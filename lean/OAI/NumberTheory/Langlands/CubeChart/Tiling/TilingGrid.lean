module

public import OAI.NumberTheory.Langlands.CubeChart.Tiling.TilingDensity
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Multi-resolution grids in a tiny chart

Take the residue classes, modulo stride, of the grid of step fast/r. Their
spacing is between side/r² (strict) and side/r. Truncate **the entire grid**
with a buffer on the slow scale around the target. On each residue class
there is still covering by cubes of the target side, and moreover disjointness
at side divided by r³.
-/

noncomputable section
open Set Filter Topology
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.CubeChart.Tiling

variable {H : Type} {d : ℕ} {I T : Type}

section Grid

private def digit {k : ℕ} (hk : 0 < k) (x : ℤ) : Fin k :=
  ⟨(x % (k:ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr
      (Int.emod_lt_of_pos _ (by positivity))⟩

private lemma digit_add {k : ℕ} (hk : 0 < k) (i : Fin k) (z : ℤ) :
    digit hk (i.val + k*z) = i := by
  apply Fin.ext
  change (_ % _ : ℤ).toNat = _
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.isLt)]
  simp

private lemma digit_sep {k : ℕ} (hk : 0 < k) {x y : ℤ}
    (h : digit hk x = digit hk y) (ne : x ≠ y) : (k : ℤ) ≤ |x-y| := by
  have e : x % (k : ℤ) = y % (k : ℤ) := by
    have c (z : ℤ) : ((digit hk z).val : ℤ) = z % (k : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
    rw [← c,← c,h]
  apply Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne))
  rw [dvd_abs]
  exact ⟨x / (k:ℤ) - y / (k:ℤ), by
    linarith [Int.emod_add_mul_ediv x k, Int.emod_add_mul_ediv y k]⟩

private def grid (b : ℝ) (z : Fin d → ℤ) : Fin d → ℝ := fun i => z i * b

private lemma finite_grid {b : ℝ} (hb : 0 < b) (R : ℝ) :
    {z : Fin d → ℤ | ‖grid b z‖ ≤ R}.Finite := by
  refine (Finite.pi' (fun _ => finite_Icc (-⌈R/b⌉) ⌈R/b⌉)).subset ?_
  intro z hz i
  have h := (norm_le_pi_norm (grid b z) i).trans hz
  change |(z i : ℝ) * b| ≤ R at h
  rw [abs_mul,abs_of_pos hb] at h
  have le := ((le_div_iff₀ hb).mpr h).trans (Int.le_ceil _)
  exact abs_le.mp (by exact_mod_cast le)

private def encode (k : ℕ) : (Fin d → Fin k) ≃ Fin (k ^ d) :=
  Fintype.equivFinOfCardEq (by simp)

private def residue {k : ℕ} (hk : 0 < k) (z : Fin d → ℤ) : Fin (k ^ d) :=
  encode k (fun i => digit hk (z i))

private lemma grid_sep {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k) {z w : Fin d → ℤ}
    (ne : z ≠ w) (e : residue hk z = residue hk w) :
    k*b ≤ ‖grid b z - grid b w‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  apply le_trans _ (norm_le_pi_norm _ i)
  have lo := digit_sep hk (congrFun ((encode k).injective e) i) hi
  simp only [Pi.sub_apply,grid,Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hb]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lo) hb.le

private lemma grid_single {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k)
    (i : Fin k) (x : ℝ) :
    ∃ z : ℤ, digit hk z = i ∧ |(z:ℝ)*b - x| ≤ k*b/2 := by
  have p : 0 < k*b := by positivity
  let t := (x - i.val*b + k*b/2)/(k*b)
  refine ⟨_,digit_add hk i ⌊t⌋, ?_⟩
  push_cast
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ p).mp (Int.lt_floor_add_one t)],
    by linarith [(le_div_iff₀ p).mp (Int.floor_le t)]⟩

private lemma grid_cover {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 0 < k)
    (i : Fin (k ^ d)) (u : Fin d → ℝ) :
    ∃ z : Fin d → ℤ, residue hk z = i ∧ ‖grid b z - u‖ ≤ k*b/2 := by
  obtain ⟨j,rfl⟩ := (encode k).surjective i
  choose z hz close using fun a => grid_single hb hk (j a) (u a)
  exact ⟨z,congrArg (encode k) (funext hz),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr close⟩

end Grid

@[expose] public section

structure Scales (l : Filter I) (f : T) (side : I → T → ℝ) (slow : I → ℝ) : Prop where
  tendsto : Tendsto slow l (𝓝[>] 0)
  small (t) : ∀ᶠ i in l, 0 < side i t ∧ side i t ≤ slow i
  sep (t) (h : t ≠ f) : Tendsto (fun i => side i f / side i t) l (𝓝 0)

variable {l : Filter I}

lemma pos {a : I → ℝ} (ha : Tendsto a l (𝓝[>] 0)) : ∀ᶠ i in l, 0 < a i :=
  (tendsto_nhdsWithin_iff.mp ha).2

lemma toZero {a : I → ℝ} (ha : Tendsto a l (𝓝[>] 0)) : Tendsto a l (𝓝 0) :=
  (tendsto_nhdsWithin_iff.mp ha).1

lemma stretch {a : I → ℝ} (ha : Tendsto a l (𝓝[>] 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => r * a i) l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (toZero ha).const_mul r,
    (pos ha).mono fun _ => mul_pos hr⟩

lemma shorter {a b : I → ℝ} (hb : Tendsto b l (𝓝[>] 0))
    (h : ∀ᶠ i in l, 0 < a i ∧ a i ≤ b i) : Tendsto a l (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (toZero hb)
      (h.mono fun _ h => h.1.le) (h.mono fun _ h => h.2),
    h.mono fun _ h => h.1⟩

lemma Scales.tendsto_side {f : T} {side : I → T → ℝ} {slow : I → ℝ}
    (σ : Scales l f side slow) (t : T) :
    Tendsto (fun i => side i t) l (𝓝[>] 0) :=
  shorter σ.tendsto (σ.small t)

lemma Scales.single {a : I → ℝ} (ha : Tendsto a l (𝓝[>] 0)) :
    Scales l () (fun i _ => a i) a :=
  ⟨ha,fun _ => (pos ha).mono fun _ h => ⟨h,le_rfl⟩,
    fun _ h => (h (Subsingleton.elim _ _)).elim⟩

def Separated [Group H] (C : CubeChart H d) (r : ℝ) {fast : ℝ} {side : T → ℝ}
    (N : Net H d fast side) : Prop :=
  ∀ (t : T) {k k'}, k ≠ k' → N.branch t k = N.branch t k' →
    let X := C.cube (side t / r^3)
    Disjoint (N.center k • X) (N.center k' • X)

end

section Build

private lemma stride_pos (fast side : ℝ) : 0 < stride fast side :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)

variable [Group H] {C : CubeChart H d} {r R : ℝ}

private structure Ready (C : CubeChart H d) (r R fast : ℝ) (side : T → ℝ)
    (slow : ℝ) : Prop where
  fast_pos : 0 < fast
  slow_pos : 0 < slow
  small : r * slow ≤ R/16
  pos (t) : 0 < side t
  le (t) : side t ≤ slow
  hi (t) : r * (stride fast (side t) * (fast/r)) ≤ side t
  lo (t) : r * (side t/r^3) < stride fast (side t) * (fast/r)
  buffer : C.cube (4*slow) * (C.cube slow)⁻¹ ⊆ C.cube (10*slow)

variable {fast slow : ℝ} {side : T → ℝ}
  (τ : Tiny C r R) (h : Ready C r R fast side slow)
include τ h

private lemma short : slow ≤ R/16 :=
  le_trans (le_mul_of_one_le_left h.slow_pos.le τ.factor.le) h.small

private lemma target {g y : H} (hy : y ∈ (g • C.cube (R/2)) * C.cube (4*slow)) :
    g⁻¹ * y ∈ C.cube R ∧ ‖C.coord (g⁻¹ * y)‖ ≤ 3*R/8 := by
  obtain ⟨_,⟨x,hx,rfl⟩,z,hz,rfl⟩ := hy
  simp only [smul_eq_mul,mul_assoc, inv_mul_cancel_left]
  have r2 := half_le_self τ.pos.le
  obtain ⟨disp,e⟩ := τ.ofCube (C.cube_mono r2 hx)
    (show 4*slow ≤ R by linarith [short τ h,τ.pos])
    (show x*z ∈ _ from smul_mem_smul_set hz)
  rw [norm_sub_rev] at disp
  have b : ‖C.coord (x*z)‖ ≤ 3*R/8 := by
    linarith [h.small,τ.bound r2 hx,norm_sub_norm_le (C.coord (x*z)) (C.coord x)]
  exact ⟨⟨_, b.trans (by linarith [τ.pos]), e⟩, b⟩

private lemma build {s : Set H} {g : H} (hs : s ⊆ g • C.cube (R/2)) :
    ∃ N : Net H d fast side, C.Fits s slow N ∧ Separated C r N := by
  let u := grid (d := d) (fast/r)
  let p := fun z => g * C.atPt (u z)
  let A := {z | ‖u z‖ ≤ R/2 ∧ p z ∈ s * C.cube (10*slow)}
  have step := div_pos h.fast_pos τ.rpos
  have fin : A.Finite := (finite_grid step (R/2)).subset (fun _ hz => hz.1)
  let := fin.fintype
  let e := (Fintype.equivFin A).symm
  let N : Net H d fast side := {
    n := Fintype.card A
    center := fun k => p (e k)
    branch := fun t k => residue (stride_pos fast (side t)) (e k) }
  refine ⟨N, ⟨fun k => (e k).property.2, ?_⟩, ?_⟩
  · intro t b y hy
    obtain ⟨mem,bound⟩ := target τ h (mul_subset_mul hs Subset.rfl hy)
    obtain ⟨z,digit,close⟩ := grid_cover step (stride_pos fast (side t)) b (C.coord (g⁻¹*y))
    have c : r * ‖u z - C.coord (g⁻¹*y)‖ ≤ side t/2 := by
      apply (mul_le_mul_of_nonneg_left close τ.rpos.le).trans
      linarith [h.hi t]
    have zu : ‖u z‖ ≤ R/2 := by
      have c' := (le_mul_of_one_le_left (norm_nonneg _) τ.factor.le).trans c
      linarith [norm_sub_norm_le (u z) (C.coord (g⁻¹*y)), h.le t, short τ h, τ.pos]
    have hit : (p z)⁻¹*y ∈ C.cube (side t) := by
      rw [show (p z)⁻¹*y = (C.atPt (u z))⁻¹*(g⁻¹*y) by simp [p,mul_assoc]]
      exact mem_smul_set_iff_inv_smul_mem.mp
        (τ.toCube (C.mem_cube zu) mem (by rwa [τ.exact zu]))
    have za : z ∈ A := by
      refine ⟨zu, ?_⟩
      apply mul_subset_mul Subset.rfl h.buffer
      rw [← mul_assoc]
      refine ⟨y,hy, ((p z)⁻¹*y)⁻¹, inv_mem_inv.mpr (C.cube_mono (h.le t) hit), ?_⟩
      simp
    obtain ⟨k,ek⟩ := e.surjective ⟨z,za⟩
    have : (e k).val = z := congrArg Subtype.val ek
    rw [← this] at digit hit
    exact ⟨k,digit,hit⟩
  · intro t k k' ne eq
    change Disjoint (p (e k) • _) (p (e k') • _)
    have b (k) : ‖u (e k)‖ ≤ R/2 := (e k).property.1
    have sep := grid_sep step (stride_pos fast (side t))
      (Subtype.val_injective.ne (e.injective.ne ne)) eq
    have ht : side t / r^3 ≤ R := (div_le_self (h.pos t).le (one_le_pow₀ τ.factor.le)).trans
      ((h.le t).trans (by linarith [short τ h,τ.pos]))
    have dis := τ.disjoint ht (C.mem_cube (b k)) (C.mem_cube (b k')) (by
      rw [τ.exact (b k),τ.exact (b k')]
      exact (h.lo t).trans_le sep)
    unfold p
    rw [mul_smul,mul_smul]
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp dis
      (mem_smul_set_iff_inv_smul_mem.mp x) (mem_smul_set_iff_inv_smul_mem.mp y)

end Build

section Eventual

variable {r : ℝ}

private lemma stride_range (hr : 1 < r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a = b ∨ a/b < (r-1)/r) :
    b < r * (stride a b * a) ∧ stride a b * a ≤ b := by
  rcases h with rfl|lt
  · rw [show stride a a = 1 by simp [stride, ha.ne']]
    push_cast
    rw [one_mul]
    exact ⟨lt_mul_of_one_lt_left ha hr,le_rfl⟩
  have rp : 0 < r := zero_lt_one.trans hr
  rw [div_lt_div_iff₀ hb rp] at lt
  have ab : a ≤ b := le_of_mul_le_mul_right (by linarith) rp
  rw [stride,max_eq_right (Nat.le_floor (by simpa using (one_le_div ha).mpr ab))]
  have t := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (b/a))
  exact ⟨by linarith [mul_lt_mul_of_pos_left t rp],
    (le_div_iff₀ ha).mp (Nat.floor_le (div_pos hb ha).le)⟩

variable {l : Filter I} {f : T} {side : I → T → ℝ} {slow : I → ℝ}
  (σ : Scales l f side slow)
include σ

private lemma spacing (hr : 1 < r) (t : T) :
    ∀ᶠ i in l,
      let a := side i f
      let b := side i t
      let δ := stride a b * (a/r)
      r * δ ≤ b ∧ r * (b/r^3) < δ := by
  have rp : 0 < r := zero_lt_one.trans hr
  have ratio : ∀ᶠ i in l, side i f = side i t ∨ side i f / side i t < (r-1)/r := by
    by_cases e : t = f
    · simp [e]
    · exact ((σ.sep t e).eventually (gt_mem_nhds (div_pos (sub_pos.mpr hr) rp))).mono
        fun _ => Or.inr
  filter_upwards [ratio,σ.small t,σ.small f] with i h ht hf
  obtain ⟨lo,hi⟩ := stride_range hr hf.1 ht.1 h
  dsimp
  constructor
  · rwa [← mul_div_assoc,mul_div_cancel₀ _ rp.ne']
  · apply lt_of_mul_lt_mul_left _ (pow_pos rp 2).le
    field_simp
    linarith

public lemma local_grid [Finite T] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {C : CubeChart H d} {R : ℝ} (τ : Tiny C r R) (h : C.Local)
    {s : Set H} {g : H} (hs : s ⊆ g • C.cube (R/2)) :
    ∀ᶠ i in l, ∃ N : Net H d (side i f) (side i),
      C.Fits s (slow i) N ∧ Separated C r N := by
  filter_upwards [eventually_all.mpr (spacing σ τ.factor),eventually_all.mpr σ.small,
    pos σ.tendsto,(toZero (stretch σ.tendsto τ.rpos)).eventually
      (gt_mem_nhds (div_pos τ.pos (show (0:ℝ) < 16 by norm_num))),
    h.recenter (stretch σ.tendsto (show (0:ℝ) < 4 by norm_num)) σ.tendsto]
    with i spacing sm sp tiny rc
  refine build τ ⟨(sm f).1,sp,tiny.le,fun t => (sm t).1,fun t => (sm t).2,
    fun t => (spacing t).1,fun t => (spacing t).2,?_⟩ hs
  exact (mul_subset_mul Subset.rfl subset_union_right).trans
    (rc.2.trans (C.cube_mono (by linarith)))

end Eventual

end OAI.NumberTheory.Langlands.CubeChart.Tiling
