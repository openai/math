module

public import OAI.NumberTheory.Langlands.Tiling
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Clipped distance in a cube chart

We need a global gauge with a sharp triangle rule (incremental cost) whose
small balls are literally cubes. Also the connected component is open.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid

open Set Filter MeasureTheory Topology
open scoped Pointwise

variable {A : Type} {d : ℕ} [Group A] [TopologicalSpace A] [MeasurableSpace A]

public structure Pitch (μ : Measure A) (C : CubeChart A d) (l : A → ℝ) : Prop where
  ok : C.OK μ
  one : l 1 = 0
  nn : ∀ x, 0 ≤ l x
  cap : ∀ x, l x ≤ 1
  inv : ∀ x, l x⁻¹ ≤ 2 * l x
  left : ∀ x y, l (x * y) ≤ 2 * l x + l y
  right : ∀ x y, l (x * y) ≤ l x + 2 * l y
  near : ∀ᶠ x in 𝓝 1, l x = 2 * ‖C.coord x‖
  ball : ∀ᶠ r in 𝓝 0, {x | l x ≤ r} = C.cube r

variable [IsTopologicalGroup A] {μ : Measure A} {C : CubeChart A d}

omit [IsTopologicalGroup A] [MeasurableSpace A] in
lemma near_mul (h : C.Local) :
    ∀ᶠ z : A × A in 𝓝 (1,1),
      ‖C.coord (z.1*z.2)‖ ≤ 2 * ‖C.coord z.1‖ + ‖C.coord z.2‖ ∧
      ‖C.coord (z.1*z.2)‖ ≤ ‖C.coord z.1‖ + 2 * ‖C.coord z.2‖ := by
  obtain ⟨B, -, H⟩ := h.mul
  have e : ∀ᶠ x in 𝓝 (1:A), B * ‖C.coord x‖ < 1 :=
    (h.tendsto_coord.norm.const_mul B).eventually (gt_mem_nhds (by simp))
  filter_upwards [H, (continuous_fst.tendsto _).eventually e, (continuous_snd.tendsto _).eventually e]
    with z err hz hz'
  have h₁ := norm_sub_norm_le (C.coord (z.1*z.2)) (C.coord z.1 + C.coord z.2)
  have h₂ := norm_add_le (C.coord z.1) (C.coord z.2)
  constructor
  · linarith [mul_le_mul_of_nonneg_right hz'.le (norm_nonneg (C.coord z.1))]
  · linarith [mul_le_mul_of_nonneg_right hz.le (norm_nonneg (C.coord z.2))]

public lemma exists_pitch (ok : C.OK μ) : ∃ l, Pitch μ C l := by
  classical
  let h := ok.toLocal
  let good (x : A) := C.atPt (C.coord x) = x
  have ti : Tendsto (fun x : A => x⁻¹) (𝓝 1) (𝓝 1) := by simpa using continuous_inv.tendsto (1:A)
  have hi : ∀ᶠ x : A in 𝓝 1, good x⁻¹ ∧ ‖C.coord x⁻¹‖ ≤ 2 * ‖C.coord x‖ := by
    refine (ti.eventually h.near).and ?_
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      (h.displacement 2 (by norm_num))] with x hx using by simpa [h.coord_one] using hx.1
  have tm : Tendsto (fun z : A × A => z.1*z.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using continuous_mul.tendsto ((1:A),(1:A))
  have td : Tendsto (fun δ : ℝ => (δ,δ)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_id
  have hm := td.eventually (h.near_prod_cube ((tm.eventually h.near).and (near_mul h)))
  obtain ⟨δ, hδ, δ1, inv, mul⟩ := (frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_lt_nhds (show (0:ℝ)<1 by simp)).and ((h.near_cube hi).and hm)) |>.exists
  let l x := if good x then min δ (2 * ‖C.coord x‖) else δ
  have nn x : 0 ≤ l x := by unfold l; split <;> positivity
  have cap x : l x ≤ δ := by unfold l; split <;> simp
  have le x (g : good x) : l x ≤ 2 * ‖C.coord x‖ := by simp [l,g]
  have low x (hx : l x < δ) : l x = 2 * ‖C.coord x‖ ∧ x ∈ C.cube (l x) := by
    unfold l at *
    split at hx
    · rename_i g
      rw [ite_eq_left g, min_eq_right ((min_lt_iff.mp hx).resolve_left (lt_irrefl _)).le]
      exact ⟨rfl, C.coord x, by simp, g⟩
    · exact (lt_irrefl _ hx).elim
  have mem x (hx : l x < δ) := C.cube_mono hx.le (low x hx).2
  have both x y : l (x*y) ≤ 2*l x + l y ∧ l (x*y) ≤ l x + 2*l y := by
    rcases le_or_gt δ (l x) with hx|hx
    · constructor <;> linarith [nn y, cap (x*y)]
    rcases le_or_gt δ (l y) with hy|hy
    · constructor <;> linarith [nn x, cap (x*y)]
    obtain ⟨g,h₁,h₂⟩ := mul x (mem x hx) y (mem y hy)
    rw [(low x hx).1, (low y hy).1]
    constructor <;> linarith [le (x*y) g]
  have near : ∀ᶠ x : A in 𝓝 1, l x = 2 * ‖C.coord x‖ := by
    filter_upwards [h.near, (h.tendsto_coord.norm.const_mul 2).eventually
      (eventually_lt_nhds (b := δ) (by simpa))] with x g hx
    unfold l
    rw [ite_eq_left (show good x from g), min_eq_right hx.le]
  refine ⟨l,ok,by simpa [h.coord_one] using near.self_of_nhds,nn,
    fun x => (cap x).trans δ1.le, ?_,fun x y => (both x y).1, fun x y => (both x y).2,
    near,?_⟩
  · intro x
    rcases le_or_gt δ (l x) with hx|hx
    · linarith [cap x⁻¹]
    obtain ⟨g,hi⟩ := inv x (mem x hx)
    rw [(low x hx).1]
    linarith [le x⁻¹ g]
  · filter_upwards [h.bound,h.near_cube h.near,eventually_lt_nhds hδ] with r bound good' hr
    ext x
    constructor
    · intro (hx : l x ≤ r)
      exact C.cube_mono hx (low x (hx.trans_lt hr)).2
    · intro hx
      exact (le _ (good' x hx)).trans (by linarith [bound x hx])

omit [MeasurableSpace A] in
public lemma open_component (h : C.Local) : IsOpen (connectedComponent (1 : A)) := by
  apply (Subgroup.connectedComponentOfOne A).isOpen_of_mem_nhds (g := 1)
  obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp h.backward
  have hc : IsPreconnected (C.cube r) := by
    have : IsPreconnected {u : Fin d → ℝ | ‖u‖ ≤ r / 2} := by
      simpa [Metric.closedBall] using (convex_closedBall (0 : Fin d → ℝ) (r/2)).isPreconnected
    exact this.image _ fun u (hu : ‖u‖ ≤ _) => (H (by
      rw [dist_zero_right]; exact lt_of_le_of_lt hu (by linarith))).continuousWithinAt
  exact mem_of_superset (h.cube_mem_nhds hr) (hc.subset_connectedComponent (h.one_mem hr.le))

variable {l : A → ℝ}

public lemma Pitch.cont (p : Pitch μ C l) : Continuous l := by
  have t : Tendsto l (𝓝 1) (𝓝 0) := by
    simpa using (p.ok.toLocal.tendsto_coord.norm.const_mul 2).congr' (EventuallyEq.symm (g := fun y => 2 * ‖C.coord y‖) p.near)
  apply continuous_iff_continuousAt.mpr
  intro x
  have s : Tendsto (fun y => l (x⁻¹*y)) (𝓝 x) (𝓝 0) :=
    t.comp (by simpa using (show Continuous (fun y => x⁻¹*y) by fun_prop).tendsto x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (show Tendsto (fun y => 4*l (x⁻¹*y))
    (𝓝 x) (𝓝 0) by simpa using s.const_mul 4)
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := p.right y (x⁻¹*y)⁻¹
    rw [show y * (x⁻¹*y)⁻¹ = x by simp] at h
    linarith [p.inv (x⁻¹*y)]
  · have h := p.right x (x⁻¹*y)
    rw [mul_inv_cancel_left] at h
    linarith [p.nn (x⁻¹*y)]

omit [IsTopologicalGroup A] in
public lemma Pitch.basis (p : Pitch μ C l) (s : Set A) (hs : s ∈ 𝓝 1) :
    ∃ r : ℝ, 0 < r ∧ {x | l x ≤ r} ⊆ s := by
  obtain ⟨r,hr,h,inc⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    (p.ball.and (p.ok.toLocal.near_cube (eventually_mem_set.mpr hs)))).exists
  exact ⟨r,hr,by rw [h]; exact fun _ => inc _⟩

namespace Pitch

variable (p : Pitch μ C l)

include p

omit [IsTopologicalGroup A] in
lemma pow (x : A) (n : ℕ) : l (x^n) ≤ 2*n*l x := by
  induction n with
  | zero => simp [p.one]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [p.right (x^n) x]

omit [IsTopologicalGroup A] in
lemma no_small :
    ∃ V ∈ 𝓝 (1:A), ∀ (x : A) (n : ℕ), (∀ k ≤ n, x^k ∈ V) → n*l x ≤ 2 := by
  obtain ⟨B,-,h⟩ := p.ok.toLocal.mul
  rw [nhds_prod_eq] at h
  obtain ⟨U,hU,W,hW,h⟩ := mem_prod_iff.mp h
  refine ⟨_, inter_mem (inter_mem hU hW) (inter_mem p.near
    ((p.ok.toLocal.tendsto_coord.norm.const_mul B).eventually
      (eventually_lt_nhds (b := (1:ℝ)/2) (by norm_num)))), ?_⟩
  intro x n hx
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  have xone := hx 1 hn
  rw [pow_one] at xone
  have err (k : ℕ) (hk : k ≤ n) :
      ‖C.coord (x^k) - k • C.coord x‖ ≤ k * ‖C.coord x‖/2 := by
    induction k with
    | zero => simp [p.ok.toLocal.coord_one]
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      specialize ih hk'
      obtain ⟨⟨hu,-⟩,-,hsmall⟩ := hx k hk'
      specialize h (show (x^k,x) ∈ U ×ˢ W from ⟨hu,xone.1.2⟩)
      simp only [mem_ofPred_eq] at hsmall h
      rw [pow_succ, add_smul, one_smul, Nat.cast_succ]
      rw [← dist_eq_norm]
      apply (dist_triangle _ (C.coord (x^k)+C.coord x) _).trans
      rw [dist_add_right, dist_eq_norm, dist_eq_norm]
      linarith [mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg (C.coord x))]
  specialize err n le_rfl
  rw [norm_sub_rev] at err
  have b := (norm_sub_norm_le _ _).trans err
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at b
  have ex := xone.2.1
  have en := (hx n le_rfl).2.1
  simp only [mem_ofPred_eq] at ex en
  rw [ex]
  linarith [p.cap (x^n)]

/-- Local powers trick upgrades continuity to uniform Lipschitz. -/
public lemma conjugation (T : Set A) (hT : IsCompact T) :
    ∃ B > 0, ∀ g ∈ T, ∀ x, l (g⁻¹*x*g) ≤ B * l x := by
  obtain ⟨V,hV,h⟩ := p.no_small
  obtain ⟨_,W,-,hW,h₁,h₂,h₃⟩ := generalized_tube_lemma hT
    (isCompact_singleton (x := (1:A))) (isOpen_interior (s := V) |>.preimage
      (show Continuous (fun z : A × A => z.1⁻¹*z.2*z.1) by fun_prop)) (by
        rintro ⟨g,x⟩ ⟨-,hx⟩
        change x = 1 at hx
        simpa [hx] using mem_interior_iff_mem_nhds.mpr hV)
  obtain ⟨r,hr,inc⟩ := p.basis W (hW.mem_nhds (h₂ rfl))
  refine ⟨8/r, by positivity, fun g hg x => ?_⟩
  let y := g⁻¹*x*g
  by_contra! bad
  have pos : 0 < l y := lt_of_le_of_lt (mul_nonneg (by positivity) (p.nn x)) bad
  rw [div_mul_eq_mul_div, div_lt_iff₀ hr] at bad
  let n := ⌈3 / l y⌉₊
  have low : 3 ≤ n * l y := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  suffices n * l y ≤ 2 by linarith
  refine h y n fun k hk => ?_
  have upper : k * l y ≤ 4 := by
    have : (k:ℝ)-1 < 3/l y := sub_lt_iff_lt_add.mpr <|
      lt_of_le_of_lt (Nat.cast_le.mpr hk) (Nat.ceil_lt_add_one (by positivity))
    linarith [(lt_div_iff₀ pos).mp this, p.cap y]
  have small : l (x^k) ≤ r := by
    apply (p.pow x k).trans
    linarith [mul_le_mul_of_nonneg_left bad.le (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right upper hr.le]
  have eq : y^k = g⁻¹ * x^k * g := by
    simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj (g⁻¹)) x k).symm
  rw [eq]
  exact interior_subset (h₃ (a := (g,x^k)) ⟨h₁ hg,inc small⟩)

omit [IsTopologicalGroup A] in
public lemma relative {I : Type*} {f : Filter I} {r s : I → ℝ}
    (hr : Tendsto r f (𝓝[>] 0)) (hs : Tendsto s f (𝓝[>] 0))
    {a : ℝ} (rat : Tendsto (fun i => r i / s i) f (𝓝 a)) :
    Tendsto (fun i => μ.real {x | l x ≤ r i} / C.mass (s i)) f (𝓝 (a^d)) := by
  have w := (((p.ok.calibrated.comp hr).div_const C.c).mul (rat.pow d))
  rw [div_self C.pos.ne',one_mul] at w
  refine w.congr' ?_
  filter_upwards [(hr.mono_right nhdsWithin_le_nhds).eventually p.ball,
    hr.eventually (eventually_mem_set.mpr self_mem_nhdsWithin),
    hs.eventually (eventually_mem_set.mpr self_mem_nhdsWithin)]
    with i ball (hr' : 0 < r i) (hs' : 0 < s i)
  rw [ball, div_pow, CubeChart.mass, Function.comp_apply]
  have hc := C.pos
  field_simp

omit [IsTopologicalGroup A] in
public lemma compact : ∀ᶠ r in 𝓝 0, IsCompact {x | l x ≤ r} := by
  filter_upwards [p.ball,p.ok.toLocal.compact_cube] with r eq h using eq.symm ▸ h

end Pitch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid
