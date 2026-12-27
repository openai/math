module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Comets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateAnalytic
public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# The weight-one series at a marked point

We compute the Eisenstein summation for weight one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp

open BSD.Modular GF Ell Tate
open Topology Filter SummationFilter
open scoped UpperHalfPlane

def tooth (z : ℂ) := -(v z)/(1-v z)

def tong (z : ℂ) := 1/2 - tooth z

variable {τ : ℍ} {z : ℂ}

private lemma away (h : z ∉ lattice τ) : 1-v z ≠ 0 :=
  sub_ne_zero.mpr (by simpa using ((ok_v h).2 0).symm)

lemma tooth_neg (h : z ∉ lattice τ) : tooth (-z) + tooth z = 1 := by
  simp only [tooth]
  have hn : -z ∉ lattice τ := by simpa
  field_simp [away h, away hn]
  rw [v_neg]
  field_simp [v_ne]
  ring

private lemma wings (f : ℤ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-((n:ℤ)+1)) ((n:ℤ)+1), f k =
      f (-((n:ℤ)+1)) + f ((n:ℤ)+1) + ∑ k ∈ Finset.Icc (-↑n) (n:ℤ), f k := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega),
    show -((n:ℤ)+1)+1 = -↑n by ring, Finset.sum_insert (by simp),
    ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), add_assoc]

lemma tong_sum (h : z ∉ lattice τ) :
    HasSum (fun k : ℤ => 1 / (z + k)) (-rho * tong z) (symmetricIcc ℤ) := by
  have hw : z ∈ Complex.integerComplement := by
    rintro ⟨n,rfl⟩
    exact h (mem_lattice.mpr ⟨0,n,by simp⟩)
  have eq : -rho * tong z = (∑' n : ℕ, cotTerm z n) + 1 / z := by
    rw [← cot_series_rep' hw, sub_add_cancel, Complex.cot_pi_eq_exp_ratio,
      tong, tooth, rho, ← show v z = Complex.exp (2*Real.pi*Complex.I*z) from rfl]
    field_simp [away h]
    ring_nf
    simp [Complex.I_sq]
  rw [hasSum_symmetricIcc_iff, eq]
  apply ((summable_cotTerm hw).hasSum.tendsto_sum_nat.add_const _).congr
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [wings, Finset.sum_range_succ, add_right_comm _ (cotTerm z n), ih]
    push_cast
    simp [cotTerm, sub_eq_add_neg, add_comm]

structure Tip (τ : ℍ) where
  t : ℂ → ℂ
  tail : Tendsto t (𝓝 0) (𝓝 0)
  step : ∀ z ∉ lattice τ, t (v z) = tooth z + t (v (τ+z))

namespace Tip

variable (p : Tip τ)

/-- Uncorrected weight-one Eisenstein. -/
def wand (z : ℂ) := 1/2 - p.t (v z) + p.t (v (τ + -z))

private lemma wand_alt (h : z ∉ lattice τ) :
    p.wand z = tong z - p.t (v (τ+z)) + p.t (v (τ + -z)) := by
  rw [wand, tong, p.step z h]; ring

lemma wand_neg (h : z ∉ lattice τ) : p.wand (-z) = -p.wand z := by
  rw [p.wand_alt h, p.wand_alt (by simpa), neg_neg, tong, tong]
  linear_combination - tooth_neg h

lemma wand_up (h : z ∉ lattice τ) : p.wand (z+τ) = p.wand z + 1 := by
  rw [add_comm z, wand, wand, show (τ : ℂ) + -(τ + z) = -z by abel,
    p.step z h, p.step (-z) (by simpa)]
  linear_combination tooth_neg h

private lemma not_tau (h : z ∉ lattice τ) (n : ℤ) : z + n * τ ∉ lattice τ := by
  rwa [Submodule.add_mem_iff_left _ (mem_lattice.mpr ⟨n,0,by simp⟩)]

private lemma tick (h : z ∉ lattice τ) (n : ℕ) :
    ∑ k ∈ Finset.Icc (-↑n) (n:ℤ), tong (z + k*τ) =
    p.wand z + p.t (v (z + (n+1)*τ)) - p.t (v (-z + (n+1)*τ)) := by
  induction n with
  | zero =>
    rw [p.wand_alt h]
    simp
    rw [add_comm (τ:ℂ) z, add_comm (τ:ℂ)]
    ring
  | succ n ih =>
    have a (w : ℂ) (hw : w ∉ lattice τ) : w + (n+1)*τ ∉ lattice τ := by
      simpa using not_tau hw (n+1)
    have b : -z ∉ lattice τ := by simpa
    push_cast
    rw [wings, ih, p.step _ (a z h), p.step _ (a _ b)]
    push_cast
    rw [show z + -(n+1)*τ = -(-z + (n+1)*τ) by ring,
        show (τ:ℂ) + (z + (n+1)*τ) = z + (n+1+1)*τ by ring,
        show (τ:ℂ) + (-z + (n+1)*τ) = -z + (n+1+1)*τ by ring]
    unfold tong
    linear_combination - tooth_neg (a _ b)

private lemma tick_tail (w : ℂ) :
    Tendsto (fun n : ℕ => p.t (v (w + (n+1)*τ))) atTop (𝓝 0) := by
  suffices Tendsto (fun n : ℕ => v (w + (n+1)*τ)) atTop (𝓝 0) from p.tail.comp this
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (qnorm τ)).const_mul (v (w+τ))
  rw [mul_zero] at h
  apply h.congr
  intro n
  simp [q, v, ← Complex.exp_nat_mul, ← Complex.exp_add]; ring_nf

lemma wand_sum (h : z ∉ lattice τ) :
    HasSum (fun k : ℤ => tong (z + k*τ)) (p.wand z) (symmetricIcc ℤ) := by
  rw [hasSum_symmetricIcc_iff]
  simp only [tick p h]
  simpa using ((p.tick_tail z).const_add (p.wand z)).sub (p.tick_tail (-z))

open scoped Classical in
/-- Weight-one Eisenstein series; assigned zero at lattice points for convenience. -/
def starling (z : ℂ) : ℂ := if z ∈ lattice τ then 0 else p.wand z - z.im / (τ.im:ℂ)

lemma starling_eq (h : z ∉ lattice τ) : p.starling z = p.wand z - z.im / (τ.im:ℂ) :=
  _root_.ite_eq_right h

lemma starling_neg (z : ℂ) : p.starling (-z) = -p.starling z := by
  classical
  by_cases h : z ∈ lattice τ
  · simp [starling, h]
  rw [p.starling_eq h, p.starling_eq (by simpa), p.wand_neg h]
  simp; ring

lemma starling_per (h : z ∈ lattice τ) : Function.Periodic p.starling z := by
  classical
  have a : Function.Periodic p.starling 1 := by
    intro u
    have m : (1:ℂ) ∈ lattice τ := mem_lattice.mpr ⟨0,1,by simp⟩
    simp [starling, Submodule.add_mem_iff_left _ m, wand, v_add, v_neg, v_one]
  have b : Function.Periodic p.starling τ := by
    intro u
    have m : (τ:ℂ) ∈ lattice τ := mem_lattice.mpr ⟨1,0,by simp⟩
    simp [starling, Submodule.add_mem_iff_left _ m]
    split_ifs with hu
    · rfl
    rw [p.wand_up hu]
    rw [add_div, div_self (by exact_mod_cast τ.im_pos.ne')]
    ring
  obtain ⟨k,j,rfl⟩ := mem_lattice.mp h
  simpa using (b.zsmul k).add_period (a.zsmul j)

end Tip


private def Twinned (f : ℤ × ℤ → ℂ) (x : ℂ) : Prop :=
  ∃ g : ℤ → ℂ,
    (∀ k, HasSum (fun j => f (k,j)) (g k) (symmetricIcc ℤ)) ∧
    HasSum g x (symmetricIcc ℤ)

section

private lemma fit {f : ℤ → ℂ} {x : ℂ} (h : HasSum f x) :
    HasSum f x (symmetricIcc ℤ) :=
  Tendsto.mono_left h le_atTop

private lemma fitted {f : ℤ × ℤ → ℂ} {x y : ℂ} (h : HasSum f x) (q : Twinned f y) :
    x = y := by
  obtain ⟨g,g₁,g₂⟩ := q
  refine (fit (h.prod_fiberwise (g := g) fun k => ?_)).unique g₂
  obtain ⟨u,hu⟩ := h.summable.prod_factor k
  rwa [← (fit hu).unique (g₁ k)]

private lemma twinned_avg {ι : Type} [Fintype ι] {f : ι → ℤ × ℤ → ℂ} {x : ι → ℂ}
    (h : ∀ i, Twinned (f i) (x i)) :
    Twinned (fun w => avg fun i => f i w) (avg x) := by
  choose g g₁ g₂ using h
  exact ⟨fun k => avg fun i => g i k,
    fun k => (hasSum_sum (s := Finset.univ) fun i _ => g₁ i k).const_smul _,
    (hasSum_sum (s := Finset.univ) fun i _ => g₂ i).const_smul _⟩

end

/-- Layer k adds the multiple Dk. -/
private def layer (D : ℕ) (u : Row ℤ) (w : ℤ × ℤ) : Row ℤ :=
  u + D • ![w.1,w.2]

private lemma tile_layer (D : ℕ) (u : Row ℤ) (w) :
    tile D (layer D u w) = tile D u := by
  rw [layer, map_add, map_nsmul]
  funext i
  simp

variable {D : ℕ} [NeZero D]

private def post (D : ℕ) (τ : ℍ) (u : Row ℤ) : ℂ := vz u τ / D

omit [NeZero D] in
private lemma post_im (u : Row ℤ) :
    ((post D τ u).im:ℂ) / τ.im = u 0 / (D:ℂ) := by
  simp [post, vz]
  field_simp [show (τ.im:ℂ) ≠ 0 by exact_mod_cast τ.im_pos.ne']

private lemma post_loc (u : Row ℤ) :
    post D τ u - loc (tile D u) τ ∈ lattice τ :=
  loc_rep (a := u 0) (b := u 1) rfl rfl τ

private lemma post_ne {u} (hu : tile D u ≠ 0) : post D τ u ∉ lattice τ := by
  intro h
  apply hu
  rw [← loc_mem (τ := τ), ← sub_sub_self (post D τ u) (loc ..)]
  exact (lattice τ).sub_mem h (post_loc u)

private lemma layer_vz (u : Row ℤ) (k j : ℤ) :
    vz (layer D u (k,j)) τ = D * (post D τ u + k*τ + j) := by
  simp [vz, layer, post]
  field_simp [NeZero.ne (D:ℂ)]
  ring

namespace Tip
variable (p : Tip τ)
variable {c : Tile D → ℂ}

private lemma layer_twinned (hc : c 0 = 0) (u : Row ℤ) :
    Twinned (fun w => comet 1 c τ (layer D u w))
      (c (tile D u) • (-rho / D * p.wand (post D τ u))) := by
  by_cases h : tile D u = 0
  · simp [comet, tile_layer, h, hc]
    exact ⟨fun _ => 0, fun _ => hasSum_zero, hasSum_zero⟩
  have hz : post D τ u ∉ lattice τ := post_ne h
  refine ⟨_, ?_, ((p.wand_sum hz).mul_left (-rho/D)).const_smul (c (tile D u))⟩
  intro k
  convert! (tong_sum (not_tau hz k)).mul_left (c (tile D u) / D) using 1
  · funext j
    dsimp
    rw [comet, tile_layer, layer_vz, pow_one]
    rw [div_mul_eq_div_div]
    ring
  · rw [smul_eq_mul]; ring

private lemma wash_twinned (hc : c 0 = 0) (u : Row ℤ) :
    Twinned (fun w => glaze D (comet 1 c τ) (layer D u w))
      (glaze D (fun a => c (tile D a) • (-rho/D * p.wand (post D τ a))) u) := by
  simp only [glaze, show ∀ w b, layer D u w + b = layer D (u+b) w from
    fun w b => add_right_comm u _ b]
  exact twinned_avg fun i => p.layer_twinned hc _

def aria (P : Tile D) := p.starling (loc P τ)

private lemma aria_at (u : Row ℤ) :
    p.aria (tile D u) = p.starling (post D τ u) := by
  simpa [aria] using (p.starling_per (post_loc (D := D) u) (loc (tile D u) τ)).symm

private lemma washed (hc : c 0 = 0) (hs : ∑ P, c P = 0) (u : Row ℤ) :
    glaze D (fun a => c (tile D a) • (-rho/D * p.wand (post D τ a))) u =
      avg (fun P => -rho/D * (c P * p.aria P)) := by
  let t (v : Row ℤ) : ℂ := (-rho/D) * (v 0 / D)
  rw [glaze_cancel hs _ _ (fun i => t (u + reprTile i)) (fun j => t (reprTile j)),
    avg_prod]
  conv_rhs => rw [← avg_const (ι := Tile D) (avg _)]
  apply avg_congr
  intro i
  apply avg_equiv (Equiv.addLeft (tile D u + i))
  intro j
  dsimp
  rw [show tile D u + i + j = tile D (u + (reprTile i + reprTile j)) by
    rw [map_add, map_add, tile_reprTile, tile_reprTile, add_assoc]]
  by_cases h : tile D (u + (reprTile i + reprTile j)) = 0
  · simp [h, hc]
  rw [p.aria_at, p.starling_eq (post_ne h), post_im]
  simp only [t, Pi.add_apply, Int.cast_add]
  ring

private def blocks : Tile D × (ℤ × ℤ) ≃ Row ℤ :=
  Equiv.ofBijective (fun r => layer D (reprTile r.1) r.2) (by
    constructor
    · rintro ⟨P,k,j⟩ ⟨Q,k',j'⟩ (h : layer D _ _ = layer D _ _)
      have pq : P = Q := by simpa only [tile_layer, tile_reprTile] using congrArg (tile D) h
      subst Q
      have h' : D • ![k,j] = D • ![k',j'] := add_left_cancel h
      have a := congrFun h' 0
      have b := congrFun h' 1
      simp [NeZero.ne D] at a b
      rw [a, b]
    · intro a
      let P := tile D a
      have eq : tile D (reprTile P) = tile D a := tile_reprTile P
      choose k hk using fun i =>
        (ZMod.intCast_eq_intCast_iff_dvd_sub (reprTile P i) (a i) D).mp (congrFun eq i)
      refine ⟨⟨P,k 0,k 1⟩, ?_⟩
      funext i
      fin_cases i <;> simp [layer, ← hk])

/-- The weight-one lattice sum via the Tate product. -/
theorem ice_one (hc : c 0 = 0) (hs : ∑ P, c P = 0) :
    ice 1 c τ = (-rho/D) * ∑ P, c P * p.aria P := by
  let term P := -rho/D * (c P * p.aria P)
  have h : HasSum (glaze D (comet 1 c τ) ∘ blocks (D := D)) (ice 1 c τ) :=
    blocks.hasSum_iff.mpr (comet_summable_glaze (by decide) hs τ.im_pos).hasSum
  have h' : HasSum (fun _ : Tile D => avg term) (ice 1 c τ) := by
    refine h.prod_fiberwise fun P => ?_
    obtain ⟨a,ha⟩ := h.summable.prod_factor P
    have k := p.wash_twinned hc (reprTile P)
    rw [p.washed hc hs] at k
    have he : a = avg term := fitted ha k
    rwa [← he]
  rw [h'.unique (hasSum_fintype _), Finset.mul_sum]
  change ∑ _ : Tile D, avg term = ∑ P, term P
  simp [avg, Complex.real_smul, ← mul_assoc]

lemma aria_neg (P : Tile D) : p.aria (-P) = -p.aria P := by
  have a := loc_add (-P) P τ
  have n : loc (0 : Tile D) τ = 0 := by simp [loc]
  rw [neg_add_cancel, n, sub_zero] at a
  simpa [aria, add_comm, add_left_comm, p.starling_neg] using p.starling_per a (-loc P τ)

lemma aria_expand (P : Tile D) (a : ℕ) (h : a • P ≠ 0) :
    p.aria (a • P) =
      p.wand (a * loc P τ) - a * (P 0).val / (D:ℂ) := by
  let u : Row ℤ := fun i => a * (P i).val
  have m : tile D u = a • P := by
    funext i
    change (↑(u i) : ZMod D) = a • P i
    simp [u]
  have e : post D τ u = a * loc P τ := by
    simp [post, u, vz, loc]; ring
  rw [← m] at h ⊢
  rw [p.aria_at, p.starling_eq (post_ne h), post_im, e]
  simp [u]

lemma aria_exp (P : Tile D) (h : P ≠ 0) :
    p.aria P = p.wand (loc P τ) - (P 0).val / (D:ℂ) := by
  simpa using p.aria_expand P 1 (by simpa)

theorem ice_polar (M : Label D) (r : Tile D → ℚ) :
    ice 1 (mount M (polarize 1 r)) τ =
      (-rho/D) * ∑ P, r P • p.aria (display M P) := by
  let m := mount M r
  have h : ∑ P, mount M (polarize 1 r) P = 0 := by
    have eq : ∑ P, m (-P) = ∑ P, m P := Equiv.sum_comp (Equiv.neg _) m
    unfold m at eq
    simp [mount_polarize, ← Finset.sum_div, Finset.sum_add_distrib, eq]
  rw [p.ice_one (by simp [mount_polarize]) h]
  have k : ∑ P, m (-P) * p.aria P = -∑ P, m P * p.aria P := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun P => by simp [aria_neg])
  have q : ∑ P, r P • p.aria (display M P) = ∑ P, m P * p.aria P :=
    Fintype.sum_equiv (display M).toEquiv _ _ (fun P => by simp [m, mount_display, Rat.smul_def])
  unfold m at k q
  congr 1
  rw [q]
  simp [mount_polarize, div_mul_eq_mul_div, add_mul, ← Finset.sum_div,
    Finset.sum_add_distrib, k]

end Tip

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Wisp
