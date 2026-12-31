module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Game
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Same-center switch between two branch readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {N X : Type} [Nontrivial N] [Finite X]
variable (c : LocalScene p N) (a : Apt N)

namespace Handshake

open ArithmeticGeometry.Langlands

open _root_.NumberField Measurements.Reading

variable {F : Type} [Field F] (ι : F →+* Cp p) (m : ℕ)

lemma cross_ball {Z : Type} [Finite Z] (f : X → Z)
    {y y' : X → 𝓞 F} {v : Z → 𝓞 F}
    (h : ∀ i, y' i = y i + v (f i)) (d : ℝ) :
    (arith ι m y).ball d ⊓ ((arith ι m v).pull f).ball d ≤
      (arith ι m y').ball d := by
  let toA := algebraMap (𝓞 F) (AinfOrder p F)
  unfold arith
  rw [pull_branch]
  intro z hz
  have e : combine p (fun i => toA (y' i)) z =
      combine p (fun i => toA (y i)) z + combine p ((fun j => toA (v j)) ∘ f) z := by
    let := Fintype.ofFinite X
    simp only [combine_apply, h, map_add, smul_add, finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib, Function.comp_apply]
  change combine p (fun i => toA (y' i)) z ∈
    (Measurements.Reading.slice p ((AinfOrder.branch p ι 0)^m) d).restrictScalars (AinfC p)
  rw [e]
  exact add_mem hz.1 hz.2

variable [NumberField F] [VerticalSystem] [TestAPI] [Nonempty X]

theorem test_switch {Z : Type} [Finite Z] (f : X → Z)
    {y y' : X → 𝓞 F} {v : Z → 𝓞 F} (h : ∀ i, y' i = y i + v (f i))
    (t : ℝ) {u : Plane} {g} (hg : IsDepth g)
    (hu : ∀ q, g q ≤ ⟪u,q⟫⁺) :
    c.test a t (arith ι m y') g ≤
      c.test a t (arith ι m y) g ⊔ c.D.record (a.atTime t u) f := by
  let s := c.test a t (arith ι m y) g ⊔ c.D.record (a.atTime t u) f
  let S := c.spectrum s
  have hv : (arith ι m v).Valid := valid_branch ..
  have hy : (arith ι m y).Valid := valid_branch ..
  have hz : (arith ι m y').Valid := valid_branch ..
  have H : S.Accepts a t id (arith ι m y) g :=
    (c.test_le_iff_id hy hg).mp le_sup_left
  apply (c.test_le_iff_id hz hg).mpr
  refine ⟨H.1, fun q hq => (S.le_profile hz).mpr ?_⟩
  have hot := S.profile_site (H.1.comp f) (c.held_iff.mpr le_sup_right)
    (a := a) (v := u) hv q
  rw [S.profile_comp H.1 a f hv] at hot
  have vp := (depth_ofReal_le.mpr (hu q)).trans hot
  exact nonpos_iff_eq_zero.mp ((S.capacity a t id q).anti (cross_ball ι m f h _)
    |>.trans_eq (((S.capacity a t id q).inf_eq_zero ..).mpr
      ⟨(S.le_profile hy).mp (H.2 _ hq), (S.le_profile (hv.pull f)).mp vp⟩))

theorem read_switch {Z : Type} [Finite Z] (f : X → Z)
    {y y' : X → 𝓞 F} {v : Z → 𝓞 F} (h : ∀ i, y' i = y i + v (f i))
    (s : Rise) (r b : ℝ) {M T} (hM : 0 ≤ M) (hT : 0 ≤ T) (t : ℝ) :
    putRead c a (arith ι m y') s r b t M T ≤
      putRead c a (arith ι m y) s r b t M T ⊔ c.D.record (a.atTime t ((M+T : ℝ) : Plane)) f := by
  unfold putRead
  rw [sup_assoc]
  apply sup_le_sup le_rfl
  refine test_switch c a ι m f h t (.of_continuous (by unfold peak; fun_prop)) ?_
  intro q
  simp [Complex.inner]
  calc
    _ ≤ (M+T)*q.re⁺ := by
      rw [peak,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tent_le_pos ..) hT)
    _ ≤ _ := by
      rw [posPart_def,mul_max_of_nonneg _ _ (add_nonneg hM hT),mul_zero,mul_comm,posPart_def]

end Handshake
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
