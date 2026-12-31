module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Rescale
public import OAI.Analysis.Langlands.Age.Score.Kernel
public import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic
import OAI.Analysis.Langlands.Age.Support
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Swapping axes in a mint
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands Geometry.Langlands

namespace Pool

variable (c : PosReal) {X : Type} (P : Pool X)

/-- Change aging rate by a factor c. -/
@[instance_reducible]
def reAge : Pool X where
  space := Rescaled ⟨(c : ℝ)⁻¹, inv_pos.mpr c.property⟩ P
  S g x := ⟨P.S (c * g) x⟩
  J m x := P.J m.val x / c

lemma dist_reAge (m n : P.reAge c) :
    dist m n = dist m.val n.val / c := by
  rw [Rescaled.dist_eq, div_eq_inv_mul]

lemma halfDist_reAge (m n : P.reAge c) :
    halfDist m n = halfDist m.val n.val / (c : ℝ)^2 := by
  rw [halfDist, dist_reAge, halfDist]
  ring

lemma J_reAge (m x) :
    (P.reAge c).J m x = P.J m.val x / c := rfl

lemma η_reAge (g m x) :
    (P.reAge c).η g m x = P.η (c * g) m.val x := by
  rw [η, dist_reAge, div_div, η]
  rfl

lemma defect_reAge (g m n) :
    (P.reAge c).defect g m n = P.defect (c * g) m.val n.val := by
  rw [defect, halfDist_reAge, halfDist_reAge, halfDist_reAge, halfDist_reAge,
    Rescaled.val_interp, Rescaled.val_zero, defect, mul_pow, ← div_div]
  ring

variable [MetricSpace X] [Zero X]

lemma Γ_reAge (g m x) :
    (P.reAge c).Γ g m x = P.Γ (c * g) m.val x := by
  rw [Γ, halfDist_reAge, J_reAge, Rescaled.val_zero, Γ, mul_pow,
    div_div, div_div]

theorem Law.reAge {P : Pool X} (h : P.Law) : (P.reAge c).Law where
  zero_left x := by rw [J_reAge, Rescaled.val_zero, h.zero_left, zero_div]
  zero_right m := by rw [J_reAge, h.zero_right, zero_div]
  speed hg x := by
    rw [dist_reAge, div_eq_iff c.property.ne', mul_comm _ (c : ℝ), ← mul_assoc]
    exact h.speed (mul_nonneg c.property.le hg) _
  lip hg x y := by
    rw [dist_reAge, div_le_iff₀' c.property, ← mul_assoc]
    exact h.lip (mul_nonneg c.property.le hg) _ _
  mixed m n x y := by
    rw [J_reAge, J_reAge, J_reAge, J_reAge, dist_reAge,
      ← sub_div, ← sub_div, ← sub_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.mixed _ _ _ _) c.property.le
  mid m n x := by
    rw [J_reAge, J_reAge, J_reAge, ← add_div, div_right_comm, Rescaled.val_interp]
    exact div_le_div_of_nonneg_right (h.mid _ _ _) c.property.le
  lower hg m x := by
    rw [η_reAge, Γ_reAge]
    exact h.lower (mul_pos c.property hg) _ _
  upper hg x y := by
    rw [Γ_reAge]
    exact h.upper (mul_pos c.property hg) _ _

end Pool

open TimeGroup
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Age.Score G}

theorem Paper.check (h : M.Sound) {f} (hf : Paper M f) : Paper M f.check where
  nonneg := by simpa using Age.check_mono hf.nonneg
  compact := hf.compact.check
  continuous := by
    rw [show ⇑f.check = _ from funext (f.check_apply)]
    exact (Age.continuous_u.mul hf.continuous).comp continuous_inv
  test := hf.test.check h

namespace Mint

structure Turn (M : Age.Score G) where
  sound : M.Sound
  π : M.Space →ₗ[ℝ] M.Space
  norm (x) : ‖π x‖ ≤ ‖x‖
  inner (f) (x) : ⟪M.vec f, π x⟫ = ⟪M.vec f.check, x⟫

theorem turn (h : M.Sound) : Nonempty (Turn M) := by
  let V := M.vec.comp Age.checkLinear
  have hv f : ‖V f‖ ≤ 1 * ‖M.vec f‖ := by rw [one_mul]; exact (h.norm_check f).le
  let D := V.extendOfNorm M.vec
  have hdD : ‖D.adjoint‖ ≤ 1 := by
    simpa [D] using LinearMap.opNorm_extendOfNorm_le h.dense zero_le_one hv
  refine ⟨⟨h, D.adjoint.toLinearMap, fun x =>
    (D.adjoint.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hdD), fun f x => ?_⟩⟩
  have e : D (M.vec f) = M.vec f.check := LinearMap.extendOfNorm_eq h.dense ⟨_,hv⟩ f
  exact (D.adjoint_inner_right _ _).trans (by rw [e])

def flipBill (b : Bill (kappa G)) : Bill (kappa G) where
  toLinearMap := {
    toFun := fun f => b (f ∘ (·⁻¹))
    map_add' := fun f g => map_add b.toLinearMap _ _
    map_smul' := fun c f => map_smul b.toLinearMap _ _
  }
  integral hf := (b.integral ((Measure.measurePreserving_inv _).integrable_comp_of_integrable hf)).trans
    (Age.int_mp (Measure.measurePreserving_inv _) hf.aestronglyMeasurable)
  nonneg hf hn := by
    have mp := Measure.measurePreserving_inv (kappa G)
    obtain ⟨g,hg,hg'⟩ := hf
    exact b.nonneg
      ⟨_,mp.integrable_comp_of_integrable hg, mp.quasiMeasurePreserving.ae hg'⟩
      (mp.quasiMeasurePreserving.ae hn)

lemma flipBill_eq (b : Bill (kappa G)) {f g} (h : ∀ z, f z = g z⁻¹) :
    flipBill b f = b g :=
  congrArg b (funext fun z => (h z⁻¹).trans (by rw [inv_inv]))

variable (B : Mint M (kappa G) id) (t : Turn M)

def speed (z : TimeGroup G) : PosReal := ⟨Age.u z, Age.u_pos z⟩

@[instance_reducible]
def flip : Mint M (kappa G) id where
  X := B.X
  d := B.d.swap
  w x := t.π (B.w x)
  χ := B.χ
  P z := (B.P z⁻¹).reAge (speed z)
  bill := flipBill B.bill
  Earn f m r := ∃ n : B.Edit, (∀ z, (m z).val = n z⁻¹) ∧ B.Earn f.check n r

lemma fare_flip (f x) : (B.flip t).fare f x = B.fare f.check x := by
  rw [fare, fare, Age.H_check, Age.V_check, add_comm, ← t.inner]
  rfl

/-- Transport edit. -/
def flipEdit (m : B.Edit) : (B.flip t).Edit := fun z => ⟨m z⁻¹⟩

lemma check_inv (f : Age G) (z) : f.check z⁻¹ = Age.u z * f z := by
  rw [Age.check_apply, inv_inv]

lemma solar_flip (f x) :
    (B.flip t).solar f x = B.flipEdit t (B.solar f.check x) := by
  funext z
  refine Rescaled.ext ?_
  change _ = (B.P _).S (f.check z⁻¹) x
  rw [check_inv]; rfl

lemma earn_flip {f m r} (h : B.Earn f.check m r) :
    (B.flip t).Earn f (B.flipEdit t m) r :=
  ⟨m, fun _ => rfl, h⟩

lemma of_earn_flip {f m r} (h : (B.flip t).Earn f m r) :
    ∃ n, m = B.flipEdit t n ∧ B.Earn f.check n r := by
  obtain ⟨n,h1,h2⟩ := h
  exact ⟨_, funext fun z => Rescaled.ext (h1 z), h2⟩

variable (m n : B.Edit) (f g : Age G)

lemma mid_flip :
    (B.flip t).mid (B.flipEdit t m) (B.flipEdit t n) =
      B.flipEdit t (B.mid m n) :=
  funext fun _ => Rescaled.ext (Rescaled.val_interp _ _ _)

lemma paste_flip :
    (B.flip t).paste f (B.flipEdit t m) (B.flipEdit t n) =
      B.flipEdit t (B.paste f.check m n) := by
  funext z
  simp only [paste, flipEdit, id_eq, check_inv, mul_eq_zero, (Age.u_pos z).ne', false_or]
  split <;> rfl

lemma J_flip (z x) :
    ((B.flip t).P z).J (B.flipEdit t m z) x =
      (B.P z⁻¹).J (m z⁻¹) x / Age.u z := rfl

lemma dist_flipEdit (z) :
    dist (B.flipEdit t m z) 0 = dist (m z⁻¹) 0 / Age.u z :=
  Pool.dist_reAge (speed z) (B.P z⁻¹) _ _

lemma inc_flip (x y z) :
    (B.flip t).inc (B.flipEdit t m) x y z =
      B.inc m x y z⁻¹ / Age.u z := by
  rw [inc, inc, J_flip, J_flip, sub_div]

lemma γ_flip (x z) :
    (B.flip t).γ f (B.flipEdit t m) x z = B.γ f.check m x z⁻¹ := by
  simp only [γ,id_eq,check_inv]
  exact Pool.Γ_reAge (speed z) (B.P _) _ _ _

lemma η_flip (x z) :
    (B.flip t).η f (B.flipEdit t m) x z = B.η f.check m x z⁻¹ := by
  simp only [η,id_eq,check_inv]
  exact Pool.η_reAge (speed z) (B.P _) _ _ _

lemma pay_flip {x y} (h : ∀ z, x z = Age.u z * y z⁻¹) :
    (B.flip t).pay f x = B.pay f.check y := by
  apply flipBill_eq
  intro z
  change f z * x z = f.check z⁻¹ * y z⁻¹
  rw [check_inv,h]; ring

lemma pay_r_flip (hg : Paper M g) {x y : TimeGroup G → ℝ} (h : ∀ z, x z = y z⁻¹) :
    (B.flip t).pay f (fun z => M.r g z * x z) =
      B.pay f.check (fun z => M.r g.check z * y z) := by
  apply pay_flip
  intro z
  rw [hg.test.r_check t.sound, inv_inv, Age.u_inv, h]
  have := Age.u_pos z
  field_simp

lemma deduction_flip (hf : Paper M f) :
    (B.flip t).deduction f (B.flipEdit t m) = B.deduction f.check m := by
  apply pay_r_flip _ _ _ _ hf
  intro z
  simp only [halfDist, dist_flipEdit, id_eq, check_inv, div_pow, mul_pow]
  rw [← div_div]
  ring

lemma save_flip (hf : Paper M f) :
    (B.flip t).save f (B.flipEdit t m) (B.flipEdit t n) = B.save f.check m n := by
  apply pay_r_flip _ _ _ _ hf
  intro z
  simp only [id_eq,check_inv]
  exact Pool.defect_reAge (speed z) (B.P _) _ _ _

lemma charge_flip (hg : Paper M g) (x) :
    (B.flip t).charge f (B.flipEdit t m) x g = B.charge f.check m x g.check :=
  pay_r_flip _ _ _ _ hg (B.γ_flip t m f x)

lemma swing_flip (a b x) :
    (B.flip t).swing f (B.flipEdit t m) a b x = B.swing f.check m b a x := by
  apply pay_flip
  intro z
  simp only [η_flip,id_eq,Age.u_inv]
  have := Age.u_pos z
  field_simp
  ring

lemma tests_flip (a b x p q) :
    (B.flip t).tests f (B.flipEdit t m) a b x p q =
      B.tests f.check m b a x q p := by
  apply pay_flip
  intro z
  simp only [γ_flip,id_eq,Age.u_inv]
  have := Age.u_pos z
  field_simp
  ring

lemma jensen_flip {s s' h} (hj : B.Jensen s' h)
    (hs : ∀ z, s z = Age.u z * s' z⁻¹) : (B.flip t).Jensen s h := by
  intro f hf z
  rw [solar_flip]
  intro j
  have e : j = fun x => B.bill (fun ω => s' ω * (B.P ω).J (B.solar f.check z ω) x) := by
    funext x
    apply flipBill_eq
    intro ω
    rw [J_flip, hs]
    have := Age.u_pos ω
    field_simp
  rw [e]
  exact hj (hf.check t.sound) z

lemma d_flip : (B.flip t).d = B.d.swap := rfl

lemma joint_flip (a b) :
    HS.joint (B.flip t).d a b = HS.joint B.d b a :=
  funext ((B.d.mix_swap a b).prox _)

theorem Law.flip {B : Mint M (kappa G) id} (h : B.Law) : (B.flip t).Law where
  proj := h.proj
  pool ω := (h.pool ω⁻¹).reAge _
  trace := h.trace.swap.post t.π t.norm (fun x _ y _ => (map_sub t.π (B.w x) (B.w y)).symm)
  jensen_h := B.jensen_flip t h.jensen_v (fun z => by
    simp [mul_inv_cancel₀ (Age.u_pos z).ne'])
  jensen_v := B.jensen_flip t h.jensen_h (fun _ => (mul_one _).symm)
  backed hf he := by
    obtain ⟨m,rfl,hm⟩ := B.of_earn_flip t he
    obtain ⟨K,hK⟩ := h.backed (hf.check t.sound) hm
    refine ⟨K,fun z => ?_⟩
    rw [dist_flipEdit, div_le_iff₀' (Age.u_pos _), mul_left_comm]
    simpa only [id_eq, check_inv] using hK z⁻¹
  rate hf he c hc := by
    obtain ⟨m,rfl,hm⟩ := B.of_earn_flip t he
    apply earn_flip
    rw [Age.check_smul]
    exact h.rate (hf.check t.sound) hm c hc
  solar hf x hx := by
    rw [d_flip,DegreePair.swap_dom] at hx
    rw [solar_flip, fare_flip]
    exact B.earn_flip t (h.solar (hf.check t.sound) x hx)
  mid hf he he' := by
    obtain ⟨m,rfl,hm⟩ := B.of_earn_flip t he
    obtain ⟨n,rfl,hn⟩ := B.of_earn_flip t he'
    rw [mid_flip, save_flip _ _ _ _ _ hf]
    exact B.earn_flip t (h.mid (hf.check t.sound) hm hn)
  upper hf he a b ha hb x := by
    obtain ⟨m,rfl,hm⟩ := B.of_earn_flip t he
    dsimp only
    rw [joint_flip,d_flip,DegreePair.surplus_swap,fare_flip,swing_flip,
      charge_flip _ _ _ _ _ hf,tests_flip,mul_comm a b]
    exact h.upper (hf.check t.sound) hm b a hb ha x
  combine hf hg hd he he' a b ha hb x := by
    obtain ⟨m,rfl,hm⟩ := B.of_earn_flip t he
    obtain ⟨n,rfl,hn⟩ := B.of_earn_flip t he'
    dsimp only
    rw [joint_flip,d_flip,DegreePair.surplus_swap,paste_flip,
      charge_flip _ _ _ _ _ hg,charge_flip _ _ _ _ _ hf,mul_comm a b]
    apply earn_flip
    rw [Age.check_add]
    refine h.combine (hf.check t.sound) (hg.check t.sound) ?_ hm hn b a hb ha x
    intro z
    rw [Age.check_apply, Age.check_apply]
    exact (hd _).imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)

end Mint
end OAI.NumberTheory.Langlands.BlochKato.SR
