module

public import OAI.NumberTheory.Langlands.FundamentalCurve.See
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Normalizing a slimness challenge
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Reading
open Sites
variable {k L : Type} [Field k] [Ring L] [Algebra k L] {B : CommAlgCat.{0} k}
variable {r s : Reading k L B}

def localArrow (M : Submonoid B) :=
  CommAlgCat.ofHom (Algebra.algHom k B (Localization M))

lemma sees_equiv (e : r.denom = s.denom) (U : SpecOpen B) :
    r.Sees U ↔ s.Sees U := by
  change Reg.Lands (localArrow r.denom) U ↔ Reg.Lands (localArrow s.denom) U
  rw [e]

variable {m : Meter k L} [m.Regular] {fee : L → ℝ} [m.Carries fee]
variable {U : SpecOpen B}

lemma see_eq (hr : r.OK m) {M} (e : r.denom = M) (l : r.Sees U)
    (l' : Reg.Lands (localArrow M) U) (D) :
    (r.see l).beta fee D =
      (r.lift (le_of_eq e.symm)).beta fee (Trop.map (Reg.evalO _ l').hom D) := by
  subst M
  exact hr.localize.beta_comp ..

lemma see_eq_of_scales (hr : r.OK m) (hs : s.OK m) (e : r.denom = s.denom)
    (h : r.Scales fee s fee 1) (l : r.Sees U) (l' : s.Sees U) (D) :
    (r.see l).beta fee D = (s.see l').beta fee D := by
  let M := r.denom ⊓ s.denom
  have eM : r.denom = M := by simp [M, e]
  have v : Reg.Lands (localArrow M) U := by rw [← eM]; exact l
  rw [see_eq hr eM _ v, see_eq hs (e.symm.trans eM) _ v, h _, one_mul]

end FundamentalCurve.Reading

namespace HeckeLFunctions.Align
open FundamentalCurve Sites Forms Pairing TimeGroup

variable {k : Type} [Field k] [Points k] {n : ℕ} [NeZero n] {K : Kit k} {m : Metering K}
variable {b : Bunch K.G.Z n} {B : CommAlgCat.{0} k}

/-- Normalize pose challenge by simultaneous right translation. -/
public lemma normalize (F : Panel K b B) (h : m.Valid)
    (ht : ∀ z x, K.s.rat x → m.perp (K.s.tr z x) = scale z * m.perp x)
    (p q : ℕ → K.Pose n) (z : ℕ → K.G.Z) (e : ∀ j i, p j i = q j i * z j)
    {U : SpecOpen B} (hp : (F.reading p).Sees U) :
    ∃ hq : (F.reading q).Sees U, ∀ D,
      ((F.reading p).see hp).beta m.perp D = ((F.reading q).see hq).beta m.perp D := by
  have hp' := F.ok h.toValid p
  have hq' := F.ok h.toValid q
  have he (j x) : (F.reading p).eval j x = K.s.tr (z j) ((F.reading q).eval j x) := by
    obtain ⟨y, rfl⟩ := F.surjective x
    rw [Panel.reading,Panel.reading]
    dsimp only
    rw [F.eval_cut, F.eval_cut, show p j = (fun i => q j i * z j) from funext (e j)]
    exact (h.toValid.op.read y).equivariant (q j ∘ b.idx) (z j)
  have := h.toValid.play
  have de : (F.reading p).denom = (F.reading q).denom := by
    ext x
    change (∀ j, IsUnit _) ↔ ∀ j, IsUnit _
    refine forall_congr' fun j => ?_
    rw [he, ← K.s.rank_eq_one, ← K.s.rank_eq_one, K.s.rank_tr _ (hq'.rat j x)]
  have := h.regular
  have := h.transverse
  have sc : (F.reading p).Scales m.perp (F.reading q) m.perp 1 := by
    refine hp'.scales_of_eq hq' zero_le_one tendsto_const_nhds ?_
    intro j x y hy hy'
    have ew : (F.reading p).weight j = scale (z j) * (F.reading q).weight j := by
      change K.weight (p j) = _ * K.weight (q j)
      simp only [Kit.weight, e, scale_mul, ← Finset.sum_mul]
      exact mul_comm ..
    rw [he] at hy
    rw [he, he, h.toValid.tr_div (hq'.rat j x) (hq'.rat j y) hy' _ hy,
      ht _ _ (h.toValid.rat_div (hq'.rat j x) (hq'.rat j y) hy'), ew, one_mul,
      mul_div_mul_left _ _ (scale_pos _).ne']
  exact ⟨(Reading.sees_equiv de U).mp hp, Reading.see_eq_of_scales hp' hq' de sc hp _⟩

end HeckeLFunctions.Align
end OAI.NumberTheory.Langlands
