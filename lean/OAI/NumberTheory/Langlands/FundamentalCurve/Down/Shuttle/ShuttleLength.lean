module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleGlass
import OAI.NumberTheory.Langlands.ED.Code.Axes
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.DomainBasic

/-!
# Denominators propagate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable [Division] [PencilExtension.{0}] {T : Arith} {s : Scalar T}
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] {g : TFun T.G C}
  {d : Type} [Fintype d] {A : Diagram d T.B}

variable (hs : s.Valid) (tight : g.toAF.Scales 1)
include hs tight

lemma same_length (hA : s.Horizontal A) (W V) :
    len C (A.post (fiber g) W) = len C (A.post (fiber g) V) :=
  (tight.len_eq _).trans (((hA.rank hs W).trans (hA.rank hs V).symm).trans (tight.len_eq _).symm)

lemma balance (hA : s.Horizontal A) {W V}
    {f : Mor (A.post (fiber g) W) (A.post (fiber g) V)} :
    f.Monic ↔ f.Epic := by
  rw [(len_faithful _).monic_iff, (len_faithful _).epic_iff,
    same_length hs tight hA W V]

variable [TorsionData] [Phases] [TorsionLaws] [InfiniteLaws]

lemma denominators (hA : s.Horizontal A) {X : C} {u : Mor (fiber g (A 0)) X}
    {p F} (h : Needle (A.post (fiber g)) u p F) :
    Denominators (A.post (fiber g)) p := by
  let Z := A.post (fiber g)
  let L := Width.sq p
  let Y := Z.twist L
  let f (W) : Mor (Z W) (Z (W+L)) := Z.act _ _ (thetaAlong p 0)
  have ht := effective hs g
  have hz := carries hs tight hA
  have hy : IsPencil (lifted g s) Set.univ Y :=
    PencilExtension.twist ht hz hz.domain (fun _ _ => trivial)
  have hf : Z.Natural Y Set.univ f := by
    intro W V _ _ a
    show Z.map _ ≫ₐ Z.map _ = Z.map _ ≫ₐ Z.map _
    change IsPencil _ _ Z at hz
    rw [← hz.comp trivial trivial trivial, ← hz.comp trivial trivial trivial]
    congr 1
    apply TorsionLaws.injective
    have e W := arEval_arrowOf (W := W) (V := W+L) (f := thetaAlong p 0)
      (by rw [add_sub_cancel_left]; exact thetaAlong_mem ..)
    rw [TorsionLaws.eval_comp, TorsionLaws.eval_comp, TorsionLaws.eval_tensor,
      TorsionLaws.eval_id, mul_one, e, e, mul_comm]
  have exacts : SendsShort (lifted g s) (AF.id C) := fun _ _ _ _ _ h => h
  intro W
  classical
  have h1 := Width.positive_one (d := d)
  obtain ⟨q, h0, hW⟩ := ((h1.eventually_smul_sub 0).and (h1.eventually_smul_sub W)).exists
  have e := hy.epic_up ht Upper.univ exacts hf trivial h0.nonneg h.denominator.epic
  have m : (f W).Monic := hz.monic_down ht Upper.univ exacts hf trivial hW.nonneg
    ((balance hs tight hA).mpr e)
  exact m.isIso ((balance hs tight hA).mp m)

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
