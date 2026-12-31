module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
public import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Reassign a crop along an isomorphism -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith
open scoped Ac

variable {R : Arith} {A B : Row R.B}

namespace Arith.Place


-- Cf. Arith.Place.Eval.ChamberPt grow_iso
lemma row_act_grow (v : R.Place) (a b : ℝ) (e : A.Iso B)
    (z : Sb (v.reduce a b A.bdl.obj)) :
    Lat.act e.toIsoA (v.grow a b A.bdl z) =
      v.grow a b B.bdl (((v.reduce a b).map e.bdlObj.hom).push z) := by
  apply Lat.ext
  rw [Lat.form_act, Form.reframe_eq_iff,
    show (R.gen.iso e.toIsoA).hom = A.bdl.map B.bdl e.bdlObj.hom from rfl,
    show (R.gen.iso e.toIsoA).inv = B.bdl.map A.bdl e.bdlObj.inv from rfl,
    integral_grow_iff, integral_grow_iff, ← Mor.seq_push, ← AF.map_seq, e.bdlObj.hom_inv,
    AF.map_aid, Mor.aid_push]
  exact ⟨le_rfl,le_rfl⟩

lemma pull_act [R.Complete] [LMS.CompletionTheory.{0}] (v : R.Place)
    {C : Row R.B} {i : Mor C.bdl.obj A.bdl.obj} (h : i.SatMono)
    (e : A.Iso B) (k : (i ≫ₐ e.bdlObj.hom).SatMono) (x : v.system A) :
    v.pull k (v.system.act e x) = v.pull h x := by
  refine (v.denseRange_pt A).induction_on x
    (isClosed_eq ((v.continuous_pull k).comp (v.system.continuous_act e))
      (v.continuous_pull h)) ?_
  intro y
  obtain ⟨a,ha⟩ := y.exists_scalar_le
  obtain ⟨b,hb⟩ := y.exists_le_scalar
  have hg := v.grow_push_part a b _ y hb
  rw [sup_eq_left.mpr ((?_ : v.scalarLat _ (min a b) ≤ v.scalarLat _ a).trans ha)] at hg
  · have hm : ((v.reduce a b).map e.bdlObj.hom).Monic := ((v.reduce a b).iso e.bdlObj).hom_monic
    rw [← hg, Lat.act_pt, row_act_grow, pull_grow, pull_grow, AF.map_seq, Mor.seq_pull,
      hm.pull_push]
  · exact Lat.scalar_mono (min_le_left ..)

end Arith.Place
namespace First.Crop

def crane (c : Crop A) (e : A.Iso B) : Crop B where
  row := c.row
  tensor := c.tensor
  i := c.i ≫ₐ e.bdlObj.hom
  sat := c.sat.seq e.bdlObj.hom_isIso.satMono

lemma crane_cap [R.Complete] [LMS.CompletionTheory.{0}]
    (v : R.Place) (c : Crop A) (e : A.Iso B) (x : v.system A) (b) :
    (c.crane e).cap v (v.system.act e x) b = c.cap v x b :=
  congrArg (fun z => v.system.mul z (0 : v.system c.tensor) ⊓ shift 0 b)
    (v.pull_act c.sat e (c.crane e).sat x)

end First.Crop
end OAI.NumberTheory.Langlands.ArithmeticIntersections
