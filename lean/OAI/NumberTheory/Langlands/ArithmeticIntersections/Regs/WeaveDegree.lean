module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

/-! # Degree invariance under port actions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
open scoped Ac
open GaloisReciprocity Arith

variable {R : Arith} [ChargeTensorAPI] [Ambient R]
  (r : Regs finiteKit.groupoid R) {A B : Alphabet}

omit [ChargeTensorAPI] [Ambient R] in
private theorem d_iso (X Y : R.Bundle) (e : IsoA X.inB Y.inB) (x) :
    Y.d ((R.gen.map e.hom).push x) = X.d x :=
  X.d_push Y (X.satMono_of_isIso Y (R.obj.iso e).hom_isIso) x

private theorem d_cyl (X : R.Bundle) (A : Alphabet) (x) :
    (X.tensor (r.tile A)).d (R.genTensor.cyl (r.tile A).inB x) = X.d x := by
  have h := (r.neutral A).d_tRight X x
  rw [show (r.row A).bdl.rank = 1 from r.rank_tile A, EReal.coe_one, one_mul] at h
  erw [Arith.genTensor_cyl]
  exact h

theorem d_pass (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    (r.tile B).d (r.pass p x) = (r.tile A).d x := by
  obtain ⟨D,f,rfl⟩ := p.exists_gate
  rw [pass, Port.bind_extend]
  let e := (r.mulIso A D).toIsoA.trans (r.iso f).toIsoA
  exact (d_iso ((r.tile A).tensor (r.tile D)) _ e _).trans (d_cyl r _ D x)

theorem d_weave (X : R.Bundle) (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x) :
    (X.tensor (r.tile B)).d (r.weave X p x) = (X.tensor (r.tile A)).d x := by
  obtain ⟨D,f,rfl⟩ := p.exists_gate
  rw [weave, Port.bind_extend]
  let e := (r.mulIso A D).toIsoA.trans (r.iso f).toIsoA
  exact (d_iso (X.tensor ((r.tile A).tensor (r.tile D))) _ ((tLeft X.inB).iso e) _).trans
    ((d_iso ((X.tensor (r.tile A)).tensor (r.tile D)) (X.tensor ((r.tile A).tensor (r.tile D)))
      (tAssoc ..) _).trans (d_cyl r (X.tensor (r.tile A)) D x))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
