module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Pass
public import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-!
# Port action with a fixed bundle

Keep an extra arithmetic bundle `X` as a factor, and vary
the passive alphabet on the other factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
open scoped Ac
open GaloisReciprocity

variable {R : Arith} (r : Regs finiteKit.groupoid R) (X : R.Bundle) {A B C : Alphabet}

/-- The tensor calculus with a fixed left spectator. -/
def spect : TensorPP (R.gen.pp.pull (tLeft X.inB)).toRawPP :=
  R.genTensor.spectate X.inB

/-- Port action with a fixed bundle on the left. -/
def weave (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) :
    (X.tensor (r.tile A)).Cut → (X.tensor (r.tile B)).Cut :=
  (spect X).port (p.bind r.bus)

@[simp] theorem weave_refl (x) : r.weave X (.refl A) x = x := by
  rw [weave, Port.bind_refl]
  exact (spect X).port_refl x

theorem weave_trans (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B C) (x) :
    r.weave X (p.trans q) x = r.weave X q (r.weave X p x) := by
  rw [weave, Port.bind_trans]
  exact (spect X).port_trans _ _ x

@[simp] theorem weave_top (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.weave X p ⊤ = ⊤ :=
  (spect X).port_top (p.bind r.bus)

@[simp] theorem weave_bot (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) : r.weave X p ⊥ = ⊥ :=
  (spect X).port_bot (p.bind r.bus)

@[simp] theorem weave_sup (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.weave X p (x ⊔ y) = r.weave X p x ⊔ r.weave X p y :=
  (spect X).port_sup (p.bind r.bus) x y

@[simp] theorem weave_inf (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x y) :
    r.weave X p (x ⊓ y) = r.weave X p x ⊓ r.weave X p y :=
  (spect X).port_inf (p.bind r.bus) x y

private theorem gen_whisker {Y Z : R.B} (f : Mor Y Z) :
    R.gen.map (X.inB ◁ₐ f) = X.gen ◁ₐ R.gen.map f := by
  have h := Arith.Bundle.map_tensor X Y X Z (aid X.obj) f
  rw [Arith.Bundle.map_aid] at h
  exact h

theorem weave_gate (f : A.Gate B) (x) :
    r.weave X f.port x = (X.gen ◁ₐ (r.iso f).bdlGen.hom).push x := by
  erw [weave, Port.bind_gate, TensorPP.port_ofIso]
  exact congrArg (fun g => Mor.push g x) (gen_whisker X (r.iso f).hom)

theorem spect_mk {Y Z : R.Bundle} (D : R.Bundle) (e : IsoA (Y.inB ⊗ₒ D.inB) Z.inB)
    (x : (X.tensor Y).Cut) :
    (spect X).port (.mk _ e) x =
      (X.gen ◁ₐ R.gen.map e.hom).push
        ((tAssoc X.gen Y.gen D.gen).hom.push (Sb.tensor x ⊤)) := by
  change (R.gen.map (X.inB ◁ₐ e.hom)).push ((R.gen.map (tAssoc X.inB Y.inB D.inB).hom).push
    (R.genTensor.cyl D.inB x)) = _
  rw [gen_whisker, show R.gen.map (tAssoc X.inB Y.inB D.inB).hom = (tAssoc ..).hom
    from Arith.Bundle.map_tAssoc_hom X Y D, Arith.genTensor_cyl, Sb.tensor_top]
  rfl

theorem weave_left (B : Alphabet) (x) :
    r.weave X (.left A B) x =
      (X.gen ◁ₐ (r.mulIso A B).bdlGen.hom).push
        ((tAssoc X.gen (r.tile A).gen (r.tile B).gen).hom.push (Sb.tensor x ⊤)) := by
  rw [weave, Port.bind_left]
  exact spect_mk X (Y := r.tile A) (Z := r.tile (A.prod B)) (r.tile B)
    (r.mulIso A B).toIsoA x

theorem weave_right (A : Alphabet) (x) :
    r.weave X (.right A B) x =
      (X.gen ◁ₐ (r.mulIso A B).bdlGen.hom).push
        ((X.gen ◁ₐ (tBraid ..).hom).push
          ((tAssoc X.gen (r.tile B).gen (r.tile A).gen).hom.push (Sb.tensor x ⊤))) := by
  rw [weave, Port.bind_right]
  refine (spect_mk X (Y := r.tile B) (Z := r.tile (A.prod B)) (r.tile A)
    ((tBraid ..).trans (r.mulIso A B).toIsoA) x).trans ?_
  rw [IsoA.trans_hom, AF.map_seq, show R.gen.map (tBraid (r.tile B).inB (r.tile A).inB).hom =
    (tBraid ..).hom from Arith.Bundle.map_tBraid_hom _ _, wl_seq, Mor.seq_push]
  rfl

theorem weave_tensor (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (u : X.Cut) (x : (r.tile A).Cut) :
    r.weave X p (u.tensor x) = u.tensor (r.pass p x) := by
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  rw [weave_trans, pass_trans, weave_left, pass_left, weave_gate, pass_gate]
  rw (transparency := .instances) [Sb.assoc_push_tensor, Sb.push_tensor,
    Sb.push_tensor, Mor.aid_push, Mor.aid_push]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs
