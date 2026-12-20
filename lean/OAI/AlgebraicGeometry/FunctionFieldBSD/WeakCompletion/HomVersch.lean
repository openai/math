module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.HomFrob
public import OAI.AlgebraicGeometry.FunctionFieldBSD.RelativeFrobenius.Versch

/-!
# Frobenius / Verschiebung laws on affine fibres

Companion to HomFrob.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp.HomOver

variable {k l R : Type} [CommRing k] [CommRing l] [CommRing R]
    {s t : k →+* R} {u v : l →+* R}
    {A : AGp (Sp k)} {B : AGp (Sp l)}
    [Smooth A.alg.π] {p : ℕ} [Fact p.Prime] {h : (p : R) = 0}

lemma fr_lift (e : (fro p h).comp s = t) (y : A.atPt t) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S)
      (x : A.atPt ((algebraMap R S).comp s)),
      A.mapPt _ (fro_over p (algebraMap R S) e) x =
        A.mapPt (algebraMap R S) rfl y := by
  obtain ⟨S,_,_,ff,h',x,hx,hf⟩ := A.alg.π.frob_lift p 1 h (Sp.pt s)
    y.val (y.2.trans (fro_sp e).symm)
  exact ⟨S,_,_,ff,⟨x,hx.trans (Sp.pt_map ..)⟩,pt.ext hf⟩

lemma versch_fr (e : (fro p h).comp s = t) :
    (versch A p h e).comp (fr A p h e) = p • id A s := by
  apply HomOver.ext
  intro S _ i x
  exact (A.versch_fr p 1 _ (fro_sp (fro_over p i e)) x).trans
    (congrArg (· • x) (pow_one p))

lemma cancel_fr (e : (fro p h).comp s = t) {f g : HomOver A t B u}
    (w : f.comp (fr A p h e) = g.comp (fr A p h e)) : f = g := by
  apply HomOver.ext
  intro S _ i y
  obtain ⟨T,_,_,ff,x,hx⟩ := fr_lift (fro_over p i e) y
  let φ := algebraMap S T
  have inj : Function.Injective (B.mapPt φ (RingHom.comp_assoc u i φ).symm) :=
    B.ff_inj S T (by rw [Sp.pt_map,RingHom.comp_assoc])
  have hx' : (fr A p h e).pt (φ.comp i) x =
      A.mapPt φ (RingHom.comp_assoc ..).symm y := hx
  apply inj
  rw [← f.naturality, ← g.naturality, ← hx']
  exact congrArg (fun F : HomOver A s B u => F.pt (φ.comp i) x) w

lemma fr_versch (e : (fro p h).comp s = t) :
    (fr A p h e).comp (versch A p h e) = p • id A t := by
  apply cancel_fr e
  rw [comp_assoc,versch_fr,comp_nsmul_id,nsmul_id_comp]

lemma versch_natural [Smooth B.alg.π]
    (e : (fro p h).comp s = t) (e' : (fro p h).comp u = v)
    (f : HomOver A s B u) :
    (versch B p h e').comp (f.bc _ e e') = f.comp (versch A p h e) := by
  apply cancel_fr e
  rw [comp_assoc,comp_assoc,versch_fr,comp_nsmul_id,
    ← fr_natural,← comp_assoc,versch_fr,nsmul_id_comp]

end OAI.NumberTheory.Transcendence.AGp.HomOver
