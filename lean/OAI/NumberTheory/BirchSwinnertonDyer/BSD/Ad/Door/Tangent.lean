module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Hollow
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Bark.Hollow

/-!
# Tangential track

Specified uniquely in Hollow.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate CategoryTheory

theorem filling : FillSpec := by
  exact fillSpec_tree

theorem exists_hollow : Nonempty Hollow := by
  exact Bark.hollow_exists

def hollow : Hollow := exists_hollow.some

namespace Latch

variable (B : Latch) (t : Tip B.U)

/-- Tangential Galois action. -/
def tangent : B.G →* Track (B.probe t) := hollow.tg B t

lemma continuous_tangent : Continuous (B.tangent t) := hollow.continuous B t

variable (g : B.G)

lemma tangent_delete :
    (B.cross t).pull ((B.tangent t g).map B.delete) = B.centerGal g :=
  hollow.delete ..

lemma tangent_crossFiber {F : Web B.A} (hf : F.Representable) (x) :
    B.crossFiber t F ((B.centerGal g).act F hf x) =
      (B.tangent t g).act _ (hf.bc B.delete) (B.crossFiber t F x) :=
  hollow.crossFiber ..

variable (e : ℕ+)

lemma tangent_root :
    ((B.root e).tangent (t.root e) g).map (B.power e) =
      (Trail.ofEq (B.probe_power t e)).pull (B.tangent t g) :=
  hollow.power ..

lemma tangent_cast_power {E : Web B.R} (he : E.Representable) (x) :
    E.cast (B.probe_power t e)
      (((B.root e).tangent (t.root e) g).act _ (he.bc (B.power e)) x) =
    (B.tangent t g).act E he (E.cast (B.probe_power t e) x) :=
  hollow.cast_power ..

lemma tangent_fromCenter {E : Web B.R} (he : E.Representable)
    {F : Web (B.root e).A} (hf : F.Representable)
    (φ : F.bc (B.root e).delete ≅ E.bc (B.power e)) (x) :
    B.fromCenter t e φ (((B.root e).centerGal g).act F hf x) =
      (B.tangent t g).act E he (B.fromCenter t e φ x) :=
  hollow.fromCenter ..

lemma tangent_fromCenter_cover {E : Web B.R} (he : E.Representable)
    {S : Type} [CommRing S] {f : (B.root e).A →+* S} (hf : f.IsEtCover)
    (φ : hf.web.bc (B.root e).delete ≅ E.bc (B.power e))
    (s : ℂ →+* ℂ) (hs : ∀ z, s (qbarComplex z) = qbarComplex (g.val z))
    (x x' : hf.web.F (B.root e).central) (hx : s.comp x.val = x'.val) :
    B.fromCenter t e φ x' = (B.tangent t g).act E he (B.fromCenter t e φ x) := by
  have h : ((B.root e).centerGal g).act _ hf.representable x = x' :=
    Subtype.ext ((Trail.point_extend_cover _ (B.root e).central_eq _ ((B.root e).central_fix g)
      hf x s hs).trans hx)
  rw [← h]
  exact B.tangent_fromCenter t g e he hf.representable φ x

include t in
lemma root_cover {E : Web B.R} (he : E.Representable) :
    ∃ (e : ℕ+) (S : Type) (_ : CommRing S) (f : (B.root e).A →+* S) (hf : f.IsEtCover),
      Nonempty (hf.web.bc (B.root e).delete ≅ E.bc (B.power e)) := by
  obtain ⟨e,F,⟨_,_,_,hf,⟨u⟩⟩,⟨φ⟩⟩ := filling.exists_root B t he
  exact ⟨e,_,_,_,hf,⟨Web.bcIso u.symm _ ≪≫ φ⟩⟩

end Latch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
