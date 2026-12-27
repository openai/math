module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BCup

/-!
# Products and Betti transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false

namespace Dia

variable {A : Type} [TopologicalSpace A] {a b : A}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

section TopFam

variable (S T : Dia (TopFam A))


lemma toFiberT_cupWith (p : M →+ N →+ L) (a : A) (x y) :
    (S.tensor T).toFiberT L a (S.cupWithAlong T (TopFam.totalFunctor A) p x y) =
      (S.fiber a).cupWith (T.fiber a) p (S.toFiberT M a x) (T.toFiberT N a y) :=
  S.nat_cupWithAlong T (TopFam.inclNat a) p x y

lemma toFiberT_cup (R : Type) [CommRing R] (a : A) (x y) :
    (S.tensor T).toFiberT R a (S.cupAlong T (TopFam.totalFunctor A) R x y) =
      (S.fiber a).cup (T.fiber a) R (S.toFiberT R a x) (T.toFiberT R a y) :=
  S.toFiberT_cupWith T (.mul : R →+ R →+ R) a x y

variable {S T} (h : S.ThreadedT) (k : T.ThreadedT)

lemma ThreadedT.motionQ_cupWith (p : M →+ N →+ L) (q : PathQ a b) (x y) :
    (h.tensor k).motionQ L q ((S.fiber a).cupWith (T.fiber a) p x y) =
      (S.fiber b).cupWith (T.fiber b) p (h.motionQ M q x) (k.motionQ N q y) := by
  induction q, x using h.motionQ_induction M with
  | step g hg x =>
    obtain ⟨y, rfl⟩ := ((k.pull g hg).toFiberT_bijective N 0).2 y
    rw [motionQ_restrict, motionQ_restrict]
    have c := toFiberT_cupWith (S.pullT g hg) (T.pullT g hg) p
    exact (congrArg ((h.tensor k).motionQ L _) (c 0 x y).symm).trans
      (((h.tensor k).motionQ_restrict L hg PathSys.unitPath _).trans (c 1 x y))

lemma ThreadedT.motionQ_cup (R : Type) [CommRing R] (q : PathQ a b) (x y) :
    (h.tensor k).motionQ R q ((S.fiber a).cup (T.fiber a) R x y) =
      (S.fiber b).cup (T.fiber b) R (h.motionQ R q x) (k.motionQ R q y) :=
  h.motionQ_cupWith k (.mul : R →+ R →+ R) q x y

end TopFam

variable {k : Type} [CommRing k]
  (D E : Dia (QP k)) (σ : Param k A)

lemma toFiber_cupWith (p : M →+ N →+ L) (a : A) (x y) :
    (D.tensor E).toFiber σ L a (D.cupWithAlong E (QP.totalFunctor σ) p x y) =
      D.cupWithAlong E (QP.ptFunctor (σ a)) p (D.toFiber σ M a x) (E.toFiber σ N a y) :=
  D.nat_cupWithAlong E (QP.ptIncl σ a) p x y

lemma toFiber_cup (R : Type) [CommRing R] (a : A) (x y) :
    (D.tensor E).toFiber σ R a (D.cupAlong E (QP.totalFunctor σ) R x y) =
      D.cupAlong E (QP.ptFunctor (σ a)) R (D.toFiber σ R a x) (E.toFiber σ R a y) :=
  D.toFiber_cupWith E σ (.mul : R →+ R →+ R) a x y

variable {D E σ} (h : D.Threaded σ) (h' : E.Threaded σ)

lemma Threaded.motionQ_cupWith (p : M →+ N →+ L) (q : PathQ a b) (x y) :
    (h.tensor h').motionQ L q (D.cupWithAlong E (QP.ptFunctor (σ a)) p x y) =
      D.cupWithAlong E (QP.ptFunctor (σ b)) p (h.motionQ M q x) (h'.motionQ N q y) := by
  induction q, x using h.motionQ_induction M with
  | step g hg x =>
    obtain ⟨y, rfl⟩ := ((h'.pull g hg).toFiber_bijective N 0).2 y
    rw [motionQ_restrict, motionQ_restrict]
    rw [← toFiber_cupWith D E (σ.pull g hg) p 0,
      ← toFiber_cupWith D E (σ.pull g hg) p 1, motionQ_restrict]

lemma Threaded.motionQ_cup (R : Type) [CommRing R] (q : PathQ a b) (x y) :
    (h.tensor h').motionQ R q (D.cupAlong E (QP.ptFunctor (σ a)) R x y) =
      D.cupAlong E (QP.ptFunctor (σ b)) R (h.motionQ R q x) (h'.motionQ R q y) :=
  h.motionQ_cupWith h' (.mul : R →+ R →+ R) q x y

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
