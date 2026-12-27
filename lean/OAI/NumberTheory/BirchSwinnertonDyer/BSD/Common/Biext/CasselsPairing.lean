module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Slots.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Alternation

/-!
# Cassels–Tate pairing and evaluation

API. The pairing is given by charges, which can be evaluated when a
cyclic symbol is known; one case is given by the Slots formula.
We need no finiteness assumption here.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
open _root_.CategoryTheory CategoryTheory

variable {K : Type} [Field K]

/-- The cyclic-slot formula. See `Slots.Formula`. -/
theorem Slots.exists_formula [CharZero K] {A B E D : AV K}
    {P : Biext A.toGS B.toGS} {Q : Biext E.toGS D.toGS}
    {n : ℕ} [NeZero n] {χ : GalAbs K →ₜ* Multiplicative (ZMod n)}
    (S : Slots P Q χ) {y : E.pts K} {z : D.pts K}
    (h : (Q.obj (algebraMap K K)).E)
    (hf : (Q.obj (algebraMap K K)).fst h = y)
    (hs : (Q.obj (algebraMap K K)).snd h = z)
    {x : A.galPts.Z1} {u : B.galPts.Z1} (hx : S.Left y x) (hu : S.Right z u) :
    ∃ F : P.Bridge x u, S.Formula y z h F := by
  exact Slots.formula_exists (S := S) h hf hs hx hu

variable [NumberField K] [Places K]
variable {A B C D : AV K} {P : Biext A.toGS B.toGS} {Q : Biext C.toGS D.toGS}
variable {x : A.galPts.Z1} {y : B.galPts.Z1}

theorem bridge_nonempty (P : Biext A.toGS B.toGS)
    (hx : CRep.H1.mk x ∈ A.sha) (hy : CRep.H1.mk y ∈ B.sha) :
    Nonempty (P.Bridge x y) := by
  exact (abundance P).bridge_nonempty hx hy

theorem Bridge.cost_support (F : P.Bridge x y)
    (hx : CRep.H1.mk x ∈ A.sha) (hy : CRep.H1.mk y ∈ B.sha) :
    (Function.support F.cost).Finite := by
  exact (abundance P).cost_support F hx hy

theorem Bridge.cost_sum (F : P.Bridge x y)
    (hx : CRep.H1.mk x ∈ A.sha) (hy : CRep.H1.mk y ∈ B.sha) :
    ∑ᶠ v, F.cost v = P.ct ⟨_,hx⟩ ⟨_,hy⟩ := by
  exact (abundance P).cost_sum F hx hy

theorem Bridge.cost_eq (F : P.Bridge x y)
    (hx : CRep.H1.mk x ∈ A.sha) (hy : CRep.H1.mk y ∈ B.sha)
    (v : Place K) (w : Br.Char v.Completion) {a : v.Completionˣ}
    {j : AlgebraicClosure K →ₐ[K] AlgebraicClosure v.Completion}
    {t : A.pts (AlgebraicClosure v.Completion)}
    (h : F.Gauge j t w.val a) :
    F.cost v = Br.bhn.inv v.Completion (w.symbol a) := by
  exact F.cost_eq' hx hy v w h

theorem ct_flip (P : Biext A.toGS B.toGS) (y : B.Sha) (x : A.Sha) :
    P.flip.ct y x = -P.ct x y := by
  exact abundance.skew P y x

theorem IsAdjoint.ct_eq {u : A.Hom C} {v : D.Hom B}
    (h : P.IsAdjoint Q u v) (x : A.Sha) (y : D.Sha) :
    P.ct x (v.onSha y) = Q.ct (u.onSha x) y := by
  exact abundance.adjoint h x y

theorem IsDuality.divisible (h : P.IsDuality) (y : B.Sha) (hy : ∀ x, P.ct x y = 0)
    (n : ℕ) [NeZero n] : ∃ z, n • z = y := by
  exact h.divisible_impl y hy n

/-- The pairing pulled back by f is alternating when f is induced
by an actual line bundle L. -/
theorem ct_alternating (P : Biext A.toGS B.toGS) (f : A.Hom B)
    (L : LineBundle A.space)
    (h : GS.prodPull (𝟙 A.toGS) f P.line.cl = A.crossCls L.cl) (x : A.Sha) :
    P.ct x (f.onSha x) = 0 := by
  exact abundance.alternating P f L h x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext
