module

public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.FRep.H0
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.FunctorProd
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# Selmer Euler characteristic (with sign h¹−h⁰)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [NumberField F]
    (X Y : FRep (QpBar p) (AbsGal F)) (T : Finset (FinPlace F))

def hSelmer : ℕ := Module.finrank (QpBar p) (X.selmer T)

def selmerChi : ℤ := (X.hSelmer T : ℤ) - X.h0

lemma Iso.hSelmer {X Y : FRep (QpBar p) (AbsGal F)} (e : X.Iso Y) :
    X.hSelmer T = Y.hSelmer T :=
  (selmer_functorial T).finrank_eq e

lemma Iso.selmerChi {X Y : FRep (QpBar p) (AbsGal F)} (e : X.Iso Y) :
    X.selmerChi T = Y.selmerChi T := by
  unfold FRep.selmerChi
  rw [e.hSelmer T, e.h0]

lemma hSelmer_eq_zero (h : X.selmer T = ⊥) : X.hSelmer T = 0 := by
  rw [hSelmer, h]
  simp

variable [FiniteDimensional (QpBar p) (X.selmer T)] [FiniteDimensional (QpBar p) (Y.selmer T)]

lemma hSelmer_prod :
    (X.prod Y).hSelmer T = X.hSelmer T + Y.hSelmer T :=
  (selmer_functorial T).finrank_prod X Y

lemma selmerChi_prod :
    (X.prod Y).selmerChi T = X.selmerChi T + Y.selmerChi T := by
  unfold FRep.selmerChi h0
  rw [hSelmer_prod, homDim_prod_right]
  omega

end OAI.NumberTheory.Langlands.FRep
