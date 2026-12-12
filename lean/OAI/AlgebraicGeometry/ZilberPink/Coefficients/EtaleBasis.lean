module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Induction
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-!
# Sheet coordinates of a finite étale cover
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

structure EtaleBasis (H J : Hall) (I : Type)
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] where
  le : H.E ≤ J.E
  ge : J.E ≤ H.E
  comm (r : H.E) :
    algebraMap H.A J.A (algebraMap H.E H.A r) =
      algebraMap J.E J.A (IntermediateField.inclusion le r)
  b : Module.Basis I H.A J.A

namespace EtaleBasis

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)

def f : Hom J H := ⟨algebraMap H.A J.A, g.le, g.comm⟩

lemma et : g.f.ψ.Etale := RingHom.etale_algebraMap.mpr inferInstance

lemma fin : g.f.ψ.Finite := RingHom.finite_algebraMap.mpr inferInstance

lemma cover : IsCoveringMap g.f.pt :=
  (Curves.FinCovering.of_proper (g.f.offingProper g.fin) (g.f.offingPt g.et)).covering

def up {x : H.Pt} (y : Sol x.toRingHom J.A) : J.Pt :=
  ⟨y.toRingHom, fun z => by
    have e := g.comm (IntermediateField.inclusion g.ge z)
    change _ = (algebraMap J.E J.A) z at e
    rw [← e, Sol.coe_toRingHom, Sol.commutes, Sol.coe_toRingHom, Sol.commutes]
    rfl⟩

lemma up_over {x : H.Pt} (y : Sol x.toRingHom J.A) : g.f.pt (g.up y) = x :=
  Sol.ext y.commutes

def yOver {y : J.Pt} {x : H.Pt} (h : g.f.pt y = x) : Sol x.toRingHom J.A :=
  ⟨y.toRingHom, DFunLike.congr_fun h⟩

lemma exists_sheetLift :
    ∃ l : I → C(H.Mark, J.Mark), (∀ i s, g.f.pt (J.loc (l i s)) = H.loc s) ∧
      ∀ s, Function.Injective (fun i => J.loc (l i s)) := by
  obtain ⟨y,hy⟩ := Sol.exists_isSplitting g.b (H.loc H.zero).toRingHom
  have hit i : ∃ l : C(H.Mark, J.Mark), J.loc (l H.zero) = g.up (y i) ∧
      ∀ s, g.f.pt (J.loc (l s)) = H.loc s := by
    obtain ⟨c,⟨z,d⟩,-⟩ := g.cover.existsUnique_continuousMap_lifts H.loc H.zero _ (g.up_over (y i))
    obtain ⟨m,e⟩ := J.surjective (c H.zero)
    obtain ⟨l,⟨_,r⟩,-⟩ := J.covering.existsUnique_continuousMap_lifts c H.zero m e
    exact ⟨l,(congrFun r _).trans z, fun s =>
      (congrArg g.f.pt (congrFun r s)).trans (congrFun d s)⟩
  choose l p q using hit
  refine ⟨l, q, fun s i j e => hy.injective ?_⟩
  have h := congrFun (g.cover.eq_of_comp_eq (J.loc.comp (l i)).continuous
    (J.loc.comp (l j)).continuous (funext fun t => (q i t).trans (q j t).symm) s e) H.zero
  have t := DFunLike.congr_fun ((p i).symm.trans (h.trans (p j)))
  exact Sol.ext t

def sheetLift : I → C(H.Mark, J.Mark) := g.exists_sheetLift.choose

lemma sheetLift_over (i s) : g.f.pt (J.loc (g.sheetLift i s)) = H.loc s :=
  g.exists_sheetLift.choose_spec.1 i s

lemma sheetLift_inj (s) : Function.Injective (fun i => J.loc (g.sheetLift i s)) :=
  g.exists_sheetLift.choose_spec.2 s

lemma splitting (s) : Sol.IsSplitting (fun i => g.yOver (g.sheetLift_over i s)) :=
  .of_injective (fun _ _ h => g.sheetLift_inj s (congrArg g.up h))
    (Module.finrank_eq_card_basis g.b).symm

def sol (s) : I ≃ Sol (H.loc s).toRingHom J.A :=
  Equiv.ofBijective _ (g.splitting s).bijective

lemma sheetLift_surj (s y) (hy : g.f.pt y = H.loc s) : ∃ i, J.loc (g.sheetLift i s) = y :=
  ⟨_, congrArg g.up ((g.sol s).apply_symm_apply (g.yOver hy))⟩

lemma sheetLift_inv (i) : ∃ k : Pass J H, k.toHom = g.f ∧
    Function.LeftInverse (g.sheetLift i) k.lift ∧ Function.LeftInverse k.lift (g.sheetLift i) := by
  obtain ⟨k,e,p⟩ := g.f.through _ _ (g.sheetLift_over i H.zero)
  refine ⟨k,e, ?_, ?_⟩
  · let u := (g.sheetLift i).comp k.lift
    have eu : u (g.sheetLift i H.zero) = _ := congrArg (g.sheetLift i) p
    refine congrFun (J.covering.eq_of_comp_eq u.continuous continuous_id ?_ _ eu)
    refine g.cover.eq_of_comp_eq (J.loc.comp u).continuous J.loc.continuous ?_ _
      (congrArg J.loc eu)
    exact funext fun s => (g.sheetLift_over i _).trans
      ((k.loc_lift s).trans (congrArg (fun f : Hom J H => f.pt (J.loc s)) e))
  · refine congrFun (H.covering.eq_of_comp_eq (k.lift.comp (g.sheetLift i)).continuous
      continuous_id ?_ _ p)
    exact funext fun s => (k.loc_lift _).trans (by rw [e, g.sheetLift_over]; rfl)

lemma sheetLift_onto (i) : Function.Surjective (g.sheetLift i) := by
  obtain ⟨_,_,p,_⟩ := g.sheetLift_inv i
  exact Function.RightInverse.surjective p

/-- Matrix of basis evaluations. -/
def E (s : H.Mark) : GL I ℂ :=
  ⟨of (fun i j => J.eval (g.sheetLift i s) (g.b j)),
    of (fun j i => J.eval (g.sheetLift i s) (EtaleTrace.dual g.b j)),
    (g.splitting s).matrix_mul (EtaleTrace.dual_spec g.b),
    (g.splitting s).mul_matrix (EtaleTrace.dual_spec g.b)⟩

lemma E_val (s i j) : (g.E s).val i j = J.eval (g.sheetLift i s) (g.b j) := rfl

lemma trace (s x) :
    H.eval s (Algebra.trace H.A J.A x) = ∑ i, J.eval (g.sheetLift i s) x :=
  (g.splitting s).trace x

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
