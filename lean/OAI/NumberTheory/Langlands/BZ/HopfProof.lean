module

public import OAI.NumberTheory.Langlands.BZ.GridTheory
public import OAI.NumberTheory.Langlands.BZ.ProductDiagram
import OAI.NumberTheory.Langlands.BZ.ProductDual
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.BZ.LengthProof
import OAI.NumberTheory.Langlands.BZ.Cuts
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.NumberTheory.Langlands.SmRep.PullMore
import OAI.NumberTheory.Langlands.SmRep.TensorBasic
import OAI.NumberTheory.Langlands.SmRep.ExactOp.ExactOpLength

/-!
# From geometric lemma and GK to Hopf identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open RepresentationTheory.Langlands

open MGL

section Exact

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Transforming constituent labels under an exact operation. -/
private lemma map_factors {F : SmRep G → SmRep H} (ex : SmRep.ExactOp F)
    {α β : Type*} (A : SmRep.Irr G → α) (B : SmRep.Irr H → β) (f : α → β)
    (he : ∀ x, (F x.out).factors.map B = {f (A x)})
    {π : SmRep G} (h : π.FiniteLength) :
    (F π).factors.map B = (π.factors.map A).map f := by
  have hf : (F π).FiniteLength := by
    refine (ex.finiteLength_iff h).mpr fun x _ => ?_
    apply SmRep.finiteLength_of_factors_ne_zero
    intro hz
    specialize he x
    rw [hz, Multiset.map_zero] at he
    exact Multiset.singleton_ne_zero _ he.symm
  rw [ex.factors h hf, Multiset.map_bind, Multiset.map_map, ← Multiset.bind_singleton]
  exact Multiset.bind_congr fun x _ => he x

end Exact

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {a b n : ℕ}

lemma constituents_dual [BasicTheory K] {π : SmRep (MGL n K)} (h : π.FiniteLength) :
    constituents π.dual = (constituents π).map Irr.dual := by
  refine map_factors (SmRep.exactOp_dual _) _ _ _ (fun x => ?_) h
  exact (HIso.iff_constituents _).mp (.of_isIso (Irr.mk n x).rep_dual)

section

variable [GK.Theory] [BasicTheory K]

lemma constituents_diagram {π : SmRep (MGL n K)} (h : π.FiniteLength) :
    constituents (π.pull diagramₜ) = (constituents π).map Irr.dual := by
  refine map_factors (SmRep.exactOp_pull _) _ _ _ (fun x => ?_) h
  exact (HIso.iff_constituents _).mp (.of_isIso (Irr.mk n x).rep_dual_diagram)

variable [PairTheory K]

lemma pairs_diagram {σ : SmRep (MGL a K × MGL b K)} (h : σ.FiniteLength) :
    pairs (σ.pull diagram₂) = (pairs σ).map fun p => (p.2.dual, p.1.dual) := by
  refine map_factors (SmRep.exactOp_pull _) _ _ _ (fun x => ?_) h
  let u := (pairOf x.out).1
  let v := (pairOf x.out).2
  have e : (x.out.pull diagram₂).IsIso (v.dual.rep.outer u.dual.rep) :=
    ((isIso_pairOf x.irred).pull _).trans ((diagramOuter _ _).isIso.trans
      (v.rep_dual_diagram.symm.outer u.rep_dual_diagram.symm))
  change pairs (x.out.pull diagram₂) = {(v.dual, u.dual)}
  rw [pairs_congr e]
  change pairs (v.dual.rep.outer u.dual.rep) = _
  rw [pairs_outer v.dual.irred.finiteLength u.dual.irred.finiteLength,
    Irr.constituents_rep, Irr.constituents_rep, Multiset.product_singleton]

end

variable [LengthTheory K]

private lemma dual_cross (x y : Irr K) :
    x.dual.cross y.dual = (x.cross y).map Irr.dual := by
  rw [Irr.cross, Irr.cross, ← constituents_dual
    (finiteLength_prod x.irred.finiteLength y.irred.finiteLength),
    constituents_congr (dual_prod x.admissible y.admissible)]
  exact (HIso.prod (.of_isIso x.rep_dual) (.of_isIso y.rep_dual)).constituents_eq

variable [GK.Theory]

private lemma reverse_cross (x y : Irr K) :
    y.dual.cross x.dual = (x.cross y).map Irr.dual := by
  have e : HIso (prod y.dual.rep x.dual.rep) ((prod x.rep y.rep).pull diagramₜ) :=
    (HIso.prodAt rfl (Nat.add_comm _ _) (.of_isIso y.rep_dual_diagram)
      (.of_isIso x.rep_dual_diagram)).trans (.of_isIso (diagram_prodAt rfl _ _ _).symm)
  exact e.constituents_eq.trans (constituents_diagram
    (finiteLength_prod x.irred.finiteLength y.irred.finiteLength))

private lemma commute_cross (x y : Irr K) : x.cross y = y.cross x := by
  have := (dual_cross x.dual y.dual).trans (reverse_cross x.dual y.dual).symm
  rwa [x.dual_dual, y.dual_dual] at this

omit [GK.Theory] in
private lemma msMap_sum {α β γ : Type*} (f : α → β) (s : Finset γ) (g : γ → Multiset α) :
    (∑ i ∈ s, g i).map f = ∑ i ∈ s, (g i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

variable [PairTheory K]

lemma cutsRep_diagram {π : SmRep (MGL n K)} (h : π.FiniteLength) :
    cutsRep (π.pull diagramₜ) = (cutsRep π).map fun p => (p.2.dual, p.1.dual) := by
  rw [cutsRep, cutsRep, msMap_sum]
  refine Fintype.sum_equiv (Split.swapEquiv _) _ _ fun s =>
    (pairs_congr (diagram_jacquet s.eqn s.swap.eqn π)).trans
      (pairs_diagram (finiteLength_jacquet _ _ _ h))

private lemma dual_cuts (x : Irr K) :
    x.dual.cuts = x.cuts.map fun p => (p.2.dual, p.1.dual) :=
  (HIso.of_isIso x.rep_dual_diagram).cutsRep_eq.trans
    (cutsRep_diagram x.irred.finiteLength)

end

theorem hopf_of_grid {K : Type} [NontriviallyNormedField K] [GK.Theory]
    [LengthTheory K] [PairTheory K] [LowerAssociation K] [GridTheory K] : HopfTheory K where
  cross_comm := commute_cross
  cross_dual := dual_cross
  cuts_dual := dual_cuts
  coprod_cross := grid_coprod

end OAI.NumberTheory.Langlands.BZ
