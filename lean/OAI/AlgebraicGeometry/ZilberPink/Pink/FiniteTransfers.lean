module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.ComponentCover
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Correspondence
import OAI.NumberTheory.Transcendence.Geo.Limit.Spectral

/-!
# Compactness for finite transfer lists
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set AG

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : Type} [Var S] {special : Set S → Prop}

/-- Strong bridge, with a constructible coverage set. -/
structure FiniteTransfers (b : Bridge special) (U : Set S) : Prop where
  dense : zcl {p ∈ b.Q | special {p.1} ∧ QPt p.2} = b.Q
  lift {Z : Set S} : ZI Z → Z ⊆ U → ∃ W, ZI W ∧ W ⊆ b.Q ∧
    zcl (Prod.fst '' W) = zcl Z ∧
      (b.T.a (Prod.snd '' W) : ℤ) - dimZ W ≤ defect special Z

lemma FiniteTransfers.defined [QForm S] {b : Bridge special} {U} (t : FiniteTransfers b U)
    (q : ∀ x, special {x} → QPt x) : Defined b.Q := by
  rw [← t.dense]
  exact (defined_of_qpt fun _ k => qpt_prod_iff.mpr ⟨q _ k.2.1,k.2.2⟩).zcl

/-- Patch-local bridges. -/
def Network (special : Set S → Prop) (P : Tile → Prop) :=
  ∀ x : (model S).X, ∃ U, ZK U ∧ x ∈ sch U ∧ ∃ b : Bridge special, P b.T ∧ FiniteTransfers b U

namespace Network
variable {P : Tile → Prop}

open Topology Spectral in
lemma transfer_of (h : Network special P) {R : Bridge special → Prop}
    (r : ∀ b U, P b.T → FiniteTransfers b U → R b) : Transfer special R := by
  classical
  choose U k m b p t using h
  have : SpectralSpace (model S).X := SpectralSpace.mk
  have c := (@compactSpace_constructibleTopology ((model S).X) _ _).isCompact_univ
  have o (x) : IsOpen[constructibleTopology _] (sch (U x)) :=
    (@isClosed_compl_iff _ (constructibleTopology _) _).mp
      (Spread.Tower.patchClosed (k x).sch_constr.compl)
  obtain ⟨F,v⟩ := @IsCompact.elim_finite_subcover _ (constructibleTopology _) _ _ c
    _ o (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  refine ⟨F.image b, ?_, fun Z i z => ?_⟩
  · intro b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact r _ _ (p x) (t x)
  obtain ⟨x,hx,e⟩ := mem_iUnion₂.mp (v (mem_univ i.eta))
  have f := (i.eta_mem_sch_iff_dense (k x)).mp e
  obtain ⟨W,iw,u,w,d⟩ := (t x).lift (i.of_zcl_eq f) inter_subset_right
  exact ⟨_, Finset.mem_image_of_mem b hx, W, iw,u,w.trans (f.trans z.zcl_eq),
    d.trans (by rw [← defect_zcl,f,defect_zcl])⟩

lemma transfer (h : Network special P) : Transfer special (fun b => P b.T) :=
  h.transfer_of (fun _ _ p _ => p)

lemma transfer_defined [QForm S] (h : Network special P)
    (q : ∀ x, special {x} → QPt x) :
    Transfer special (fun b => P b.T ∧ Defined b.Q) :=
  h.transfer_of (fun _ _ p t => ⟨p,t.defined q⟩)
