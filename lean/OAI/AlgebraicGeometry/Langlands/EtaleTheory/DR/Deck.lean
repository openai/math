module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Family
public import OAI.NumberTheory.Langlands.AG.Separated

/-! # Finite Zariski coverings -/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc}

structure Deck (P : Family X) : Prop where
  fin : Finite P.I
  op (i) : OpenImm (P.u i)
  all (p) : ∃ i, p ∈ Set.range (ptMap (P.u i))

variable {P : Family X} {n : ℕ}

namespace Deck

open NumberTheory.Langlands

variable (d : Deck P)
include d

lemma cover : P.Cover zariski := by
  refine ⟨fun i => zarChart (d.op i), fun (p : GeoFld) (x : spec p ⟶ X) => ?_⟩
  let z : (spec p).Pt := (ptSpec _).symm (IsLocalRing.closedPoint p)
  obtain ⟨i,h⟩ := d.all (ptMap x z)
  refine ⟨i,(d.op i).exists_lift x ?_⟩
  rintro _ ⟨w,rfl⟩
  rwa [show w = z from (ptSpec _).injective (@Subsingleton.elim (PrimeSpectrum p) _ _ _)]

lemma base (w : P.Word n) : OpenImm (P.base w) := by
  induction n with
  | zero => exact .of_isIso _
  | succ n ih => exact ((d.op _).base (P.step w)).comp (ih _)

lemma leg (w : P.Word n) (j) : OpenImm (P.π w j) := by
  have := (d.op (w j)).mono
  exact .of_comp (g:=P.u _) (by rw [P.over]; exact d.base w)

lemma pull (f : Y ⟶ X) : Deck (P.pull f) := by
  refine ⟨d.fin,fun i => (d.op i).base (pb.isPullback f _).flip,fun p => ?_⟩
  obtain ⟨i,h⟩ := d.all (ptMap f p)
  exact ⟨i, (pb.isPullback f _).range_ptMap.symm ▸ (show p ∈ ptMap f ⁻¹' Set.range _ from h)⟩

omit d in
lemma find [CompactSpace X.Pt] (Pred : ∀ {U : Spc}, (U ⟶ X) → Prop)
    (h : ∀ p, ∃ (U : Spc) (f : U ⟶ X), OpenImm f ∧ p ∈ Set.range (ptMap f) ∧ Pred f) :
    ∃ P : Family X, Deck P ∧ ∀ i, Pred (P.u i) := by
  choose U f op mem ok using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun p => Set.range (ptMap (f p)))
    (fun p => (op p).pt.isOpen_range) (fun p _ => Set.mem_iUnion.mpr ⟨p,mem p⟩)
  refine ⟨⟨s,fun i => U i,fun i => f i⟩,⟨inferInstanceAs (Finite s),fun _ => op _,?_⟩,fun _ => ok _⟩
  intro p
  obtain ⟨i,k⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
  obtain ⟨m,z⟩ := Set.mem_iUnion.mp k
  exact ⟨⟨i,m⟩,z⟩

end Deck

structure Studio (P : Family X) : Prop extends Deck P where
  meet {n : ℕ} (w : P.Word (n+1)) : IsAffine (P.meet w)

lemma Deck.studio [QcSepScheme X] (d : Deck P) (a : ∀ i, IsAffine (P.U i)) :
    Studio P := by
  have m (i) : Affine (P.u i) :=
    .of_comp ((a i).affine IsAffine.pt _) (QcSepScheme.sep _)
  have step {n : ℕ} (w : P.Word n) : Affine (P.base w) := by
    induction n with
    | zero => exact .of_isIso _
    | succ n ih => exact ((m _).base (P.step w)).comp (ih _)
  exact ⟨d,fun w => ((step _).base (P.step w).flip).isAffine (a _)⟩

lemma Studio.pull (s : Studio P) {f : Y ⟶ X} (h : Affine f) :
    Studio (P.pull f) :=
  ⟨s.toDeck.pull f,fun w => (h.base (P.pull_isPullback f w).flip).isAffine (s.meet w)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
