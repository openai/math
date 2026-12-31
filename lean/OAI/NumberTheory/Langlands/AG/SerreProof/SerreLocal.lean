module

public import OAI.NumberTheory.Langlands.AG.SerreAPI
public import OAI.NumberTheory.Langlands.AG.HigherAPI
import OAI.NumberTheory.Langlands.AG.FTSepTools
import OAI.NumberTheory.Langlands.FiniteDesc
import OAI.NumberTheory.Langlands.AG.QCFlat
import OAI.NumberTheory.Langlands.AG.QC.UnitBase

/-!
# Locality on the target for Serre statements
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Space QC Filter

namespace SerreProof

variable {k : Type} [CommRing k] [HigherAPI]
  {X Y : Space k} [FTSep X] [FTSep Y] {f : X ⟶ Y}

/-- Coherence of a pushforward can be tested on affine base changes. -/
lemma finite_local {i : ℕ} {M : QC X}
    (h : ∀ {A : CommAlgCat.{0} k} [FTSep (Spec A)] {U : Space k} [FTSep U]
      {j : Spec A ⟶ Y} {a : U ⟶ X} {b : U ⟶ Spec A},
      IsPullback a b f j → OpenImm j → ((rpush b i).obj ((pull a).obj M)).IsFinite) :
    ((rpush f i).obj M).IsFinite := by
  apply isFinite_of_chart
  intro A y hy
  have := hy.ftSep
  obtain ⟨e⟩ := HigherAPI.flat (pb.isPullback f (ofPoint y)) hy.flat i
  have := h (pb.isPullback f (ofPoint y)) hy (𝟙 A)
  rw [← ofPoint_id y]
  have : Module.Finite A
      (((pull (pb.fst f (ofPoint y)) ⋙ rpush (pb.snd f (ofPoint y)) i).obj M).obj (𝟙 A)) :=
    this
  exact Module.Finite.equiv (appEquiv (e.app M).symm (𝟙 A))

/-- Eventual acyclicity can be tested on affine base changes. -/
lemma acyclic_local {α β : Type*} {l : Filter α} {P : α → β → Prop} {M : α → β → QC X}
    (h : ∀ {A : CommAlgCat.{0} k} [FTSep (Spec A)] {U : Space k} [FTSep U]
      {j : Spec A ⟶ Y} {a : U ⟶ X} {b : U ⟶ Spec A},
      IsPullback a b f j → OpenImm j →
      ∀ᶠ n in l, ∀ m, P n m → ((pull a).obj (M n m)).AcyclicOver b) :
    ∀ᶠ n in l, ∀ m, P n m → (M n m).AcyclicOver f := by
  choose A x hx hp using (fun p : Y.Pt => IsScheme.exists_chart p)
  let j (p) : Spec (A p) ⟶ Y := ofPoint (x p)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => Set.range (ptMap (j p))) (fun p => OpenImm.isOpen (hx p))
    (fun p _ => Set.mem_iUnion.mpr ⟨p,(range_ptMap_ofPoint _).ge (hp p)⟩)
  have inst (p) : FTSep (Spec (A p)) := (hx p).ftSep
  have hev : ∀ᶠ n in l, ∀ p ∈ s, ∀ m, P n m →
      ((pull (pb.fst f (j p))).obj (M n m)).AcyclicOver (pb.snd f (j p)) :=
    (eventually_all_finset s).mpr fun p _ => h (pb.isPullback ..) (hx p)
  filter_upwards [hev] with n hn m hm i
  apply zero_open
  intro q
  obtain ⟨p,hp,hq⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
  obtain ⟨e⟩ := HigherAPI.flat (pb.isPullback f (j p)) (hx p).flat (i+1)
  exact ⟨_,j p,hx p,hq,(hn p hp m hm i).of_iso (e.app _)⟩

end SerreProof
end OAI.NumberTheory.Langlands.AG
