module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.CrossLift
public import OAI.SetTheory.Langlands.SmallIndex.Small
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.TokenCut

/-!
# Capturing a tape by few tokens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open SetTheory.Langlands

open Arith Set Function

variable {R S : Arith} {Q : PrimePlaces S} {L} {u : Tape Q L}
variable {G : Type} [MeasurableSpace G]

def capture (l : u.Label G) : Set S.Token :=
  range (fun w => (u.T w).token) ∪
  range (fun (B,w) => (u.S B w).token) ∪
  range (fun (B,w) => Token.arr .c (u.ev B w)) ∪
  range (fun (B,C,w) => Token.arr .c (u.res B C w)) ∪
  range (fun (p,z,w) => Token.arr .c (u.radT p z w)) ∪
  range (fun (p,B,z,w) => Token.arr .c (u.radS p B z w)) ∪
  range (fun a : Box L × ℝ × {s : Set G // MeasurableSet s} =>
    Token.arr .g (l.cell a.1 a.2.1 a.2.2.val).incl)

theorem capture_small [TopologicalSpace G] [BorelSpace G] [PolishSpace G] (l : u.Label G) :
    SmallIndex (capture l) := by
  have b := SmallIndex.box L
  have r := SmallIndex.real
  have q := SmallIndex.countable Nat.Primes
  have g := SmallIndex.measurableSets G
  have bw := b.prod r
  unfold capture
  refine SmallIndex.union ?_ ((b.prod (r.prod g)).range _)
  refine SmallIndex.union ?_ ((q.prod (b.prod (r.prod r))).range _)
  refine SmallIndex.union ?_ ((q.prod (r.prod r)).range _)
  refine SmallIndex.union ?_ ((b.prod bw).range _)
  refine SmallIndex.union ?_ (bw.range _)
  exact SmallIndex.union (r.range _) (bw.range _)

theorem capture_lift (m : Map R S) (hm : Injective m.token)
    (l : u.Label G) (h : capture l ⊆ range m.token) : Nonempty (LiftData m u l) := by
  simp only [capture, union_subset_iff, range_subset_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨t,s⟩,ev⟩,rs⟩,rt⟩,rb⟩,c⟩ := h
  choose T it using (fun w => (m.bundle_mem_range_iff (u.T w)).mpr (t w))
  choose X ix using (fun B w => (m.bundle_mem_range_iff (u.S B w)).mpr (s (B,w)))
  exact ⟨{
    T := T
    S := X
    i w := m.cmpEq (it w)
    j B w := m.cmpEq (ix B w)
    ev B w := m.arr_lifts hm _ _ _ (ev (B,w))
    res B C w := m.arr_lifts hm _ _ _ (rs (B,C,w))
    radT p z w := m.arr_lifts hm _ _ _ (rt (p,z,w))
    radS p B z w := m.arr_lifts hm _ _ _ (rb (p,B,z,w))
    cell B w s hs := m.subCmp_lifts hm _ _ (c (B,w,⟨s,hs⟩))
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
