module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Elementary.Expand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PrepClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Atlasing.Narrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.LensApply

/-!
# Elementary MDS for arbitrary endpointless epoch order
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands

open Set

variable {ι : Type} [LinearOrder ι]

namespace Station
open Atlasing

private theorem chainAbove [NoMaxOrder ι] (s : Finset ι) (i : ι) (h : ∀ x ∈ s, i < x) :
    ∃ f : ℕ → ι, StrictMono f ∧ f 0 = i ∧ ↑s ⊆ range f := by
  induction s using Finset.induction_on_min generalizing i with
  | empty =>
    obtain ⟨f, hf, f0⟩ := Nat.exists_strictMono' i
    exact ⟨f, hf, f0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨f, hf, f0, hfs⟩ := ih j hj
    refine ⟨fun n => Nat.casesOn n i f, strictMono_nat_of_lt_succ ?_, rfl, ?_⟩
    · rintro (_|n)
      · exact (h j (Finset.mem_insert_self ..)).trans_eq f0.symm
      · exact hf n.lt_succ_self
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨1, f0⟩
      · obtain ⟨n, hn⟩ := hfs hx
        exact ⟨n + 1, hn⟩

private theorem chainThrough [NoMinOrder ι] [NoMaxOrder ι] [Nonempty ι] (s : Finset ι) :
    ∃ e : ℤ ↪o ι, ↑s ⊆ range e := by
  obtain ⟨a, ha⟩ := s.bddBelow
  obtain ⟨i, hi⟩ := exists_lt a
  obtain ⟨f, hf, _, hfs⟩ := chainAbove s i (fun _ hx => hi.trans_le (ha hx))
  obtain ⟨j, hj⟩ := exists_lt (f 0)
  obtain ⟨g, hg, g0⟩ := Nat.exists_strictAnti' j
  let h (k : ℤ) : ι := Int.casesOn k f g
  have hh : StrictMono h := by
    apply strictMono_int_of_lt_succ
    rintro (n | _ | n)
    · exact hf n.lt_succ_self
    · exact g0.trans_lt hj
    · exact hg n.lt_succ_self
  refine ⟨OrderEmbedding.ofStrictMono h hh, fun _ hx => ?_⟩
  obtain ⟨n, hn⟩ := hfs hx
  exact ⟨n, hn⟩

end Station

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {K : WordKit}

private theorem prep_restrict {A : Station G ι K} (h : A.Prep) (e : ℤ ↪o ι) :
    (Station.Atlasing.restrict A e).Prep := by
  intro n
  change UnitPrep _ _ fun f => A.slot n (f.mapDomain e)
  refine ⟨fun f g => ?_, ?_, fun f g => ?_, ?_⟩
  · rw [MP.mapDomain_sup _ _ e.injective, (h n).sup]
  · rw [Finsupp.mapDomain_zero, (h n).zero]
  · convert (h n).short _ _ using 1
    rw [← MP.mapDomain_sub _ _ e.injective, MP.mass_mapDomain]
  · obtain ⟨c, hc⟩ := (h n).pulse
    refine ⟨c, fun f hf hb => ?_⟩
    rw [hc, MP.mass_mapDomain]
    · intro i
      by_cases hi : i ∈ range e
      · obtain ⟨k, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply_of_injective e.injective]
        exact hf k
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
        exact ⟨0, by ext; simp [Cell.strip, Profile.strip]⟩
    · rwa [MP.mass_mapDomain]

variable [T2Space G] [SecondCountableTopology G] [NoMinOrder ι] [NoMaxOrder ι]

attribute [local instance] prepTheory

theorem Station.Prep.toMDS {A : Station G ι K} (h : A.Prep) : A.MDS := by
  refine ⟨fun n => (h n).sup, fun n f => ?_⟩
  rcases isEmpty_or_nonempty ι with hem|hne
  · obtain ⟨_, hc⟩ := (h n).pulse
    have e : f.mass = 0 := by
      rw [show f = 0 by exact Finsupp.ext (fun i => isEmptyElim i), MP.mass_zero]
    have l : f.mass ≤ stationSize n := e.trans_le (stationSize_pos n).le
    exact (hc f (fun i => isEmptyElim i) l).trans (min_eq_right l).symm
  obtain ⟨e, he⟩ := Station.chainThrough f.support
  have eq := Finsupp.mapDomain_comapDomain _ e.injective f he
  rw [← eq, MP.mass_mapDomain]
  exact (Station.interpolation _ (prep_restrict h e)).len n _

namespace Elementary

theorem expand_mds (I : Input G ι K) : ∃ A, Expansion I A ∧ A.MDS := by
  obtain ⟨A, h, p⟩ := expand I
  exact ⟨A, h, p.toMDS⟩

end Elementary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
