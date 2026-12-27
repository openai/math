module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Repeat


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

/-- Array for the term of a complex. -/
abbrev tray (S : Series σ) (C : Type*) [Category* C] [Abelian C] (b : Block I) (j : ℤ) : Tray C :=
  .of (S.index b j)

open Polar
open Tray (box axis)

variable {ι : Type*}
variable {S : Series σ} {m : Mass C}

section

variable [Uncountable I] [S.Bond C]
variable (p : S.Exact m A)
variable (b : ι → Block I) (j : ι → ℤ)
variable (d : Pairwise (fun i k => Disjoint (b i).s (b k).s)) (v : A.Valid (⋃ i, (b i).s))

local notation "a" => (fun i => S.tray C (b i) (j i))

include p d v

private lemma aux (l : List ι) (h : l.Nodup) :
    ∃ q : S.Cube m (A.array (box a l)) ι,
      (∀ i (hi : i ∈ l), q.law.P (bit i) = S.frac (b i) (j i) ∧
        q.cut (bit i) = ((axis a i l hi).rows X).cut (S.bd (b i) A (j i))) ∧
      ∀ i ∉ l, ∀ e, (A.array (box a l)).Inv (b i).s (q.cut e) := by
  classical
  induction l with
  | nil =>
    refine ⟨.zero (p.array _) _, by simp, fun i _ e => ?_⟩
    dsimp only [Cube.zero]
    split
    · exact .top
    · exact .bot
  | cons i l ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp h
    obtain ⟨q,hb,ht⟩ := ih nodup
    have w := (v.mono (Set.subset_iUnion _ i)).array (box a l)
    have t := ht i fresh
    refine ⟨q.next w t i (j i), ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk'
      · exact ⟨q.law.next_new .., by
          rw [Tray.axis_head]
          exact (q.new ..).trans (S.probe_array (A.align_array ..) _ .bd)⟩
      · have ne : k ≠ i := by rintro rfl; contradiction
        refine ⟨(q.law.next_old i _ ne).trans (hb k hk').1, ?_⟩
        rw [Tray.axis_tail a hk' ne]
        refine (q.old _ _ _ _ ne).trans ?_
        rw [(hb k hk').2]
        exact ((Rows.refines_prod _ _).cut _).symm
    · intro k hk e
      simp only [List.mem_cons,not_or] at hk
      exact S.splice_inv _
        ((v.mono (Set.union_subset (Set.subset_iUnion _ i) (Set.subset_iUnion _ k))).array _)
        (d (Ne.symm hk.1)) (ht k hk.2 _) (ht k hk.2 _)

/-- Cube with all the requested probes reading independent bits.
This form suffices on our exact series; it gives the rule for all lattice
expressions by `Reads.pair`. -/
theorem independent (l : List ι) (h : l.Nodup) :
    ∃ q : S.Cube m (A.array (box a l)) ι,
      ∀ i (hi : i ∈ l), q.law.P (bit i) = S.frac (b i) (j i) ∧
        ∀ c, q.Reads (((axis a i l hi).rows X).cut (S.probe (b i) A (j i) c)) (bit i) := by
  obtain ⟨q,hq,-⟩ := aux p b j d v l h
  refine ⟨q, fun i hi => ⟨(hq i hi).1, fun c => ?_⟩⟩
  have w := v.mono (Set.subset_iUnion _ i)
  constructor
  · rw [(hq i hi).2]
    apply Rows.cut_mono
    cases c
    · exact le_rfl
    · exact S.bd_le w _
  · rw [← q.size, (hq i hi).2, m.size_cut, m.size_cut]
    cases c
    · rfl
    · rw [probe, p.size_cyc w]

end

end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
