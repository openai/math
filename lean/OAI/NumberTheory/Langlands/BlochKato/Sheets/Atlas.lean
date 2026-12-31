module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Tilt
public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Light

/-!
# Local geometry: interface to ray laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section _root_.MeasureTheory _root_.Topology Filter
open Transverse
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {p : Nat.Primes}
  {m : Mesh} {E : Type} [CompleteLattice E] [Ranked E]
  {P Q : Part E}
  {F : Fam B.D} {R : Radar F} {M : F.Model}


/-- Constant incidence of a scalar enlargement, on finite and on deep jets. -/
structure Reach (j : Gap F) (z : PhasePair G p) (d u : Nib B) : Prop where
  le : d ≤ u
  contact {s} (hs : 0 < s) (t) :
    j (F.triangle p s t (base F d))
      (F.triangle p s (t+(u.foot z s - d.foot z s)) (base F u)) = 0
  trail {s} (hs : 0 < s) :
    Trail s (fun t => j (base F u)
      (base F d ⊔ F.triangle p s t (base F u))) 0 (u.foot z s - d.foot z s)

/-- Exact polygon cost oracle for the coefficient glass in every scalar. -/
structure Clear (g : Glass F E) (j : Gap F) (p : Nat.Primes) : Prop where
  base (d) : Film j p (Sheets.base F d) 1
  tip (d a) : Film j p (Sheets.base F d ⊓ g.inc a) (rk a)

structure Atlas (R : Radar F) (M : F.Model) (p : Nat.Primes) : Prop where
  good : p ∈ B.good
  adm : M.Admissible
  jet : R.JetLaws
  film (z) : Film (R.j p z) p M.val 1
  clear {E : Type} [CompleteLattice E] [Ranked E] (g : Glass F E) (z) :
    Clear g (R.j p z) p
  reach {d u} (l : d ≤ u) :
    ∀ᵐ z ∂legMeasure G p, Reach (R.j p z) z d u

theorem base_mono (F : Fam B.D) : Monotone (base F) :=
  fun _ _ l => F.line_mono l

lemma Quiet.base (F : Fam B.D) (d) : Quiet (Sheets.base F d) :=
  by unfold Sheets.base; rw [Fam.val_line]; exact Quiet.scalar _

namespace Glass

variable (g : Glass F E)

lemma board_le {d : Mappe P (Nib B)} {b u} (h : ∀ i, d.val i + b ≤ u) :
    g.board d b ≤ base F u := by
  rw [← g.flat d.s (Quiet.base F u)]
  exact g.bracket_mono (fun i => base_mono F (h i))

lemma le_board {d : Mappe P (Nib B)} {b u} (h : ∀ i, u ≤ d.val i + b) :
    base F u ≤ g.board d b := by
  rw [← g.flat d.s (Quiet.base F u)]
  exact g.bracket_mono (fun i => base_mono F (h i))

end Glass

namespace Off

variable {g : Glass F E} {H : Set (PhasePair G p)}
  {d : Mappe P (Nib B)} {b} (h : Off M g m H d b)
include h

lemma top : ∀ᶠ u in atTop, M.val ≤ base F u := by
  have w : ∀ᶠ u in atTop, ∀ i, d.val i + b ≤ u :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  exact w.mono fun _ l => h.hi.trans (g.board_le l)

lemma bounds : ∃ a u, a ≤ u ∧ 0 ≤ u ∧ base F a ≤ M.val ∧ M.val ≤ base F u := by
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i => -(d.val i + -b))).bddAbove
  obtain ⟨u,v,l,r⟩ := (top h |>.and ((eventually_ge_atTop (-k)).and (eventually_ge_atTop 0))).exists
  have lo : ∀ i, -k ≤ d.val i + -b :=
    fun i => neg_le.mpr (hk (Set.mem_range_self i))
  exact ⟨_,_,l,r,(g.le_board lo).trans h.lo,v⟩

lemma foot_hi {z} (hz : z ∈ H) (s : m.Index) (x : Nib B) :
    Nib.foot (x+b) z s.val = x.foot z s.val := by rw [Nib.add,h.absent z hz,add_zero]

lemma foot_lo {z} (hz : z ∈ H) (s : m.Index) (x : Nib B) :
    Nib.foot (x + -b) z s.val = x.foot z s.val := by
  rw [← sub_eq_add_neg,Nib.sub,h.absent z hz,sub_zero]

end Off

lemma Reach.hit {j : Gap F} {z : PhasePair G p} {d u : Nib B}
    (r : Reach j z d u) {s} (hs : 0 < s) {a b}
    (l : u.foot z s - b ≥ d.foot z s - a) :
    j (F.triangle p s a (base F d)) (F.triangle p s b (base F u)) = 0 :=
  j.zero_trans (r.contact hs a) (j.zero (F.triangle_anti _ _ (by linarith only [l]) _))

end OAI.NumberTheory.Langlands.BlochKato.Sheets
