module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Sizes
import OAI.NumberTheory.Langlands.BlochKato.SR.PressureInk
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Reliability of all valid edits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Cal EN Lab _root_.Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

/-- Disjoint slot sum. -/
theorem off_slot {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {J : Type}
    {f : J → Age G} (apart : Pairwise fun j k => f j ⊓ f k = 0)
    {z j} (h : f j z ≠ 0) {k} (ne : k ≠ j) : f k z = 0 := by
  have e : min (f k z) (f j z) = 0 := congrArg (fun x : Age G => x z) (apart ne)
  rcases min_choice (f k z) (f j z) with e'|e' <;> rw [e'] at e
  · exact e
  · exact (h e).elim

namespace Render

variable (r : Render a)

theorem pad_rel (i z) :
    (r.pad i).rel.rel z =
      ∑ j, r.q.slotAge j (T.blur i z) • r.leg i j (T.record i z) :=
  T.inks_rel ..

theorem pad_only (i) : (r.pad i).rel.relOnly = (r.pad i).rel :=
  T.inks_only ..

theorem pad_axis (hp : r.A.p ∈ B.C.good) (i b k z) :
    ((r.pad i).axis b k).axis b r.A.p z = r.axis i b k (T.mark i z) :=
  B.C.axisInk_axis S _ b _ _ hp z

theorem pad_away (i b k) {p} (hp : p ≠ r.A.p) :
    ((r.pad i).axis b k).axis b p = 0 :=
  B.C.axisInk_axis_of_ne S _ b _ _ (.inr hp)

variable {r} (h : r.A.Good) (hq : r.q.Valid)

theorem pad_slot (r : Render a) (i z j)
    (hj : ∀ k ≠ j, r.q.slotAge k (T.blur i z) = 0) :
    (r.pad i).rel.rel z = r.q.slotAge j (T.blur i z) • r.leg i j (T.record i z) := by
  rw [pad_rel, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  intro k _ ne
  rw [hj k ne, zero_smul]

include h hq

theorem valid (i) : (r.plan i).Valid where
  rel := T.inks_valid i _ _ hq.nonneg hq.short hq.disjoint fun j =>
    (pours_limited hq j).choose_spec.good i
  relOnly := r.pad_only i
  axis b k := B.C.axisInk_valid S _ b _ _ h.good ((plays_limited h hq b k).choose_spec.good i)
  axisOnly _ _ := B.C.axisInk_axisOnly ..

omit h hq in
private theorem scaled {t : Brush T r.full} {C L} (h : r.A.Good)
    (ht : t.Limited C) (i g) {s} (hs : 0 ≤ s) (hL : s ≤ L) :
    dist ((s • t i g).state (T.E i).X) 0 ≤ L * C := by
  have : IsCone (T.E i).X := (h.sound false i).cone
  rw [Tone.state_smul _ (ht.good i g) hs]
  rw [dist_dilate_zero _ hs]
  exact mul_le_mul hL (ht.speed i g) dist_nonneg (hs.trans hL)

theorem sound : r.Sound where
  pt i y x := by simp [Assay.Chart.pt, map, ins]
  valid := valid h hq
  rel := r.pad_rel
  anchor := r.pad_axis h.good
  away i b k _ hp := r.pad_away i b k hp
  fits c hp off := by
    choose C hC using pours_limited hq
    choose D hD using plays_limited h hq
    choose L hL using fun j => (r.q.slotAge j).bounded
    obtain ⟨u,hu⟩ := Set.finite_range (fun j => L j * C j) |>.bddAbove
    obtain ⟨v,hv⟩ := Set.finite_range (fun x : Bool × _ => D x.1 x.2) |>.bddAbove
    refine ⟨max 0 (max u v), fun i => ⟨?_,?_,?_,?_⟩⟩
    · intro z hz
      refine ⟨?_,rfl⟩
      rw [pad_rel]
      exact Finset.sum_eq_zero fun j _ => by rw [off j (T.blur i z) hz, zero_smul]
    · intro b k q hq
      exact ⟨r.pad_away i b k (ne_of_mem_of_not_mem hp hq).symm, rfl⟩
    · intro z
      have : ∃ j, ∀ k ≠ j, r.q.slotAge k (T.blur i z) = 0 := by
        by_cases hz : ∀ k, r.q.slotAge k (T.blur i z) = 0
        · exact ⟨none,fun k _ => hz k⟩
        · push Not at hz; obtain ⟨j,hj⟩ := hz
          exact ⟨j,fun _ => off_slot hq.disjoint hj⟩
      obtain ⟨j,hj⟩ := this
      rw [pad_slot _ i z j hj]
      exact le_max_of_le_right (le_max_of_le_left ((scaled h (hC j) i _
        (hq.nonneg j (T.blur i z)) (abs_le.mp (hL j _)).2).trans (hu ⟨j,rfl⟩)))
    · intro b k q z
      by_cases he : q = r.A.p
      · subst q
        rw [pad_axis _ h.good]
        exact le_max_of_le_right (le_max_of_le_right
          (((hD b k).speed i _).trans (hv ⟨(b,k),rfl⟩)))
      · rw [pad_away _ i b k he, Pi.zero_apply, Tone.state_zero, dist_self]
        exact le_max_left ..

end Render

theorem Venue.Good.reliable {A : Venue T} (h : A.Good) : A.Reliable :=
  fun _ hq _ _ _ => Render.sound h hq

end OAI.NumberTheory.Langlands.BlochKato.SR
