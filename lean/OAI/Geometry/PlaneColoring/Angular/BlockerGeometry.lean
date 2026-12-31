module

public import OAI.Geometry.PlaneColoring.Angular.SweepHypotheses
public import OAI.Geometry.PlaneColoring.Cover.PersistenceAndRecurrence
import OAI.Geometry.PlaneColoring.Angular.SignedPadding
import OAI.Geometry.PlaneColoring.Book.View.Blockers
import OAI.Geometry.PlaneColoring.Cover.PipesDiagonals

/-! Discharge geometric input, in particular the challenge at blockers. -/

namespace OAI.Geometry.PlaneColoring.Angular
open Filter _root_.Topology Pipes Book

variable {H : Cover} {s : Score H}

private theorem diagonal_pair (v : View s) (m : Mask) (h : diagonal v.ty m) :
    H.Crown v.x ∧ ∃ i ∈ H.M v.x, ∃ j ∈ H.M v.x,
      v.pal m = {i,j} ∧ i ≠ j ∧ ¬ H.Edge v.x i j := by
  have key : ∀ t m, diagonal t m → t.crown ∧ m &&& t.pal = m ∧
      ∃ i j, paletteOf m = {i,j} ∧ i ≠ j ∧ ¬(t.sig.next i j ∨ t.sig.next j i) := by
    unfold Ty.sig
    decide +kernel
  obtain ⟨hc, hm, i, j, hp, hne, hn⟩ := key _ _ h
  have he : v.pal m = {v.f.frame.perm.symm i, v.f.frame.perm.symm j} := by
    rw [View.pal, hp, Frame.pal_insert, Frame.pal_singleton]
    rfl
  have hsub : v.pal m ⊆ H.M v.x := by rw [← v.pal_ty]; exact v.pal_subset.mpr hm
  refine ⟨v.crown.mp hc, _, hsub ?_, _, hsub ?_, he, v.f.frame.perm.symm.injective.ne hne, ?_⟩
  · simp [he]
  · simp [he]
  · simpa [v.crown_edge_iff hc] using hn

variable [H.Good] [H.HasParity]

private theorem blocker_ok (v : View s) (m n : Mask) (h : blocker v.ty m n) :
    ∃ z : Mask, (z = m ∨ z = n) ∧ H.Blocker v.x (v.pal z) := by
  simp only [blocker, beq_iff_eq] at h
  split at h
  · next hs =>
    refine ⟨m, .inl rfl, (v.s_blocker hs).mpr ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hc, i, hi, j, hj, he, hne, hn⟩ := diagonal_pair v _ h.1.1
  by_cases hb : H.Blocker v.x (v.pal m)
  · exact ⟨_, .inl rfl, hb⟩
  rw [he] at hb
  refine ⟨n, .inr rfl, ?_⟩
  rcases h.2 with hd | hmn
  · exact (hb ((v.d hd).of_nonedge hi hj hne hn)).elim
  obtain ⟨_, k, hk, l, hl, he', hne', hn'⟩ := diagonal_pair v _ h.1.2
  rw [he']
  by_contra hh
  have e := hc.missing_unique hi hj hne hn hb hk hl hne' hn' hh
  have em := v.pal_injective (he.trans (e.trans he'.symm))
  simp [em] at hmn

public theorem prove_geometry (s : Score H) [Sound] [Census s] : SweepHypotheses s where
  regular := regular_signed
  padding := geometry_padding
  challenge v m n h := by
    obtain ⟨z, hmn, hb⟩ := blocker_ok v m n h
    obtain ⟨t, ht⟩ := hb.letter
    refine ⟨z, hmn, t, ht.eventually.mono fun a ha => ?_⟩
    have he (b) : (v.pipe a).letter b = z :=
      v.pal_injective ((v.pal_letter a b).trans (s.letter_reading _ ha))
    exact ⟨he false, he true, reading_off v ha⟩

end OAI.Geometry.PlaneColoring.Angular
