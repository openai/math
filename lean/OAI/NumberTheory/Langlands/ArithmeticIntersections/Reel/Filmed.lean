module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Loom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Soundstage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Shelf.Ready.Recording
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Section
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# Loom theorem

With literal analytic readings supplied, charged tickets exist.
Use a slightly larger star where the average bill is still
acceptable; find cheap finite corrections there.

-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Shelf

open CategoryTheory.Langlands

open BLine BF BL Set Theater Rack Filter
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {p : ℕ} [Fact p.Prime]
  {d : Shelf p (BF C)} {S : StudyOf p} {U V : Region p}
  {g : Gens (FB.system C) (Ground p)}

variable [LengthComplete C] [Subsingleton (Eval C)]
  [IsAlgClosed (Ground p)] [SoundstageAPI] [NatTransferWorks.{0,0}]

omit [LengthComplete C] [Subsingleton (Eval C)] [SoundstageAPI] [NatTransferWorks] in
private lemma pad_left {E : Row (FB C)} {u : FB.system C E} {m} (h : Between u m)
    (A : Row (FB C)) :
    Between ((FB.system C).mul (0 : FB.system C A) u) m := by
  simpa using (show Between (0 : FB.system C A) 0 by simp [Between]).mul h

lemma rich (r : d.Ready) (tv : (d.theater S U g).Valid) :
    (d.theater S U g).Rich := by
  classical
  intro E u m _ _ _ _ _ x W lit crop bound tail
  have bill := (crop.money.tender.receipt tv).2
  refine ticket_of_sections lit bill (fun b scene ε he => ?_) bound tail
  obtain ⟨V, v, m₀, k⟩ := lit.venue tv scene.sub
  let η := min (ε / 2) 1
  have ep : 0 < η := lt_min (half_pos he) one_pos
  have e2 : η + η ≤ ε := (add_le_add (min_le_left ..) (min_le_left ..)).trans_eq (add_halves ε)
  obtain ⟨A, c, av, cover, bc, avg⟩ :=
    hall scene.expandable v.isOpen v.inside (bill.mono v.sub) ep
  have sub := av.trans v.sub
  have ca := cover.1.trans interior_subset
  have vu := interior_subset.trans (ca.trans sub)
  let n := max m₀ 0
  have bd z (hz : pt z ∈ A.dom.set) : Between (u z) n :=
    (k z (av hz)).weaken (le_max_left _ _)
  have xc := bc scene.hx
  have xa := ca (interior_subset xc)
  refine ⟨_, ⟨isOpen_interior, bc, vu⟩, n + 1, fun H hw hc avoid inside => ?_⟩
  by_cases ne : H.Nonempty
  swap
  · refine ⟨E, _, .const _, fun _ _ =>
      (pad_left (bd x xa) E).weaken (le_add_of_nonneg_right zero_le_one),
      fun z hz => (ne ⟨_, hz⟩).elim, ?_⟩
    rw [gap_self, cash, ← (bill _ (scene.sub scene.hx)).extend_pt]
    exact add_nonneg (sub_nonneg.mpr ((bill.mono scene.sub).extend_le_sum scene.hx)) he.le
  -- Pick representatives by input value, preserving local constancy.
  have pick (y : FB.system C E) : ∃ L, Between y n → E.point L = y := by
    by_cases h : Between y n
    · obtain ⟨_, eq⟩ := E.exists_point ⟨n, h⟩
      exact ⟨_, fun _ => eq⟩
    · exact ⟨base _, fun k => (h k).elim⟩
  choose val eq using pick
  let color z := val (u z)
  have lc z (hz : z ∈ H) : ∀ᶠ v in nhds z, color v = color z :=
    (crop.locally_const z (hw hz) (vu (inside ⟨_, hz, rfl⟩))).mono
      fun _ e => congrArg val e
  obtain ⟨D, stage⟩ := SoundstageAPI.obtain_stage A c cover x xc H hc
    (image_subset_iff.mp inside) avoid color lc
  have cp : 0 < D.cost + 1 := add_pos_of_nonneg_of_pos stage.nonneg one_pos
  let a : PosReal := ⟨η / (D.cost + 1), div_pos ep cp⟩
  have fee : a * D.cost ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) a.prop.le).trans_eq
      (div_mul_cancel₀ _ cp.ne')
  obtain ⟨_, _, _, _, j⟩ := r.record tv sub ca xc stage hc ne inside lc fee ep
    (min_le_right ..) n
  let A' := r.jet a
  have cast : Casting A.dom x D.spots D.exterior :=
    ⟨stage.spots_subset, stage.dense, stage.center, stage.exterior_subset, stage.collar⟩
  obtain ⟨_, p, k, trap, center⟩ := (j.kit ep.le (min_le_right ..)).showing
    tv sub cast isOpen_interior (interior_subset.trans ca) inside
    (crop.money.pad (0 : FB.system C A')) (le_max_right ..) ep
    (fun z hz => pad_left (bd z hz) A') (fun z hz => by
      rw [point_head, show E.point (color z) = u z from eq _ (bd z hz)])
  refine ⟨A', _, p, fun z _ => k z, fun z hz => (trap z hz).trans e2, center.trans ?_⟩
  rw [cash]
  linarith only [avg _ scene.hx, e2]

end Shelf

theorem LoomAPI.proved [Rack.NatTransferWorks.{0,0}] [SoundstageAPI] : LoomAPI where
  filmed r v := Theater.Rich.filmed (Shelf.rich r v)
  exists_projection a _ h k r good := ⟨_, r.projects good a h k⟩
  plays tv w := w.plays tv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
