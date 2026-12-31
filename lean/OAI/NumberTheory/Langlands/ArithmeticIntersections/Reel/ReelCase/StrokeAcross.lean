module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Across
public import OAI.NumberTheory.Langlands.ExtensionRowFun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSystem
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Transport Reel strokes across extension
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.ReelCase


open Arith BLine
open scoped Ac

variable {R S : Arith} {p : ℕ} [Fact p.Prime]
variable {v : R.Place} {w : S.Place} [LMS.CompletionTheory.{0}]

private theorem dist_bdl {A B : Row R.B}
    (i : A.Iso B) (x y : v.Lat A.bdl) :
    dist (Place.Lat.act (B := B.obj) i.toIsoA x) (Place.Lat.act (B := B.obj) i.toIsoA y) = dist x y := by
  have := v.system.dist_act i x.pt y.pt
  rw [Place.Lat.act_pt, Place.Lat.act_pt, Place.Lat.dist_pt, Place.Lat.dist_pt, i.dim_eq] at this
  have hpos := B.dim_pos
  exact (div_left_inj' (by positivity : √B.dim ≠ 0)).mp this

variable [LMS.RevalueAPI.{0}] [PaintAPI] [R.Complete] [S.Complete]

lemma Across.stroke {d : ReelCase p v} {g : ReelCase p w}
    {m : Map R S} {hm : m.place v = w}
    (k : Across hm d g) (hd : d.Valid) (hg : g.Valid)
    {r : Request p} {L : StudyOf p} {V : Region p} (h : r.Good L V) :
    ∃ i : (m.bundleR.row (d.row r (hd.rank_pos h))).Iso (g.row r (hg.rank_pos h)),
      ∀ z, BLine.pt z ∈ V →
      Place.Lat.act (A := _) i.toIsoA (m.lat hm (d.stroke r z)) = g.stroke r z := by
  obtain ⟨i, hi⟩ := k r.a r.block
  refine ⟨⟨S.isoObj i, .rfl⟩, fun z hz => ?_⟩

  apply dist_le_zero.mp; apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨δ,hδ,u⟩ := h.uniform _ (half_pos hε)
  have vz := h.info.valid hz
  obtain ⟨y,hy,hyz⟩ := h.info.dense vz _ hδ
  rw [h.info.symm] at hyz
  have c := h.info.toClean
  have ne := (u hd).paint vz (c.subset hy) hyz
  rw [(hd.paintFacts h).paint_eq hy] at ne
  have ne' := (u hg).paint vz (c.subset hy) hyz
  rw [(hg.paintFacts h).paint_eq hy] at ne'
  trans ε/2 + ε/2
  · refine (dist_triangle _ (g.dry r y) _).trans (add_le_add ?_ ((dist_comm ..).le.trans ne'.le))
    have eq : Place.Lat.act (A := (m.bundleR.row (d.row r (hd.rank_pos h))).obj) (B := (g.row r (hg.rank_pos h)).obj) (S.isoObj i) (m.lat hm (d.dry r y)) = g.dry r y :=
      hi _ _ (Request.good_frame c hy) (Request.cost_nonneg c) (Request.bound_frame c hy)
    erw [← eq, dist_bdl, Map.dist_lat]
    exact ne.le
  · exact (add_halves ε).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.ReelCase

