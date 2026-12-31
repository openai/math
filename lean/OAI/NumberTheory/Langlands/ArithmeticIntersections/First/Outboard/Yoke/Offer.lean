module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Shuttle

/-! # Evaluation on chart slots -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n
variable {U W : o.Width} {i : Ix}

/-- Evaluation, used when width matches. -/
def ev (c : Chart K) (W : o.Width) : Mor (y.slot c) (y.carrier W) :=
  y.feed c (fun e => y.inc c.p _ ≫ₐ y.rod _ W (c.leg e.p))

variable {c d : Chart (T.K n)}

lemma hub_ev (h : W.w = c.w) (e) :
    y.hub c e ≫ₐ y.ev c W = y.inc c.p _ ≫ₐ y.rod _ W (c.leg e.p) := by
  apply y.hub_feed c _ _ e
  congr 1
  rw [leg,leg,← Mor.seq_assoc,← Mor.seq_assoc _ _ (y.rod _ _ (c.leg End.R.p)),
    y.arm_inc le_rfl (c.ab o _), y.arm_inc le_rfl (c.ab o _), Mor.seq_assoc, Mor.seq_assoc,
    y.rod_comp (c.ab o _) (c.base o h _), y.rod_comp (c.ab o _) (c.base o h _), add_comm]

lemma generic (h : W.w = c.w) :
    (y.L.gen.map (y.ev c W)).range = y.cut c.p W := by
  rw [← (y.hub_iso c .L).epic.range_seq, ← AF.map_seq,y.hub_ev h]
  exact y.reach_gen _ (c.base o h _)

lemma local_image (h : W.w = c.w) (v : FinPlace K) {a b : ℝ} (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.ev c W)).range = y.image c.p W v a b := by
  obtain ⟨e,he⟩ := End.off v.p
  rw [← (y.hub_away c v e he hab).epic.range_seq, ← AF.map_seq,y.hub_ev h]
  exact y.reach_win v (c.base o h _) (c.bfit o).le (Finsupp.single_eq_of_ne he) hab

lemma ev_comm (m : Move c d i) (hu : U.w = c.w) (hw : W.w = d.w) :
    y.L.gen.map (y.ev c U ≫ₐ y.rod U W i) =
      y.L.gen.map (y.shuttle c d i ≫ₐ y.ev d W) := by
  apply y.ext_slot
  congr 1
  rw [← Mor.seq_assoc, y.hub_ev hu, ← Mor.seq_assoc _ _ (y.ev d W), y.hub_shuttle m,
    Mor.seq_assoc _ _ (y.ev d W), y.hub_ev hw,
    ← Mor.seq_assoc _ _ (y.rod _ _ (d.leg End.L.p)), y.arm_inc m.sub (m.bb o _),
    Mor.seq_assoc,Mor.seq_assoc,y.rod_comp (m.bb o _) (d.base o hw _),
    y.rod_comp (c.base o hu _) (by rw [hu,hw]; exact m.toRise), diff_leg]

lemma ev_mono (h : W.w = c.w) (hf : c.p.f.mass ≤ W.w) :
    (y.L.gen.map (y.ev c W)).Monic := by
  apply (len_faithful _).monic_iff.mpr
  change rk (y.L.gen.map _).range = y.L.spanLen _
  rw [y.generic h,y.slot_size]
  exact y.rank hf

lemma ev_snug (h : W.w = c.w) (hf : c.p.f.mass < W.w) :
    y.L.Snug (y.ev c W) := by
  have m := y.ev_mono h hf.le
  refine ⟨(y.L.strict_iff_of_monic m).mpr ?_,m⟩
  rw [y.generic h,← y.wick_range,(y.wick _ _).snug.range,EReal.coe_eq_coe_iff]
  exact neg_injective (by rw [y.tail_price hf,y.slot_price,h])

lemma ev_win (h : W.w = c.w) (hf : c.p.f.mass ≤ W.w) (v : FinPlace K)
    {a b : ℝ} (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.ev c W)).Monic := by
  apply (len_faithful _).monic_iff.mpr
  change rk (((y.L.winAt v a b).map _).range) = _
  rw [y.local_image h v hab, ← y.image_range v hf hab]
  exact ((len _).rk_monic ((y.wick _ _).snug.win ..)).trans
    (y.L.span_eq_win ((y.tail_size hf).trans (y.slot_size c).symm) ..)

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
