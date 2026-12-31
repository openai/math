module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Slot
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Restrictions, transitions and radices -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n
variable {i j : Ix}

variable (c d : Chart (T.K n))

/-- Map of slots across widths, offsets and pieces. Laws for Move only. -/
def shuttle (i : Ix) : Mor (y.slot c) (y.slot d) :=
  y.feed c (fun e =>
    y.arm c.p d.p (c.B o) (d.B o) (i + diff c d e.p) ≫ₐ y.hub d e)

variable {c d}

lemma leg_arm (h : Move c d i) (e e' : End) :
    y.L.gen.map (y.leg c e ≫ₐ y.arm c.p d.p _ (d.B o) (i + diff c d e'.p)) =
      y.L.gen.map (y.arm c.p d.p (c.A o) _ (i + diff c d e.p + diff c d e'.p) ≫ₐ y.leg d e) := by
  have k : c.leg e.p + (i + diff c d e'.p) =
      i + diff c d e.p + diff c d e'.p + d.leg e.p := by unfold diff; abel
  rw [leg, leg, y.arm_comp le_rfl h.sub (c.ab o _) (h.bb o _),
    y.arm_comp h.sub le_rfl (h.aa o _ _) (d.ab o _),k]

lemma hub_shuttle (h : Move c d i) (e) :
    y.hub c e ≫ₐ y.shuttle c d i =
      y.arm c.p d.p (c.B o) (d.B o) (i + diff c d e.p) ≫ₐ y.hub d e := by
  apply y.hub_feed c _ _ e
  rw [← Mor.seq_assoc,← Mor.seq_assoc _ _ (y.hub d .R),AF.map_seq,
    AF.map_seq _ _ (y.hub d .R), y.leg_arm h,y.leg_arm h]
  rw [AF.map_seq, AF.map_seq _ _ (y.leg d .L), Mor.seq_assoc, Mor.seq_assoc,
    ← AF.map_seq _ (y.leg d .R), ← AF.map_seq _ (y.leg d .L),
    y.leg_hub d, add_right_comm i]

lemma shuttle_id (c : Chart K) :
    y.L.gen.map (y.shuttle c c 0) = aid _ := by
  rw [← AF.map_aid]
  apply y.ext_slot
  rw [y.hub_shuttle (Move.id c), Mor.seq_aid, diff, sub_self,add_zero, AF.map_seq,
    y.arm_id,Mor.aid_seq]

lemma shuttle_comp {e : Chart K} (h : Move c d i) (g : Move d e j) :
    y.L.gen.map (y.shuttle c d i ≫ₐ y.shuttle d e j) = y.L.gen.map (y.shuttle c e (i+j)) := by
  apply y.ext_slot
  rw [← Mor.seq_assoc,y.hub_shuttle h, Mor.seq_assoc,y.hub_shuttle g,← Mor.seq_assoc,
      y.hub_shuttle (h.comp g),AF.map_seq,
      y.arm_comp h.sub g.sub (h.bb o _) (g.bb o _), diff_path,AF.map_seq]

lemma shuttle_mono (h : Move c d i) :
    (y.L.gen.map (y.shuttle c d i)).Monic := by
  apply AR.mono_of_pair (y.hub_iso c .L).epic
  rw [← AF.map_seq,y.hub_shuttle h,AF.map_seq]
  exact (y.arm_mono h.sub (h.bb o _) (c.bfit o).le
    ((Profile.mass_le_mass h.sub).trans (d.bfit o).le)).seq (y.hub_iso d .L).monic

lemma shuttle_win (h : Move c d i) (v : FinPlace K) {a b : ℝ}
    (hz : i v.p = 0) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.shuttle c d i)).Monic := by
  obtain ⟨e,he⟩ := End.off v.p
  apply AR.mono_of_pair (y.hub_away c v e he hab).epic
  rw [← AF.map_seq,y.hub_shuttle h,AF.map_seq]
  exact (y.arm_win v h.sub (h.bb o _) (c.bfit o).le
    ((Profile.mass_le_mass h.sub).trans (d.bfit o).le)
    (by rw [Finsupp.add_apply,hz,diff_off he, add_zero]) hab).seq
      (y.hub_away d v e he hab).monic

lemma span_slot (he : c.p = d.p) :
    y.L.spanLen (y.slot c) = y.L.spanLen (y.slot d) := by
  rw [y.slot_size,y.slot_size,he]

lemma shuttle_iso (h : Move c d i) (he : c.p = d.p) :
    (y.L.gen.map (y.shuttle c d i)).IsIso :=
  AR.iso_span_monic (y.span_slot he) (y.shuttle_mono h)

lemma shuttle_win_iso (h : Move c d i) (he : c.p = d.p) (v : FinPlace K) {a b : ℝ}
    (hz : i v.p = 0) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.shuttle c d i)).IsIso :=
  AR.iso_span_monic (y.L.span_eq_win (y.span_slot he) v a b) (y.shuttle_win h v hz hab)

lemma transition (h : Move c d 0) (he : c.p = d.p) (hw : c.w = d.w) :
    y.L.Snug (y.shuttle c d 0) :=
  y.L.snug_of_iso (y.shuttle_iso h he) (neg_injective (by rw [y.slot_price,y.slot_price,he,hw]))

open Filter

lemma inclusion (h : Move c d 0) (hw : c.w = d.w) (ha : c.a = d.a) :
    y.L.Snug (y.shuttle c d 0) := by
  obtain ⟨b,bc,bd,hb⟩ := ((y.left_belt c).and ((y.left_belt d).and
    (eventually_ge_atTop (0 : ℝ)))).exists
  apply bc.transport bd (congrArg _ (y.hub_shuttle h .L).symm)
  · have e : diff c d End.L.p = 0 := by rw [diff,Chart.leg,Chart.leg,ha,sub_self]
    unfold TB
    rw [e,add_zero,show c.B o = d.B o by unfold Chart.B; rw [hw,ha]]
    exact y.arm_res h.sub _
  · exact fun v _ => y.shuttle_win h v rfl hb

/-- Also saturated across offsets. -/
lemma shuttle_snug (h : Move c d 0) (hw : c.w = d.w) :
    y.L.Snug (y.shuttle c d 0) := by
  let e : Chart K := ⟨d.p,d.w,c.a,c.nn,d.fits.trans_le (by gcongr; exact h.decrease)⟩
  have h₀ : Move c e 0 := ⟨h.toRise,h.sub,le_rfl⟩
  have h₁ : Move e d 0 := ⟨.zero le_rfl,le_rfl,h.decrease⟩
  refine ((y.inclusion h₀ hw rfl).seq (y.transition h₁ rfl rfl)).congr ?_
  rw [y.shuttle_comp h₀ h₁,add_zero]

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
