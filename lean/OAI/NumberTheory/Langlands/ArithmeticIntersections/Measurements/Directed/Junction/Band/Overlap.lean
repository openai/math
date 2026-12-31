module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SlopesBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Slope-window overlap calculus

Two half-open slope windows [a,b) and [c,d), c ≤ a ≤ d ≤ b. The
induced morphism has image the high truncation at a of the second
window. Both the epimorphism onto the image and the inclusion are
strict for all truncations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Arith

namespace Band

variable {R : Arith} [Truncates R] {a b c d : ℝ}

theorem pull_low_head (X : R.C) (h : a ≤ d) :
    (R.trunc d X).proj.pull (R.trunc a (R.trunc d X).quot) = R.trunc a X := by
  let U := R.trunc d X
  have hh : SlopeGE a U.proj.ker.obj := by
    rw [Sb.ker_proj]
    exact (R.trunc_ge d X).anti h
  simpa only [Mor.ker_seq, Sb.ker_proj] using
    ((R.isTrunc a U.quot).preimage U.proj_epic hh).eq_trunc

theorem push_low (X : R.C) (d t) :
    (R.trunc d X).proj.push (R.trunc t X) = R.trunc t (R.trunc d X).quot := by
  rcases le_total t d with h|h
  · conv_lhs => rhs; rw [← pull_low_head X h]
    rw [(R.trunc d X).proj_epic.push_pull]
  · have h' := (R.trunc_eq_bot_iff ..).mpr ((R.trunc_lt d X).mono h)
    exact le_antisymm (Mor.sends_iff_push.mp (R.sends_trunc _ t)) (by rw [h']; exact bot_le)

theorem push_high_head (X : R.C) (h : a ≤ b) :
    (R.trunc a X).incl.push (R.trunc b (R.trunc a X).obj) = R.trunc b X := by
  refine le_antisymm (Mor.sends_iff_push.mp (R.sends_trunc _ b)) ?_
  let f := Sb.ofLE (R.trunc_antitone X h)
  have he : (R.trunc a X).incl.push f.range = R.trunc b X := by
    rw [← Mor.range_seq, Sb.ofLE_incl, Sb.range_incl]
  exact he.symm.le.trans ((R.trunc a X).incl.push_mono (R.range_le_trunc f (R.trunc_ge b X)))

theorem pull_high (X : R.C) (a t) :
    (R.trunc a X).incl.pull (R.trunc t X) = R.trunc t (R.trunc a X).obj := by
  rcases le_total a t with h|h
  · conv_lhs => rhs; rw [← push_high_head X h]
    rw [(R.trunc a X).incl_monic.pull_push]
  · have h' := (R.trunc_eq_top_iff ..).mpr ((R.trunc_ge a X).anti h)
    exact le_antisymm (by rw [h']; exact le_top) (Mor.sends_iff_pull.mp (R.sends_trunc _ t))

omit [Truncates R] in
abbrev head (X : R.C) (a : ℝ) := (R.trunc a X).obj
omit [Truncates R] in
abbrev span (X : R.C) (a b : ℝ) := R.trunc b (head X a)
omit [Truncates R] in
abbrev zone (X : R.C) (a b : ℝ) := (span X a b).quot

theorem zone_high (X : R.C) (a b) : SlopeGE a (zone X a b) :=
  (R.trunc_ge a X).epi (span X a b).proj_epic

theorem zone_low (X : R.C) (a b) : SlopeLT b (zone X a b) :=
  R.trunc_lt b _

theorem rank_zone (X : R.C) (h : a ≤ b) :
    R.rk (zone X a b) = R.rk (head X a) - R.rk (head X b) := by
  have hr := R.rk_exact (span X a b).short
  have e : R.rk (span X a b).obj = R.rk (head X b) := by
    refine R.rk_iso (((span X a b).incl_monic.seq (R.trunc a X).incl_monic).iso
      (R.trunc b X).incl_monic ?_)
    rw [Mor.range_seq, Sb.range_incl, Sb.range_incl]
    exact push_high_head X h
  rw [e] at hr
  exact (eq_sub_iff_add_eq').mpr hr.symm

theorem rank_overlap (X : R.C) (ca : c ≤ a) (ad : a ≤ d) :
    R.rk (head (zone X c d) a) = R.rk (zone X a d) := by
  let Z := zone X c d
  have hr := R.rk_exact (R.trunc a Z).short
  have e : R.rk (R.trunc a Z).quot = R.rk (zone X c a) := by
    refine R.rk_iso (((span X c d).proj_epic.seq (R.trunc a Z).proj_epic).iso
      (span X c a).proj_epic ?_)
    rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj]
    exact pull_low_head _ ad
  change R.rk (zone X c d) = R.rk (head Z a) + _ at hr
  rw [e, rank_zone X ca, rank_zone X (ca.trans ad)] at hr
  rw [rank_zone X ad]
  linarith

theorem overlap (X : R.C) (ca : c ≤ a) (db : d ≤ b) :
    let J := R.trunc a (zone X c d)
    ∃ (h : Mor (head X a) (head X c)) (p : Mor (zone X a b) J.obj),
      h ≫ₐ (R.trunc c X).incl = (R.trunc a X).incl ∧
      h ≫ₐ (span X c d).proj = (span X a b).proj ≫ₐ p ≫ₐ J.incl ∧
      p.Epic ∧ ∀ t, p.push (R.trunc t (zone X a b)) = R.trunc t J.obj := by
  intro J
  let h := Sb.ofLE (R.trunc_antitone X ca)
  have hk := Sb.ofLE_incl (R.trunc_antitone X ca)
  let f := h ≫ₐ (span X c d).proj
  have he : span X a b ≤ f.ker :=
    Mor.le_ker_iff.mpr ((R.trunc_ge b _).orth ((zone_low X c d).mono db) _)
  let g := (span X a b).desc f he
  have ge := (span X a b).proj_desc f he
  let p := J.lift g (R.range_le_trunc g (zone_high X a b))
  have e : (span X a b).proj ≫ₐ p ≫ₐ J.incl = f := by rw [Sb.lift_incl, ge]
  have push_head (t : ℝ) (at' : a ≤ t) :
      h.push (R.trunc t (head X a)) = R.trunc t (head X c) := by
    apply (R.trunc c X).incl_monic.push_injective
    rw [← Mor.seq_push, hk, push_high_head X at', push_high_head X (ca.trans at')]
  have push (t : ℝ) (at' : a ≤ t) :
      p.push (R.trunc t (zone X a b)) = R.trunc t J.obj := by
    apply J.incl_monic.push_injective
    rw [← push_low (head X a) b t, ← Mor.seq_push p, ← Mor.seq_push, e,
      push_high_head _ at']
    unfold f
    rw [Mor.seq_push, push_head t at', push_low]
  have top (t : ℝ) (ta : t ≤ a) :
      p.push (R.trunc t (zone X a b)) = R.trunc t J.obj ↔ p.Epic := by
    rw [(R.trunc_eq_top_iff ..).mpr ((zone_high X a b).anti ta),
      (R.trunc_eq_top_iff ..).mpr ((R.trunc_ge a _).anti ta)]
    rw [Mor.push_top, Mor.epic_iff_range]
  have ep := (top a le_rfl).mp (push a le_rfl)
  refine ⟨h, p, hk, e.symm, ep, fun t => ?_⟩
  rcases le_total a t with h|h
  · exact push t h
  · exact (top t h).mpr ep

def Gap (F G : AF R.C R.C) (s : ℝ) : Prop :=
  ∀ (a : ℝ) {A B : R.C}, IsBundle A → SlopeGE a A → SlopeLT (a-s) B →
    ∀ f : Mor (F A) (G B), f = 0

omit [Truncates R] in
theorem bundle_head (X : R.C) [IsBundle X] (a) : IsBundle (head X a) :=
  IsBundle.of_monic (R.trunc a X).incl_monic

theorem desc {F G : AF R.C R.C} {s : ℝ} (hf : F.Exact) (hg : G.Exact)
    (h : Gap F G s) {X Y : R.C} [IsBundle X] (a b : ℝ) (f : Mor (F X) (G Y)) :
    ∃ (g : Mor (F (zone X a b)) (G (zone Y (a-s) (b-s))))
      (i : Mor (F (head X a)) (G (head Y (a-s)))),
      i ≫ₐ G.map (R.trunc (a-s) Y).incl = F.map (R.trunc a X).incl ≫ₐ f ∧
      i ≫ₐ G.map (span Y (a-s) (b-s)).proj = F.map (span X a b).proj ≫ₐ g := by
  have := bundle_head X a
  have e := hg (R.trunc (a-s) Y).short
  have he := e.exact.lift_seq e.monic (F.map (R.trunc a X).incl ≫ₐ f)
    (h a (bundle_head X a) (R.trunc_ge a X) (R.trunc_lt _ Y) _)
  generalize e.exact.lift _ _ _ = i at he
  have q := hf (span X a b).short
  exact ⟨_, i, he, (q.exact.seq_desc q.epic _
    (h b (bundle_head (head X a) b) (R.trunc_ge ..) (zone_low Y ..) _)).symm⟩

end Band

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
