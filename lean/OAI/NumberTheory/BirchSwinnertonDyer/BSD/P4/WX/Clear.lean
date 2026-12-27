module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWireValid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Broad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local

/-!
# Bare-wire validity criterion

An uncut box (valid word) gives a stable wire if at the threshold extremes:
* wide;
* negative-side bound at root (non-strict; with margins).

Wide propagates to all caps of sufficiently high degree (similarly
negative); band concentration from the same bill plus free root moves.
Test once: preserved on steps, including footprint enlargements.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut ZeroObject

namespace BSD.P4.WX


open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open Log (Budget)

variable {C : Context} {W V : WX C} {w : W.α → Wrd W.I}

namespace Step
variable (s : W.Step V)

lemma tm_width (d i) :
    (s.tm d).twist.width (s.e i) = s.ctrl (d.twist.width i) :=
  (Twist.width_inflate V.ref s.e (d.twist.reindex s.r s.linLe.lin) i).trans
    (Twist.width_reindex ..)

lemma tm_leg (d) :
    (s.tm d).leg = Function.extend s.e (d.reindex s.r s.linLe).leg 0 :=
  rfl

lemma margins_tm (hw : W.Valid w) (d i) :
    V.margins (s.valid hw) (s.tm d).leg (s.e i) = s.ctrl (W.margins hw d.leg i) := by
  ext j
  simp only [margins, tm_leg, ctrl_apply, Leg.sliceMargin_apply, word,
    WW.margin_reaxis _ _ _ s.e.injective,s.e.injective.extend_apply]
  rfl

lemma margins_out (hw : W.Valid w) (d) (j) (h : j ∉ Set.range s.e) :
    V.margins (s.valid hw) (s.tm d).leg j = 0 := by
  have z t : j ∉ (s.word w t).axes := by
    rw [word,WW.axes_reaxis]
    exact fun k => h (Set.image_subset_range _ _ k)
  ext t
  simp [margins, tm_leg, Function.extend_apply' _ _ _ h,
    WW.margin_of_notMem _ _ _ (z t)]

lemma tm_wide (hw : W.Valid w) {d : W.T}
    (h : d.twist.WideWith (W.margins hw d.leg)) :
    (s.tm d).twist.WideWith (V.margins (s.valid hw) (s.tm d).leg) := by
  refine (Twist.wideWith_inflate_iff V.ref s.e (d.twist.reindex s.r s.linLe.lin) _).mpr ⟨?_,?_⟩
  · simpa only [Function.comp_def, margins_tm _ hw] using! h.reindex s.r s.linLe.lin
  · intro j hj
    rw [margins_out _ hw _ _ hj]
    intro k
    change 0 ≤ C.R.ref.width
    simpa [Realization.ref] using C.R.b_pos.le

end Step

namespace WireBox

/-- Uncut threshold test. -/
structure Clear (x : W.WireBox) : Prop where
  word : W.Valid x.base.w
  ps : x.base.ps = []
  top : ∃ hi, hi.deg = x.ceil ∧
    (x.boxE hi).d.twist.WideWith (W.margins word (x.boxE hi).d.leg)
  bot : ∃ lo, lo.deg = x.floor ∧
    W.margins word (x.boxE lo).d.leg x.root ≤ -(x.boxE lo).d.twist.width x.root

lemma step_d (s : W.Step V) (x : W.WireBox) (a) :
    ((s.wireBox x).boxE (s.ctrl a)).d = s.tm (x.boxE a).d :=
  (s.match_wireBox x).boxE a |>.d.symm

lemma Clear.step {x : W.WireBox} (h : x.Clear) (s : W.Step V) :
    (s.wireBox x).Clear := by
  refine ⟨s.valid h.word,?_,?_,?_⟩
  · change x.base.ps.map _ = _
    rw [h.ps,List.map_nil]
  · obtain ⟨hi,d,w⟩ := h.top
    refine ⟨_, (s.ctrl_deg hi).symm.trans (congrArg s.ctrl d), ?_⟩
    rw [step_d]
    exact s.tm_wide h.word w
  · obtain ⟨lo,d,m⟩ := h.bot
    refine ⟨_, (s.ctrl_deg lo).symm.trans (congrArg s.ctrl d), ?_⟩
    rw [step_d]
    erw [s.margins_tm h.word, s.tm_width, ← map_neg]
    exact s.ctrl_mono m

variable (x : W.WireBox)

lemma leg_cap (a) : (x.boxE a).d.leg = x.base.d.leg := add_zero _

lemma seam_cap (a) : (x.boxE a).d.twist.seam = x.base.d.twist.seam := add_zero _

lemma width_cap (a) (i) :
    (x.boxE a).d.twist.width i = x.base.d.twist.width i + if i = x.root then a.deg else 0 := by
  change (x.base.d.twist + Twist.unary x.root a.uniform).width i = _
  rw [Twist.width_add, Pi.add_apply, Twist.width_unary, Ctrl.mass_uniform]

namespace Clear
variable {x} (h : x.Clear)
include h

lemma fees (a : W.Cap) (δ : W.I → W.Depth) (hl : ∀ i ≠ x.root, 0 ≤ δ i)
    (hr : x.ceil ≤ a.deg + δ x.root) :
    (x.boxE a).d.twist.seam.Fits Set.univ
      ((x.boxE a).d.twist.width + δ - W.margins h.word (x.boxE a).d.leg) := by
  obtain ⟨hi,d,w⟩ := h.top
  unfold Twist.WideWith Twist.BigOn at w
  rw [leg_cap, seam_cap] at w ⊢
  apply w.mono
  intro i _
  simp only [Pi.sub_apply, Pi.add_apply, width_cap, d, add_assoc]
  apply sub_le_sub_right
  apply add_le_add_right
  split
  · subst i; exact hr
  · simpa using hl i (by assumption)

lemma wide {a : W.Cap} (ha : x.High a) :
    (x.boxE a).d.twist.WideWith (W.margins h.word (x.boxE a).d.leg) := by
  simpa [Twist.WideWith,Twist.BigOn] using h.fees a 0 (fun _ _ => le_rfl) (by simpa using ha)

lemma small {a : W.Cap} (ha : x.Low a) :
    (-(x.boxE a).d.twist).BigOn {x.root} (W.margins h.word (x.boxE a).d.leg) := by
  obtain ⟨lo,d,m⟩ := h.bot
  rw [leg_cap] at m ⊢
  rw [width_cap,ite_eq_left rfl,d] at m
  rw [Twist.bigOn_singleton,Twist.width_neg,Pi.neg_apply,width_cap,ite_eq_left rfl]
  exact m.trans (neg_le_neg (add_le_add_right ha _))

open QSlot

lemma blank : x.base.Blank := by
  refine ⟨h.word, ?_⟩
  rw [h.ps]
  exact regular_nil _

lemma slot :
    x.base.slot = W.XG (.clear _) x.base.w := by
  unfold Tray.slot Tray.slotG
  rw [h.ps]
  rfl

lemma high (a : W.Cap) (ha : x.High a) :
    Concentrated x.base.slot (x.boxE a).d := by
  rw [h.slot]
  exact W.broad_conc _ h.word (h.wide ha)

lemma low (a : W.Cap) (ha : x.Low a) :
    IsZero (x.boxE a).sec := by
  change IsZero ((Γ x.base.slot).obj _)
  rw [h.slot]
  have k := (W.flex_ord (.clear _) h.word).lower (h.small ha)
  exact Γ_zero_of_ge k (by simp)

lemma band (v : W.Plc) (a : W.Cap) (t) :
    (x.boxR v a t).Sound := by
  let g := Glass.clear C.R
  let z := v.single (max t 0)
  let p : Cut W.P :=
    ⟨z.uniform, by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; simp [z]⟩
  have hr := regular_singleton.mpr (W.reg_pin g h.word x.root p)
  have r : (x.boxR v a t).ps = [LegTwist.pinCut x.root p] := by
    change _ :: x.base.ps = _
    rw [h.ps]
    rfl
  refine ⟨⟨h.word,?_⟩,?_⟩
  · rw [r]; exact hr
  · change Concentrated (QSlot (W.XG g x.base.w) (x.boxR v a t).ps) (x.boxE a).d
    rw [r]
    let k := x.ceil - min a.deg (a-z).deg
    have q := W.flex_ord g h.word
    apply q.concentrated_move hr (q.allows.free (.pin p) k)
    have b : (x.boxE a).d - ((LegTwist.pinCut x.root p : Cut W.T) : W.T) = (x.boxE (a-z)).d := by
      change (x.boxE a).d - x.pole z = _
      rw [boxE_d,boxE_d,map_sub,add_sub_assoc]
    simp only [Corners.cons, Corners.nil, b]
    constructor
    · apply h.fees
      · intro i hi; simp [hi]
      · rw [unitVec_same]
        exact sub_le_iff_le_add'.mp (sub_le_sub_left inf_le_left _)
    · apply h.fees
      · intro i hi; simp [hi]
      · rw [unitVec_same]
        exact sub_le_iff_le_add'.mp (sub_le_sub_left inf_le_right _)

lemma valid : x.Valid := ⟨h.blank,h.high,h.low,fun v _ _ => h.band v _ _⟩

lemma stable : x.Stable := fun s => (h.step s).valid

end Clear
end WireBox
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
