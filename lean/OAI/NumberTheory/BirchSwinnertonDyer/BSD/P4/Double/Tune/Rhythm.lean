module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Response.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GermTint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Margin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Fare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Base

/-!
# Geometry of the edge seed request

Choose v large on y and all sufficiently large r on x.
The four positive words have margin bounded by a
preliminary constant k. Widths ±v pay this margin
even after subtracting the seam.

Fix G guard on x when reading y-marker of duration 2v.
Fix K=v+G. We want such markers resolved even when G
comes in addition to another reading duration, so allow
that much more in seed durations when crossing widths on y.

`Stage` assembles a plot request with widths, durations
at scale. High (y width v) vs low (final y width v₀).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Short Log Response

structure Rhythm where
  edge : Chord
  v₀ : ℝ
  k : ℝ
  xcharge : ℝ
  ycharge : ℝ
  allowance : Allowance edge.E xcharge ycharge
  v : ℝ
  G : ℝ
  range : |v₀| ≤ v
  covers : k ≤ v
  xfee : xcharge + mass edge.E + k ≤ v
  yfee : ycharge + edge.m + k ≤ v
  guard : Guard (rev edge.E) (2*v) G
  G_nonneg : 0 ≤ G

namespace Rhythm

theorem choose (e : Chord) (v₀ k : ℝ) :
    ∃ P : Rhythm, P.edge = e ∧ P.v₀ = v₀ ∧ P.k = k := by
  obtain ⟨a,b,h⟩ : ∃ a b, Allowance e.E a b := ⟨_,_, e.E.allow_allowance 1⟩
  let X := a + mass e.E + k
  let Y := b + e.m + k
  let v := max (max |v₀| k) (max X Y)
  have hr : |v₀| ≤ v := le_sup_of_le_left le_sup_left
  have hv := (abs_nonneg v₀).trans hr
  have guard := Guard.of_cap (rev_nonneg.mpr e.nonneg)
    (fun z hz => le_of_abs_le (e.rev_time z hz)) (mul_nonneg zero_le_two hv) le_rfl
  exact ⟨⟨e,v₀,k,a,b,h,v,_,hr,le_sup_of_le_left le_sup_right,
    le_sup_of_le_right le_sup_left, le_sup_of_le_right le_sup_right,
    guard.mono le_sup_left, le_sup_right⟩,rfl,rfl,rfl⟩

variable (P : Rhythm)

def K := P.v + P.G

lemma v_nonneg : 0 ≤ P.v := (abs_nonneg _).trans P.range
lemma v_le_K : P.v ≤ P.K := le_add_of_nonneg_right P.G_nonneg
lemma K_nonneg : 0 ≤ P.K := P.v_nonneg.trans P.v_le_K

end Rhythm

variable {α : Type} {b : Budget α} {R : Realization} [R.World]

structure Stage (N : Model R) (b : Budget α) (W : α → AxBlock ℝ Ax) where
  t : Rhythm
  fee : 2 * N.cost plus ≤ t.k
  light : b.Light
  axes (i) : N.Allows (W i)
  c : Scale b.u
  main : CoverM.Stage N
  highEnough : t.K ≤ main.T

namespace Stage

variable {N : Model R} {W : α → AxBlock ℝ Ax} (P : Stage N b W)

abbrev r := P.main.T

lemma height : P.t.K ≤ P.r := P.highEnough

lemma vr : P.t.v ≤ P.r := P.t.v_le_K.trans P.height
lemma r_nonneg : 0 ≤ P.r := P.t.v_nonneg.trans P.vr
lemma kr : P.t.k ≤ P.r := P.t.covers.trans P.vr

abbrev S : Cut (OTb b Ax) := P.t.edge.cut P.c
abbrev panel := P.t.edge.panel (b := b) P.c
abbrev instrument := P.t.edge.edge N.catalog P.c P.axes

abbrev low : OTb b Ax := P.c.initial P.r P.t.v₀
abbrev high : OTb b Ax := P.c.initial P.r P.t.v

def short := P.c.span (P.r - P.t.K) (sub_nonneg.mpr P.height)
def highShort := P.c.span (P.r - P.t.v) (sub_nonneg.mpr P.vr)
def mid := P.c.span (P.r + P.t.K) (add_nonneg P.r_nonneg P.t.K_nonneg)
def long := P.c.span (3 * P.r) (mul_nonneg (by norm_num) P.r_nonneg)
def highLong := P.c.span (3 * P.r + P.t.G)
  (add_nonneg (mul_nonneg (by norm_num) P.r_nonneg) P.t.G_nonneg)

def jump := P.c.span (P.t.v - P.t.v₀) (sub_nonneg.mpr <| le_of_abs_le P.t.range)
def spy := P.c.span (2 * P.t.v) (mul_nonneg zero_le_two P.t.v_nonneg)
def gap := P.c.span P.t.G P.t.G_nonneg

lemma jump_le : P.jump ≤ P.spy :=
  P.c.span_le (by linarith [(abs_le.mp P.t.range).1])


lemma short_le : P.short ≤ P.mid :=
  P.c.span_le (by linarith [P.t.K_nonneg])

lemma highShort_le : P.highShort ≤ P.mid :=
  P.c.span_le (by linarith [P.t.K_nonneg,P.t.v_nonneg])

lemma short_add : P.short + P.gap = P.highShort :=
  P.c.span_add (by unfold Rhythm.K; ring)

lemma long_add : P.long + P.gap = P.highLong := P.c.span_add rfl

abbrev Seed :=
  (P.instrument.glass P.low).Seed P.short_le P.long
abbrev HighSeed :=
  (P.instrument.glass P.high).Seed P.highShort_le P.highLong


lemma jump_add : P.low + (iarch y P.jump).val = P.high := by
  simp only [low,high,jump,Scale.initial_eq,iarch,iheft_eq,Scale.coe_span,map_sub]
  abel

lemma rule {s : Span b.u} (hs : s ≤ P.spy) : FrameRule P.S (iarch y s) (iarch x P.gap) := by
  rw [iarch_eq,iarch_eq,S,Chord.cut,← seamCut_rev]
  apply Guides.rule ⟨y,x,y_ne_x⟩
  change Guides (rev _) _ _
  rw [P.c.rev_seam]
  exact (P.c.guides P.t.guard).le hs


def Timed (s : Span b.u) := ∃ a, ∃ h, s = P.c.span a h

lemma timed_short : P.Timed P.highShort := ⟨_,_,rfl⟩
lemma timed_mid : P.Timed P.mid := ⟨_,_,rfl⟩
lemma timed_long : P.Timed P.highLong := ⟨_,_,rfl⟩

abbrev marker (s) := P.panel.cons (iarch x s)

lemma guarded {s} (hs : P.Timed s) (i : Ax) :
    ∃ t, P.Timed t ∧ (P.marker s).Guard (archMark i t) := by
  rcases Response.axes i with rfl|rfl
  · exact ⟨s,hs,Panel.guard_mem (by simp [marker,iarch_eq])⟩
  · obtain ⟨d,h,rfl⟩ := hs
    obtain ⟨b,hb⟩ := P.t.edge.guards h
    refine ⟨P.c.span (b ⊔ 0) le_sup_right,⟨_,_,rfl⟩,?_⟩
    rw [← iarch_eq]
    exact swap_rule (P.t.edge.rule P.c (hb.mono le_sup_left) le_rfl le_rfl)


open scoped Cut

private abbrev frame (r : ℝ) : OTb b Ax := P.c.initial r P.t.v

private lemma seam_frame (r) : (P.frame r).seam = 0 := by simp [frame, Scale.initial_eq]

private lemma frame_wide {r} (hr : P.t.v ≤ r) (i) :
    P.c.times P.t.v ≤ (P.frame r).width i := by
  rcases Response.axes i with rfl|rfl
  · simpa [frame, Scale.initial_eq] using P.c.times.monotone' hr
  · simp [frame, Scale.initial_eq]

private def charge :=
  Fare.surcharge x y (P.c.times P.t.xcharge) (P.c.times P.t.ycharge)

private lemma budget (i) :
    P.charge i + P.S.val.width i + P.c.times P.t.k ≤ P.c.times P.t.v := by
  rcases Response.axes i with rfl|rfl
  · rw [charge,Fare.surcharge_left,S,P.t.edge.width_x,← map_add,← map_add]
    exact P.c.times.monotone' P.t.xfee
  · rw [charge,Fare.surcharge_right x_ne_y,S,P.t.edge.width_y,← map_add,← map_add]
    exact P.c.times.monotone' P.t.yfee

private lemma fit : P.S.val.seam.Fits Set.univ P.charge := by
  rw [S,Chord.coe_cut,Twist.seam_pair]
  exact Fare.pair (by
    convert scale_allowance P.t.allowance P.c.unit P.c.unit_nonneg using 1 <;>
      ext <;> simp [mul_comm]) x_ne_y


variable {m : Ax → Ctrl b.u ℝ} (hm : ∀ i, m i ≤ P.c.times P.t.k)
include hm

private lemma wide {r : ℝ} (hr : P.t.v ≤ r) :
    Corners [P.S] (P.frame r) (fun t => t.WideWith m) := by
  simp only [Corners.cons,Corners.nil,Twist.WideWith,Twist.BigOn,Twist.seam_sub,seam_frame,
    zero_sub,Twist.width_sub]
  refine ⟨SeamTuple.Fits.zero.mono (fun i _ =>
    sub_nonneg.mpr <| (hm i).trans ((P.c.times.monotone' P.t.covers).trans (P.frame_wide hr i))),
    P.fit.neg.mono (fun i _ => ?_)⟩
  rw [Pi.sub_apply,Pi.sub_apply,sub_right_comm,le_sub_iff_add_le,le_sub_iff_add_le]
  exact (add_le_add le_rfl (hm i)).trans ((P.budget i).trans (P.frame_wide hr i))

lemma wide_high :
    Corners [P.S] P.high (fun t => t.WideWith m) :=
  P.wide hm P.vr

lemma wide_short :
    Corners [P.S] (P.high - iarch x P.highShort) (fun t => t.WideWith m) := by
  suffices h : P.high - iarch x P.highShort = P.frame P.t.v by rw [h]; exact P.wide hm le_rfl
  simp only [high,frame,Scale.initial_eq,iarch,highShort,Scale.coe_span,iheft_eq,map_sub]
  abel

lemma narrow :
    Corners [P.S]
      (P.high - iarch x P.mid + iarch x P.gap - iarch y P.spy)
      (fun t => (-t).WideWith m) := by
  have eq : P.high - iarch x P.mid + iarch x P.gap - iarch y P.spy = -P.frame P.t.v := by
    simp only [high,frame,Scale.initial_eq,iarch,mid,gap,spy,Rhythm.K,two_mul,Scale.coe_span,
      iheft_eq,map_add]
    abel
  have h := P.wide hm le_rfl
  rw [eq]
  simp only [Corners.cons,Corners.nil,Twist.WideWith,Twist.BigOn, neg_neg, Twist.seam_neg,
    Twist.seam_sub,Twist.width_neg,Twist.width_sub,seam_frame,neg_zero,zero_sub] at *
  have hn := h.2.neg
  rw [neg_neg] at hn
  refine ⟨h.1,hn.mono (fun i _ => ?_)⟩
  simp only [Pi.sub_apply,Pi.neg_apply]
  apply sub_le_sub_right
  have w : 0 ≤ (P.S.val.width i : Ctrl b.u ℝ) := Twist.width_nonneg P.S.2 i
  simpa using (sub_le_self ((P.frame P.t.v).width i) w).trans (le_add_of_nonneg_left w)


omit hm

lemma panel_safe : P.panel.Safe := Panel.safe_one _

/-- Valid positive entry, at prelim margin. -/
structure Ready (w : α → Wrd Ax) : Prop where
  ok : N.Valid b W w
  margin (i) : ok.margin i ≤ P.c.times P.t.k

namespace Ready
variable {P} {w : α → Wrd Ax} (r : P.Ready w)

abbrev slot := P.panel_safe.slot N.catalog r.ok


private lemma kill {X : Room R W (.ord b Ax)} {p q} (hp : QSlot.Reg X p)
    (hq : QSlot.Reg X q) (g : QSlot.Killed (QSlot X [q]) p)
    (d) (hz : IsZero ((Γ X).obj (d + p.val - q))) :
    IsZero ((Γ X).obj d) := by
  have le : d ≤ d+p := le_add_of_nonneg_right p.2
  let f := (Γ X).map (homOfLE le)
  have : Mono f := hp.sections.mono_map _ le_rfl
  have := hq.mono_sections hz
  let z := f ≫ (Γmap (QSlot.π X [q])).app (d+p)
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← cancel_mono z,Category.id_comp,zero_comp,
    show z = _ from (Γmap (QSlot.π X [q])).naturality (homOfLE le)]
  change _ ≫ (sections Ax _).map ((QSlot X [q]).map (homOfLE le)) = 0
  rw [g.eq_zero _ le_rfl, Functor.map_zero, comp_zero]

include r

lemma vanishes :
    IsZero (QSlot.seat ((N.station b W).X w)
      (P.high - iarch x P.mid) P.panel.cuts) := by
  apply kill ((P.instrument.marked P.gap).safe.slot N.catalog r.ok).reg.head
    ((swap_safe (Panel.safe_rule (P.rule le_rfl))).slot N.catalog r.ok).reg.head
    ((swap_rule (P.rule le_rfl)).model N.catalog r.ok)
  exact r.slot.reg.Γ_zero
    (KSlot.lowerCorners fun _ h =>
      (N.frame r.ok).toInertia.lower (P.narrow r.margin _ h)) (by simp [panel,Chord.panel])


lemma hot {x} (h : Corners [P.S] x (fun t => t.WideWith r.ok.margin)) :
    (N.station b W).HotSeat w x P.panel :=
  ⟨r.slot,r.slot.reg.concentrated fun _ he => (N.frame r.ok).toInertia.inZero (h _ he)⟩

end Ready

variable (w : α → Wrd Ax)

abbrev wire := seat R W w P.high .nil
abbrev strip := seat R W w P.high P.panel
abbrev mark (s) := seat R W w P.high (P.marker s)

lemma enterStripe : Stripe (P.high - P.S.val) P.high .nil .nil P.panel :=
  QSlot.Stripe.cut (sub_add_cancel ..)
lemma readStripe (s) : Stripe (P.high - (iarch x s).val) P.high P.panel P.panel (P.marker s) :=
  QSlot.Stripe.cut (sub_add_cancel ..)

abbrev enter : P.wire w ⟶ P.strip w :=
  (P.enterStripe.snd R W).arrow w
abbrev read (s) : P.strip w ⟶ P.mark w s :=
  ((P.readStripe s).snd R W).arrow w


namespace Ready
variable {P w} (r : P.Ready w)

abbrev wireSlot := Panel.safe_nil.slot N.catalog r.ok
abbrev markSlot (s) := (P.instrument.marked s).safe.slot N.catalog r.ok

abbrev wireRig : Rig (saw ..) (P.wire w) := r.wireSlot.seatRig .nil P.high
abbrev stripRig : Rig (saw ..) (P.strip w) := r.slot.seatRig P.panel P.high
abbrev markRig (s) : Rig (saw ..) (P.mark w s) := (r.markSlot s).seatRig (P.marker s) P.high

lemma lse_enter : r.wireRig.LSE r.stripRig (P.enter w) := by
  refine (P.enterStripe.rig_split ⟨r.wireSlot,?_⟩ r.wireSlot r.slot).2
  have h := P.wide_high r.margin
  simp only [Corners.cons,Corners.nil] at h
  exact (N.frame r.ok).toInertia.inZero h.2

lemma lift_read (s) : r.stripRig.Lift (r.markRig s) (P.read w s) :=
  Step.lift _ ..

lemma lse_short : r.stripRig.LSE (r.markRig P.highShort) (P.read w P.highShort) :=
  ((P.readStripe _).rig_split (r.hot (P.wide_short r.margin)) r.slot (r.markSlot _)).2

lemma lsm_mid : r.stripRig.LSM (r.markRig P.mid) (P.read w P.mid) :=
  (P.readStripe _).lsm (r.hot (P.wide_high r.margin)) (r.markSlot _) r.vanishes

end Ready
end Stage
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
