module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Survey
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Stage.Proof
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalProgram

open Analysis.AsymptoticField Set PressureLaw Ports PressureFeedback Slot Relay
open scoped FastCol FastVJet Quick Matrix Matrix.Norms.Elementwise

section
variable [Scale] [Params]

/-! ## Surveying a response -/

/-- Result of taking a cap challenge. -/
def Receipt (s : Stage) (p : Post) (u : Root) (d extra : ℝ) (want : Prop) : Prop :=
  s.desk.Le u.v (cost 813 * d ⊔ extra) ∧
  Exterior s.desk s.Y p (cost 813 * d ⊔ extra) ∧ want

/-- Physical readback to a particular cleared response. Desks and the pressure
machine use different labels for the same image; Exit identifies the
emission in terms of momentum in pressure labels (`Photo`). -/
structure View (d : Stage) (p : Post) (u : Root) : Prop where
  ok : d.OK
  clears : ∀ x ∈ d.b.slab d.all, Space x.1 (d.g.Y x)
  note : Notice d.desk p d.Y u.m u.v
  photo : ∀ {t}, t ∈ d.all → d.Photo u t

variable {p : Post} {u : Root}

namespace View

variable {d : Stage} (s : View d p u) {t : 𝓡}
include s

theorem clear (ht : t ∈ d.all) : Clear d.v d.g t :=
  ⟨s.ok.venue, s.ok.vie.shot (s.ok.span ht), fun x hx => s.clears (t, x) ⟨ht, hx⟩⟩

theorem image (ht : t ∈ d.all) : region d.desk d.Y t = (d.g.shot t).Y '' d.Ω :=
  (s.photo ht).image

theorem isOpen (ht : t ∈ d.all) : IsOpen (region d.desk d.Y t) := by
  rw [s.image ht]
  exact ((s.clear ht).shot.toIsChange s.ok.board.openΩ).opImage.isOpen

theorem memRegion {x} (hx : x ∈ d.b.slab d.all) :
    d.g.Y x ∈ region d.desk d.Y x.1 := by
  rw [s.image hx.1]
  exact ⟨x.2, hx.2, rfl⟩

theorem source (ht : t ∈ d.all) :
    Source d.Ω (slice (d.pull u.m) t) :=
  let a := s.photo ht
  ⟨a.reg, _, s.ok.venue.outer, s.ok.venue.workspace, a.inside⟩

/-- Recover exterior and velocity bounds. -/
theorem coarse {A : ℝ} (hA : 0 ≤ A)
    (hm : d.desk.Le u.m A) (hi : ∀ x ∈ d.b.slab d.all, ‖d.incident p x‖ ≤ A) :
    d.desk.Le u.v A ∧ Exterior d.desk d.Y p A := by
  have bound t (ht : t ∈ d.all) :=
    (s.photo ht).bound A hA (fun x hx => hm _ ⟨ht, hx⟩)
  constructor
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [s.note.velocity t ht _ hx]
    apply (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (bound t ht _))
    obtain ⟨z, hz, e⟩ := (s.image ht).subset ⟨x, hx, rfl⟩
    dsimp at e ⊢
    rw [← e]
    exact hi (t, z) ⟨ht, hz⟩
  intro t ht y hy
  rw [← s.note.exterior _ ht _ hy]
  exact bound t ht y

variable [HarmFrame]
variable [FarApart]

theorem read_eq (ht : t ∈ d.all)
    {a : Side} (ha : a.Allowed t) :
    a.read t (slice p.out t) =
      a.read t ((d.g.shot t).output d.Ω (slice (d.pull u.m) t)) := by
  rw [← (s.photo ht).emit]
  exact Side.read_eq ha fun y hy =>
    (s.note.exterior _ ht _ (fun he => hy ((s.clear ht).image ((s.image ht).subset he)))).symm

open Repinning

variable [HarmColShift] [NearlyInternal.ColKernelTheory]

/-- Coarse outward bound from a coarse momentum bound, even at early times. -/
theorem outward_le (ht : t ∈ d.all) {A : ℝ} (hA : 0 ≤ A)
    (hm : ∀ x ∈ d.desk.W, ‖u.m (t, x)‖ ≤ A) : ‖outward p t‖ ≤ A := by
  change ‖Side.outward.read t (slice p.out t)‖ ≤ _
  rw [s.read_eq ht (by intro h; cases h), Side.read]
  beta_reduce
  rw [send_eq]
  refine (sendScale.le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_sendScale).trans ?_)
  have ho := s.ok.board.openΩ
  have h := (s.clear ht).shot
  have a := s.source ht
  have r := NearlyInternal.cLeray_op.reg (h.regular_push ho a) (h.bounded_push ho a)
  refine VJet.Reader.shell.norm_apply_le _ (r.ni.after ((NearlyInternalOn.const radius).smul .id))
    (fun x _ => ?_)
  rw [Function.comp_apply, ← (s.photo ht).emit]
  exact (s.photo ht).bound A hA hm _

end View

open Office Clock

variable [Clock] [Office] [Floor] [Helm] [Permission]

theorem front_ok : front.OK := Permission.whole.toOK

theorem front_end : front.desk.stop = finish := Permission.whole.end_eq
theorem front_tail : front.low.b = tailI := front_ok.leave

theorem span_front : span ⊆ front.all :=
  Icc_subset_Icc (front_ok.launch.le.trans
    (front_ok.wake.le.trans start_wide.1)) front_end.ge

theorem low_span : front.low.span ⊆ front.all :=
  Icc_subset_Icc front_ok.launch.le front_ok.curtain

theorem side_end : side.desk.stop = side.low.b :=
  front_tail.symm

variable {h j β : Line} {d m e extra : ℝ}

def Clean.request (c : Clean parcel h j β d m) (a : Side) {t} (ht : t ∈ a.span)
    (k : Jet) (hk : ‖k‖ ≤ 1) : Request :=
  ⟨h, j, β, d, m, a, t, k, c, ht, hk⟩

/-! ## Inputs to Exit -/

section
variable (S : View front p u)
include S

omit [Permission] in
/-- Local criterion for using a model field at each point,
returning compatibility, the coarse bound, and the evaluation. -/
theorem compatible {A : ℝ} (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (h : ∀ x ∈ front.b.slab front.all,
      Slot.Pot (f x.1) (sky.Y x) ∧ ‖f x.1 (sky.Y x)‖ ≤ A ∧
      EqOn (slice p.inc x.1) (f x.1) (region across here x.1)) :
    front.Compatible p ∧
    (∀ x ∈ front.b.slab front.all, ‖front.incident p x‖ ≤ A) ∧
    (∀ x ∈ front.b.slab front.all, front.incident p x = f x.1 (sky.Y x)) := by
  have e x hx : front.incident p x = _ := (h x hx).2.2 (S.memRegion hx)
  refine ⟨fun x hx => ?_, fun x hx => e x hx ▸ (h x hx).2.1, e⟩
  obtain ⟨pot, -, eq⟩ := h x hx
  have n := eq.eventuallyEq_of_mem ((S.isOpen hx.1).mem_nhds (S.memRegion hx))
  rw [cdiv_congr n, ccurl_congr n]
  exact ⟨pot.div, pot.curl⟩

variable [FarApart] [VJet.ColFunctions]

/-- The clean incident is harmonic throughout the image, and near its
`Request` model with zero error. -/
theorem Clean.input (c : Clean parcel h j β d m) (s : Sends across here p h j) (he : 0 ≤ e) :
    front.Compatible p ∧
    (∀ x ∈ front.b.slab front.all, ‖front.incident p x‖ ≤ peak 1 * d) ∧
    ∀ (a : Side) {t} ht k hk, front.Near p ((c.request a (t := t) ht k hk).team sky) e := by
  obtain ⟨cpt, b, hg⟩ := compatible S (A := peak 1 * d)
    (fun t => if t < start then 0 else supply h j t) (by
      intro x hx
      split_ifs with lt
      · refine ⟨Slot.Pot.const _, ?_, fun y hy => (s _ hx.1 _ hy).trans (ite_eq_left lt)⟩
        rw [Pi.zero_apply, norm_zero]
        trop [c.actuator.nonneg]
      have ht : x.1 ∈ span := ⟨not_lt.mp lt, hx.1.2.trans front_end.le⟩
      have hy := S.clears x hx
      refine ⟨(c.glass ht).pot hy, ((c.glass ht).jet hy).norm.trans (c.peak_size ht), ?_⟩
      rw [c.supply_eq ht]
      exact fun y hy => (s _ hx.1 _ hy).trans (ite_eq_right lt))
  refine ⟨cpt, b, fun _ _ _ _ _ => ⟨fun x hx ht => ?_, fun x hx => ?_⟩⟩
  · rw [hg x hx]
    rcases ht.lt_or_eq with h | h
    · rwa [ite_eq_left h, Pi.zero_apply, norm_zero]
    · rwa [ite_eq_right (not_lt_of_ge h.ge), h, c.supply_onset, Pi.zero_apply, norm_zero]
  · rw [hg x ⟨span_front hx.1, hx.2⟩, ite_eq_right hx.1.1.not_gt]
    exact show ‖_ - supply h j _ _‖ ≤ _ by rwa [sub_self, norm_zero]

/-- The spray challenge gives a spray in Exit: in particular the
canceling input gives **exact beat cancellation** for the incident in
labels, because on this early interval only soft time multipliers
are used to read it. -/
theorem Spray.input (c : Spray beginI h d)
    (s : ∀ t ∈ across.span, ∀ y ∈ region across here t, p.inc (t, y) = Slot.regField (h t) y)
    (he : 0 ≤ e) :
    front.Compatible p ∧
    (∀ x ∈ front.b.slab front.all, ‖front.incident p x‖ ≤ peak 1 * d) ∧
    ∃ Q, front.Spray Q d ∧
      ∀ x ∈ front.b.slab front.all, ‖front.incident p x - Q x‖ ≤ e := by
  have hd := c.nonneg
  let Q (x : Event) := Slot.spreadField Rc (h x.1) (sky.Y x)
  have w : front.low.span = Icc beginI tailI := by
    rw [← Permission.beginI, ← front_tail]
  have hv t (ht : t ∉ front.low.span) : h t = 0 :=
    Classical.byContradiction fun hn => ht (w.symm.subset (c.support hn))
  have bound t : ‖h t‖ ≤ peak 1 * d := by
    by_cases ht : t ∈ front.low.span
    · exact (c.tone.bound _ (w.subset ht)).trans (by trop)
    rw [hv t ht, norm_zero]; trop
  have rc : 1 ≤ ‖Rc‖ := by trop
  have price x (hx : x ∈ front.b.slab front.all) : ‖Q x‖ ≤ ‖h x.1‖ :=
    Slot.norm_spread _ ((S.clears x hx).unit.trans rc)
  obtain ⟨cpt, b, hg⟩ := compatible S (fun t => Slot.regField (h t)) fun x hx =>
    ⟨Slot.pot_spread .., (price x hx).trans (bound _), fun y hy => s _ hx.1 y hy⟩
  refine ⟨cpt, b, Q, ?_, fun x hx => ?_⟩
  swap
  · have e : front.incident p x = Q x := hg x hx
    rwa [e, sub_self, norm_zero]
  have reg : RegularOn Q front.b.dom :=
    Slot.reg_spread Rc (c.tone.reg.after RegularOn.id.fst) front_ok.vie.regY
  have tab {a : Drum} (ha : a.grade = 0) (hp : ∀ t, a.pace t = ∅)
      (hy : Tab (a.box front.b) sky.Y 1) :
      Tab (a.box front.b) Q (Stage.budget * d) := by
    have nn : 0 ≤ Stage.budget * d := by trop
    refine Tab.of_slice front_ok.board reg nn (fun t _ => hp t) (fun t ht hu => ?_)
    exact Tab.of_cjet ha (reg_slice (b := front.b) reg hu) nn fun _ hx hxt =>
      (Slot.jet_spread (r := Rc) (JetBound.const (h t)) (((hy.slice hu ht).cjet hx hxt).mono rc)).mono
        ((bound t).trans (by trop))
  refine ⟨hd, ⟨_, tab rfl (fun _ => rfl) Permission.late⟩, tab rfl (fun _ => rfl) Permission.pose,
    ?_, ?_, ?_, ?_⟩
  · intro x _ hx
    unfold Q
    rw [hv _ hx, Slot.spread_zero]
  · intro x hx
    refine beat_spread (r := Rc) (Y := fun t => sky.Y (t, x))
      (c.zero _ Permission.beginI front_tail front_ok.width)
      (reg_column Permission.soft.reg hx) (fun t ht => ?_)
    have j := Permission.soft.cjet (x := (t, x))
      ⟨front_ok.span (low_span ht), hx⟩ ht
    exact (j.mono rc).left (fun _ h => .inr ⟨h, rfl⟩)
  · intro x hx
    exact Slot.Pot.jac (hf := (Slot.pot_spread Rc (h x.1) _)) (s := sky.shot x.1) (x := x.2)
      (f := Slot.spreadField Rc (h x.1)) front_ok.board.openΩ
      ((S.clear hx.1).shot) hx.2
  obtain ⟨g, hg⟩ := c.tone.cover
  rw [w, Permission.beginI, front_tail]
  exact ⟨g, hg.ni, hg.nonneg, fun _ hx =>
    (price _ ⟨low_span (w.symm.subset hx.1), hx.2⟩).trans (hg.major _ hx.1),
    hg.total.trans (by trop)⟩

end

variable [FarApart]

omit [Permission] in
theorem View.paid (S : View front p u) (hd : 0 ≤ d)
    (hi : ∀ x ∈ front.b.slab front.all, ‖front.incident p x‖ ≤ peak 1 * d)
    (hm : across.Le u.m e) (he : e ≤ cost 813 * d ⊔ extra)
    {want : Prop} (h : want) : Receipt front p u d extra want := by
  have h' : peak 1 * d ≤ cost 813 * d ⊔ extra := by trop
  obtain ⟨hv, hp⟩ := S.coarse ((by trop : 0 ≤ peak 1 * d).trans h') (fun _ hx => (hm _ hx).trans he)
    (fun _ hx => (hi _ hx).trans h')
  exact ⟨hv, hp, h⟩

variable [HarmFrame] [NearlyInternal.ColKernelTheory] [HarmColShift]

section Full

variable [HarmCol] [HarmMomentTheory] [Switch]

open Panelist Program Switch

namespace View

variable (S : View front p u)
include S

omit [NearlyInternal.ColKernelTheory] [HarmColShift] in
theorem win (R : Request)
    (hw : (R.ask signal).Win venue (R.team sky) (front.pull u.m) extra) :
    ‖VJet.cform R.k (R.side.read R.atTime (slice p.out R.atTime) - R.target)‖
      ≤ R.tolerance ⊔ extra := by
  have ht := span_front R.instant
  rw [map_sub, S.read_eq ht (Side.allowed R.time), ← (S.clear ht).score (S.source ht)]
  exact hw

/-- Winning every jet probe from time `l` on gives actual port estimates.
Use a direct momentum estimate for the earlier (outward) times. -/
theorem port_pair (c : Clean parcel h j β d m)
    {l : 𝓡} (hl : start ≤ l) (hlt : l ≤ 1)
    {E r : ℝ} (he : 0 ≤ E) (hm : front.Before u l E)
    (hw : ∀ (a : Side) {t} (ht : t ∈ a.span), l ≤ t → ∀ k hk,
      let R := c.request a ht k hk
      (R.ask signal).Win venue (R.team sky) (front.pull u.m) r) :
    (∀ t ∈ cavity, ‖inward p t - β t + lp h t‖ ≤ rent t d ⊔ r) ∧
    (∀ t ∈ front.all, ‖outward p t‖ ≤ cost 552 * m ⊔ rent t d ⊔ r ⊔ E) := by
  constructor
  · intro t ht
    rw [sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
    exact VJet.norm_le_of_cform fun k =>
      (S.win _ (hw .inward ht (hlt.trans ht.1) _ (norm_fixed_le k)) :)
  intro t ht
  rcases le_total t l with hs | hs
  · exact (S.outward_le ht he (fun _ hx => hm _ ⟨ht, hx⟩ hs)).trans le_sup_right
  refine le_trans ?_ le_sup_left
  have ht' : t ∈ Side.outward.span := ⟨hl.trans hs, ht.2.trans front_end.le⟩
  rw [← sub_zero (outward p t)]
  exact VJet.norm_le_of_cform fun k =>
    (S.win _ (hw .outward ht' hs _ (norm_fixed_le k)) :)

end View

variable [Program] [Program.OK] [Licensed] [Panelist] [Booked]
variable [GateTheory] [Projection]

theorem full_caps (play : Play β d) : Caps across here full β d (native β) := by
  intro p u b want e extra h challenge he herr hx
  have S : View front p u :=
    ⟨front_ok, Permission.clears, h.note, Stage.photo front_ok h⟩
  -- The candidate can enter Exit at our chosen signal.
  obtain ⟨_, _, F, hF, hs, hf⟩ := Booked.film
  have host : front.Hosting cleared panel F :=
    ⟨Permission.whole, OK.qualifies, hF, hs⟩
  have hr : Response across b here (F.law front (signal β)) p u :=
    { h with stress := hf β _ _ h.stress }
  have pays : front.Pays u e := ⟨he, herr⟩
  have hd := play.nonneg
  cases challenge with
  | clean c hs =>
    -- Win on clean requests.
    obtain ⟨comp, bound, near⟩ := c.input S hs he
    have award (a : Side) {t} (ht : t ∈ a.span) k hk :=
      Stage.award host (Licensed.valid (c.request a ht k hk)) hr pays comp (near a ht k hk)
    have w := award .outward start_span 0 (by simp)
    obtain ⟨hi, ho⟩ := S.port_pair c le_rfl start_lt_one.le (by trop) w.early
      (fun a _ ht _ k hk => (award a ht k hk).win)
    refine S.paid hd bound w.coarse ?_ ⟨?_, ?_, c.regular.quietLP hd⟩
    · change Stage.fee * (d ⊔ e) ≤ _
      trop
    · exact fun _ ht => (hi _ ht).trans (by trop)
    · exact fun _ ht => (ho _ ht).trans (by trop)
  | spray spray hs =>
    -- Pay only the tiny spray fee in the score on a zero-size request.
    obtain ⟨comp, bound, Q, hQ, diff⟩ := spray.input S hs he
    have c := (Play.zero le_rfl).clean parcel
    have rinse (a : Side) {t} (ht : t ∈ a.span) (hl : front.low.b ≤ t) k hk :=
      Stage.spray host (Licensed.valid (c.request a ht k hk)) hr rfl hl pays comp hQ diff
    have hl := start_tail.trans front_tail.ge
    have hlt := front_tail.le.trans tail_lt_one.le
    have w := rinse .inward ⟨le_rfl, Slot.one_lt_last.le⟩ hlt 0 (by simp)
    obtain ⟨hi, ho⟩ := S.port_pair c hl hlt (by trop) w.early
      (fun a _ ht h k hk => (rinse a ht h k hk).win)
    refine S.paid hd bound w.coarse (by trop) ?_
    simp only [lp_zero, Pi.zero_apply, sub_zero, add_zero, rent, mul_zero] at hi ho
    exact ⟨fun _ ht => (hi _ ht).trans (by trop), fun _ ht => (ho _ ht).trans (by trop)⟩
  | general s =>
    -- Ask for empty incident (same signal). The discrepancy can be billed
    -- as additional error d, as we only need the coarse conclusion.
    let R := (play.clean parcel).request .outward start_span 0 (by simp)
    have comp : front.Compatible p := fun _ hx =>
      ⟨s.div _ hx.1 _ (S.memRegion hx), s.curl _ hx.1 _ (S.memRegion hx)⟩
    have bound x (hx : x ∈ front.b.slab front.all) : ‖front.incident p x‖ ≤ d :=
      s.bound _ hx.1 _ (S.memRegion hx)
    have near : front.Near p (R.team sky) (d ⊔ e) := by
      refine ⟨fun _ hx _ => (bound _ hx).trans le_sup_left, fun x hx => ?_⟩
      change ‖_ - supply 0 0 x.1 (sky.Y x)‖ ≤ _
      have val : supply 0 0 x.1 (sky.Y x) = 0 := by
        simp [supply, Slot.regField_zero, Slot.singFieldR_zero]
      rw [val, sub_zero]
      exact (bound x ⟨span_front hx.1, hx.2⟩).trans le_sup_left
    have pays' : front.Pays u (d ⊔ e) :=
      ⟨he.trans le_sup_right, fun _ hx => (herr _ hx).trans le_sup_right⟩
    have w := Stage.award host (Licensed.valid R) hr pays' comp near
    refine S.paid hd (fun _ hx => (bound _ hx).trans (by trop)) w.coarse ?_ trivial
    change Stage.fee * (d ⊔ (d ⊔ e)) ≤ _
    trop

end Full

/-- Short protocol, from the wash bound from Exit. -/
theorem short_caps (hd : 0 ≤ d) : Caps skim here (.early Clock.weight) 0 d (unstressed skim) := by
  intro p u b want e extra hr challenge he herr hx
  have S : View side p u := by
    refine ⟨Permission.side, fun x hx => Permission.clears x ⟨?_, hx.2⟩, hr.note,
      Stage.photo Permission.side hr⟩
    exact ⟨hx.1.1, hx.1.2.trans (side_end.le.trans front_ok.curtain)⟩
  have wt t (ht : t ∈ skim.span) : Clock.weight t ∈ Icc 1 (cost 812.4) :=
    S.ok.weight t ⟨ht.1, ht.2.trans side_end.le⟩
  have paid {B D w} (hB : B ≤ cost 813 * d) (hD : D ≤ cost 813 * d)
      (s : Shelter skim here p B) (z : Weighted Clock.weight skim here p D w) :
      Receipt side p u d extra (WeightBill skim p Clock.weight D extra) := by
    have hz := Stage.wash S.ok side_end hr hr.stress ⟨he, herr⟩ z.ni z.nonneg
      (fun _ hs => z.major _ hs.1 _ (S.memRegion hs))
    have hm x (hs : x ∈ skim.zone) :
        Clock.weight x.1 * ‖u.m x‖ ≤ D ⊔ extra :=
      (hz _ hs).trans (sup_le_sup z.mass (by trop))
    have hc : skim.Le u.m (cost 813 * d ⊔ extra) := fun _ hs =>
      (le_mul_of_one_le_left (norm_nonneg _) (wt _ hs.1).1).trans
        ((hm _ hs).trans (sup_le_sup_right hD _))
    obtain ⟨hv, hp⟩ := S.coarse (by trop) hc (fun _ hs =>
      (s.bound _ hs.1 _ (S.memRegion hs)).trans (hB.trans le_sup_left))
    refine ⟨hv, hp, fun t ht => ?_⟩
    have wp : 0 < Clock.weight t := one_pos.trans_le (wt t ht).1
    have dn := (norm_nonneg _).trans z.mass
    apply le_trans (b := D ⊔ extra) _ (by trop)
    rw [← le_div_iff₀' wp]
    exact S.outward_le ht (by trop)
      (fun x hs => (le_div_iff₀' wp).mpr (hm (t, x) ⟨ht, hs⟩))
  cases challenge with
  | wash s z => exact paid (by trop) (by trop) s z
  | general s =>
    -- Take a constant envelope, pay for the worst weight.
    have l := S.ok
    obtain ⟨v, m, eq⟩ := Stage.Mass.flat l.forward (l.short_from l.enter ⟨l.forward, le_rfl⟩)
      (by trop : 0 ≤ cost 812.4 * d)
    have z : Weighted Clock.weight skim here p (cost 812.4 * d) v := by
      refine ⟨m.ni, m.pos, fun t ht y hy => ?_, m.bound⟩
      rw [eq]
      exact mul_le_mul (wt t ht).2 (s.bound t ht y hy) (norm_nonneg _) (by trop)
    obtain ⟨hv, hp, _⟩ := paid (by trop) (by trop) s z
    exact ⟨hv, hp, trivial⟩

end

public theorem redeem [HarmCol] [HarmFrame] [HarmColShift] [HarmMomentTheory]
    [NearlyInternal.ColKernelTheory] [Projection] :
    WStep (FarApart Program.OK Licensed Permission Booked GateTheory)
      (: CapsLaw) := by
  filter_upwards
  intros
  exact ⟨full_caps, short_caps⟩

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
