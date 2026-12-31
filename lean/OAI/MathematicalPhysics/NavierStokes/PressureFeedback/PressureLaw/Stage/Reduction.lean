module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.EarlyEstimatesAndSetup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Restore

/-! # Day dynamics: reduction with the actual stress

Setup, geometry and error bills, followed by the reduction
(`Actual reduction`).

We work henceforth on the day board (`d.v.b`), day span (`daySlab` in
spacetime), day geometry `r.v.g`. Geometry may have been changed
outside the day span, but that does not affect the purely spatial
regularity grades we need.

All Campaign equations still on the relevant spans, regularity and
support all through the collars. In particular we restart with the
same momentum and velocity, taking the **formula** for stress
to control support through collars.

* `Banded`: existential Tab on a pure spatial rate through a span.
* `OK.period`, `Campaign.preY`, `.preM`: the early bill extends
  to displacement and tilt (its physical Jacobian).
* `Whole`: moving to the day world while retaining mixed spatial
  regularity (`mixedBox`).
* `Campaign`: actual day stress `S`. Day momentum is the ideal
  cotangent Duhamel solution `ideal`, plus a tiny error `C`.
  `small`, `jac_small`: repricing now also exploits mixed regularity.

Mixed here means all spatial derivatives at the high isotropic rate
as well as (and mixed with) arbitrary horizontal derivatives at
the thin rate. Vertical derivatives thus come at a high but fixed
cost, which is appropriate for errors but not for the non-error
terms. Later to price the latter, we'll exploit the reduced
dynamics calculating mainly with the thin rate (plus one vertical
derivative where appropriate).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open Analysis.AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale]

section
variable {B : Board} {T : Set 𝓡} {D : Set AsymptoticVector3}
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : FieldOn E} {a : ℝ}

abbrev frame (B : Board) (T : Set 𝓡) (D : Set AsymptoticVector3) := (Drum.space T D ∅ 0).box B

abbrev Banded (B : Board) (T : Set 𝓡) (D : Set AsymptoticVector3) (f : FieldOn E) :=
  ∃ a, Tab (frame B T D) f a

lemma reduceFrame {d : Drum} (hs : T ⊆ d.span) (hv : ∀ x, D ⊆ d.thin x) :
    (d.box B).Gives (frame B T D) :=
  (show d.Gives (.space T D ∅ 0) from ⟨hs, fun _ => empty_subset _, hv, .inr (.inl rfl)⟩).box

section
variable {g : FieldOn E}

lemma slab_eq (h : Tab (frame B T D) f a) (hb : B.OK)
    (hg : RegularOn g B.dom) (he : EqOn g f (B.slab T)) :
    Tab (frame B T D) g a :=
  Tab.of_slice hb hg h.nonneg (fun _ _ => rfl) fun _ ht hu =>
    (h.slice hu ht).congr hb.openΩ.isOpen (fun _ hx => he ⟨ht, hx⟩)

namespace Banded

lemma reg (h : Banded B T D f) : RegularOn f B.dom := h.choose_spec.reg

lemma sub [ModelVectorSpace E E₀] (h : Banded B T D f) (hg : Banded B T D g) : Banded B T D (f - g) :=
  ⟨_, h.choose_spec.sub hg.choose_spec⟩

lemma restrict {T' D'} (h : Banded B T D f) (ht : T' ⊆ T) (hv : D' ⊆ D) :
    Banded B T' D' f :=
  ⟨_, h.choose_spec.restrict (reduceFrame ht (fun _ => hv))⟩

lemma reprice [ModelVectorSpace E E₀] (h : Banded B T D f) (hb : B.OK)
    (ht : JetThick B.Ω D) (ha : 0 ≤ a) (hle : ∀ p ∈ B.slab T, ‖f p‖ ≤ a) :
    Tab (frame B T D) f a := by
  refine Tab.of_slice hb h.reg ha (fun _ _ => rfl) fun t hs hu => ?_
  have q := h.choose_spec.slice hu hs
  exact Tab.of_cjet rfl q.reg ha (fun x hx _ => q.reg.interp hb.openΩ.isOpen subset_rfl ht.step
    (fun _ hy => q.cjet hy trivial) (fun _ hy => hle _ ⟨hs, hy⟩) _ hx)

end Banded

lemma jac_tab {G : Vie} {v : VF} {P R : ℝ}
    (hb : B.OK) (hinv : Tab (frame B T D) (fun p => (G.F p)⁻¹) P)
    (hv : Tab (frame B T D) v a) (hr : 0 < R) (hd : ball R ⊆ D) :
    Tab (frame B T D) (G.jac v) (R * a * P) := by
  have h : Tab (frame B T D) (fun p => jacobianWithin univ (slice v p.1) p.2) (R * a) := by
    refine Tab.of_entry (mul_nonneg hr.le hv.nonneg) fun i j =>
      ((hv.axis hb hr (fun _ _ _ => .inl hd) j).apply i).congr hb.isOpen (fun (t, x) hp => ?_)
    exact congrFun
      ((hv.reg.regAt (hb.isOpen.mem_nhds hp)).dirDerivWithin_right (asymptoticUnitVec j)) i
  exact h.matMul hinv

end

variable [Params]

namespace OK
variable {d : Stage} (l : OK d)
include l

lemma thick_high : JetThick d.Ω high := fun _ hx _ hv _ ht =>
  l.thick _ hx _ ((norm_smul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ht.le).trans hv))

variable [HarmonicTransfer.FarApart]

lemma thick_thin : JetThick d.Ω thin := l.venue.jetThick thin_width

lemma thick_mixed : JetThick d.Ω mixed :=
  fun _ hx _ hv => Or.elim hv (l.thick_thin _ hx _) (l.thick_high _ hx _)

end OK

abbrev pre (d : Stage) := Icc d.desk.start start

abbrev preBox (d : Stage) := frame d.b (pre d) high

namespace OK
variable {d : Stage} (l : OK d)
include l

lemma inset : start ∈ pre d := ⟨l.launch.le.trans l.lowStart.1, le_rfl⟩

lemma period : pre d ⊆ d.all :=
  Icc_subset_Icc_right (l.lowStart.2.trans l.curtain)

lemma base (w : Booth d) : Banded d.b (pre d) high w.v :=
  Banded.restrict w.vs l.period subset_union_right

lemma shift {w : Booth d} (hv : Tab (preBox d) w.v a) :
    Tab (preBox d) w.y (cost 812.4 * (cost 812.4 ^ 3 * a)) := by
  have hf := reduceFrame (B := d.b) (d := Drum.space d.all high ∅ 0) (D := high)
    l.period (fun _ => subset_rfl)
  have hd : (Drum.space (pre d) high ∅ 0).OK d.b :=
    ⟨ordConnected_Icc, l.period.trans l.span, fun _ ht => l.short _
      (l.period ht), fun _ _ _ hv => hv.elim⟩
  exact (l.rate.F.restrict hf).mulVec (((l.rate.invF.restrict hf).mulVec hv).integrate
    l.board hd ⟨le_rfl, l.inset.1⟩)

lemma jac {w : Booth d} (hv : Tab (preBox d) w.y a) :
    Tab (preBox d) w.M (cost 812.2 * a * cost 812.4 ^ 3) :=
  jac_tab l.board (l.rate.invF.restrict (reduceFrame l.period (fun _ => subset_rfl))) hv
    (Real.exp_pos _) subset_rfl

lemma regM (w : Booth d) : RegularOn w.M d.b.dom :=
  (l.jac (l.shift (l.base w).choose_spec)).reg

end OK

abbrev daySlab (d : Stage) := d.v.b.slab span
abbrev mixedDrum := Drum.space span mixed ∅ 0
abbrev mixedBox (d : Stage) := mixedDrum.box d.v.b
abbrev Mixed (d : Stage) (f : FieldOn E) := Banded d.v.b span mixed f
abbrev thinDrum := Drum.space span thin ∅ 0
abbrev thinBox (d : Stage) := thinDrum.box d.v.b

abbrev rent := cost 812.4
abbrev pitch := cost 812.2

namespace Whole
variable {d : Stage} {r : Cut}
variable (s : Whole d r)
include s

lemma venue_board : d.v.b.OK := s.venue.board

lemma stage : d.v.b.dom ⊆ d.b.dom := prod_mono s.collar subset_rfl

lemma work : daySlab d ⊆ d.b.slab d.all := prod_mono s.use_day subset_rfl

lemma day : daySlab d ⊆ d.v.b.dom := prod_mono s.venue.span subset_rfl

lemma opens : start ∈ d.v.b.U := s.venue.span start_span
lemma closes : finish ∈ d.v.b.U := s.venue.span finish_span

lemma window (h : span ⊆ T) : (frame d.b T D).Gives (frame d.v.b span D) :=
  ⟨s.stage, preimage_mono h, fun _ => subset_rfl, .inr (.inl rfl)⟩

lemma mixedDrumOK : mixedDrum.OK d.v.b := s.venue.span_space
lemma thinDrumOK : thinDrum.OK d.v.b := s.venue.span_space

lemma mixed_m (w : Booth d) : Mixed d w.m := ⟨_, w.ms.choose_spec.restrict (s.window s.use_day)⟩
lemma mixed_v (w : Booth d) : Mixed d w.v := ⟨_, w.vs.choose_spec.restrict (s.window s.use_day)⟩
lemma mixed_S (w : Booth d) : Mixed d w.S := ⟨_, w.ss.choose_spec.restrict (s.window s.use_day)⟩

lemma match_day {z : Spot → E}
    (h : Tab (d.highLate.box d.b) (fun p => z (d.g p)) a)
    (hr : RegularOn (fun p => z (r.v.g p)) d.v.b.dom) :
    Tab (mixedBox d) (fun p => z (r.v.g p)) a :=
  slab_eq (h.restrict (s.window s.open_day)) s.venue_board hr
    (fun _ hp => congrArg z (s.agrees hp).symm)

lemma LF : Tab (mixedBox d) r.v.g.F (cost 812.4) :=
  s.match_day (z := Spot.F) s.late_rate.F s.clear.vie.regF

lemma LL : Tab (mixedBox d) r.v.g.L (cost 812.4) :=
  s.match_day (z := Spot.L) s.late_rate.L s.clear.vie.regL

lemma LA : Tab (mixedBox d) r.v.g.A (cost 812.4) :=
  s.match_day (z := Spot.A) s.late_rate.A s.clear.vie.regA

lemma inv : Tab (mixedBox d) (fun p => (r.v.g.F p)⁻¹) (cost 812.4 ^ 3) :=
  s.match_day (z := fun p => p.F⁻¹) s.late_rate.invF s.clear.vie.reg_inverse

lemma LB : Tab (mixedBox d) r.v.g.B (cost 812.4) :=
  (s.LA.transpose.sub s.LA).mono (sup_le le_rfl le_rfl)

variable {t : 𝓡} {p : Event}

lemma path (ht : t ∈ span) :
    EqOn (d.g.shot t).Y (r.v.g.shot t).Y d.Ω :=
  fun _ hx => congrArg Spot.Y (s.agrees ⟨ht, hx⟩)

lemma out_eq (ht : t ∈ span) (m : AsymptoticVector3 → AsymptoticVector3) :
    (d.g.shot t).output d.Ω m = (r.v.g.shot t).output d.Ω m :=
  congrArg NearlyInternal.cLeray <|
    ((s.clear.vie.shot (s.venue.span ht)).toIsChange s.board.openΩ).put_congr
      (s.path ht) (fun _ _ => rfl)

lemma leray_eq (hp : p ∈ daySlab d) (m : VF) :
    d.g.leray d.Ω m p = r.v.g.leray d.Ω m p :=
  by exact (congr (s.out_eq hp.1 (slice m p.1)) (s.path hp.1 hp.2) : (_ : AsymptoticVector3) = _)

lemma div_eq {S S' : Sq} (h : EqOn S S' (daySlab d)) (hp : p ∈ daySlab d) :
    d.g.div S p = r.v.g.div S' p := by
  unfold Vie.div Shot.div Shot.density Vie.shot slice
  rw [s.agrees hp]
  apply congrArg; refine Finset.sum_congr rfl fun i _ => ?_
  apply cds_congr_nhds (vs := [asymptoticUnitVec i])
  filter_upwards [s.board.openΩ.isOpen.mem_nhds hp.2] with x hx
  have hq : (p.1, x) ∈ daySlab d := ⟨hp.1, hx⟩
  rw [s.agrees hq, h hq]

lemma B_eq (hp : p ∈ daySlab d) : d.g.B p = r.v.g.B p :=
  congrArg Spot.B (s.agrees hp)

lemma A_eq (hp : p ∈ daySlab d) : d.g.A p = r.v.g.A p :=
  congrArg Spot.A (s.agrees hp)

lemma jac_eq (hp : p ∈ daySlab d) (v : VF) :
    d.g.jac v p = r.v.g.jac v p := by
  unfold Vie.jac Shot.jac Vie.shot slice
  rw [s.agrees hp]

lemma draw_div {S : Sq} (h : Tab (mixedBox d) S a) :
    Tab (mixedBox d) (r.v.g.div S) (pitch * a * rent ^ 3) :=
  s.clear.vie.tab_div s.venue_board s.inv h (Real.exp_pos _) (fun _ _ _ => .inl subset_union_right)

lemma draw_grad {φ} (h : Tab (mixedBox d) φ a) :
    Tab (mixedBox d) (r.v.g.grad φ) (pitch * a * rent ^ 3) :=
  s.clear.vie.tab_grad s.venue_board s.inv h (Real.exp_pos _) (fun _ _ _ => .inl subset_union_right)

end Whole
end

namespace Campaign

/-! ## Campaign: early prices -/

variable [Params] [Campaign]

section
variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

lemma preY : Tab (preBox d) w.y (cost 812.47 * err) :=
  (ok.shift ((ok.base w).reprice ok.board ok.thick_high
    (mul_nonneg (Real.exp_pos _).le err_nn) fun _ hp =>
      (pre_bound ⟨ok.period hp.1, hp.2⟩ hp.1.2).2)).mono (by trop [err_nn])

lemma preM : Tab (preBox d) w.M (cost 812.48 * err) :=
  (ok.jac preY).mono (by trop [err_nn])

end

/-! ## Actual day stress -/

/-- Actual excitation on a Film branch. -/
def actual := F.read d (w.M + z.M) + F.input c.signal

/-- Actual day stress; the formula ensures support through collars. -/
def S (p : Event) : AsymptoticMatrix3 :=
  total fun i => (F.mark i p.2 * actual i p.2) • F.actor i p

lemma store_read {M : Sq} (h : RegularOn M d.b.dom) :
    Store d.Ω (F.read d M) :=
  have t := Store.const (ι := ι) h
  Store.interval (b := d.b) (show Store d.b.dom (fun i p => contract (F.sensor i p) (M p)) from
    (host.film.sensor.store.joint.transpose.matMul t.joint).trace) ok.board
    (ok.span ok.enter) (ok.span ⟨ok.forward, le_rfl⟩)

lemma store_input : Store d.Ω (F.input c.signal) :=
  (host.film.pin.store.mul (contest.ok.varies.store.pull Change.id.snd)).total
    ok.board.openΩ.isOpen

lemma store_actual : Store d.Ω actual :=
  (store_read ((ok.regM w).add (ok.regM z))).add store_input

lemma store_picture :
    Store d.b.dom (fun i p => (F.mark i p.2 * actual i p.2) • F.actor i p) :=
  ((host.film.mark.store.mul store_actual).static (b := d.b)).smul host.film.actor.store

lemma reg_S : RegularOn S d.v.b.dom :=
  (store_picture.reg_total ok.board.isOpen).mono whole.stage

lemma shot : EqOn w.S S (daySlab d) := story.mono whole.work

lemma mixed_S : Mixed d S :=
  ⟨_, slab_eq (whole.mixed_S w).choose_spec whole.venue_board reg_S shot.symm⟩

lemma actor_of_stress {p} (h : S p ≠ 0) :
    ∃ i, F.actor i p ≠ 0 ∧ F.mark i p.2 ≠ 0 := by
  by_contra! hn
  have he i : (F.mark i p.2 * actual i p.2) • F.actor i p = 0 := by
    by_cases ha : F.actor i p = 0
    · rw [ha, smul_zero]
    rw [hn i ha, zero_mul, zero_smul]
  exact h (by simp only [S, he, total_zero])

lemma support_S : d.v.b.Holds d.v.W S := by
  intro t ht x hx hn
  obtain ⟨i, ha, -⟩ := actor_of_stress hn
  exact (host.film.holds i t (whole.collar ht) x hx ha).1

/-! ## Restarting -/

def ideal := target r.v.g start w.v S

def C := w.m - ideal

lemma restart_bound [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] {p}
    (hp : p ∈ daySlab d) : ‖C p‖ ≤ cost 812.47 * err := by
  obtain ⟨t, x⟩ := p
  let Z := target d.g d.desk.start w.v w.S
  have hr := (Vie.OK.reg_eddy ok.vie w.vr).sub (w.srDiv ok)
  have hc : RegularOn Z d.v.b.dom :=
    (ok.natural_drift.reg hr).mono whole.stage
  have ha : Z (t, x) = ideal (t, x) +
      ((r.v.g.F (t, x))⁻¹)ᵀ *ᵥ ((r.v.g.F (start, x))ᵀ *ᵥ Z (start, x)) := by
    refine Transport.cotangent whole.venue_board whole.clear.vie whole.opens
      (whole.day hp).1 hp.2 hc (fun s hs => ?_)
    have hq : (s, x) ∈ daySlab d := ⟨ordConnected_Icc.uIcc_subset start_span hp.1 hs, hp.2⟩
    have h : dot Z (s, x) = _ :=
      (Transport.force ok.board ok.vie (ok.span ok.enter) hr
        (whole.stage (whole.day hq))).eqn
    rw [h, Pi.sub_apply, whole.div_eq shot hq,
      Vie.eddy, Vie.eddy, whole.B_eq hq, whole.A_eq hq]
    rfl

  have hcost q (hq : q ∈ daySlab d) : ‖w.m q - Z q‖ ≤ cost 812.45 * err :=
    (w.credit_eq ok (whole.stage (whole.day hq))) ▸ credit q (whole.work hq)
  have ho : (start, x) ∈ daySlab d := ⟨start_span, hp.2⟩
  have hz : ‖Z (start, x)‖ ≤ cost 812.46 * err := by
    rw [← sub_sub_self (w.m (start, x)) (Z (start, x))]
    trop [hcost _ ho, (pre_bound (whole.work ho) le_rfl).1]
  rw [C, Pi.sub_apply, ← sub_eq_of_eq_add ha, sub_sub_eq_add_sub, add_sub_right_comm]
  trop [err_nn, hz, hcost _ hp, whole.LF.norm (whole.day ho) ho.1,
    whole.inv.norm (whole.day hp) hp.1]

lemma mixed_ideal : Mixed d ideal :=
  ⟨_, whole.inv.transpose.mulVec <| Tab.integrate
    (whole.LF.transpose.mulVec
      ((whole.LB.mulVec (whole.mixed_v w).choose_spec).sub
        (whole.draw_div mixed_S.choose_spec)))
    whole.venue_board whole.mixedDrumOK start_span⟩

lemma small [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] :
    Tab (mixedBox d) C (cost 812.47 * err) :=
  ((whole.mixed_m w).sub mixed_ideal).reprice whole.venue_board ok.thick_mixed
    (mul_nonneg (Real.exp_pos _).le err_nn) (fun _ => restart_bound)

lemma jac_small [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] :
    Tab (mixedBox d) (r.v.g.jac C) (cost 812.48 * err) :=
  (jac_tab whole.venue_board whole.inv small
    (Real.exp_pos _) subset_union_right).mono (by trop [err_nn])

lemma dot_ideal {p} (hp : p ∈ d.v.b.dom) :
    HasRegularDerivAlongAt p (1, 0) ideal
      (r.v.g.B p *ᵥ w.v p - r.v.g.div S p - (r.v.g.A p)ᵀ *ᵥ ideal p) :=
  Transport.force whole.venue_board whole.clear.vie whole.opens
    ((whole.LB.reg.mulVec (whole.mixed_v w).reg).sub
      (whole.draw_div mixed_S.choose_spec).reg) hp

/-! ## Actual reduction

The day response is still in terms of the **ordinary** stress, hence
not affordable: vertical mark derivatives will not be cheap. Apply
stress reduction, with the usual restoration, and move the error
into the sight velocity to keep the evolution exact. Set

    reduced = reduced state = m − restore
    clean   = cleaned state = reduced − C = ideal − restore
    sight   = actual sight velocity = v − div K − proj (clean)
    nominal = nominal sight velocity = tr (reduced) + Q.

Then:

* `runs`: clean = passive(force(sight,W)), W actual reduced stress.
  Here and throughout, use vacuum stress reduction: although the
  stress need not unfold as the actor output of a vacuum lantern,
  it's **supported** in vacuum so the reduction turns out the same.
* `sight_close`: sight − nominal is tiny.
* All actual fields are through the mixed regularity grade `Mixed`.
  `restored`: the restoring cost, in terms of the sup of actual S.
* `score`: same output test on the reduced as on m.

We pin down the sight velocity first from these exact identities;
it is a *different* field from the one in the later approximate
panel test.
-/

/-- Actual reduced stress. Use the vacuum formula because stress is
supported on labels in vacuum. -/
def W := r.v.g.L.red start S

def K := r.v.g.L.redK start S
def φ := r.v.g.L.redD start S

/-- Restoration. -/
def restore := r.v.g.restore K φ

/-- Reduced state. -/
def reduced := w.m - restore

/-- Clean reduced state. -/
def clean := ideal - restore

/-- Actual sight velocity: constructed to make the reduced dynamics
for the clean state exact. -/
def sight : VF :=
  w.v - r.v.g.div K - fun p => (r.v.g.L p).proj *ᵥ clean p

/-- Nominal reduced velocity. -/
def nominal := r.v.g.vo d.Ω team.Q reduced

variable {p : Event} {a : ℝ}

lemma bd : d.v.b.OK := whole.venue_board
lemma g : r.v.g.OK d.v.b := whole.clear.vie
lemma day : daySlab d ⊆ d.v.b.dom := whole.day

lemma spot (hp : p ∈ daySlab d) : (r.v.g p).OK := g.spot _ (day hp)

lemma opens : start ∈ d.v.b.U := whole.opens
lemma closes : finish ∈ d.v.b.U := whole.closes

lemma split : reduced = C + clean := by
  unfold reduced C clean
  abel

/-! ## Restoration bill -/

lemma billK (h : Tab (mixedBox d) S a) :
    Tab (mixedBox d) K (rent ^ 5 * a) :=
  Performs.redK.tab bd whole.mixedDrumOK start_span (one_le_cost _) whole.LL h

lemma billφ (h : Tab (mixedBox d) S a) :
    Tab (mixedBox d) φ (rent ^ 5 * a) :=
  Performs.redD.tab bd whole.mixedDrumOK start_span (one_le_cost _) whole.LL h

lemma restore_bill (h : Tab (mixedBox d) S a) :
    Tab (mixedBox d) restore (pitch * (rent ^ 5 * a) * rent ^ 3) :=
  ((whole.draw_div (billK h)).sub (whole.draw_grad (billφ h))).mono
    (sup_le le_rfl le_rfl)

lemma restored [HarmonicTransfer.FarApart] (ha : 0 ≤ a) (h : ∀ p ∈ daySlab d, ‖S p‖ ≤ a) :
    Tab (mixedBox d) restore (cost 812.45 * a) :=
  (restore_bill (mixed_S.reprice bd ok.thick_mixed ha h)).mono (by trop [ha])

lemma rawK : Mixed d K := ⟨_, billK mixed_S.choose_spec⟩
lemma rawφ : Mixed d φ := ⟨_, billφ mixed_S.choose_spec⟩
lemma mixed_restore : Mixed d restore := ⟨_, restore_bill mixed_S.choose_spec⟩
lemma mixed_reduced : Mixed d reduced := (whole.mixed_m w).sub mixed_restore
lemma mixed_clean : Mixed d clean := mixed_ideal.sub mixed_restore

lemma proj_mixed :
    Tab (mixedBox d) (fun p => (r.v.g.L p).proj) (‖(1 : AsymptoticMatrix3)‖ ⊔ rent * rent) :=
  let h := whole.LL.snd.snd.snd
  (Tab.const _).sub (h.vecMulVec h)

lemma mixed_sight : Mixed d sight :=
  ⟨_, ((whole.mixed_v w).choose_spec.sub (whole.draw_div rawK.choose_spec)).sub
    (proj_mixed.mulVec mixed_clean.choose_spec)⟩

/-! ## Vanishing -/

lemma both_zero {x} {t} (ht : t ∈ d.v.b.U) (hx : x ∈ d.Ω)
    (h : ∀ s ∈ [[start, t]], S (s, x) = 0) :
    K (t, x) = 0 ∧ φ (t, x) = 0 :=
  ⟨(Performs.redK.natural bd opens g.regL).zero_at ht hx h,
    (Performs.redD.natural bd opens g.regL).zero_at ht hx h⟩

lemma zero_germ {x} {t} (ht : t ∈ d.v.b.U) (hx : x ∈ d.Ω)
    (h : ∀ᶠ y in 𝓝 x, K (t, y) = 0 ∧ φ (t, y) = 0) :
    r.v.g.div K (t, x) = 0 ∧ restore (t, x) = 0 :=
  (g.shot ht).restore_zero (K := slice K t) (d := slice φ t) bd.openΩ hx h

lemma supportK : d.v.b.Holds d.v.W K :=
  (Performs.redK.natural bd opens g.regL).holds support_S

lemma supportφ : d.v.b.Holds d.v.W φ :=
  (Performs.redD.natural bd opens g.regL).holds support_S

lemma closed : IsClosed d.v.W := ok.venue.outer.isClosed

lemma support_restore : d.v.b.Holds d.v.W restore :=
  g.holds_restore bd closed supportK supportφ

lemma support_m : d.v.b.Holds d.v.W w.m :=
  fun t ht => w.holds t (whole.collar ht)

lemma support_reduced : d.v.b.Holds d.v.W reduced :=
  support_m.sub support_restore

lemma clean_start {x} (hx : x ∈ d.Ω) : clean (start, x) = 0 := by
  rw [clean, Pi.sub_apply, ideal, target, Transport.drift_start,
    (zero_germ opens hx (.of_forall fun _ => ⟨Lantern.redK_init .., Lantern.redD_init ..⟩)).2,
    sub_self]

/-! ## Restoration identity -/

lemma skewK (p) : (K p)ᵀ = -K p := Lantern.redK_skew ..

open Matrix

lemma inflate (hp : p ∈ daySlab d) (h : K p ≠ 0) :
    r.v.g.Av p = r.v.g.A p := by
  have hv : r.v.g.B p = 0 := by
    by_contra hn
    suffices K p = 0 from h this
    refine (both_zero (day hp).1 hp.2 (fun s hs => by_contra fun hg => ?_)).1
    have hq : (s, p.2) ∈ daySlab d :=
      ⟨ordConnected_Icc.uIcc_subset start_span hp.1 hs, hp.2⟩
    obtain ⟨i, ha, -⟩ := actor_of_stress hg
    exact hn ((whole.B_eq hp).symm.trans
      (host.film.vacuum i _ (whole.work hq) ha _ (whole.work hp).1))
  unfold Vie.Av Vie.A
  unfold Vie.B at hv
  rw [(spot hp).vacuum, hv, zero_mul, add_zero]

lemma red_id (hp : p ∈ daySlab d) :
    W p = S p + dot K p + termR (r.v.g.A p) (K p) - dot φ p • 1 := by
  have h : termR (r.v.g.Av p) (K p) = termR (r.v.g.A p) (K p) := by
    by_cases hn : K p = 0
    · simp [hn, termR]
    rw [inflate hp hn]
  rw [← h]
  exact g.red_vac_identity bd opens reg_S (day hp)

lemma divW (hp : p ∈ daySlab d) :
    r.v.g.divT W p = r.v.g.div S p +
      (dot restore p + (r.v.g.A p)ᵀ *ᵥ restore p - r.v.g.B p *ᵥ r.v.g.div K p) := by
  have ht := (day hp).1
  have hh y hy := spot (p := (p.1, y)) ⟨hp.1, hy⟩
  have he : r.v.g.div W p = r.v.g.divT W p :=
    (g.shot ht).div_eq_divT bd.openΩ (W := slice W p.1)
      (fun y hy => Lamp.OK.red_mul_N (L := r.v.g.L) (hh y hy).lamp _ _) hp.2
  exact he.symm.trans (g.restore_div bd reg_S rawK.reg rawφ.reg
    (fun q _ => skewK q) _ ht (fun _ hy => red_id ⟨hp.1, hy⟩) _ hp.2)

lemma dot_clean (hp : p ∈ daySlab d) :
    dot clean p = -(r.v.g.Av p *ᵥ clean p) + r.v.g.force sight W p := by
  have hd : r.v.g.B p * (r.v.g.L p).proj = (r.v.g.A p)ᵀ - r.v.g.Av p :=
    (spot hp).vac_diff.symm
  have ht := bd.dot_at mixed_restore.reg (day hp)
  refine ((dot_ideal (day hp)).sub ht).eqn.trans ?_
  rw [Vie.force, divW hp, sight, Pi.sub_apply, Pi.sub_apply,
    mulVec_sub, mulVec_mulVec, hd, sub_mulVec, clean, Pi.sub_apply]
  simp only [mulVec_sub]
  abel

lemma runs (hp : p ∈ daySlab d) :
    reduced p = C p + r.v.g.L.passive start (r.v.g.force sight W) p := by
  rw [split, Pi.add_apply,
    g.eq_passive bd opens (day hp) mixed_clean.reg
      (fun _ hs => dot_clean ⟨ordConnected_Icc.uIcc_subset start_span hp.1 hs, hp.2⟩)
      (clean_start hp.2)]

/-! ## Restoration of emission and velocity -/

variable {t : 𝓡}

lemma source {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : FieldOn E}
    (hf : RegularOn f d.v.b.dom) (hi : d.v.b.Holds d.v.W f) (ht : t ∈ d.v.b.U) :
    Source d.Ω (slice f t) :=
  ⟨reg_slice hf ht, _, ok.venue.outer, ok.venue.workspace, hi t ht⟩

variable [NearlyInternal.ColKernelTheory]

lemma out (ht : t ∈ d.v.b.U) :
    (r.v.g.shot t).output d.Ω (slice reduced t) =
      (r.v.g.shot t).output d.Ω (slice w.m t) -
      (r.v.g.shot t).push d.Ω (slice (r.v.g.div K) t) :=
  have hs := g.shot ht
  have ho := bd.openΩ
  (hs.output_sub ho (source (whole.mixed_m w).reg support_m ht)
    (source mixed_restore.reg support_restore ht)).trans <|
    congrArg (_ - ·) (hs.restore_output ho (source rawK.reg supportK ht)
      (source rawφ.reg supportφ ht) (fun _ _ => skewK _))

/-- Same score, by exterior emissions. -/
lemma score : c.score d.v team reduced = c.score d.v team w.m := by
  have ht := contest.ok.instant
  have hu := ok.venue.span ht
  refine contest.reporter (slice reduced c.instant) (slice w.m c.instant)
    (source mixed_reduced.reg support_reduced hu)
    (source (whole.mixed_m w).reg support_m hu) ?_
  rw [whole.out_eq ht, out hu, whole.out_eq ht, (whole.path ht).image_eq]
  exact fun y hy => by rw [Pi.sub_apply, Shot.OK.push_off _ hy, sub_zero]

lemma restored_leray (hp : p ∈ daySlab d) :
    r.v.g.leray d.Ω reduced p =
      d.g.leray d.Ω w.m p - r.v.g.div K p := by
  rw [whole.leray_eq hp]
  have ht := (day hp).1
  refine (congrFun (out ht) ((r.v.g.shot p.1).Y p.2)).trans ?_
  rw [Pi.sub_apply, (g.shot ht).push_apply bd.openΩ _ hp.2]
  rfl

lemma sight_sub (hp : p ∈ daySlab d) :
    sight p - nominal p =
      w.input p - team.Q p + (r.v.g.L p).proj *ᵥ C p := by
  have h : nominal p =
      team.Q p + (r.v.g.leray d.Ω reduced p - (r.v.g.L p).proj *ᵥ reduced p) := rfl
  rw [h, restored_leray hp, split, Pi.add_apply, mulVec_add,
    sight, Pi.sub_apply, Pi.sub_apply, Booth.input, Pi.sub_apply, Booth.leray]
  abel

lemma sight_close [HarmonicTransfer.FarApart] (hp : p ∈ daySlab d) :
    ‖sight p - nominal p‖ ≤ cost 812.48 * err := by
  rw [sight_sub hp]
  have h := proj_mixed.norm (day hp) hp.1
  simp only [norm_one] at h
  trop [h, restart_bound hp, now p hp]

end Campaign

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
