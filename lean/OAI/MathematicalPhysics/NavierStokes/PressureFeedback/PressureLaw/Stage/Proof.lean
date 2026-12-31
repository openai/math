module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prediction
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pairing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Scene

/-! # Removing the marks and concluding the response estimate

Through the rest of this argument all pricing derivatives are spatial.

* Fine grade: thin jets.
* Rich grade: also thin jets on one vertical derivative, on selected
  labels `H`. In particular recovers Fine when `H` empty.

Two inputs to gaining this grade:
* Directly weakening a pose estimate.
* Recovery via transfer (`Lush`).

It propagates through time-integral operators, reduced div and watch
(which use horizontal derivatives only); `Performs`, `PlusTab`.
All these estimates in a geometry with pose bounds, `Vivid`.

* `DayFine`, `DayRich`: fine and rich through the day.
  `proposed_price`, `branch_price`, `branchKick_price`: propagation to predictions
  (both grades; low readout always uses rich recovery). After applying
  marks, only Fine propagates.
* Stress approximation and residue estimate. A marked branch
  predicts actual stress to within a multiple of `err` when using `nominal`.
  Changing the *unmarked* contribution by changing velocity
  is Lipschitz in Fine. So, if velocity leakage and `err` are tiny,
  `defect` is tiny and
  the corrected candidate has tiny residue (`residue_price`).
* Oscillation leakage. Given a rich price on `nominal`, we can
  price both the velocity switch and the change in score.
* Postproduction. Use these estimates to close the a priori bound on
  the reduced state; return to the original equations and conclude.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureLaw.Stage

open Analysis.AsymptoticField Set Relay Filter Topology
open scoped Interval FastCol Matrix Matrix.Norms.Elementwise Quick

variable [Scale] [Params]

/-! ## Rich prices and recovery -/

section

abbrev thinRate (T : Set 𝓡) := Drum.space T thin ∅ 0

lemma thinBid (T : Set 𝓡) : (thinRate T).Bid 0 bandwidth :=
  .thin (Real.exp_pos _) (fun _ => subset_rfl)

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

abbrev Fine (b : Board) (T : Set 𝓡) :=
  Tab (Y := E) ((thinRate T).box b)

abbrev Rich (b : Board) (T : Set 𝓡) (H : Set AsymptoticVector3) :=
  Extra (E := E) (thinRate T) b H (asymptoticUnitVec 2)

abbrev RichSpatial (Ω H : Set AsymptoticVector3) :=
  PlusTab (E := E) (Kernel.band Ω) H (asymptoticUnitVec 2)

variable {b : Board} {T : Set 𝓡} {Ω H A : Set AsymptoticVector3} {f : FieldOn E} {a : ℝ} {d : Stage}

lemma rich_static {f : AsymptoticVector3 → E} (h : RichSpatial b.Ω H f a) (hb : b.OK) :
    Rich b T H (fun p => f p.2) a :=
  PlusTab.static (d := thinRate T) h hb

section
variable [ModelVectorSpace E E₀]

lemma Fine.rich (h : Fine b T f a) (hb : b.OK) : Rich b T ∅ f a :=
  PlusTab.of_thin hb.isOpen h (fun _ _ _ hx => hx.elim)

lemma pose_spatial {f : AsymptoticVector3 → E} (h : Tab (Kernel.roots Ω A) f a)
    (ho : IsOpen Ω) (hh : H ⊆ A) :
    RichSpatial Ω H f (budget * a) := by
  have q : Fee ((Kernel.roots Ω A).window H) 0 (asymptoticUnitVec 2) budget := by
    exact Fee.ball (Real.exp_pos _) fun _ _ hx _ hv => Or.inr ⟨hh hx.2, hv⟩
  exact PlusTab.restrict ⟨ho, h.mono (le_mul_of_one_le_left h.nonneg (one_le_cost _)),
      (h.window H).charge ho q⟩
    ⟨subset_rfl, subset_rfl, fun _ _ => Or.inl, .inr (.inl rfl)⟩ ho subset_rfl

lemma pose_rich (h : Tab ((d.pose T).box b) f a) (hb : b.OK) (hh : H ⊆ d.v.active) :
    Rich b T H f (budget * a) :=
  PlusTab.of_slice hb h.reg (mul_nonneg (Real.exp_pos _).le h.nonneg) (fun _ _ => rfl)
    (fun _ ht hu => pose_spatial (h.slice hu ht) hb.openΩ.isOpen hh)

end

/-- Rates for RF recovery. Parameterized to work for day or low. -/
structure Vivid (d : Stage) (b : Board) (T : Set 𝓡) (g : Vie) : Prop where
  board : b.OK
  drum : (thinRate T).OK b
  vie : g.OK b
  steady : ∀ t ∈ T, Steady b.Ω thin (g.shot t).Y
  Y : Tab ((d.pose T).box b) g.Y budget
  L : Tab ((d.pose T).box b) g.L budget
  B : Tab ((d.pose T).box b) g.B budget
  density : Tab ((d.pose T).box b) g.density budget
  inverse : Tab ((d.pose T).box b) g.density⁻¹ budget

namespace Vivid
variable {g : Vie}

lemma ofRate (hb : b.OK) (hd : (thinRate T).OK b) (hv : g.OK b)
    (hs : ∀ t ∈ T, Steady b.Ω thin (g.shot t).Y)
    {m : Drum} (hr : g.Rate (m.box b) a) (hd' : m.Gives (d.pose T)) (hp : a ≤ budget) :
    Vivid d b T g :=
  ⟨hb, hd, hv, hs, (hr.Y.restrict hd'.box).mono hp, (hr.L.restrict hd'.box).mono hp,
   ((hr.A.transpose.sub hr.A).restrict hd'.box).mono (max_le hp hp),
   (hr.density.restrict hd'.box).mono hp, (hr.inverse.restrict hd'.box).mono hp⟩

variable (l : Vivid d b T g)
include l
variable {s t : 𝓡}

lemma lush (ht : t ∈ T) : Kernel.Lush (g.shot t) b.Ω d.v.active :=
  have hu := l.drum.subset ht
  ⟨l.vie.shot hu, l.board.openΩ, l.steady t ht, l.Y.slice hu ht, l.L.slice hu ht,
    l.density.slice hu ht, l.inverse.slice hu ht⟩

lemma recover [Projection] [GateTheory] {m : VF} (hm : Fine b T m a) (hp : b.Payload m) :
    Rich b T d.v.active (g.tr b.Ω m) (cost 802.2 * a) := by
  refine PlusTab.of_slice l.board ((l.vie.tr_vie l.board).reg hp)
    (mul_nonneg (Real.exp_pos _).le hm.nonneg) (fun _ _ => rfl) fun t ht hu => ?_
  exact (l.lush ht).fruit.recover (hp.source hu).tucked (hm.slice hu ht)

abbrev cap := budget * budget

omit l [Scale] in
lemma cap_one : 1 ≤ cap := one_le_mul_of_one_le_of_one_le (one_le_cost _) (one_le_cost _)

variable (hh : H ⊆ d.v.active)
include hh

lemma lantern : Rich b T H g.L cap := pose_rich l.L l.board hh

variable [HarmonicTransfer.FarApart] {v : VF}

lemma bay (hs : s ∈ T) (hv : Rich b T H v a) :
    Rich b T H (g.L.bay s v) (cost 802.11 * a) :=
  (Performs.bay.extra l.board l.drum hs cap_one (l.lantern hh) hv).mono (by trop [hv.nonneg])

lemma scan {W : Sq} (hs : s ∈ T) (ht : t ∈ T)
    (hw : Rich b T H W cap) (hv : Rich b T H v a) :
    RichSpatial b.Ω H (scan g s t (g.L.bay s v) W) (cost 802.12 * a) := by
  have ll := l.lantern hh
  have hr := Performs.red.extra l.board l.drum ht cap_one ll hw
  have p := (l.bay hh hs hv).watch (thinBid T) hr ll
  exact (PlusTab.interval (d := thinRate T) p l.board l.drum hs ht).mono (by trop [hv.nonneg])

lemma through {W : Sq} (hs : start ∈ T) (hw : Rich b T H W a) :
    Rich b T H (through g W) (cost 802.11 * a) := by
  have ll := l.lantern hh
  have hr := Performs.red.extra l.board l.drum hs cap_one ll hw
  exact (Performs.passive.extra l.board l.drum hs cap_one ll
    (hr.divT (thinBid T) ll (pose_rich l.density l.board hh)
      (pose_rich l.inverse l.board hh))).mono (by trop [hw.nonneg])

lemma swirl (hs : start ∈ T) (hv : Rich b T H v a) :
    Rich b T H (g.swirl v) (cost 802.11 * a) :=
  (Performs.passive.extra l.board l.drum hs cap_one (l.lantern hh)
    ((pose_rich l.B l.board hh).mulVec hv)).mono (by trop [hv.nonneg])

end Vivid

variable {r : Cut}

namespace Whole
variable (s : Whole d r)
include s

lemma vivid [HarmonicTransfer.FarApart] : Vivid d d.v.b span r.v.g := by
  have t : thin ⊆ hor (cost 545) := hor_subset (by trop)
  refine Vivid.ofRate s.venue_board s.thinDrumOK s.clear.vie
    (fun _ ht => s.clear.move.steady (span_wide ht) t) s.clear.rate
    ⟨span_wide, fun _ => empty_subset _, fun _ _ => Or.imp (fun h => t h)
      (And.imp_right (fun h => ball_subset (by trop) h)), .inr (.inl rfl)⟩ (by trop)

lemma lowPose : (d.pose d.late).Gives (d.pose d.low.span) :=
  ⟨s.lowLate, fun _ => subset_rfl, fun _ => subset_rfl, .inr (.inl rfl)⟩

lemma lowRates : Vivid d d.b d.low.span d.g :=
  have h : d.low.span ⊆ d.all := s.useLoop
  Vivid.ofRate s.board
    ⟨ordConnected_Icc, h.trans s.span, fun _ ht => s.short _ (h ht), fun _ _ _ hv => hv.elim⟩
    s.vie (fun _ ht => s.late_move.steady (s.lowLate ht) subset_union_left) s.pose s.lowPose le_rfl

lemma cut :
    ((d.pose d.late).box d.b).Gives ((d.pose span).box d.v.b) :=
  ⟨s.stage, preimage_mono s.open_day, fun _ => subset_rfl, .inr (.inl rfl)⟩

end Whole

/-! ## Propagation to predicted readings and kicks -/

abbrev DayFine (d : Stage) := Fine (E := E) d.v.b span

abbrev DayRich (d : Stage) := Rich (E := E) d.v.b span

lemma toThin (h : Tab (mixedBox d) f a) : DayFine d f a :=
  h.restrict (reduceFrame subset_rfl (fun _ => subset_union_left))

abbrev ThinBand (d : Stage) (f : FieldOn E) := Banded d.v.b span thin f

lemma mixed_thin (h : Mixed d f) : ThinBand d f := ⟨_, toThin h.choose_spec⟩

end

open Vivid (cap)
variable {H : Set AsymptoticVector3}
namespace Campaign
variable [Campaign]

lemma actor (hh : H ⊆ d.v.active) (i) :
    DayRich d H (F.actor i) cap :=
  pose_rich ((host.film.actor.tab i).restrict whole.cut) bd hh

lemma modulator_price (i) : DayFine d (fun p => modulator i p.2) budget :=
  (Tab.static (d := thinDrum) ((host.film.mark.tab i).sub (.const 1))).mono
    (max_le le_rfl ((norm_one (α := 𝓡)).le.trans (one_le_cost _)))

variable [HarmonicTransfer.FarApart]

lemma input_price (hh : H ⊆ d.v.active) (i) :
    RichSpatial d.Ω H (F.input c.signal i) (cost 802.11 * c.size) := by
  have ho := bd.openΩ.isOpen
  have hp := host.film.pin
  have q := contest.ok
  have hm := ((hp.mul ((Bill.varies q.varies q.signal).pull Change.id.snd)).total ho).tab i
  exact (pose_spatial hm ho hh).mono (by trop [size_nn, host.panel.signal_size])

variable {v : VF} {M : ℝ}

lemma run_price (hh : H ⊆ d.v.active) (hv : DayRich d H v M) (i) :
    RichSpatial d.Ω H (dayRead (r.v.g.L.bay start v) i) (cost 802.12 * M) :=
  whole.vivid.scan hh start_span finish_span
    (pose_rich ((host.film.sensor.tab i).restrict whole.cut) bd hh) hv

lemma low_price :
    Fine d.b d.low.span z.m (cost 546 * fuel) :=
  (Banded.restrict z.ms ok.useLoop subset_union_left).reprice ok.board ok.thick_thin
    (mul_nonneg (Real.exp_pos _).le fuel_nn)
    (fun _ hp => tune.bound _ ⟨ok.useLoop hp.1, hp.2⟩)

variable [Projection] [GateTheory]

lemma low_recover :
    Rich d.b d.low.span d.v.active lowNominal (cost 802.21 * fuel) :=
  ((pose_rich (tune.spray.pose.restrict whole.lowPose.box) ok.board subset_rfl).add
    (whole.lowRates.recover low_price (z.payload ok))).mono (by trop [fuel_nn])

lemma read_price (hh : H ⊆ d.v.active) (i) :
    RichSpatial d.Ω H (lowRead i) (cost 802.22 * fuel) :=
  (whole.lowRates.scan hh ⟨le_rfl, d.low.order⟩ ⟨d.low.order, le_rfl⟩
    (pose_rich ((host.film.sensor.tab i).restrict whole.lowPose.box) ok.board hh)
    (low_recover.restrict .refl ok.board.isOpen (preimage_mono hh))).mono (by trop [fuel_nn])

/-- Both channels of input; one will be zero. -/
abbrev pot := c.size ⊔ fuel

lemma recover {m} (hm : DayFine d m M) (hp : d.v.b.Payload m) :
    DayRich d d.v.active (r.v.g.vo d.Ω team.Q m) (cost 802.21 * (c.size ⊔ M)) :=
  ((pose_rich contest.incident bd subset_rfl).add (whole.vivid.recover hm hp)).mono
    (by trop [size_nn, hm.nonneg])

lemma proposed_price (hh : H ⊆ d.v.active) (hv : DayRich d H v M) (i) :
    RichSpatial d.Ω H (proposed v i) (cost 802.22 * (pot ⊔ M)) :=
  (((run_price hh hv i).add (read_price hh i)).add (input_price hh i)).mono
    (by trop [size_nn, fuel_nn, hv.nonneg])

lemma branch_price (hh : H ⊆ d.v.active) (hv : DayRich d H v M) (i) :
    DayRich d H (branch v i) (cost 802.23 * (pot ⊔ M)) :=
  ((rich_static (T := span) (proposed_price hh hv i) bd).smul (actor hh i)).mono
    (by trop [hv.nonneg, size_nn, fuel_nn])

lemma branchKick_price (hh : H ⊆ d.v.active) (hv : DayRich d H v M) (i) :
    DayRich d H (branchKick v i) (cost 802.24 * (pot ⊔ M)) :=
  (whole.vivid.through hh start_span (branch_price hh hv i)).mono
    (by trop [hv.nonneg, size_nn, fuel_nn])

lemma unmarked_price (hv : DayFine d v M) :
    DayFine d (unmarked v) (cost 802.24 * (pot ⊔ M)) :=
  (Tab.total bd.isOpen (st_branch hv.reg)
    (fun i => (branch_price (empty_subset _) (hv.rich bd) i).tab)).mono
    (by trop [hv.nonneg, size_nn, fuel_nn, host.film.size])

lemma ripple_price (hv : DayFine d v M) :
    DayFine d (ripple v) (cost 802.24 * (pot ⊔ M)) :=
  (Tab.total bd.isOpen (st_modulator.static.smul (st_branch hv.reg))
    (fun i => (modulator_price i).smul (branch_price (empty_subset _) (hv.rich bd) i).tab)).mono
    (by trop [hv.nonneg, size_nn, fuel_nn, host.film.size])

lemma osc_price (hv : DayFine d v M) :
    DayFine d (osc v) (cost 802.25 * (pot ⊔ M)) :=
  (whole.vivid.through (empty_subset _) start_span
    ((ripple_price hv).rich bd)).tab.mono
      (by trop [hv.nonneg, size_nn, fuel_nn])

end Campaign

/-! ## Stress approximation -/

namespace Campaign
variable [Campaign] [HarmonicTransfer.FarApart]
variable {v u : VF} {M : ℝ} {x : AsymptoticVector3} {p : Event}

lemma proposed_dist (hv : RegularOn v d.v.b.dom) (hu : RegularOn u d.v.b.dom)
    (h : DayFine d (v - u) M) (i) (hx : x ∈ d.Ω) :
    ‖proposed v i x - proposed u i x‖ ≤ cost 802.12 * M := by
  have a := (Performs.red.natural bd closes g.regL).reg (st_sensor.slice i)
  have e := ((natural_integrate bd opens).duct.comp
    ((g.duct_watch bd a).comp bay.duct)).sub hv hu
      (show (finish, x) ∈ d.v.b.dom from ⟨closes, hx⟩)
  simp only [proposed, Pi.add_apply, add_sub_add_right_eq_sub]
  exact le_of_eq_of_le (congrArg _ e.symm)
    ((run_price (empty_subset _) (h.rich bd) i).tab.norm hx trivial)

variable [Projection] [GateTheory]

/-! First propagate some finite thin prices to the fields involved;
needed both for panel candidacy and interpolation. -/

lemma preparedNominal : ThinBand d nominal :=
  ⟨_, (recover (mixed_thin mixed_reduced).choose_spec reduced_payload).tab⟩

lemma prepared : ThinBand d candidate :=
  ⟨_, (mixed_thin mixed_reduced).choose_spec.add (osc_price preparedNominal.choose_spec)⟩

variable [NearlyInternal.ColKernelTheory]

lemma nearly : DayFine d (sight - nominal) (cost 812.48 * err) :=
  ((mixed_thin mixed_sight).sub preparedNominal).reprice bd ok.thick_thin
    (mul_nonneg (Real.exp_pos _).le err_nn) (fun _ => sight_close)

lemma masked {i} (h : Label i x) :
    ‖F.mark i x * (actual i x - proposed nominal i x)‖ ≤ cost 812.52 * err := by
  by_cases e : F.mark i x = 0
  · rw [e, zero_mul, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le err_nn
  rw [← sub_add_sub_cancel (actual i x) (proposed sight i x) _]
  trop [err_nn, (host.film.mark.tab i).norm h.1 trivial, excitation h e,
    proposed_dist mixed_sight.reg nominal_reg nearly i h.1]

lemma branch_approximation (hv : RegularOn v d.v.b.dom)
    (h : DayFine d (v - nominal) M) (i) (hp : p ∈ daySlab d) :
    ‖(F.mark i p.2 * actual i p.2) • F.actor i p -
      modulator i p.2 • branch nominal i p - branch v i p‖ ≤
      cost 812.53 * err ⊔ cost 802.13 * M := by
  unfold branch
  rw [smul_smul, ← sub_smul, ← sub_smul]
  by_cases e : F.actor i p = 0
  · rw [e, smul_zero, norm_zero]
    exact le_sup_of_le_right (mul_nonneg (Real.exp_pos _).le h.nonneg)
  have ma := masked (i := i) (x := p.2) ⟨hp.2, p.1, hp.1, e⟩
  have eq (m u v w : 𝓡) : m * u - (m - 1) * v - w = m * (u - v) - (w - v) := by ring
  rw [modulator, Pi.sub_apply, Pi.one_apply, eq]
  trop [err_nn, h.nonneg, ma, proposed_dist hv nominal_reg h i hp.2,
    (actor subset_rfl i).tab.norm (day hp) hp.1]

/-- Approximate the actual stress by the oscillation on nominal
velocity plus the mean on a new trial velocity. Two uses: `stress`
(no change of velocity) and `defect_price` (the actual switch).
A later interpolation turns this pointwise price into a Fine price. -/
lemma approximation (hv : RegularOn v d.v.b.dom)
    (h : DayFine d (v - nominal) M) (hp : p ∈ daySlab d) :
    ‖S p - ripple nominal p - unmarked v p‖ ≤
      cost 812.54 * err ⊔ cost 802.14 * M := by
  have d := day hp
  have ha := store_picture.varies (whole.stage d)
  have hb := (st_modulator.varies hp.2).smul ((st_branch nominal_reg).varies d)
  have hc := (st_branch hv).varies d
  rw [S, ripple, unmarked, ← total_sub ha hb, ← total_sub (ha.sub hb) hc]
  exact (norm_total_le ((ha.sub hb).sub hc) (fun i => branch_approximation hv h i hp)).trans
    (by trop [err_nn, h.nonneg, host.film.size])

lemma stress (hv : DayFine d nominal M) (hp : p ∈ daySlab d) :
    ‖S p‖ ≤ cost 812.54 * err ⊔ cost 802.24 * (pot ⊔ M) := by
  have h : DayFine d (nominal - nominal) 0 := by rw [sub_self]; exact Tab.zero
  have e := approximation hv.reg h hp
  conv_lhs =>
    rw [← sub_add_cancel (S p) (ripple nominal p), ← sub_add_cancel
      (S p - ripple nominal p) (unmarked nominal p)]
  trop [err_nn, hv.nonneg, e, (unmarked_price hv).norm (day hp) hp.1,
    (ripple_price hv).norm (day hp) hp.1]

lemma defect_price (h : DayFine d (alt - nominal) M) :
    DayFine d defect (cost 812.54 * err ⊔ cost 802.14 * M) :=
  Banded.reprice
    ⟨_, ((mixed_thin mixed_S).choose_spec.sub (ripple_price preparedNominal.choose_spec)).sub
      (unmarked_price (recover prepared.choose_spec candidate_payload).tab)⟩
    bd ok.thick_thin (le_sup_of_le_right (mul_nonneg (Real.exp_pos _).le h.nonneg))
    (fun _ => approximation alt_reg h)

lemma residue_price (h : DayFine d (alt - nominal) M) :
    DayFine d residue (cost 812.55 * err ⊔ cost 802.15 * M) := by
  have hv : DayFine d (sight - alt) (cost 812.48 * err ⊔ M) := by
    rw [← sub_sub_sub_cancel_right sight alt nominal]
    exact nearly.sub h
  have hs := whole.vivid.swirl (empty_subset _) start_span (hv.rich bd)
  have hw := whole.vivid.through (empty_subset _) start_span ((defect_price h).rich bd)
  exact slab_eq ((((toThin small).add hs.tab).sub hw.tab).mono (by trop [err_nn, h.nonneg]))
    bd residue_reg (fun _ => replay)

end Campaign

end

/-! ## Oscillatory leakage

An oscillatory field is almost invisible both to probing and to transfer:
sum the single-branch bounds using regular families.
Here only the unmarked factor on each branch needs rich pricing; the
mask needs a small vertical primitive and horizontal constancy.

`spectral`: modulators pass through reduction and kick, giving an
oscillatory decomposition of `osc`.
`hidden`: charge the leakage of the sum on a slice.
`leakage`, `invisible`: our two leakage bounds.

We finish by applying Panel stability and bootstrapping the sup bound.
-/

namespace Campaign
variable [Campaign]

variable {p : Event}

lemma pass_through {W : Sq} {m : AsymptoticVector3 → 𝓡}
    {a} (hm : Wisp d.Ω m a) (hw : RegularOn W d.v.b.dom)
    (hp : p ∈ d.v.b.dom) :
    through r.v.g (fun q => m q.2 • W q) p = m p.2 • through r.v.g W p := by
  have hr := red.reg hw
  refine Eq.trans (pass.congr ?_ hp) (pass.scale ((g.duct_divT bd).reg hr) m hp)
  refine EqOn.trans ((g.duct_divT bd).congr (red.scale hw m)) ?_
  rintro ⟨t, x⟩ hx
  exact (g.shot hx.1).divT_wisp bd.openΩ hm (reg_slice hr hx.1) hx.2

variable [Projection] {v : VF}

lemma spectral (hv : RegularOn v d.v.b.dom) (hp : p ∈ d.v.b.dom) :
    osc v p = total fun i => modulator i p.2 • branchKick v i p :=
  (through_flow.total (st_modulator.static.smul (st_branch hv)) hp).trans
    (congrArg _ (funext fun i =>
      pass_through (host.film.wisp i) ((st_branch hv).slice i) hp))

lemma tally :
    c.score d.v team candidate =
      c.score d.v team reduced + c.score d.v team (osc nominal) :=
  ok.venue.score_add contest.ok.instant contest.probe.reg reduced_payload (osc_payload nominal_reg)

variable [GateTheory] [HarmonicTransfer.FarApart] {t : 𝓡} {M : ℝ}

lemma hidden (hv : DayRich d d.v.active v M) (ht : t ∈ span) :
    ‖Spool.test d.v team (slice (osc v) t)‖ ≤ (cost 803.75)⁻¹ * (pot ⊔ M) ∧
    Tab (Kernel.band d.Ω) ((r.v.g.shot t).tr d.Ω (slice (osc v) t))
      ((cost 803.75)⁻¹ * (pot ⊔ M)) := by
  have hu := ok.venue.span ht
  let f i := slice (branchKick v i) t
  let A := cost 802.24 * (pot ⊔ M)
  have rich i : RichSpatial d.Ω d.v.active (f i) A :=
    (branchKick_price subset_rfl hv i).slice bd hu ht
  have support i : Inside d.Ω (d.v.W ∩ d.v.active) (f i) :=
    support_branchKick v i t hu
  have active i := (support i).mono inter_subset_right
  have tucked i : Tucked d.Ω (f i) :=
    ⟨_, ok.venue.outer, ok.venue.workspace, (support i).mono inter_subset_left⟩

  have st : Store d.Ω (fun i => modulator i • f i) :=
    st_modulator.smul ((st_branchKick hv.tab.reg).atTime (.const t) (fun _ => hu))
  have ins i := ((support i).mono inter_subset_left).smul (modulator i)
  have dec : EqOn (slice (osc v) t) (fun x => total fun i => modulator i x • f i x) d.Ω :=
    fun _ hx => spectral hv.tab.reg ⟨hu, hx⟩

  -- Sum the single-wisp leakage prices.
  constructor
  · have probe := pose_spatial contest.probe bd.openΩ.isOpen subset_rfl
    refine (ok.venue.test_total probe.tab.reg st ins dec (fun i =>
      ok.venue.test_osc (host.film.wisp i) probe.tab.reg
        ⟨(rich i).tab.reg, tucked i⟩ (probe.dot (rich i)).nonneg ?_)).trans ?_
    · intro x hx
      have h := probe.dot (rich i)
      by_cases hk : x ∈ d.v.active
      · exact h.extra.norm hx ⟨trivial, hk⟩
      have hs : Inside d.Ω d.v.active (fun x => team.probe x ⬝ᵥ f i x) :=
        .of_zero fun _ hx hn => by rw [(active i).zero_at hx hn, dotProduct_zero]
      rw [(hs.cd h.isOpen whole.closed _).zero_at hx hk, norm_zero]
      exact h.nonneg
    · trop [hv.nonneg, size_nn, fuel_nn, host.film.size]
  · exact (ok.venue.tr_total (g.shot hu) st ins dec (fun i =>
      (whole.vivid.lush ht).fruit.kill whole.closed (tucked i) (active i)
        (rich i) (host.film.wisp i))).mono
      (by trop [hv.nonneg, size_nn, fuel_nn, host.film.size])

lemma invisible (hv : DayRich d d.v.active v M) :
    ‖c.score d.v team (osc v)‖ ≤ (cost 803.75)⁻¹ * (pot ⊔ M) :=
  (hidden hv contest.ok.instant).1

lemma leakage (hv : DayRich d d.v.active nominal M) :
    DayFine d (alt - nominal) ((cost 803.75)⁻¹ * (pot ⊔ M)) := by
  refine Tab.of_slice bd (alt_reg.sub nominal_reg)
    (by trop [size_nn, fuel_nn, hv.nonneg]) (fun _ _ => rfl) (fun t ht hu => ?_)
  exact (hidden hv ht).2.congr bd.openΩ.isOpen
    (fun x hx => switch (show (t, x) ∈ d.v.b.dom from ⟨hu, hx⟩))

end Campaign

/-! ## Postproduction

Here is the closing bootstrap, for a bound M on `reduced` (also covering
the `pot`, i.e. contest and particular input sizes):

* `promote`: `nominal` is rich at cost [802.3] M, by recovery.
* Velocity and probe leakage ≤ M / [803.7]. Thus the candidate
  residue is tiny even in grade 7.
* `fund`: pay sizes and candidate residue only. Stability gives
  a new bound for the candidate on this scale.
* `demote`: within this valuation, `nominal` has *fine* regularity:
  subtract velocity leakage from candidate velocity.
* `osc` now prices out at this lower valuation too, by mere fine
  propagation! Thus `reduced` has this new valuation minus a few
  [802.3] losses, still much smaller than the leakage gain.

Absorb to give the final `reduced` price. Then transfer the score,
bound stresses and price the restored piece at ordinary high cost.
-/

namespace Campaign
variable [Campaign]

/-- Candidate (Panel) error. -/
def lapse (M : ℝ) := cost 812.6 * err ⊔ (cost 803.6)⁻¹ * M

def fund (M : ℝ) := pot ⊔ lapse M

/-- Goal price e.g. for `reduced`. -/
def finalBill := cost 802.5 * pot ⊔ cost 812.7 * err

structure Ceiling (M : ℝ) : Prop where
  allowance : pot ≤ M
  bound : ∀ p ∈ daySlab d, ‖reduced p‖ ≤ M

lemma cash : 0 ≤ pot := le_sup_of_le_left size_nn

lemma reserve (M) : pot ≤ fund M := le_sup_left
lemma claim_lapse (M) : lapse M ≤ fund M := le_sup_right
lemma payable (M) : 0 ≤ lapse M :=
  le_sup_of_le_left (mul_nonneg (Real.exp_pos _).le err_nn)

variable [HarmonicTransfer.FarApart]

lemma funded : pot ≤ finalBill := by
  unfold finalBill; trop [cash]

variable [Projection] [GateTheory]

namespace Ceiling
variable {M : ℝ} (h : Ceiling M)
include h

omit [HarmonicTransfer.FarApart] [Projection] [GateTheory] in
lemma nonneg : 0 ≤ M := cash.trans h.allowance

lemma promote :
    DayRich d d.v.active nominal (cost 802.3 * M) :=
  (recover ((mixed_thin mixed_reduced).reprice bd ok.thick_thin h.nonneg h.bound)
    reduced_payload).mono (by trop [size_nn, fuel_nn, h.allowance])

lemma leak :
    DayFine d (alt - nominal) ((cost 803.7)⁻¹ * M) :=
  (leakage h.promote).mono (by trop [cash, h.allowance])

variable [NearlyInternal.ColKernelTheory]

lemma valid : P.Candidate d.v r c team candidate (lapse M) :=
  ⟨⟨_, prepared.choose_spec.to_body bd subset_rfl 0 one_le_bandwidth le_rfl
      (fun _ => subset_rfl)⟩, support_candidate,
   ((residue_price h.leak).to_body bd subset_rfl 7 one_le_bandwidth le_rfl
     (fun _ => subset_rfl)).mono (by unfold lapse; trop [h.nonneg, err_nn])⟩

lemma subsidy : DayFine d candidate (cost 697 * fund M) :=
  (((contest.stable _ _ h.valid).1).restrict
    (reduceFrame subset_rfl (fun _ => subset_rfl))).mono (by
      unfold fund; trop [size_nn, fuel_nn, payable M])

omit [Projection] [GateTheory] [NearlyInternal.ColKernelTheory] in
lemma bill_le : (cost 803.7)⁻¹ * M ≤ lapse M :=
  le_sup_of_le_right (by trop [h.nonneg])

lemma demote : DayFine d nominal (cost 802.3 * fund M) := by
  rw [← sub_sub_self alt nominal]
  exact ((recover h.subsidy candidate_payload).tab.sub h.leak).mono
    (by trop [size_nn, fuel_nn, h.nonneg, reserve M, h.bill_le.trans (claim_lapse M)])

lemma discount : DayFine d reduced (cost 802.4 * fund M) := by
  have e : reduced = candidate - osc nominal := (add_sub_cancel_right _ _).symm
  rw [e]
  exact (h.subsidy.sub (osc_price h.demote)).mono (by trop [cash, reserve M])

lemma win : c.Win d.v team w.m (cost 697 * lapse M) := by
  unfold Contest.Win
  rw [← score, ← sub_eq_of_eq_add tally, sub_right_comm]
  have hs : ‖c.score d.v team candidate - c.target‖ ≤
      c.tol ⊔ cost 697 * lapse M := (contest.stable _ _ h.valid).2
  trop [hs, invisible h.promote, h.bill_le, size_nn, fuel_nn, h.allowance, contest.ok.tol]

end Ceiling

variable [NearlyInternal.ColKernelTheory]

lemma close : Ceiling finalBill := by
  refine ⟨funded, (AbsorptionTest.boundsOn (fun p => ‖reduced p‖) _).absorb_max
    (q := (cost 803.5)⁻¹) (cash.trans funded) (inv_lt_one_of_one_lt₀ (by trop))
    ⟨_, fun _ hp => mixed_reduced.choose_spec.norm (day hp) hp.1⟩
    (fun M hM hb p hp => ?_)⟩
  have h : Ceiling M := ⟨funded.trans hM.le, hb⟩
  exact (h.discount.norm (day hp) hp.1).trans (by
    unfold fund lapse finalBill; trop [cash, err_nn, h.nonneg])

lemma finish_win : c.Win d.v team w.m
    ((cost 803.2)⁻¹ * fuel ⊔ cost 812.8 * err) := by
  have h := close.win
  unfold Contest.Win at *
  exact h.trans (by unfold lapse finalBill; trop [contest.ok.tol, size_nn, fuel_nn, err_nn])

lemma end_stress (p) (hp : p ∈ daySlab d) :
    ‖S p‖ ≤ cost 812.71 * (pot ⊔ err) :=
  (stress close.promote.tab hp).trans (by unfold finalBill; trop [cash, err_nn])

lemma late_bound (p) (hp : p ∈ daySlab d) :
    ‖w.m p‖ ≤ cost 812.8 * (c.size ⊔ fuel ⊔ err) := by
  have h := close.bound p hp
  unfold finalBill at h
  have g := restored (by trop [cash, err_nn]) end_stress
  rw [show w.m p = reduced p + restore p from (sub_add_cancel _ _).symm]
  trop [h, g.norm (day hp) hp.1, cash, err_nn]

end Campaign

/-! ## Both awards -/

variable [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory]

/-- Fee scale here absorbs Picard residuals. -/
abbrev totalError (e a : ℝ) := e ⊔ (cost 814)⁻¹ * a

structure Prize {σ : Type} (d : Stage) (c : Contest σ)
    (s : Team) (u : Root) (t : 𝓡) (e a : ℝ) : Prop where
  coarse : d.desk.Le u.m (Stage.fee * (c.size ⊔ a ⊔ e))
  early : d.Before u t (cost 547 * a ⊔ Stage.fee * e)
  win : c.Win d.v s (d.pull u.m) ((cost 803.1)⁻¹ * a ⊔ Stage.fee * e)

variable {e : ℝ} {u : Root} {t : 𝓡}

namespace Campaign

/-- Put back the particular solution. -/
lemma returnPrize [Projection] [GateTheory] [Campaign]
    (hm : EqOn (d.pull u.m) (w.m + z.m) (d.b.slab d.all))
    (he : 0 ≤ e) (herr : err = totalError e fuel)
    (hi : fuel = 0 ∨ d.low.b ≤ c.instant)
    (ht : t ∈ d.early)
    (h : ∀ q ∈ d.b.slab d.all, q.1 ≤ t → ‖w.input q‖ ≤ err) :
    Prize d c team u t e fuel where
  coarse := by
    rintro ⟨s, y⟩ ⟨hs, hy'⟩
    obtain ⟨x, hx, rfl⟩ := ok.chart.hat.surjOn hy'
    have hq : (s, x) ∈ d.b.slab d.all := ⟨hs, hx⟩
    change ‖d.pull u.m (s, x)‖ ≤ _
    rw [hm hq, Pi.add_apply]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (sup_le ?_ ?_)
    · rcases le_total s start with hp | hp
      · trop [(pre_bound hq hp).1, size_nn, fuel_nn, err_nn, herr, he]
      · trop [late_bound (s, x) ⟨⟨hp, hs.2.trans whole.end_eq.le⟩, hx⟩,
          size_nn, fuel_nn, err_nn, herr, he]
    · trop [tune.bound _ hq, size_nn, fuel_nn, he]
  early := by
    rintro ⟨s, y⟩ ⟨hs, hy'⟩ hp
    obtain ⟨x, hx, rfl⟩ := ok.chart.hat.surjOn hy'
    have hq : (s, x) ∈ d.b.slab d.all := ⟨hs, hx⟩
    change ‖d.pull u.m (s, x)‖ ≤ _
    rw [hm hq, Pi.add_apply]
    trop [(early ht h _ hq hp).1, tune.bound _ hq, fuel_nn, err_nn, herr, he]
  win := by
    have eq : c.score d.v team (d.pull u.m) = c.score d.v team w.m := by
      refine test_congr (x := slice (d.pull u.m) c.instant) (y := slice w.m c.instant)
        (fun x hx => ?_)
      have hq : (c.instant, x) ∈ d.b.slab d.all :=
        ⟨whole.use_day contest.ok.instant, hx⟩
      have hz : z.m (c.instant, x) = 0 := by
        rcases hi with hi | hi
        · simpa [hi] using tune.bound _ hq
        · exact tune.beat.mute _ hq (fun ht => ht.2.not_ge hi)
      unfold slice
      rw [hm hq, Pi.add_apply, hz, add_zero]
    rw [Contest.Win, eq]
    exact finish_win.trans (sup_le_sup_left (by trop [fuel_nn, err_nn, herr, he]) _)

end Campaign

variable {d : Stage} {r : Cut} {ι κ σ : Type} [Index ι] [Index κ] [Index σ]
omit [HarmonicTransfer.FarApart] [NearlyInternal.ColKernelTheory] in
lemma story {F : Film ι σ} {signal : σ → 𝓡} {w z : Booth d}
    (l : OK d) (hr : F.law d signal (tilt d.desk d.Y u.v) u.S)
    (h : w.Records u) (hz : z.S = 0) :
    EqOn (w - z).S (F.stress d signal ((w - z).M + z.M)) (d.b.slab d.all) := by
  intro q hq
  rw [w.S_sub, hz, sub_zero, h.S hq, hr hq]
  unfold Film.stress
  refine congrArg _ (funext (fun i => ?_))
  have he : F.read d ((w - z).M + z.M) i q.2 =
      F.read d (d.pull (tilt d.desk d.Y u.v)) i q.2 := by
    refine intervalIntegral_congr ?_
    rw [uIcc_of_le l.forward]
    intro t ht
    dsimp only
    rw [Pi.add_apply, w.M_sub z l (p := (t, q.2)) ⟨l.span ht, hq.2⟩, sub_add_cancel,
      h.tilt_eq l (show (t, q.2) ∈ _ from ⟨ht, hq.2⟩)]
  rw [he]

variable [Projection]
variable {P : Panel κ σ} {F : Film ι σ} {c : Contest σ} {s : Team}
  {b : ℝ} {p : Post}

lemma prize [GateTheory] (hh : d.Hosting r P F) (hc : d.Case r P c s)
    (hr : Response d.desk b d.Y (F.law d c.signal) p u)
    (he : d.Pays u e) (hp : d.Compatible p)
    {Q : VF} {a} (hq : d.Spray Q a) (hi : a = 0 ∨ d.low.b ≤ c.instant)
    (ht : t ∈ d.early) (hst : start ≤ t)
    (hpre : ∀ q ∈ d.b.slab d.all, q.1 ≤ t → ‖d.incident p q - Q q‖ ≤ e)
    (hnow : ∀ q ∈ d.b.slab span, ‖(d.incident p q - Q q) - s.Q q‖ ≤ e) :
    Prize d c s u t e a := by
  have g : Whole d r := hh.whole
  obtain ⟨z, hz, hzq⟩ := g.tune hq
  obtain ⟨w, h⟩ := g.record hr
  have hprice q (ha : q ∈ d.b.slab d.all) :
      ‖(w - z).credit q‖ ≤ cost 812.45 * totalError e a := by
    rw [w.credit_sub z g.toOK ⟨g.span ha.1, ha.2⟩]
    have h₀ : ‖w.credit q‖ ≤ _ := h.price g.toOK hr he ha.1 ha.2
    trop [h₀, hz.defect _ ha, hz.spray.nonneg, he.1]
  have hiq q (ha : q ∈ d.b.slab d.all) :
      (w - z).input q = d.incident p q - Q q := by
    rw [w.input_sub z g.toOK ⟨g.span ha.1, ha.2⟩, h.input g.toOK hr ha, hzq]
  have hm q (ha : q ∈ d.b.slab d.all) (hb : q.1 ≤ t) :
      ‖(w - z).input q‖ ≤ totalError e a := by
    rw [hiq q ha]
    exact le_sup_of_le_left (hpre _ ha hb)
  have hn q (ha : q ∈ d.b.slab span) :
      ‖(w - z).input q - s.Q q‖ ≤ totalError e a := by
    rw [hiq q ⟨g.use_day ha.1, ha.2⟩]
    exact le_sup_of_le_left (hnow q ha)
  let : Campaign :=
    ⟨d, r, ι, κ, σ, F, P, c, s, w - z, z, a, totalError e a, hh, hc, hz, le_sup_of_le_left he.1,
      (h.flat g.toOK hr hp).sub g.toOK hz.flat, hprice, fun _ ha hb => hm _ ha (hb.trans hst),
      hn, story g.toOK hr.stress h hz.zeroS⟩
  refine Campaign.returnPrize ?_ he.1 rfl hi ht hm
  change EqOn _ ((w - z).m + z.m) _
  rw [w.m_sub, sub_add_cancel]
  exact h.m.symm

variable [GateTheory]

/-- A priori award for a contest: actual incident approximates a clean
request; play the licensed team. -/
theorem award (hh : d.Hosting r P F) (hc : d.Case r P c s)
    (hr : Response d.desk b d.Y (F.law d c.signal) p u)
    (he : d.Pays u e) (hp : d.Compatible p) (hn : d.Near p s e) :
    d.Award c s u e := by
  have l : OK d := hh.whole.toOK
  have h := prize hh hc hr he hp spray_zero (.inl rfl)
    (l.useLow l.lowStart) le_rfl
    (fun _ hq ht => by simpa using hn.pre _ hq ht)
    (fun _ hq => by simpa using hn.now _ hq)
  have hw : 0 ≤ Stage.fee * e := mul_nonneg (Real.exp_pos _).le he.1
  exact ⟨by simpa [sup_eq_left.mpr hc.ok.nonneg] using h.coarse,
    by simpa [sup_eq_right.mpr hw] using h.early,
    by simpa [sup_eq_right.mpr hw] using h.win⟩

/-- Spray cancellation estimate against a zero-size contest. -/
theorem spray {Q a} (hh : d.Hosting r P F) (hc : d.Case r P c s)
    (hr : Response d.desk b d.Y (F.law d c.signal) p u)
    (hc0 : c.size = 0) (ht : d.low.b ≤ c.instant)
    (he : d.Pays u e) (hp : d.Compatible p) (hq : d.Spray Q a)
    (hn : ∀ x ∈ d.b.slab d.all, ‖d.incident p x - Q x‖ ≤ e) :
    d.Rinse c s u a e := by
  have g : Whole d r := hh.whole
  have now q (ha : q ∈ d.b.slab span) :
      ‖(d.incident p q - Q q) - s.Q q‖ ≤ e := by
    have hmem : q ∈ d.v.b.dom := ⟨g.venue.wide (span_wide ha.1), ha.2⟩
    have hz := hc.incident.norm hmem ha.1
    rw [hc0, mul_zero, norm_le_zero_iff] at hz
    rw [hz, sub_zero]
    exact hn _ ⟨g.use_day ha.1, ha.2⟩
  have h := prize hh hc hr he hp hq (.inr ht)
    (g.useLow ⟨d.low.order, le_rfl⟩) g.lowStart.2 (fun _ ha _ => hn _ ha) now
  exact ⟨by simpa [hc0, sup_eq_right.mpr hq.nonneg] using h.coarse, h.early, h.win⟩

end PressureFeedback.PressureLaw.Stage

end

end OAI.MathematicalPhysics.NavierStokes
