module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APILoad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading.Estimate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Gauge.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Lifted cargo for peel

Proofs for `RigAPI`, `LadingAPI` (ADS seed). All using the common rectangle
lift (`Lift`, `Estimate`). This file:

* boost (`warm`), stability at the boost scale;
* the K comparison on the fore sector (`Data.stock`);
* inserting the actual exterior (`Cargo.laden`).

In both exterior cases we prepare the compact end metric first. In the
actual case we join it negligibly to a stationary model through scri,
producing negligible equation error. No such model needed on compacta
in positive reciprocal radius: mild (C⁰) matching with K suffices for lifting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Matrix Ultra CEFE
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {D : Deck} {b : Pattern} {x₀ z₀ : V 4} {x z : Hy (V 4)}

/-! ## Scale conveniences -/

section
variable [Request] [Design] [Scene]

lemma h_small : h ≺ 1 := by
  intro e
  exact d_small (e.trans (.of_le (.of_forall h_pos.le) (.of_forall h_lt_d.le)))

lemma h_huge : Huge 0 h⁻¹ := by
  intro x hx
  obtain ⟨c, hc⟩ := std_zero_iff.mp hx
  have hn : Near (𝓝 0) (c * h) := by
    simpa only [mul_zero] using (Near.const c).mul (near_zero_iff.mpr h_small)
  filter_upwards [hc, hn.ev_lt (.const 1) zero_lt_one] with _ hc hc'
  rw [hc, ← one_div]
  exact (lt_div_iff₀ h_pos).mpr hc'

lemma loss_small {a : ℝ} (ha : 0 < a) : h ^ a ≺[loss] 1 := by
  have e [UIdx] : h⁻¹ ^ (-a) = h ^ a := by
    rw [Real.inv_rpow h_pos.le, Real.rpow_neg h_pos.le, inv_inv]
  simpa only [Real.rpow_zero, e] using
    (h_huge.rpow_lt_rpow (.const (-a)) (.const 0)).mpr (.of_forall (neg_neg_of_pos ha))

lemma loss_small_nat {a : ℕ} (ha : 0 < a) : h ^ a ≺[loss] 1 := by
  simpa only [Real.rpow_natCast] using loss_small (Nat.cast_pos (α := ℝ) |>.mpr ha)

lemma loss_h : h ≺[loss] 1 := by simpa using loss_small (a := 1) zero_lt_one

lemma freq : 1 ≲[loss] nick⁻¹ := by
  refine .of_le (.of_forall zero_le_one) (.of_forall ?_)
  intro
  apply one_le_inv₀ ((Real.rpow_pos_of_pos h_pos _)) |>.mpr
  exact Real.rpow_le_one h_pos.le (h_lt_d.trans d_lt_one).le (by norm_num [peelPower])

lemma boost_cost :
    h ^ (0.15 : ℝ) * nick⁻¹ * nick⁻¹ * nick⁻¹ ≲[loss] h ^ (0.12 : ℝ) := by
  refine .of_abs_le (.of_forall ?_)
  intro
  simp only [nick, ← Real.rpow_neg h_pos.le, ← Real.rpow_add h_pos]
  rw [abs_of_pos (Real.rpow_pos_of_pos h_pos _), abs_of_pos (Real.rpow_pos_of_pos h_pos _)]
  exact Real.rpow_le_rpow_of_exponent_ge h_pos (h_lt_d.trans d_lt_one).le
    (by norm_num [peelPower])

end

/-! ## On the fore sector -/

structure Stage (D : Deck) (b : Pattern) : Prop where
  good : D.Good
  basic : Pattern.Basic D b
  wake : Wake b.U b.rect

section
variable [SlabAPI]

namespace Stage

variable (s : Stage D b)
include s

lemma geo : D.Geometry := s.good.geometry
lemma compact : IsCompact (D.fore b) := compact_sector s.good
omit [SlabAPI] in lemma pos : 0 < b.U := s.basic.span.1

omit [SlabAPI] in
lemma span : Span D (1.8*b.U) :=
  ⟨s.good, mul_pos (by norm_num) s.pos, by linarith [s.pos, s.basic.span.2]⟩

omit [SlabAPI] in lemma width : 1.8*b.U < 10*b.U := by linarith [s.pos]
omit [SlabAPI] in lemma thin : 1.8*b.U < 1.9*b.U := by linarith [s.pos]

lemma incl : D.fore b ⊆ D.sector (6*b.U) := s.span.mono (by linarith [s.pos])
lemma early (hx : x₀ ∈ D.fore b) : x₀ ∈ D.early := s.span.early hx
lemma chart (hx : x₀ ∈ D.fore b) : x₀ ∈ D.domain := s.span.chart hx

lemma rides (hx : x₀ ∈ D.fore b) : Rides D 0 b.rect x₀ := by
  apply s.span.rides s.wake.toSails s.width hx
  have hx₁ := (eventually_nhdsSet_iff_forall.mp s.basic.solves _ hx.1).self_of_nhds
  have hx₂ := (eventually_nhdsSet_iff_forall.mp s.basic.made _ (s.incl hx)).self_of_nhds
  exact show Threads ((D.rectCap b.rect).g x₀) from
    hx₂.metric ▸ threads_of_thread hx₁.thread

lemma sch [Align.EndAPI] [CurvatureAPI] (hx : x₀ ∈ D.fore b) :
    Rides D 0 Align.schwEnd x₀ :=
  s.span.rides_sch s.wake.toSails s.width hx

lemma sewn (hx : x₀ ∈ D.fore b) : b.W =ᶠ[𝓝 x₀] D.rectRaw b.rect :=
  eventually_nhdsSet_iff_forall.mp s.basic.sewn x₀ (s.incl hx)

end Stage

/-! ## Boosted lift -/

variable [Request] [Design] [Scene]

section

variable {G : Hy Metric} (s : Stage D b)
  (w : Windup b.U b.rect h peelPower G)

include s w

lemma boost_perfect (hx : x₀ ∈ D.fore b) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (Perfect 0 G z) := by
  filter_upwards [w.sails, hz.open open_harbor (s.span.in_harbor hx s.thin)] with _ hw hz
  exact sails_perfect hw hz

lemma boost_compare (hx : x₀ ∈ D.fore b) :
    Compare D x₀ b.rect loss nick⁻¹ (h ^ (0.15 : ℝ)) b.rect G :=
  compare_fixed s.geo (s.rides hx).toFloats freq
    (boost_cost.trans_strict (loss_small (by norm_num)))
    (fun _ hz => (boost_perfect s w hx hz).mono Perfect.regular)
    (fun _ hz => (w.diff (hz.open open_harbor (s.span.in_harbor hx s.thin))).mono_budget
      loss.base_le)

lemma boost_rides : Ev (∀ᶠ x in 𝓝ˢ (D.fore b), Rides D 0 G x) := by
  refine ev_compact s.compact _ fun x₀ hx₀ x hx => ?_
  have c := boost_compare s w hx₀
  filter_upwards [c.floats hx, boost_perfect s w hx₀ (c.port hx)] with _ hf hp
  exact ⟨hf, hp⟩

theorem warm [Align.EndAPI] [CurvatureAPI] [ConformalAPI] [BridgeAPI]
    (r : Recipe) : Warm D b G where
  trueAt := (boost_rides s w).mono fun he => he.mono fun _ h => h.trueAt s.geo
  metric := (boost_rides s w).mono fun he => he.mono fun _ h => (h.sized s.geo).metric_made
  minus := w.sails.mono fun hw _ => s.span.before hw s.thin
  tilt x hx := by
    obtain ⟨x₀, hx₀, hn⟩ := s.compact.exists_near hx
    exact ((((boost_compare s w hx₀).rect r hn).error).mono boost_cost).congr
      (hx.mono fun hx => EventuallyEq.sub .rfl (s.sewn hx))

end

end

open Align Chamber

/-! ## From vacua to liftable ends -/

lemma perfect_final {g : Metric} {W : V 4 → T4 4}
    (h : ∀ᶠ z in 𝓝 z₀, EndValid g W z) :
    Perfect 0 g z₀ where
  regular := h.mono fun _ h =>
    ⟨h.radius, h.cd, h.lorentz, fun he => by rw [h.weyl, he, zero_smul]⟩
  ric := h.mono fun _ h hne => by rw [h.ricci hne, mul_zero, zero_smul]

lemma scri_vacuum [EndAPI] [CurvatureAPI] {κ : ℝ} {G g : Metric} (hv : 0 < v z₀)
    (hg : ∀ᶠ p in 𝓝 (ef z₀), Vacuum (-3*κ) g p)
    (he : G =ᶠ[𝓝 z₀] scriPull g) : Perfect κ G z₀ :=
  (scri_perfect hv (hg.mono fun _ h => ⟨h.cd, h.lorentz, h.ricci⟩)).congr he

lemma scri_jet [EndAPI] {f g : Hy Metric} {c : Budget} {A : Hy ℝ}
    (hv : 0 < v z₀) (hz : Near (𝓝 z₀) z)
    (hj : AllJetAt c A (g - f) (ef z)) (hs : A ≺[c] 1) :
    AllJetAt c A (scriPull g - scriPull f) z := by
  refine (jet_pull_small hz ((EndAPI.smooth_v (radius_of_v hv.le)).pow 2)
    (EndAPI.smooth_ef hv) hj hs).congr (.of_forall ?_)
  intro
  exact Eventually.of_forall fun _ => by
    simp [scriPull, Coord.pullback, pull, mul_sub, sub_mul, smul_sub]

section

lemma cap_conn [BridgeAPI] {c : Cartan.Cap} {g : Metric}
    (he : c.g =ᶠ[𝓝 x₀] g) (i : Fin 4) :
    (makeVac c x₀).A i =
      TAlg.ofMat (Cartan.canon g (fun y => sliceCoframe (g y)) x₀ i) := by
  rw [makeVac_eq (c' := { c with g := g }) he .rfl rfl]
  rw [makeVac, make, matterP_zero]
  rfl

lemma rect_omega (D : Deck) (g : Metric) (x : V 4) :
    (D.rectRaw g x).I.Ω = D.defining x := by
  rw [Deck.rectRaw, makeVac, make_Ω]; rfl

variable (d : D.Geometry) {κ : ℝ} {G g : Metric}
include d

lemma recover_native (hx : x₀ ∈ D.domain) (ho : 0 < D.omg x₀)
    (he : G =ᶠ[𝓝 (D.port x₀)] scriPull g) :
    (D.rectCap G).g =ᶠ[𝓝 x₀] D.fromNative g := by
  filter_upwards [d.open_domain.mem_nhds hx, d.cd_omg.continuous.continuousAt.eventually
    (lt_mem_nhds ho), (d.port hx).cd.continuousAt.eventually he] with y hy ho he
  change D.fromEnd G y = _
  rw [← d.fromEnd_scriPull _ hy ho]
  simp [Deck.fromEnd, Coord.pullback, he]

variable [EndAPI] [CurvatureAPI] [ConformalAPI] [BridgeAPI]

lemma Rides.native (hf : Rides D κ G x₀) (ho : 0 < D.omg x₀)
    (he : G =ᶠ[𝓝 (D.port x₀)] scriPull g) :
    ∀ᶠ y in 𝓝 x₀, TrueAt κ (D.rectRaw G) y ∧
      (D.rectRaw G y).metric = D.fromNative g y := by
  filter_upwards [hf.eventually d, recover_native d hf.chart ho he] with y hf he
  exact ⟨hf.trueAt d, (hf.sized d).metric_made.trans he⟩

lemma Floats.rigged (hf : Floats D G x₀) (ho : 0.02 < D.omg x₀)
    (he : G =ᶠ[𝓝 (D.port x₀)] scriPull g) :
    ∀ᶠ y in 𝓝 x₀, D.Rigged g (D.rectRaw G) y := by
  have hn := recover_native d hf.chart (lt_trans (by norm_num) ho) he
  filter_upwards [hf.eventually d, hn.eventually_nhds, d.cd_omg.continuous.continuousAt.eventually
    (lt_mem_nhds ho)] with y hf hn ho
  change (D.rectCap G).g =ᶠ[𝓝 y] D.fromNative g at hn
  exact ⟨(hf.sized d).metric_made.trans hn.eq_of_nhds,
    (rect_omega ..).trans (d.defining_large ho.le),
    (hf.sized d).cof.trans (congrArg _ hn.eq_of_nhds),
    cap_conn hn⟩

end

lemma near_bound {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) : x ≲ 1 :=
  .of_at (|a| + 1) (by
    filter_upwards [hx.norm.ev_lt (.const (‖a‖+1)) (lt_add_one _)] with _ h
    simpa using h.le)

lemma near_unit {x : Hy ℝ} {a : ℝ} (hx : Near (𝓝 a) x) :
    1 ≲ x ↔ a ≠ 0 :=
  Iff.symm <| not_iff_comm.mp ⟨fun e => hx.unique (near_zero_iff.mpr e),
    fun h => near_zero_iff.mp (h.symm ▸ hx)⟩

lemma open_here {δ : ℝ} : IsOpen {p | Here δ p} :=
  (isOpen_lt continuous_const (continuous_rad.comp continuous_sp)).inter
    (isOpen_lt ((continuous_apply 0).sub (continuous_rad.comp continuous_sp)).abs
      continuous_const)

lemma open_there {ρ : ℝ} : IsOpen {z | There ρ z} :=
  (isOpen_lt continuous_v.abs continuous_const).inter
    (isOpen_lt (continuous_apply 0).abs continuous_const)

lemma near_v (hz : Near (𝓝 z₀) z) : Near (𝓝 (v z₀)) (v z) :=
  hz.map_nhds continuous_v.continuousAt

/-! ## The K field -/

/-- K in end coordinates: overlap across a standard positive interface. -/
def field (ρ : ℝ) (k : KCore) : Metric := fun z =>
  if v z < ρ / 2 then k.endMetric z else scriPull k.g z

def Strip (ρ : ℝ) (z : V 4) : Prop := There ρ z ∧ |v z| < 0.1

lemma open_strip {ρ : ℝ} : IsOpen {z | Strip ρ z} :=
  open_there.inter (isOpen_lt continuous_v.abs continuous_const)

section
variable [Request] [Design] [Scene]

structure Data (D : Deck) (b : Pattern) (ρ : ℝ) (k : Hy KCore)
    (a s : Hy Metric) (W : Hy (V 4 → T4 4)) : Prop extends Stage D b where
  extent : 0 < ρ
  margin : D.ε ≤ ρ / 1000
  core : KGood D.δ ρ k
  station : StationGood ρ k s W
  vac : Chamber.Exact D.δ a
  mild : Mild D k a
  long : Long ρ s a
  limited : Limited D.δ k a

variable {ρ : ℝ} {k : Hy KCore} {a s : Hy Metric} {W : Hy (V 4 → T4 4)}

namespace Data

variable [SlabAPI]

variable (c : Data D b ρ k a s W) (hx₀ : x₀ ∈ D.fore b)
include c hx₀

lemma facts : D.EarlyFacts x₀ := c.span.facts hx₀

lemma time : |D.port x₀ 0| < 2 := (c.facts hx₀).ret_abs

lemma nport (hx : Near (𝓝 x₀) x) : Near (𝓝 (D.port x₀)) (D.port x) :=
  near_port c.geo (c.chart hx₀) hx

omit hx₀ in
lemma nomg (hx : Near (𝓝 x₀) x) : Near (𝓝 (D.omg x₀)) (D.omg x) :=
  hx.map_nhds c.geo.cd_omg.continuous.continuousAt

lemma outer (ho : D.omg x₀ ≤ 0) : v (D.port x₀) ≤ 0 :=
  (c.geo.port_v (c.chart hx₀)).trans_le
    (div_nonpos_of_nonpos_of_nonneg ho (c.chart hx₀).1.le)

lemma inner (ho : 0 < D.omg x₀) : 0 < v (D.port x₀) :=
  v_pos c.geo (c.chart hx₀) ho

lemma strip (ho : D.omg x₀ ≤ 0) : Strip ρ (D.port x₀) := by
  have hv : -100 * D.ε < v (D.port x₀) :=
    (c.facts hx₀).depth.1.trans_eq (c.geo.port_v (c.chart hx₀)).symm
  have ev := abs_of_nonpos (c.outer hx₀ ho)
  exact ⟨⟨by linarith [c.margin, c.extent], c.time hx₀⟩, by linarith [c.good.eps.2]⟩

lemma here (ho : 0 < D.omg x₀) : Here D.δ (ef (D.port x₀)) := by
  obtain ⟨h, h'⟩ := (c.facts hx₀).native ho
  constructor
  · simpa only [c.geo.link (c.chart hx₀) ho]
  · simpa only [ef_retarded (c.inner hx₀ ho)] using c.time hx₀

lemma there (ho : D.omg x₀ ≤ 0) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (There ρ z) := hz.open open_there (c.strip hx₀ ho).1

lemma field_end (ho : D.omg x₀ ≤ 0) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (field ρ k =ᶠ[𝓝 z] k.endMetric) :=
  ev_eq hz fun _ hy =>
    ((near_v hy).ev_lt (.const _) ((c.outer hx₀ ho).trans_lt (half_pos c.extent))).mono
      fun h => ite_eq_left h

lemma field_native (ho : 0 < D.omg x₀) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (field ρ k =ᶠ[𝓝 z] scriPull k.g) := by
  have hv := c.inner hx₀ ho
  rcases lt_or_ge (ρ/2) (v (D.port x₀)) with lt|ge
  · exact ev_eq hz fun _ hy =>
      ((Near.const _).ev_lt (near_v hy) lt).mono fun he => ite_eq_right he.not_gt
  · have there : There ρ (D.port x₀) :=
      ⟨by rw [abs_of_pos hv]; linarith, c.time hx₀⟩
    refine ev_eq hz fun y hy => ?_
    have he := c.core.match_end y ((hy.open open_there there).and ((near_v hy).ev_pos hv))
      ((near_unit (near_v hy)).mpr hv.ne')
    exact he.mono fun he => by simp only [field, he, ite_self]

lemma station_perfect (ho : D.omg x₀ ≤ 0) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (Perfect 0 s z) :=
  (ev_germ _ hz (fun y hy => c.station.compact y (c.there hx₀ ho hy))).mono perfect_final

variable [EndAPI]

lemma nef (ho : 0 < D.omg x₀) (hz : Near (𝓝 (D.port x₀)) z) :
    Near (𝓝 (ef (D.port x₀))) (ef z) :=
  hz.map_nhds (EndAPI.smooth_ef (c.inner hx₀ ho)).continuousAt

lemma field_jet (hz : Near (𝓝 (D.port x₀)) z) :
    AllJetAt loss h (field ρ k - schwEnd) z := by
  rcases le_or_gt (D.omg x₀) 0 with ho|ho
  · exact (c.core.compact_approx z (c.there hx₀ ho hz)).congr
      ((c.field_end hx₀ ho hz).mono fun e => e.sub .rfl)
  · have hv := c.inner hx₀ ho
    have hn := c.nef hx₀ ho hz
    refine (scri_jet hv hz (c.core.native_approx (ef z)
      (hn.open open_here (c.here hx₀ ho)) (near_bound hn.norm)) loss_h).congr ?_
    have es : Ev (scriPull schw =ᶠ[𝓝 z] schwEnd) :=
      ev_eq hz fun _ hy => ((near_v hy).ev_pos hv).mono EndAPI.scriPull_schw
    filter_upwards [c.field_native hx₀ ho hz, es] with _ he es
    exact he.sub es.symm

variable [CurvatureAPI]

lemma field_perfect (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (Perfect 0 (field ρ k) z) := by
  rcases le_or_gt (D.omg x₀) 0 with ho|ho
  · have hp : Ev (Perfect 0 k.endMetric z) :=
      (ev_germ _ hz (fun y hy => c.core.compact y (c.there hx₀ ho hy))).mono perfect_final
    filter_upwards [hp, c.field_end hx₀ ho hz] with _ hp he
    exact hp.congr he
  · have hg := ev_germ _ (c.nef hx₀ ho hz) (fun y hy =>
      c.core.native y (hy.open open_here (c.here hx₀ ho)) (near_bound hy.norm))
    filter_upwards [hg, (near_v hz).ev_pos (c.inner hx₀ ho), c.field_native hx₀ ho hz]
      with _ hg hv he
    exact scri_vacuum hv (by rw [mul_zero]; exact hg) he

lemma field_compare :
    Compare D x₀ schwEnd loss 1 h schwEnd (field ρ k) :=
  compare_unit c.geo (c.sch hx₀).toFloats loss_h
    (fun _ hz => (c.field_perfect hx₀ hz).mono Perfect.regular)
    (fun _ => c.field_jet hx₀)

lemma station_compare (ho : D.omg x₀ ≤ 0) :
    Compare D x₀ schwEnd loss 1 (h^2) (field ρ k) s :=
  (c.field_compare hx₀).again (loss_small_nat (by decide))
    (fun _ hz => (c.station_perfect hx₀ ho hz).mono Perfect.regular)
    fun z hz => (c.station.close z (c.there hx₀ ho hz)).congr
      ((c.field_end hx₀ ho hz).mono fun e => EventuallyEq.sub .rfl e)

lemma field_rides (hx : Near (𝓝 x₀) x) : Ev (Rides D 0 (field ρ k) x) := by
  filter_upwards [(c.field_compare hx₀).floats hx, c.field_perfect hx₀ (c.nport hx₀ hx)]
    with _ hf hp
  exact ⟨hf, hp⟩

lemma station_rides (ho : D.omg x₀ ≤ 0) (hx : Near (𝓝 x₀) x) :
    Ev (Rides D 0 s x) := by
  filter_upwards [(c.station_compare hx₀ ho).floats hx, c.station_perfect hx₀ ho (c.nport hx₀ hx)]
    with _ hf hp
  exact ⟨hf, hp⟩

variable [ConformalAPI] [BridgeAPI]

omit hx₀

lemma rigged_both {G g : Hy Metric}
    (hf : ∀ x₀ ∈ D.fore b, ∀ x : Hy (V 4), Near (𝓝 x₀) x → Ev (Floats D G x))
    (he : ∀ x₀ ∈ D.fore b, 0 < D.omg x₀ → ∀ z : Hy (V 4), Near (𝓝 (D.port x₀)) z →
      Ev (G =ᶠ[𝓝 z] scriPull g)) :
    Ev (∀ x ∈ D.fore b, x 0 ≤ 0.05 → ∀ᶠ y in 𝓝 x, D.Rigged g (D.rectRaw G) y) := by
  apply ev_forall.mpr
  intro x
  refine ev_imp.mpr fun hx => ev_imp.mpr fun ht => ?_
  obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near hx
  have ht₀ := (near_pi.mp hn 0).le (.const _) ht
  have ho : 0.02 < D.omg x₀ :=
    lt_trans (by norm_num) (c.geo.peel.positive hx₀.1 ht₀).2
  filter_upwards [hf _ hx₀ _ hn, (Near.const _).ev_lt (c.nomg hn) ho,
    he _ hx₀ (lt_trans (by norm_num) ho) _ (c.nport hx₀ hn)] with _ hr ho he
  exact hr.rigged c.geo ho he

lemma field_rigged :
    Ev (∀ x ∈ D.fore b, x 0 ≤ 0.05 → ∀ᶠ y in 𝓝 x, D.Rigged k.g (D.rectRaw (field ρ k)) y) :=
  c.rigged_both (fun _ hx₀ _ => (c.field_compare hx₀).floats)
    (fun _ hx₀ ho _ => c.field_native hx₀ ho)

theorem stock (r : Recipe) : Stock D b k (D.rectRaw (field ρ k)) where
  trueAt := ev_compact c.compact _ fun _ hx₀ _ hx =>
    (c.field_rides hx₀ hx).mono fun hr => hr.trueAt c.geo
  native := c.field_rigged.mono fun e _ hx ht => (e _ hx ht).mono fun _ h => h.metric
  schwarzschild := eventually_nhdsSet_iff_forall.mpr fun _ hx₀ =>
    ((c.sch hx₀).eventually c.geo).mono fun _ hr =>
      ⟨hr.trueAt c.geo, (hr.sized c.geo).metric_made.trans (sch_fromEnd c.geo hr.chart)⟩
  close x hx := by
    obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near hx
    exact (c.field_compare hx₀).error r hn

end Data

/-! ## Joining to a through-scri comparison

Diagonalize cutoffs of the metric so as to affect none of the polynomial
radii. In a fixed strip the entire discrepancy with the stationary model
is negligible, hence so is the cost in equation error there. Recall the
model itself has zero cosmological constant.
-/

lemma h_pos_pow (n : ℕ) [UIdx] : 0 < h ^ n := pow_pos h_pos _

lemma h_pow_lt {n m : ℕ} (lt : n < m) [UIdx] : h ^ m < h ^ n :=
  pow_lt_pow_right_of_lt_one₀ h_pos (h_lt_d.trans d_lt_one) lt

lemma poly_unit (n : ℕ) : h ^ n ≐[poly] 1 := by
  simpa only [Real.rpow_natCast, inv_pow, inv_inv, inv_one] using
    (h_huge.same_poly_rpow (.const (n : ℝ))).inv

lemma poly_lt {x y : Hy ℝ} (hb : x ≲[poly] y) :
    ∃ n : ℕ, Ev (|x| ≤ (h ^ n)⁻¹ * |y|) := by
  obtain ⟨a, ha, hb⟩ := h_huge.bound_poly_iff.mp hb
  obtain ⟨q, hq⟩ := std_zero_iff.mp ha
  obtain ⟨n, hn⟩ := exists_nat_gt q
  refine ⟨n, ?_⟩
  filter_upwards [hq, hb, h_huge.one_lt] with _ he h1 h2
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [he, ← inv_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h2.le hn.le

lemma poly_large {x : Hy ℝ} (hp : Ev (0 < x)) (hb : 1 ≲[poly] x) :
    ∃ n : ℕ, Ev (h ^ n < x) := by
  obtain ⟨n, hn⟩ := poly_lt hb
  refine ⟨n+1, ?_⟩
  filter_upwards [hp, hn] with _ hp hn
  rw [abs_one, abs_of_pos hp, le_inv_mul_iff₀ (h_pos_pow _), mul_one] at hn
  exact lt_of_lt_of_le (h_pow_lt (by simp)) hn

lemma poly_jet {g : Hy (V 4 → ℝ)} {m : ℕ} (hg : JetAt poly m 1 g z) :
    ∃ n : ℕ, JetAt loss m ((h^n)⁻¹) g z := by
  obtain ⟨n, hn⟩ := poly_lt hg.bound
  refine ⟨n, hg.cd, .of_abs_le (hn.mono fun he => ?_)⟩
  simpa only [abs_one, mul_one, abs_of_pos (inv_pos.mpr (h_pos_pow _))] using he

lemma rapid_jet {g : Hy (V 4 → ℝ)} {f : Hy Metric} (hg : AllJetAt poly 1 g z)
    (hf : ∀ n : ℕ, AllJetAt loss (h^n) f z) (n : ℕ) :
    AllJetAt loss (h^n) (fun y => g y • f y) z := by
  intro k
  obtain ⟨m, hm⟩ := poly_jet (hg k)
  refine (hm.smul (hf (m+n) k) (.const _)).mono (.of_ev_eq (.of_forall ?_))
  intro
  rw [pow_add, inv_mul_cancel_left₀ (h_pos_pow _).ne']

lemma loss_pow {n m : ℕ} (lt : n < m) : h^m ≺[loss] h^n := by
  have e (k : ℕ) [UIdx] : h⁻¹ ^ (-(k : ℝ)) = h ^ k := by
    rw [Real.rpow_neg (inv_nonneg.mpr h_pos.le), Real.rpow_natCast, inv_pow, inv_inv]
  simpa only [e] using
    (h_huge.rpow_lt_rpow (.const (-(m:ℝ))) (.const (-(n:ℝ)))).mpr
      (.of_forall (neg_lt_neg (Nat.cast_lt.mpr lt)))

lemma Data.vac_germ (c : Data D b ρ k a s W)
    (hp : Ev (Here D.δ x)) (hb : ‖x‖ ≲[poly] 1) :
    Ev (∀ᶠ y in 𝓝 x, Vacuum (-3*m^2) a y) := by
  have hu : Ev (∀ y, Here D.δ y → ‖y‖ < ‖x‖+1 → Vacuum (-3*m^2) a y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hl =>
      c.vac y hy ((Budget.Bound.of_le (.of_forall (norm_nonneg _)) (hl.mono LT.lt.le)).trans
        (hb.add .rfl))
  filter_upwards [hu, hp] with _ hu hp
  filter_upwards [open_here.mem_nhds hp,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))]
    with y hy hl using hu y hy hl

lemma Data.vac_ef (c : Data D b ρ k a s W)
    (hv : Ev (0 < v z)) (hb : 1 ≲[poly] v z) (hh : Ev (Here D.δ (ef z))) :
    Ev (∀ᶠ p in 𝓝 (ef z), Vacuum (-3*m^2) a p) := by
  have bi : (v z)⁻¹ ≲[poly] 1 := by simpa using hb.inv_rev (.of_forall one_ne_zero)
  refine c.vac_germ hh (Budget.Bound.trans ?_ ((Budget.Bound.const 2).add bi))
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [hv, hh] with _ hv hh
  nth_rewrite 1 [← tx_sp (ef z)]
  rw [norm_tx, Real.norm_eq_abs, ← ef_radius hv]
  have ht := abs_lt.mp hh.2
  have hp := rad_nonneg (sp (ef z))
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    ((norm_le_rad _).trans (by linarith))

section
omit [Scene] [Design] [Request]

lemma strip_radius (hz : Strip ρ z₀) : 0 < rad (sp z₀) :=
  (one_add_v z₀) ▸ (by linarith [(abs_lt.mp hz.2).1] : 0 < 1 + v z₀)

lemma strip_here (d : D.Good) (hz : Strip ρ z₀) (hv : 0 < v z₀) :
    Here D.δ (ef z₀) := by
  rw [Here, ef_retarded hv, ef_radius hv]
  exact ⟨(show 2 - 2 * D.δ < (0.1 : ℝ)⁻¹ by linarith [d.delta.1]).trans
    (by simpa only [one_div] using one_div_lt_one_div_of_lt hv (abs_lt.mp hz.2).2), hz.1.2⟩

lemma jet_v [EndAPI] (c : Budget) (hz : Ev (Strip ρ z)) :
    AllJetAt c 1 v z := by
  have hb : Ev (‖z‖ ≤ 2) := hz.mono fun hz => by
    rw [← tx_sp z, norm_tx]
    have hs := norm_le_rad (sp z)
    rw [← one_add_v] at hs
    exact max_le hz.1.2.le (by linarith [(abs_lt.mp hz.2).2])
  obtain ⟨z₀, hn⟩ := exists_near_of_norm_le hb
  have lo := (Near.const _).le (near_v hn) (hz.mono fun hz => (abs_lt.mp hz.2).1.le)
  exact .of_near (EndAPI.smooth_v (by rw [← one_add_v]; linarith)) hn

end

namespace Join

lemma step_jet (x : Hy ℝ) : AllJetAt poly 1 Real.smoothTransition x := by
  rcases ev_or.mp (.of_forall (lt_or_ge x 0)) with h|h
  · exact AllJetAt.zero.congr (h.mono fun h => (gt_mem_nhds h).mono fun _ h =>
      Real.smoothTransition.zero_of_nonpos h.le)
  rcases ev_or.mp (.of_forall (lt_or_ge 1 x)) with h'|h'
  · exact (AllJetAt.const (.const ‖(1:ℝ)‖)).congr (h'.mono fun h =>
      (lt_mem_nhds h).mono fun _ h => Real.smoothTransition.one_of_one_le h.le)
  exact .of_compact isCompact_Icc (fun _ _ => Real.smoothTransition.contDiff.contDiffAt)
    (h.and h')

def cut (d : ℝ) (z : V 4) : ℝ :=
  Real.smoothTransition (2*d⁻¹ * v z - 1)

def mix (d : ℝ) (s a : Metric) : Metric :=
  fun z => s z + cut d z • (scriPull a z - s z)

section
omit [Scene] [Design] [Request]
variable {s a : Metric} {d : ℝ}

lemma mix_low (hd : 0 < d) (hz : v z₀ < d/2) :
    mix d s a =ᶠ[𝓝 z₀] s := by
  filter_upwards [continuous_v.continuousAt.eventually (gt_mem_nhds hz)] with z hz
  change v z < d/2 at hz
  rw [mix, cut, Real.smoothTransition.zero_of_nonpos, zero_smul, add_zero]
  field_simp; linarith

lemma mix_high (hd : 0 < d) (hz : d < v z₀) :
    mix d s a =ᶠ[𝓝 z₀] scriPull a := by
  filter_upwards [continuous_v.continuousAt.eventually (lt_mem_nhds hz)] with z hz
  change d < v z at hz
  rw [mix, cut, Real.smoothTransition.one_of_one_le, one_smul, add_sub_cancel]
  field_simp; linarith
end

lemma cut_jet [EndAPI] (n : ℕ) (hz : Ev (Strip ρ z)) :
    AllJetAt poly 1 (cut (h^n)) z := by
  have b : 2*(h^n)⁻¹ ≲[poly] 1 := by
    simpa using (Budget.Bound.const 2).mul (poly_unit n).inv.1
  have mul : AllJetAt poly 1 (fun y => 2*(h^n)⁻¹ * v y) z := by
    simpa only [mul_one, smul_eq_mul] using (jet_v poly hz).const_smul b
  exact (mul.sub (.const (.const ‖(1:ℝ)‖))).comp_left (step_jet _)

def Bare (G : Metric) (z : V 4) : Prop := ContDiffAt ℝ ∞ G z ∧ (G z).IsSymm

omit [Scene] [Design] [Request] in
lemma bare_mix [EndAPI] (d : ℝ) {s a : Metric}
    (hz : 0 < rad (sp z₀)) (hs : Bare s z₀) (ha : Bare (scriPull a) z₀) :
    Bare (mix d s a) z₀ := by
  have hc : ContDiffAt ℝ ∞ (cut d) z₀ :=
    Real.smoothTransition.contDiff.contDiffAt.comp _
      ((contDiffAt_const.mul (EndAPI.smooth_v hz)).sub contDiffAt_const)
  exact ⟨hs.1.add (hc.smul (ha.1.sub hs.1)), hs.2.add ((ha.2.sub hs.2).smul _)⟩

variable [EndAPI] [CurvatureAPI]

lemma mixed_est (c : Data D b ρ k a s W) (d : ℕ) (hz : Ev (Strip ρ z)) :
    Ev (Bare (mix (h^d) s a) z) ∧
      ∀ n : ℕ, AllJetAt loss (h^n) (mix (h^d) s a - s) z := by
  have ht := hz.mono And.left
  have bs : Ev (Bare s z) :=
    (c.station.compact z ht).mono fun h => ⟨h.cd, h.lorentz.isSymm⟩
  rcases ev_or.mp (.of_forall (lt_or_ge (v z) (h^d/2))) with lo|hi
  · have e : Ev (mix (h^d) s a =ᶠ[𝓝 z] s) := lo.mono (mix_low (h_pos_pow _))
    constructor
    · filter_upwards [bs, e] with _ b e
      exact ⟨b.1.congr_of_eventuallyEq e, e.eq_of_nhds.symm ▸ b.2⟩
    exact fun _ => AllJetAt.zero.congr (e.mono fun he => he.mono fun _ e => sub_eq_zero.mpr e)
  · have hv := hi.mono (lt_of_lt_of_le (half_pos (h_pos_pow _)))
    have hb : 1 ≲[poly] v z := by
      refine (poly_unit d).2.trans (poly.of_bound ?_)
      refine ⟨2, by norm_num, hi.mono fun e => ?_⟩
      rw [abs_of_pos (h_pos_pow _)]
      linarith [le_abs_self (v z)]
    constructor

    · have vac := c.vac_ef hv hb ((hz.and hv).mono fun hh => strip_here c.good hh.1 hh.2)
      filter_upwards [bs, hv, vac] with _ bs hv vac
      have hp := (scri_vacuum hv vac .rfl).regular.self_of_nhds
      exact bare_mix _ hp.radius bs ⟨hp.cd, hp.lorentz.isSymm⟩
    · intro n
      refine (rapid_jet (cut_jet d hz) (c.long z (ht.and hv) hb) n).congr (.of_forall ?_)
      exact Eventually.of_forall fun _ => add_sub_cancel_left _ _

def Target (ρ t : ℝ) (s a : Metric) (n : ℕ) (G : Metric) : Prop :=
  ∀ z : V 4,
    (v z ≤ 0 → G =ᶠ[𝓝 z] s) ∧
    (t^n < v z → G =ᶠ[𝓝 z] scriPull a) ∧
    (Strip ρ z → Bare G z ∧ ContDiffAt ℝ ∞ (G - s) z ∧ |jnorm n (G-s) z| ≤ t^n)

lemma mixed_target (c : Data D b ρ k a s W) {n d : ℕ} (hd : n < d) :
    Ev (Target ρ h s a n (mix (h^d) s a)) := by
  refine ev_forall.mpr fun z => (Ev.of_forall (fun hv => mix_low (h_pos_pow d)
    (hv.trans_lt (half_pos (h_pos_pow _))))).and <| (Ev.of_forall (fun hv =>
      mix_high (h_pos_pow d) ((h_pow_lt hd).trans hv))).and <| ev_imp.mpr fun hz => ?_
  obtain ⟨bare, jet⟩ := mixed_est c d hz
  filter_upwards [bare, c.station.compact z (hz.mono And.left),
    ((jet d n).bound.trans_strict (loss_pow hd)).strict.lt]
    with _ hb hs he
  rw [abs_of_pos (h_pos_pow _)] at he
  exact ⟨hb, hb.1.sub hs.cd, he.le⟩

lemma exists_mix (c : Data D b ρ k a s W) :
    ∃ G : Hy Metric, ∀ n, Ev (Target ρ h s a n G) := by
  refine sat _ fun n => ?_
  have hm : Ev (∀ m ∈ Iic n, Target ρ h s a m (mix (h^(n+1)) s a)) := by
    refine (eventually_all_finite (finite_Iic n)).mpr ?_
    exact fun m hm => mixed_target c (Nat.lt_succ_of_le hm)
  exact hm.mono fun h => ⟨_, h⟩

end Join

/-! ## Lifting after joining

Again study end metric G case-by-case on monads in the fore sector:
at an inner reference point (omg positive), G matches actual;
at an outer one, it matches station to negligible errors.
-/

structure Cargo (D : Deck) (b : Pattern) (ρ : ℝ) (k : Hy KCore)
    (a s : Hy Metric) (W : Hy (V 4 → T4 4)) (G : Hy Metric) : Prop
    extends Data D b ρ k a s W where
  mix (n : ℕ) : Ev (Join.Target ρ h s a n G)

namespace Cargo
open SmoothBranching.Extensions

variable {G : Hy Metric} (c : Cargo D b ρ k a s W G)

include c

lemma bottom :
    Ev (∀ z : V 4, v z ≤ 0 → G =ᶠ[𝓝 z] s) :=
  (c.mix 0).mono fun h z => (h z).1

lemma high (hv : Ev (0 < v z)) (hb : 1 ≲[poly] v z) :
    Ev (G =ᶠ[𝓝 z] scriPull a) := by
  obtain ⟨n, hn⟩ := poly_large hv hb
  filter_upwards [c.mix n, hn] with _ h hn
  exact (h z).2.1 hn

lemma bare (hz : Ev (Strip ρ z)) : Ev (Join.Bare G z) := by
  filter_upwards [c.mix 0, hz] with _ h hz
  exact ((h z).2.2 hz).1

lemma jets (hz : Ev (Strip ρ z)) (n : ℕ) :
    AllJetAt loss (h^n) (G - s) z := by
  intro j
  let d := j + n + 1
  apply JetAt.of_le (k := d) _ (.of_forall (by dsimp [d]; omega))
  constructor
  · filter_upwards [c.mix d, hz] with _ h hz
    exact (((h z).2.2 hz).2.1).of_le (by exact_mod_cast (le_top (α := ℕ∞) (a := (d : ℕ∞))))
  · apply Budget.Bound.of_abs_le
    filter_upwards [c.mix d, hz] with _ h hz
    rw [abs_of_pos (h_pos_pow _)]
    exact ((h z).2.2 hz).2.2.trans (h_pow_lt (by dsimp [d]; omega)).le

variable [SlabAPI] (hx₀ : x₀ ∈ D.fore b)
include hx₀

lemma strip_ev (ho : D.omg x₀ ≤ 0) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (Strip ρ z) := hz.open open_strip (c.strip hx₀ ho)

lemma high' (ho : 0 < D.omg x₀) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (G =ᶠ[𝓝 z] scriPull a) :=
  c.high ((near_v hz).ev_pos (c.inner hx₀ ho))
    (poly.of_bound ((near_unit (near_v hz)).mpr (c.inner hx₀ ho).ne'))

variable [EndAPI] [CurvatureAPI]

lemma outer_end (ho : D.omg x₀ ≤ 0) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (EndAt G z) := by
  have cmp := c.station_compare hx₀ ho
  have hs := c.strip_ev hx₀ ho hz
  have hn : Near (𝓝 (schwEnd (D.port x₀))) (G z) :=
    near_add_small (cmp.limit' hz)
      ((c.jets hs 1).val.trans_strict (loss_small_nat zero_lt_one)).strict
  have hl := hn.ev cmp.normal.regular.self_of_nhds.lorentz.eventually_symm
  filter_upwards [hl, hs, c.bare hs, c.bottom, c.station_perfect hx₀ ho hz]
    with _ hl hs hb he hp
  exact ⟨strip_radius hs, hb.1, hl hb.2, fun hv =>
    (hp.congr (he _ hv.le)).regular.self_of_nhds.vanishes hv⟩

lemma outer_compare (ho : D.omg x₀ ≤ 0) {n : ℕ} (hn : 0 < n) :
    Compare D x₀ schwEnd loss 1 (h^n) s G :=
  (c.station_compare hx₀ ho).again (loss_small_nat hn)
    (fun _ hz => ev_germ _ hz (fun _ => c.outer_end hx₀ ho))
    (fun _ hz => c.jets (c.strip_ev hx₀ ho hz) n)

lemma inner_perfect (ho : 0 < D.omg x₀) (hz : Near (𝓝 (D.port x₀)) z) :
    Ev (Perfect (m^2) G z) := by
  have hn := c.nef hx₀ ho hz
  filter_upwards [c.vac_germ (hn.open open_here (c.here hx₀ ho))
      (poly.of_bound (near_bound hn.norm)),
    (near_v hz).ev_pos (c.inner hx₀ ho), c.high' hx₀ ho hz] with _ vac hv he
  exact scri_vacuum hv vac he

omit [CurvatureAPI] in
lemma inner_near (ho : 0 < D.omg x₀) (hz : Near (𝓝 (D.port x₀)) z) :
    Near (𝓝 (schwEnd (D.port x₀))) (G z) := by
  have hv := c.inner hx₀ ho
  have hn := c.nef hx₀ ho hz
  have hh := hn.open open_here (c.here hx₀ ho)
  have hb := near_bound hn.norm
  have ha : Near (𝓝 (schw (ef (D.port x₀)))) (a (ef z)) :=
    near_add_small (near_add_small
      (hn.map_nhds (EndAPI.smooth_schw (ef_radius_pos hv)).continuousAt)
      ((c.core.native_approx _ hh hb).val.trans_strict loss_h).strict) (c.mild _ hh hb)
  have hj := hz.map_nhds ((EndAPI.smooth_ef hv).jacmat (show ∞+1 ≤ ∞ from le_rfl)).continuousAt
  rw [← EndAPI.scriPull_schw hv]
  refine Near.congr ?_ ((c.high' hx₀ ho hz).mono fun e => e.symm.eq_of_nhds)
  exact ((near_v hz).pow 2).smul ((ha.prodMk hj).map_nhds (f := fun p => pull p.1 p.2)
    ((contDiffAt_id.fst.pull contDiffAt_id.snd).continuousAt (n := ∞)))

lemma floats (hx : Near (𝓝 x₀) x) : Ev (Floats D G x) := by
  rcases le_or_gt (D.omg x₀) 0 with ho|ho
  · exact (c.outer_compare hx₀ ho zero_lt_one).floats hx
  · have hz := c.nport hx₀ hx
    exact floats_of_near c.geo (c.chart hx₀) hx
      ((c.inner_perfect hx₀ ho hz).mono Perfect.regular)
      (near_fromEnd c.geo (c.chart hx₀) hx (c.inner_near hx₀ ho hz))
      (c.sch hx₀).thread

lemma inner_rides (ho : 0 < D.omg x₀) (hx : Near (𝓝 x₀) x) :
    Ev (Rides D (m^2) G x) := by
  filter_upwards [c.floats hx₀ hx, c.inner_perfect hx₀ ho (c.nport hx₀ hx)] with _ hf hp
  exact ⟨hf, hp⟩

lemma away_compare (ho : 0 < D.omg x₀) (hg : gap (ef (D.port x₀)) ≠ 0) :
    Compare D x₀ schwEnd loss 1 (h^2) (field ρ k) G := by
  have hs := loss_small_nat (a := 2) (by decide)
  refine (c.field_compare hx₀).again hs
    (fun _ hz => (c.inner_perfect hx₀ ho hz).mono Perfect.regular)
    fun z hz => ?_
  have hn := c.nef hx₀ ho hz
  have cg : Continuous gap :=
    ((continuous_rad.comp continuous_sp).sub continuous_const).abs.add (continuous_apply _).abs
  have lim := c.limited _ (hn.open open_here (c.here hx₀ ho)) (near_bound hn.norm)
    ((near_unit (hn.map_nhds cg.continuousAt)).mpr hg)
  refine (scri_jet (c.inner hx₀ ho) hz lim hs).congr ?_
  filter_upwards [c.high' hx₀ ho hz, c.field_native hx₀ ho hz] with _ h h' using h.sub h'

end Cargo

section
omit [Scene] [Design] [Request]

lemma gap_identity (ho : 0 < D.omg x₀) :
    gap (D.native x₀) = (D.omg x₀)⁻¹ * (|D.mark x₀| + |x₀ 3|) := by
  have h₃ : D.native x₀ 3 = (D.omg x₀)⁻¹ * x₀ 3 := rfl
  have hr : rad (sp (D.native x₀)) - 3 = (D.omg x₀)⁻¹ * D.mark x₀ := by
    rw [Deck.native, sp_tx, rad_smul, abs_of_pos (inv_pos.mpr ho), Deck.mark, R]
    field_simp
  rw [gap, h₃, hr, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ho), mul_add]

lemma away_gap (d : D.Geometry) (hx₀ : x₀ ∈ D.domain) (ho : 0 < D.omg x₀)
    (hx : Near (𝓝 x₀) x) (hg : 1 ≲ |D.mark x| + |x 3|) :
    gap (ef (D.port x₀)) ≠ 0 := by
  have cm : Continuous D.mark :=
    (continuous_rad.comp continuous_sp).sub (continuous_const.mul d.cd_omg.continuous)
  rw [d.link hx₀ ho, gap_identity ho]
  exact mul_ne_zero (inv_pos.mpr ho).ne' ((near_unit
    (hx.map_nhds (cm.abs.add (continuous_apply 3).abs).continuousAt)).mp hg)

end

namespace Cargo

variable [SlabAPI] [EndAPI] [CurvatureAPI] [ConformalAPI] [BridgeAPI]
  {G : Hy Metric} (c : Cargo D b ρ k a s W G)
include c

lemma physical (hx : Ev (x ∈ D.fore b ∧ 0 < D.omg x)) (hb : 1 ≲[poly] D.omg x) :
    Ev (∀ᶠ y in 𝓝 x, TrueAt (m^2) (D.rectRaw G) y ∧
      (D.rectRaw G y).metric = D.fromNative a y) := by
  obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near (hx.mono And.left)
  have hv : Ev (0 < v (D.port x)) := hx.mono fun hx => c.inner hx.1 hx.2
  have hp : 1 ≲[poly] v (D.port x) := by
    refine hb.trans (.of_le (hx.mono fun hx => hx.2.le) ?_)
    filter_upwards [hx] with _ hx
    rw [c.geo.port_v (c.chart hx.1), Deck.depth]
    exact le_div_self hx.2.le (c.chart hx.1).1 (hx.1.1.2.trans (by norm_num))
  filter_upwards [c.floats hx₀ hn, hx, hv, c.high hv hp,
    c.vac_ef hv hp (hx.mono fun hx => c.here hx.1 hx.2)] with _ hf hx hv he vac
  exact Rides.native c.geo ⟨hf, scri_vacuum hv vac he⟩ hx.2 he

lemma studio :
    Ev (∀ x ∈ D.fore b, D.omg x = 0 → ∀ᶠ y in 𝓝 x,
      TrueAt 0 (D.rectRaw G) y ∧ (D.rectRaw G y).metric = D.fromEnd s y) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun ho => ?_
  obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near hx
  have le := ((c.nomg hn).eq_of_const ho).le
  filter_upwards [c.floats hx₀ hn, c.station_perfect hx₀ le (c.nport hx₀ hn),
    c.bottom, ho] with _ hf hp hb ho
  have he := hb (D.port x) (by rw [c.geo.port_v hf.chart, Deck.depth, ho, zero_div])
  have hr : Rides D 0 G x := ⟨hf, hp.congr he⟩
  filter_upwards [hr.eventually c.geo,
    (c.geo.port hf.chart).cd.continuousAt.eventually he] with y hr he
  refine ⟨hr.trueAt c.geo, (hr.sized c.geo).metric_made.trans ?_⟩
  change D.fromEnd G y = _
  simp only [Deck.fromEnd, Coord.pullback, he]

omit [BridgeAPI] in
lemma away (r : Recipe) (hx : Ev (x ∈ D.fore b)) (hg : 1 ≲ |D.mark x| + |x 3|) :
    AllJetAt loss (h^2) (D.rectRaw G - D.rectRaw (field ρ k)) x := by
  obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near hx
  rcases le_or_gt (D.omg x₀) 0 with ho|ho
  · have u := (c.station_compare hx₀ ho).error r hn
    have v := (c.outer_compare hx₀ ho (n := 2) (by decide)).error r hn
    exact (v.add u).congr (.of_forall (Eventually.of_forall fun y => (sub_add_sub_cancel ..).symm))
  · exact (c.away_compare hx₀ ho (away_gap c.geo (c.chart hx₀) ho hn hg)).error r hn

lemma residual_estimate (r : Recipe) (hx : Ev (x ∈ D.fore b)) (n : ℕ)
    (hm : m ^ 2 ≲[loss] h ^ n) :
    AllJetAt loss (h^n) (residual (D.rectRaw G)) x := by
  obtain ⟨x₀, hx₀, hn⟩ := c.compact.exists_near hx
  rcases le_or_gt (D.omg x₀) 0 with ho|ho
  · refine ((c.outer_compare hx₀ ho (Nat.succ_pos n)).residual_est r hn ?_).mono
      (loss_pow n.lt_succ_self).bound
    exact (c.station_rides hx₀ ho hn).mono fun hr =>
      (hr.eventually c.geo).mono fun _ hr => hr.trueAt c.geo
  · exact residual_exact ((c.inner_rides hx₀ ho hn).mono fun hr =>
      (hr.eventually c.geo).mono fun _ hr => hr.trueAt c.geo) hm

theorem laden (r : Recipe) (hm : ∀ n : ℕ, m^2 ≲[loss] h^n) :
    Laden D b k a s (D.rectRaw (field ρ k)) (D.rectRaw G) where
  toStock := c.stock r
  fine := ev_compact c.compact _ fun _ hx₀ _ hx =>
    (c.floats hx₀ hx).mono fun hf => ⟨(hf.sized c.geo).fine, rect_omega _ _ _⟩
  physical _ := c.physical
  defect x hx n := by
    have hr := c.residual_estimate r hx n (hm n)
    exact ⟨hr.fst, Budget.Bound.trans (.of_abs_le (.of_forall (abs_abs _).ge)) hr.snd.val⟩
  rigged := by
    filter_upwards [c.field_rigged, c.rigged_both (fun _ hx₀ _ => c.floats hx₀)
      (fun _ hx₀ ho _ => c.high' hx₀ ho)] with _ k a
    exact fun _ hx ht => (a _ hx ht).and (k _ hx ht)
  studio := c.studio
  away _ := c.away r

end Cargo

/-! ## Contracts -/

lemma small_cosmological [Sparse] (n : ℕ) : m^2 ≲[loss] h^n := by
  refine .of_le (.of_forall (sq_nonneg _)) ?_
  filter_upwards [Sparse.infinite (q := 400) (by decide) (by decide) (n+2)] with _ hn
  rw [m, h, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, ← pow_mul]
  refine pow_le_pow_of_le_one d_pos.le d_lt_one.le ?_
  have hn' : 2 ≤ S 400 := (Nat.le_add_left _ _).trans hn
  calc
    _ ≤ S 400 ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans hn)
    _ ≤ Slot.step (S 400) :=
      le_trans (Nat.pow_le_pow_right (S_pos (by decide)) (hn'.trans (Nat.le_add_right ..)))
        (Slot.pow_step _).le
    _ ≤ S 800 := S_step (by decide) (by decide) (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by decide)

end

variable [Sweep.Gauge.ManufacturingAPI]

private def vacuumSlots (s : Slots) : Sweep.Gauge.Manufacturing :=
  (s.1, s.2.1, 0, s.2.2)

lemma recipe : Nonempty Recipe := by
  obtain ⟨f, hc, he⟩ := Sweep.Gauge.make_slots
  refine ⟨f ∘ vacuumSlots, ?_, ?_⟩
  · intro s hs
    exact (hc (vacuumSlots s) hs).1.comp _
      (contDiffAt_id.fst.prodMk
        (contDiffAt_id.snd.fst.prodMk (contDiffAt_const.prodMk contDiffAt_id.snd.snd)))
  · intro c x h
    exact he c 0 x (h.metric.contDiffAt.of_le (by decide))
      (h.cd_omega.of_le (by decide)) h.threads.1

variable [SlabAPI] [EndAPI] [CurvatureAPI] [ConformalAPI] [BridgeAPI]

theorem rigAPI [Cartan.GeometryAPI] [Cartan.GaugeAPI] [TransformAPI] : RigAPI := by
  obtain ⟨r⟩ := recipe
  exact rig r

theorem ladingAPI [Request] [Design] [Scene] [Sparse] : LadingAPI := by
  obtain ⟨r⟩ := recipe
  constructor
  · intro D b G good basic wake boost
    exact warm ⟨good, basic, wake⟩ boost r
  · intro D b ρ k a s W good basic wake extent margin vac core station long lim mild
    have c : Data D b ρ k a s W :=
      ⟨⟨good, basic, wake⟩, extent, margin, core, station, vac, mild, long, lim⟩
    obtain ⟨G, hG⟩ := Join.exists_mix c
    exact ⟨_, _, Cargo.laden ⟨c, hG⟩ r small_cosmological⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Seed.Lading.rigAPI SmoothBranching.ADS.Seed.Lading.ladingAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Lading
