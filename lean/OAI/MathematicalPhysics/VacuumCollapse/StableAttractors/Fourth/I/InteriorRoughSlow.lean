module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorBridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I.InteriorFeedback
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Nominal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutRetAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHostAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorldAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeLevels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthBadWedgeHarbor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.VReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineBandTaylor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFIRAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthTwinBand
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

/-!
# Low-order slow solver and raw transfer

In rough jobs slow forcings can be solved on the wedge through many
low orders, at the **uncut** background gU. Retardation in powers,
when requested in the parametrix, can be ensured by an envelope argument.
We blur the result into a small band; paying a small-cap debt we can also
switch operators, to those at the filled tuned background gStar.
Finally lift this solution-with-debt to the work cylinder.

This provides `RoughSlow` of Interior.Bridge: see EAssign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I

set_option autoImplicit false
open scoped Accelerate

noncomputable section

open scoped Dominance Price Tactic.Generic

open Ep ER Filter Topology

/-! ## Uncut response

### Envelopes for retardation -/

namespace Ramp

lemma clamp {v : ℋ (ℝ → ℝ)} (p : K.g.StepEnv v) (t : ℋ ℝ) :
    K.g.StepEnv (fun y => v (min (y-t) 0)) where
  pos := p.pos.mono fun h _ => h _
  past h := p.past (h.mono fun h => by price only [h])
  near h := p.near fun g => h (g.mono (Ev.all (by intro; price only)))

lemma base {γ : ℋ ℝ} (w : Weight γ) (c : ℝ) :
    K.g.StepEnv (fun t => Real.exp (γ*t) * K.val ^ c) :=
  (Gauge.StepEnv.exp w.nonneg (Scale.Bd.zero_iff.mp w.bd)).mul
    (.const (Ev.all (Real.rpow_pos_of_pos K.pos _)))

/-- Increasing sharply from negligible to full across the available gap. -/
lemma rise {s t : ℋ ℝ} (ht : Ev (s < t)) (gap : K.Lo 0 (t-s)) :
    ∃ v : ℋ (ℝ → ℝ), K.g.StepEnv v ∧
      (∀ y : ℋ ℝ, K.g.Dom (v y) 1) ∧
      (∀ y : ℋ ℝ, Ev (t ≤ y) → Ev (v y = 1)) ∧
      (∀ y : ℋ ℝ, Ev (y ≤ s) → K.Negl (v y)) := by
  let r : ℋ ℝ := (Real.log K.val)^2 / (t-s)
  have lo : Ev (0 ≤ r) := ht.mono fun h => div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.le)
  have hi : K.g.Dom r 1 := by
    unfold r
    dominance only [K.log_mag.1, gap]

  refine ⟨_, clamp (Gauge.StepEnv.exp lo hi) t, ?_, ?_, ?_⟩
  · intro y
    refine .of_le ?_
    evt [lo] with lo
    price +logs only [lo]
  · intro y hy
    evt [hy]
    price +logs only [hy]
  intro y hy _ c _
  evt [hy, ht, lo, K.log_tendsto.eventually (eventually_ge_atTop (-c))] with hy ht lo hi
  have z : r * (t-s) = (Real.log K.val)^2 := div_mul_cancel₀ _ (sub_ne_zero.mpr ht.ne')
  price +logs only [z, hy, lo, hi, Real.log_pos K.one_lt, K.one_lt]

variable [Epoch] {j : Job} {γ : ℋ ℝ} {a : Start j} {c : ℝ}

/-- Extend the slow forcing to the whole spacetime, appropriately
small under the exponential weight tightened by the past ramp.
For non-retarded problems the additional envelope factor v is just 1. -/
lemma asking [Ground] (w : Weight γ)
    {f : ℋ j.Field} (b : (full 20 γ).Band j.order slowCut c f)
    (late : a.Late (full 20 γ) f) :
    ∃ (g : ℋ j.Field) (v : ℋ (ℝ → ℝ)), (full 20 γ).Null (g-f) ∧
      K.g.StepEnv v ∧ (∀ t : ℋ ℝ, K.g.Dom (v t) 1) ∧
      (a.ret → ∀ t : ℋ ℝ, Ev (t ≤ a.time) → K.Negl (v t)) ∧
      ∀ y : ℋ (X 4), K.g.Sym ⊤ g y (fun _ => K.val ^ max slowCut 0)
        (Real.exp (γ*(y 0)) * K.val ^ c * v (y 0)) := by
  let d := full_domain w at20
  by_cases r : a.ret
  · obtain ⟨t, h, l, n⟩ := late r
    obtain ⟨v, vp, vd, v1, v0⟩ := rise h l
    obtain ⟨g, b, e, z⟩ := d.extend_zero b a.ret (fun _ => n)
    refine ⟨g, v, e, vp, vd, fun _ => v0, fun y => ?_⟩
    rcases Ev.or_iff.mp (Ev.all (lt_or_ge (y 0) t)) with p | p
    · refine Gauge.Sym.zero.congr ?_
      evt [z, p]
      exact ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds p)).mono
        (fun x h => z r x h.le)
    exact (b.sym_max y trivial).mono (Gauge.Dom.refl.congr_right (by
      evt [v1 _ p] with l
      rw [l, mul_one]
      rfl))
  refine ⟨_, (fun _ => 1), d.error b.cap, .one, fun _ => .refl, fun h => (r h).elim, fun y => ?_⟩
  simp only [mul_one]
  exact (d.band b).sym_max y trivial

end Ramp

/-! ### Raw solve -/

section

/-- Station operator at g, including feedback but without
scale channel (`linF` in red job, `cF` in constraint job). -/
def Job.onStation [Epoch] [Cur] (g : TenF) : (j : Job) → j.Field → j.Field
  | .c => (station.law .inner).cF g
  | .red | .nominal => (station.law .inner).linF g

variable [Epoch]

/-- Facts in force: in addition to those used for forward estimates,
uncut responses and geometry, and fill comparison with the uncut background. -/
structure Forge : Prop extends Cabin where
  ret : ∀ w : ℋ (ℝ → ℝ), K.g.StepEnv w → URet tuned w
  fill : Fill.Nominal
  book : UncutBook tuned

omit [Epoch] in
lemma forge : Usually Forge := by
  generic e =>
    exact ⟨demand% cabin, (demand% uretarded) tuned (.all tuned_norm), demand% Fill.nominal,
      (demand% uncutBook) tuned (.all tuned_norm)⟩

variable {γ : ℋ ℝ} {j : Job} {a : Start j} {c : ℝ}

lemma ur (s : Forge) {w : ℋ (ℝ → ℝ)} (p : K.g.StepEnv w) :
    UResponds tuned w (j.onStation gU) := by
  cases j with
  | nominal | red => exact (s.ret w p).red
  | c => exact (s.ret w p).c

variable [Ladder]

lemma compress {h : ℋ j.Field} {x : ℋ (X 4)} {b : ℋ ℝ}
    (p : K.g.Sym kHost h x (fun _ => H.val ^ 5) (H.val ^ 20 * b)) :
    K.g.Sym kHost h x (fun _ => 1) (b * K.val ^ fine) := by
  refine ⟨p.uc, fun l le _ => (p.bound l le).trans ?_⟩
  have le : l.length ≤ root := (Nat.cast_le.mp le).trans (by unfold kHost; price only)
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one]
  have fee : (20 + 5 * (l.length : ℝ)) * Ep.a ≤ fine :=
    le_trans (b := (20 + 5 * (root : ℝ)) * Ep.a) (by price only [le]) (by price)
  dominance only [fee]

variable [Ground]

omit [Ladder] in
lemma inside {x : ℋ (X 4)} (h : Ev (x ∈ wedge 20)) : EuInside tuned x :=
  Ground.wedges.to_uncut (levN 20) (levN 95) (by norm_num) h

/-- Apply uncut response. Low through kHost; if start requested, also low to
any precision through that time; operator error negligible at value. -/
lemma raw (s : Forge) (w : Weight γ)
    {f : ℋ j.Field} (b : (full 20 γ).Band j.order slowCut c f) (late : a.Late (full 20 γ) f) :
    ∃ h : ℋ j.Field, (wed 20 γ).Low kHost (c+fine) h ∧
      (a.ret → ∀ d : ℝ, ((wed 20 γ).through a.time).Low kHost d h) ∧
      (wed 20 γ).Tiny (j.onStation gU h - f) := by
  obtain ⟨g, v, e, p, base, ret, q⟩ := Ramp.asking w b late
  have fee : K.g.Dom (K.val ^ max slowCut 0) RSolver := by
    unfold RSolver σSolver
    dominance only
  obtain ⟨h, r⟩ := ur s ((Ramp.base w c).mul p) g (fun x => (q x).cost (fun _ => fee))
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x hx
    apply (compress (r (inside hx)).1).mono
    change K.g.Dom _ (Real.exp (γ * x 0) * _)
    dominance! only [base (x 0)]
  · intro ret' d x hx
    apply (compress (r (inside hx.1)).1).mono
    change K.g.Dom _ (Real.exp (γ * x 0) * _)
    dominance! only [ret ret' _ hx.2 (d-c-fine)]
  · intro d
    have z := (e.restrict wedge20 0 d).bd
    have n : (wed 20 γ).Bd d (j.onStation gU h - g) := by
      intro x hx
      apply ((r (inside hx)).2 (d-c)).val.trans
      change K.g.Dom _ (Real.exp (γ * x 0) * _)
      dominance! only [base (x 0)]
    exact (n.add z).congr (Ev.all (sub_add_sub_cancel ..))

omit [Ladder] [Ground] in
lemma order_host (r : j.rough) : j.order = 100 := by cases j <;> first | rfl | cases r

/-- Blurring width, narrower than the debt width so we can afford the lift. -/
@[price_unfold] def sieve := eps0 / 2

/-- CK out of wedge, then blur. Through order 2 the change saves a power:
we have many low orders (`kHost` large even compared to 1/sieve).
The through-start-time gain for the low solution is preserved (causality),
and with the cap now we get the usual null-prefix conclusion. -/
lemma refine_low (r : j.rough) (w : Weight γ) {h : ℋ j.Field}
    (b : (wed 20 γ).Low kHost c h)
    (n : a.ret → ∀ d : ℝ, ((wed 20 γ).through a.time).Low kHost d h) :
    ∃ u : ℋ j.Field, (full 20 γ).Band j.order sieve c u ∧ a.On (wed 20 γ) u ∧
      (wed 20 γ).Low 2 (c - 1) (u - h) := by
  let wd := wed_domain w at20
  have big : 100 ≤ kHost := by unfold kHost; price
  have l := wd.low b
  have wide := soften.low_band w.nonneg l sieve
  rw [order_host r]
  refine ⟨_, (wide.restrict (full_domain w at20).sub).lower big, ?_, ?_⟩
  · intro p
    have cap := wide.cap.restrict (wd.through a.time).sub
    refine (wd.through _).reg.null cap ?_
    intro d
    exact ((soften.low_past w.nonneg (wd.low_past _ (n p d)) _).restrict (through_sub wd.sub)).bd
  · have le : 2 ≤ kHost := le_trans (by decide) big
    have diff := (soften.low_error w.nonneg l (show 0 ≤ sieve by price) le).restrict wd.sub
    have save : (1 : ℝ) ≤ 0.2 * root * sieve := by price
    have diff := diff.grow (sub_le_sub_left (save.trans <| mul_le_mul_of_nonneg_right
      (by unfold kHost; price only) (by price)) _)
    exact (diff.add ((wd.low_error b _).lower le)).congr (Ev.all (sub_add_sub_cancel ..))

end

/-! ## Comparing two runs of the station law

### Some algebra -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compare nearby quantities, saving one power for the difference. -/
structure Track (d : View K (X 4)) (n : ℕ) (c : ℝ) (u v : ℋ (X 4 → E)) : Prop where
  one : d.Low n c u
  diff : d.Low n (c-1) (u-v)

namespace Track

variable {d : View K (X 4)} {n : ℕ} {c p : ℝ} {u v f g : ℋ (X 4 → E)}

lemma two (h : Track d n c u v) : d.Low n c v :=
  (h.one.sub (h.diff.grow (by price))).congr (Ev.all (sub_sub_cancel ..))

lemma grow (h : Track d n c u v) (le : c ≤ p) : Track d n p u v :=
  ⟨h.one.grow le, h.diff.grow (sub_le_sub_right le _)⟩

lemma germ (h : Track d n c u v)
    (a : ∀ x : ℋ (X 4), d.has x → Ev (u =ᶠ[𝓝 x] f))
    (b : ∀ x : ℋ (X 4), d.has x → Ev (v =ᶠ[𝓝 x] g)) : Track d n c f g :=
  ⟨h.one.germ a, h.diff.germ fun x hx =>
    ((a x hx).and (b x hx)).mono fun p => p.1.sub p.2⟩

lemma congr (h : Track d n c u v)
    (a : Ev (u = f)) (b : Ev (v = g)) : Track d n c f g :=
  h.germ (fun _ _ => a.mono EventuallyEq.of_eq) (fun _ _ => b.mono EventuallyEq.of_eq)

lemma zero : Track d n c (E := E) 0 0 :=
  ⟨.zero, View.Low.zero.congr (Ev.all (sub_self _).symm)⟩

lemma sub (h : Track d n c u v) (k : Track d n c f g) : Track d n c (u-f) (v-g) :=
  ⟨h.one.sub k.one, (h.diff.sub k.diff).congr (Ev.all (sub_sub_sub_comm ..))⟩

lemma apply (h : Track d n c u v) {A B : ℋ (X 4 → E →L[ℝ] F)}
    (k : Track d.bare n p A B) :
    Track d n (p+c) (fun x => A x (u x)) (fun x => B x (v x)) := by
  refine ⟨h.one.apply k.one, ?_⟩
  rw [add_sub_assoc]
  apply ((h.diff.apply k.one).add ((h.two.apply k.diff).grow (by price))).congr
  evt []
  funext x
  simp

lemma fir (h : Track d n c u v) {P : ℋ ℝ} {W : ℋ (Set (X 4))}
    {L : ℋ ((X 4 → E) → X 4 → F)}
    (k : FIR K P W L) (s : Samples P W d d) {m : ℕ} :
    Track d m c (L u) (L v) :=
  ⟨k.low s h.one.bd _, k.low_sub s (fun _ hx => (h.one.uc _ hx).continuous)
    (fun _ hx => (h.two.uc _ hx).continuous) h.diff.bd _⟩

variable {s t : ℋ Frozen}

lemma data (a : Track d 1 c s.a t.a) (l : Track d 0 c s.lam t.lam)
    (f : Track d 0 c s.f t.f) :
    Track d 0 c s.data t.data := by
  let r : ℋ Frozen := ⟨s.a-t.a, s.lam-t.lam, s.f-t.f⟩
  have h : d.Low 0 (c-1) r.data := View.Low.data a.diff l.diff f.diff
  exact ⟨View.Low.data a.one l.one f.one, h.germ fun _ hx =>
    ((a.one.uc _ hx).ev_nat.and (a.two.uc _ hx).ev_nat).mono fun h => Frozen.data_sub h.1 h.2⟩

lemma input {u v : ℋ TenF} (h : Track d 2 c u v) (k : Track d 0 c s.data t.data) :
    Track d 0 c (s.input u) (t.input v) :=
  ⟨h.one.input k.one, (h.diff.withData k.diff).germ fun _ hx =>
    ((h.one.uc _ hx).ev_nat.and (h.two.uc _ hx).ev_nat).mono fun h =>
      withData_sub h.1 h.2 _ _⟩

open Wave

lemma single {ι : Type} [Fintype ι] {A B : ℋ (LinearEq ι)}
    {u v : ℋ (X 4 → ι → E)}
    (h : Track d 2 c u v) (k : Track d.bare 0 p A B) :
    Track d 0 (c + max p 0) (Twin.single A u) (Twin.single B v) := by
  refine ⟨h.one.single k.one, ?_⟩
  rw [add_sub_right_comm]
  apply ((h.diff.single k.one).sub ((h.two.acc k.diff).grow (by price))).germ
  intro x hx
  evt [(h.one.uc _ hx).ev_nat, (h.two.uc _ hx).ev_nat] with a b
  filter_upwards [a.ev_nat, b.ev_nat] with y ay by'
  simp only [Pi.sub_apply, Twin.single_sub _ ay by']
  rw [Coeff.sub_acc]
  unfold Twin.single
  abel

lemma firstJet (h : Track d 1 c u v) : Track d 0 c
    (fun x => (u x, grad4 u x)) (fun x => (v x, grad4 v x)) := by
  have low {u : ℋ (X 4 → E)} {c : ℝ} (b : d.Low 1 c u) :
      d.Low 0 c (fun x => (u x, grad4 u x)) :=
    (b.lower (by decide)).prod (.pi fun _ => b.pd _)
  refine ⟨low h.one, (low h.diff).germ fun x hx => ?_⟩
  evt [(h.one.uc _ hx).ev_nat, (h.two.uc _ hx).ev_nat] with a b
  filter_upwards [a.ev_nat, b.ev_nat] with y ay by'
  exact Prod.ext rfl (funext fun _ => pd_sub _ ay.diff1 by'.diff1)

end Track
end

/-! ### Background jets -/

section

variable [Epoch]

abbrev R [Cur] := station.law .inner

def sJet [Cur] (g : TenF) := (R.freeze g).input g

lemma sJet_eq (s : Forge) : Ev (sJet gStar = jetStar) := by
  evt [s.scene] with h
  rw [sJet, jetStar, h.tuned.frozen]

lemma samples0 (s : Forge) : Samples Δ readPatch (wedgeV 20) (wedgeV 20) :=
  fun _ _ _ hy => ⟨(s.scene.and hy).mono (fun p => p.1.wedge_in p.2.1), .refl⟩

lemma samplesw (s : Forge) {γ : ℋ ℝ} (w : Weight γ) :
    Samples Δ readPatch (wed 20 γ) (wed 20 γ) :=
  View.Access.growth (samples0 s) (Ev.all (fun _ _ h => h.2.2)) w.nonneg

lemma both_lam (s : Forge) : Ev (∀ g, (R.pre g).lam = 0) := by
  evt [s.fir.station.lam] with h
  intro g
  funext x
  simp [Law.pre, h]

variable [Ground]

lemma wedge55 : (wedgeV 20).Sub (workV 55) :=
  Window.W55 (w := .all) (γ := 0)

lemma tube_in : (wedgeV 20).Sub (View.of K (Cyl.tube 1)) :=
  wedge55.trans (View.of_sub (Ev.all (fun hx => hx.1)))

lemma wedge60 : (wedgeV 20).Sub (wedgeV 60) :=
  Ground.wedges.wedge_mono at20 (levEv 60) (Ev.all (by norm_num))

/-- The f slot of the frozen settings is null on both backgrounds;
in particular for gU, from vacuum and FIR. -/
lemma freeze_f (s : Forge) : Track (wedgeV 20) 0 fine (R.freeze gStar).f (R.freeze gU).f := by
  have hf : (wedgeV 20).Null (R.freeze gStar).f :=
    (s.fir.f.restrict (d' := wedgeV 20) (fun _ _ => ⟨trivial, .refl⟩)).congr
      (s.scene.mono fun s => congrArg Frozen.f s.tuned.frozen)
  have hc (c : ℝ) : (wedgeV 20).Bd c (R.C gU) := by
    intro x hx
    have b := ((s.book.raw.vacuum (inside hx)).vec.bound [] (by simp)) c
    exact b.dom.congr_right (Ev.all (one_mul _).symm)
  have hr := (s.fir.station.ic.null (samples0 s) hc).neg
  have hu : (wedgeV 20).Null (R.freeze gU).f := by
    apply hr.congr
    evt [s.fir.station.f, s.fir.station.cap] with f cap
    change -R.ic (R.C gU) = R.base.f + R.cap _ - _
    rw [f, cap]
    simp
  exact ⟨hf _ _, hf.sub hu _ _⟩

/-- Compare the background jets including the (frozen) station readings. -/
lemma jetTrack [Ladder] (s : Forge) : Track (wedgeV 20) 0 fine (sJet gStar) (sJet gU) := by
  have g : Track (wedgeV 20) 2 fine gStar gU := by
    constructor
    · exact s.fill.band.low.weaken (fun _ _ => ⟨trivial, .refl⟩) (by price) (by price)
    · exact s.fill.wedge_low.weaken wedge60 (by price) (by price)
  refine g.input (.data ?_ ?_ (freeze_f s))
  · have k := (s.fir.a.restrict tube_in) 1
    have b : (wedgeV 20).Low 1 fine (R.freeze gStar).a := (k.grow (by price)).congr
      (s.scene.mono fun s => congrArg Frozen.a s.tuned.frozen)
    refine ⟨b, ?_⟩
    exact (g.fir s.fir.station.ia.toFIR (samples0 s)).diff.congr
      (Ev.all (add_sub_add_left_eq_sub ..).symm)
  · exact Track.zero.congr ((both_lam s).mono fun h => (h _).symm)
      ((both_lam s).mono fun h => (h _).symm)

def Safe (g : ℋ TenF) := Ev (∀ x, Temporal (unpack (g x)))

omit [Ground] in
lemma safeU (s : Forge) : Safe gU :=
  s.book.raw.u.regular.mono fun h x => (h x).1.2.self_of_nhds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Epoch] [Ground] in
/-- Compare any fixed regular expression of the jet, via Lipschitz control
at the nominal jet. -/
lemma travels [FiniteDimensional ℝ E] {f : Inp ℝ → E} (h : Inp.VReg f) :
    Usually (Track (wedgeV 20) 0 (2*fine)
      (fun x => f (sJet gStar x)) (fun x => f (sJet gU x))) := by
  generic e =>
    have s := demand% forge
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    have jet := (jetTrack s).congr (sJet_eq s) (Ev.all rfl)
    have low := (demand% h.jetStar' (show 0 < 2*fine by price)).low.weaken
      wedge55 (Nat.zero_le _) le_rfl
    have lip := demand% h.jetStar_lip (show 0 < fine by price)
    refine Track.congr ⟨low, .intro ?_ ?_⟩
      ((sJet_eq s).mono fun h => funext fun x => congrArg f (congrFun h.symm x)) (Ev.all rfl)
    · intro x hx
      apply UCAt.of_ev
      have temp : Ev (∀ x, Temporal (unpack (gU x))) := safeU s
      evt [(low.uc _ hx).ev_nat, (jet.two.uc _ hx).ev_nat, temp] with star raw t
      have reg := h.cAt (j := sJet gU x) (Inp.good_of_temporal (t x))
      exact star.sub ((reg.lower le_top).comp x raw)
    · rintro (_ | _) le
      · refine View.bd_of.mpr fun x hx => ?_
        have err : K.Bd (fine-1) (sJet gU x - jetStar x) :=
          (jet.diff.bd.of_val x hx).neg.congr (Ev.all (neg_sub ..))
        have b := (lip (wedge55 x hx).1 (by price) err).2
        exact (b.neg.mono (by price)).congr (Ev.all (neg_sub ..))
      · simp at le

end

/-! ### Comparing red and C at two backgrounds (both station) -/

section
variable [Epoch]

/-- Pass from the raw uncut solution v to a blurred u, while also passing
from gU to gStar, keeping the one-power gain for discrepancies. -/
def Comparison (j : Job) :=
  ∀ (γ : ℋ ℝ), Weight γ → ∀ {c : ℝ} {u v : ℋ j.Field},
    Track (wed 20 γ) 2 c u v →
    Track (wed 20 γ) 0 (c + 4*fine) (j.onStation gStar u) (j.onStation gU v)

omit [Epoch] in
/-- linC may use the fully frozen data to compute coefficients,
as it does not inspect the stress forcing. -/
lemma at_freeze (s : Law) (g h : TenF) :
    s.linC g h = (s.freeze g).varC g (s.varPre g h) h := by
  have invF (p q : Frozen) (f : TenF) :
      p.varC g q h = Frozen.varC {p with f} g q h := rfl
  exact invF ..

lemma Safe.linC {g : ℋ TenF} (t : Safe g) (h : ℋ TenF) :
    Ev ((fun x => (fderiv ℝ Inp.localC (sJet g x)) ((R.varPre g h).input h x))
      = R.linC g h) := by
  refine Ev.mono t (fun t => ?_)
  rw [at_freeze]
  exact funext fun x => Inp.fderiv_localC
    (Inp.good_of_temporal (j := sJet g x) (t x)).1 _

lemma Safe.linF {g : ℋ TenF} (t : Safe g) (h : ℋ TenF) :
    Ev ((fun x => (fderiv ℝ Inp.localF (sJet g x)) ((R.varFreeze g h).input h x))
      = R.linF g h) :=
  Ev.mono t fun t => funext fun x =>
    Inp.fderiv_localF (Inp.good_of_temporal (j := sJet g x) (t x)) _

variable {γ : ℋ ℝ} {c : ℝ}

lemma safeStar (s : Forge) : Safe gStar := s.scene.mono Scene.temporal

lemma lam_pre (s : Forge) (g h : ℋ TenF) : Ev (0 = (R.varPre g h).lam) := by
  evt [both_lam s] with l
  funext x
  simp [Law.varPre, l]

omit [Epoch] in
/-- Track station variations: pre-readings into constraint variation linC;
read this back in the stress slot; apply equation linearization. -/
lemma station_red : Usually (Comparison .red) := by
  generic e =>
    have s := demand% forge
    have linC := demand% travels Inp.vreg_localC.fderiv
    have linF := demand% travels Inp.vreg_localF.fderiv
    intro γ w c u v h
    have a := h.fir s.fir.station.ia.toFIR (samplesw s w) (m := 1)
    have l : Track (wed 20 γ) 0 c (R.varPre gStar u).lam (R.varPre gU v).lam :=
      Track.zero.congr (lam_pre s ..) (lam_pre s ..)
    have f : Track (wed 20 γ) 0 c (R.cap u) (R.cap v) :=
      Track.zero.congr (s.fir.station.cap.mono fun h => congrFun h.symm _)
        (s.fir.station.cap.mono fun h => congrFun h.symm _)
    have pre : Track (wed 20 γ) 0 c ((R.varPre gStar u).input u) ((R.varPre gU v).input v) :=
      h.input (.data a l f)
    have q := (pre.apply linC).congr ((safeStar s).linC _) ((safeU s).linC _)
    have i := q.fir s.fir.station.ic.toFIR (samplesw s w) (m := 0)
    have le : c ≤ 2*fine + c := by price
    have b : Track (wed 20 γ) 0 (2*fine+c)
        ((R.varFreeze gStar u).input u) ((R.varFreeze gU v).input v) :=
      (h.grow le).input (.data (a.grow le) (l.grow le) ((f.grow le).sub i))
    exact ((b.apply linF).grow (by price)).congr
      ((safeStar s).linF _) ((safeU s).linF _)

lemma Safe.cF {g : ℋ TenF} (t : Safe g) {u : ℋ VecF} (p : (wed 20 γ).Low 2 c u)
    (x : ℋ (X 4)) (hx : (wed 20 γ).has x) :
    Ev (Twin.single (fun x => (sJet g x).cCoeff) u -
        (fun x => (sJet g x).divForm (R.ic u x, grad4 (R.ic u) x))
      =ᶠ[𝓝 x] R.cF g u) :=
  (Ev.and t (p.uc x hx).ev_nat).mono fun h =>
    h.2.ev_nat.mono fun y hy => (cF_eq R g u y (h.1 y) hy).symm

omit [Epoch] in
/-- Likewise for the C-wave: track wave operator and flux term. -/
lemma station_c : Usually (Comparison .c) := by
  generic e =>
    have s := demand% forge
    have wave := demand% travels Inp.vreg_cCoeff
    have flux := demand% travels Inp.vreg_divForm
    intro γ w c u v h
    have i := (h.fir s.fir.station.ic.toFIR (samplesw s w)).firstJet
    exact (((h.single wave).grow (by price)).sub ((i.apply flux).grow (by price))).germ
      ((safeStar s).cF h.one) ((safeU s).cF h.two)

/-! ## Returning to tuned law -/

variable [Ground] [Ladder]
variable {j : Job}

/-- The smaller gain for restoring scale feedback. -/
lemma tuned_toll (s : Forge) (r : j.rough) (w : Weight γ)
    {u : ℋ j.St} (h : (wed 20 γ).Band j.order sieve c u.h) :
    (wed 20 γ).Bd (c - 0.009) ((j.L u).h - j.onStation gStar u.h) := by
  cases j with
  | nominal => cases r
  | c => exact View.Bd.zero.congr (s.scene.mono fun S =>
      (sub_eq_zero.mpr (S.tuned.station_cF _).symm).symm)
  | red =>
    have b := s.toCabin.feed_toll (j := .red) w h.cap h.bd
    refine (b.bd.restrict wedge20).congr ?_
    evt [s.scene] with S
    change _ = law.linF gStar _ - (station.law .inner).linF gStar _
    rw [S.tuned.linF, S.tuned.station_linF, S.varF_split, S.varF_split, add_sub_add_left_eq_sub]
    rfl

omit [Ground] [Ladder] in
lemma rough_rhs [Cur] (r : j.rough) (f u : j.Field) :
    State.field (f - (j.L (State.field u)).h) =
      State.field f - j.L (State.field u) := by
  rw [State.field_sub]
  cases j with
  | nominal => cases r
  | red | c => rfl

/-- Wedge solve with debt. Solution at a small cap; debt estimated at values
by the comparisons and raw solution; hence by cap closure also in band.
That is, we didn't have to pay for many derivatives of operator discrepancies. -/
lemma on_wedge (s : Forge) (comp : Comparison j) (r : j.rough) (w : Weight γ)
    {a : Start j} {f : ℋ j.Field} (b : (full 20 γ).Band j.order slowCut c f)
    (late : a.Late (full 20 γ) f) :
    ∃ u, WithDebt j a (wedS 20 γ) sieve (c+fine) (c-0.006) (State.field f) u := by
  obtain ⟨v, p, n, raw_eq⟩ := raw s w b late
  obtain ⟨u, h, z, close⟩ := refine_low r w p n
  have hw := h.restrict wedge20
  let y : ℋ j.St := State.field u
  refine ⟨y, .field hw, ?_, fun hr => .field (z hr)⟩
  have order := order_host r
  have comp := (comp γ w (u := u) ⟨hw.low.lower (order_range j).1, close⟩).diff.bd
  have toll := tuned_toll s r w (u := y) hw

  have val : (wed 20 γ).Bd (c-0.008) (f - (j.L y).h) := by
    apply (((toll.mono (by price)).add (comp.mono (by price))).add (raw_eq _)).neg.congr
    evt []
    change -((_ - j.onStation gStar u) + (j.onStation gStar u - _) + _) = _
    rw [sub_add_sub_cancel, sub_add_sub_cancel, neg_sub]

  have cap : (wed 20 γ).Cap sieve (f - (j.L y).h) :=
    ((b.widen (by price)).cap.sub
      (s.toCabin.band (Rack.rough r) w (by price) ((show sieve ≤ eps0 by price).trans j.eps_le_top)
        (.field h)).h.cap).restrict wedge20
  have low := (wed_domain w at20).reg.renew_bd cap val
  have err := (low.trade j.order).grow (show _ ≤ c-0.006 by rw [order]; price)
  exact (SView.Band.field err).congr (Ev.all (rough_rhs r f u))

end

/-- Slow solver in rough problems (given lifting). -/
public theorem rough_slow : Usually (
    ∀ j : Job, j.rough → ∀ γ : ℋ ℝ, Weight γ → SmallLift j γ → RoughSlow j γ) := by
  generic e =>
    have : Ground := ⟨demand% Ep.wedges⟩
    have := demand% ladder
    have compares : ∀ j, Comparison j
      | .red | .nominal => demand% station_red
      | .c => demand% station_c
    intro j r γ w lift a c f b late
    obtain ⟨u, d⟩ := on_wedge (demand% forge) (compares j) r w b late
    obtain ⟨v, _, k⟩ := lift a (by price) (by price) (by price)
      (.field (b.mono le_rfl (by price) (by price))) late.onTime.field d
    refine ⟨v, k.band.mono le_rfl (by price) ?_, k.err.widen (by price), k.start⟩
    price

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.I
