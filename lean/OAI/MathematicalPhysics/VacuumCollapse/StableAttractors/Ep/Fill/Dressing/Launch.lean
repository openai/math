module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Spool

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdWedgeUncutAlbumAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Case
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The exterior correction class

Putting fields on the torus. Caps, encodings, addition closure,
and the initial representative for the constraint itself.

* `launch`: spatial cutoff and periodize. For a periodic field
  controlled through the chamber (`Glint`), if it starts sufficiently
  late this gives global control (`Glint.flight`).
* `Cor`: class on the torus (see `cor_launch`, `initial_cor`).
* `Latch`: converting an encoding into a thread input. `Latch.repair`:
  the resulting chart fields; torus dispatch follows in X.Gain.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price
open ER Ribbon Cyl Set Filter Topology

/-! ## Launch from the chamber -/

def hoop (y : X 4) : ℝ :=
  Real.smoothTransition (20000 * (1 - rad y))

section
variable {y : X 4}

lemma hoop_per (t : ℝ) : Periodic hoop t :=
  fun z => by rw [hoop, hoop, rad_add]

lemma hoop_zero (hy : 1 ≤ rad y) : hoop y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by price only [hy])

lemma hoop_off (hy : y ∉ tube 1) : hoop =ᶠ[𝓝 y] 0 :=
  (continuous_rad.continuousAt.eventually (le_mem_nhds (lt_of_not_ge hy))).mono
    fun _ h => hoop_zero h

lemma hoop_one (hy : rad y ≤ 0.9999) : hoop =ᶠ[𝓝 y] 1 := by
  have h : rad y < 0.99995 := lt_of_le_of_lt hy (by norm_num)
  filter_upwards [continuous_rad.continuousAt.eventually (ge_mem_nhds h)] with z hz
  change rad z ≤ _ at hz
  exact Real.smoothTransition.one_of_one_le (by price only [hz])

lemma hoop_reg (y : X 4) : CAt ⊤ hoop y := by
  by_cases h : 0 < rad y
  · exact Real.smoothTransition.contDiffAt.comp y
      (contDiffAt_const.mul (contDiffAt_const.sub (rad_cAt h)))
  exact contDiffAt_const.congr_of_eventuallyEq (hoop_one (le_trans (not_lt.mp h) (by norm_num)))

end

variable [Epoch] {s : Side} {a b c : ℝ} {y : ℋ (X 4)}

lemma hoop_blot (y : ℋ (X 4)) : H.Sym 0 0 hoop y := by
  by_cases h : Ev (y ∈ tube 1)
  · have r : Ev (rad y ∈ Icc 0 1) := h.mono fun h => ⟨len_nonneg _, h⟩
    simpa only [Scale.Sym, Real.rpow_zero] using!
      Fixed.fixed_sym (G := H.g) r (fun z _ => hoop_reg z) hoop_per
  · exact Gauge.Sym.zero.congr ((Ev.not_iff.mpr h).mono fun h => hoop_off h)

lemma OnDeck.hoop [Underway] (h : OnDeck y s) :
    Ev (hoop =ᶠ[𝓝 y] 1) := by
  unfold OnDeck at h
  evt [zone_short s (show (0.15:ℝ) ≤ 0.5 by norm_num) small_pad, h] with p h
  exact hoop_one (p y h)

lemma start_regX [Bed] (s : Side) : Ev (Continuous (startX s)) := by
  obtain ⟨_, h⟩ := passes
  exact h.mono fun p => continuous_iff_continuousAt.mpr fun y =>
    (p.start_reg s y trivial).continuousAt

section
variable {F : Type}

def Launchable [Zero F] (s : Side) (a : ℝ) (f : ℋ (X 4 → F)) : Prop :=
  Ev (StartsX s a f)

lemma Launchable.early [Zero F] [Bed] {f : ℋ (X 4 → F)}
    (g : Launchable s a f) (h : Ev (startX s y < a)) :
    Ev (f =ᶠ[𝓝 y] 0) := by
  unfold Launchable at g
  evt [start_regX s, h, g] with c h g
  exact (c.continuousAt.eventually (gt_mem_nhds h)).mono fun z h => g z h

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma Launchable.scale {φ : ℋ ScalF} (h : Launchable s a φ) (f : ℋ (X 4 → F)) :
    Launchable s a (φ • f) :=
  Ev.mono h fun h z hz => (congrArg (· • f z) (h z hz)).trans (zero_smul _ _)

omit [Epoch] in
def launch (f : X 4 → F) : X 4 → F :=
  (hoop • f) ∘ foldX

variable [Underway]

lemma launch_here (g : OnDeck y s) (f : ℋ (X 4 → F)) : Ev (launch f =ᶠ[𝓝 y] f) := by
  evt [g.cyl, g.hoop] with hy h
  have k : ‖X.tail y‖ < Real.pi :=
    ((norm_le_len _).trans hy).trans_lt (by price only [Real.two_le_pi])
  filter_upwards [X.continuous_tail.norm.continuousAt.eventually (gt_mem_nhds k), h] with z k e
  rw [launch, Function.comp_apply, foldX_of_lt k, Pi.smul_apply', e, Pi.one_apply, one_smul]

variable {f : ℋ (X 4 → F)}

lemma Glint.wrap (h : Glint s b c f) (g : Launchable s a f)
    (ha : 1 ≤ a) (hb : 0 ≤ b) (y : ℋ (X 4)) :
    H.Sym b c (hoop • f) y := by
  by_cases k : Ev (y ∈ tube 1)
  · refine ((hoop_blot y).kcost hb).ksmul₀ ?_
    cases s
    · by_cases r : Ev (0.2 ≤ startX .inner y)
      · exact h.blot (k.and r)
      exact Gauge.Sym.zero.congr (g.early ((Ev.not_iff.mpr r).mono fun r =>
        (lt_of_not_ge r).trans (by price only [ha])))
    · exact h.blot k
  apply Gauge.Sym.zero.congr
  evt [Ev.not_iff.mpr k] with k
  filter_upwards [hoop_off k] with z r
  rw [Pi.smul_apply', r, Pi.zero_apply, zero_smul]

lemma Glint.flight (h : Glint s b c f) (g : Launchable s a f)
    (ha : 1 ≤ a) (hb : 0 ≤ b) :
    Ev (PerX Δ (launch f) ∧ StartsX s a (launch f)) ∧
    (View.all H _).Band 0 b c (launch f) := by
  constructor
  · obtain ⟨_, p⟩ := passes
    unfold Launchable at g
    evt [p, g, h.per] with p g e
    refine ⟨perX_fold (fun z => congrArg₂ (· • ·) (hoop_per Δ z) (e z)), ?_⟩
    intro z k
    rw [launch, Function.comp_apply, Pi.smul_apply', g _ (by rwa [(p.start s).fold]), smul_zero]
  · apply View.Band.of_sym
    intro y _
    simp only [View.all, one_mul]
    change H.Sym b c (launch f) y
    apply ((h.wrap g ha hb _).translate (v := foldX y - y)).congr
    evt []
    apply comp_foldX_near (c := 0)
    intro z r
    rw [Pi.smul_apply', hoop_zero, zero_smul]
    exact le_trans (by price only [Real.two_le_pi]) (r.1.trans (norm_le_len _))

end

lemma Encoded.launch [Underway] {f : ℋ VecF} (h : Encoded s b c f) :
    Encoded s b c (launch f) :=
  h.congr fun _ hy => launch_here hy _

/-! ## Correction class -/

/-- The correction class at inlet level a, slow exponent b, size exponent c.
Its key structure is an encoding (`Encoded`) by strands on tapes.
Exported as `CorX` in XVac. -/
structure Cor (s : Side) (a b c : ℝ) (f : ℋ VecF) : Prop where
  ready : Ev (PerX Δ f ∧ StartsX s a f)
  band : (View.all H _).Band 0 5 (c+10) f
  code : Encoded s b c f

variable {f : ℋ VecF}

lemma Cor.start (h : Cor s a b c f) : Launchable s a f := h.ready.mono fun h => h.2

lemma cor_launch [Underway] (h : Glint s 2 c f) (g : Launchable s a f)
    (e : Encoded s b c f) (ha : 1 ≤ a) :
    Cor s a b c (launch f) :=
  let k := h.flight g ha (by norm_num)
  ⟨k.1, k.2.mono le_rfl (by norm_num) (by price only), e.launch⟩

theorem Cor.add_slow [Underway] [Ladder] (h : Cor s a b c f) {a' b' c' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c ≤ c') (p : Range b')
    {w : ℋ VecF} (r : Ev (PerX Δ w ∧ StartsX s a' w))
    (band : (View.all H _).Band 0 b' c' w) :
    Cor s a' b' c' (f + w) := by
  have g : Glint s b' c' w := ⟨r.mono fun r => r.1.time, fun _ => band.all_sym p.nn _⟩
  refine ⟨?_, (h.band.mono le_rfl le_rfl (by price only [hc])).add
      (band.mono le_rfl (by price only [p.small]) (by price only)),
    (h.code.mono hb hc).add (.slow p g)⟩
  evt [h.ready, r] with k r
  exact ⟨k.1.add r.1, fun z hz => by
    rw [Pi.add_apply, k.2 z (hz.trans_le ha), r.2 z hz, add_zero]⟩

/-! ## Initial representative -/

def germinal [Cur] (s : Side) : VecF := (stationX s).C (pilot.g s)

def loose [Cur] (s : Side) : VecF := spill s (reveal (cord pilot))

/-- Initial representative (before localization): host constraint
plus tension playback. -/
def parentField [Cur] (s : Side) : VecF := germinal s + loose s

section
open StableAttractors.Extensions
variable [Underway] [Ladder]

lemma OnDeck.remote_loose (h : OnDeck y s) (m : ¬ Active Δ pilot s y) (d : ℝ) :
    H.Sym 2 d (loose s) y := by
  by_cases ho : Ev (y ∈ seen pilot s)
  · obtain ⟨l, x, v⟩ := pilot_ok.entered h.quay ho
    change Stop s l x y at v
    have off : Tail l x d := v.off m
    unfold loose
    exact v.spill_blot ((v.dual_blot (v.cord_dual off)).kmono (by price only))
      (by price only [v.slope_cap])
  · exact Gauge.Sym.zero.congr (spill_off h.cyl (Ev.not_iff.mpr ho) _)

lemma AtCore.tight {l : ℋ Kit.Lens} {x : ℋ (X 4)}
    (v : AtCore Δ pilot s l x y) (hy : OnDeck y s) :
    Ev ((stationX s).C (pilot.g s + hymn pilot s l) y = parentField s y) := by
  have t := hy.dock
  evt [v.base_link t, v.wave_link t, v.spill_eq hy (reveal (cord pilot)),
    Site.cord_tension pilot l x, v.focus, v.back] with b g e cv yx e'
  have k : tint l (reveal (cord pilot) l) (pin pilot l x) =
      cord pilot l (gaze l x) := congrArg (reveal (cord pilot) l) e'
  rw [parentField, Pi.add_apply, germinal, g.C, b.C, loose, e.self_of_nhds, stain, pullCov,
    yx, k, cv, Mat.mv_sub]
  abel

lemma OnDeck.parent (h : OnDeck y s) :
    H.Negl ((stationX s).C (emit pilot s) y - parentField s y) := by
  have k := pilot_ok.emit_seat s h.cyl
  by_cases m : Active Δ pilot s y
  · obtain ⟨l, x, v⟩ := m
    intro d
    exact (v.wave_seat.change_strain k (v.peeled_emit h) d).congr
      ((v.tight h).mono fun e => by rw [e])
  intro d
  exact ((pilot_ok.off_C h.dock m d).sub (h.remote_loose m d).kval).congr (.all (sub_sub ..))

variable (p : Range b) (aux : Ev (Periodic (stationX s).a Δ))
include p aux

lemma germinal_glint : Glint s b 10 (germinal s) := by
  constructor
  · evt [aux, pilot_ok.cocycle] with aux k
    intro z
    unfold germinal Frozen.C
    have per : Periodic (grad4 (pilot.g s)) Δ := fun x => funext fun i => (k.periodic s).pd i x
    rw [per z, k.periodic s z, aux z]
  · intro y hy
    exact relax ((pilot_ok.raw_seat s (hy.mono fun h => quay_tube _ h)).strain) p.rise
      (by rw [pilot_slope]; price only)

lemma parent_glint : Glint s 2 10 (parentField s) :=
  ((germinal_glint p aux).mono (by price only [p.small]) le_rfl).add
    (((styled_cord p s).spill p).mono le_rfl (by norm_num))

lemma parent_code : Encoded s b 10 (parentField s) :=
  (Encoded.slow p (germinal_glint p aux)).add
    ((Encoded.spill (styled_cord p s)).mono le_rfl (by norm_num))

/-- Initial representative for constraint of the emitter, with any
allowed inlet shutter. -/
theorem initial_cor (ha : 1 ≤ a) (χ : ℋ ScalF)
    (r : Ev (PerX Δ χ ∧ StartsX s a χ))
    (d : (View.all H _).Band 0 0 0 χ) :
    ∃ f : ℋ VecF, Cor s a b 10 f ∧
      ∀ y : ℋ (X 4), OnDeck y s →
        H.Negl (f y - χ y • (stationX s).C (emit pilot s) y) := by
  have g : Glint s 0 0 χ := ⟨r.mono fun r => r.1.time, fun _ => d.all_sym le_rfl _⟩
  have e : Launchable s a χ := r.mono fun r => r.2
  refine ⟨_, cor_launch ((g.mono (by norm_num) le_rfl).scale (parent_glint p aux))
    (e.scale _) ((parent_code p aux).scale p (g.mono p.nn le_rfl)) ha, ?_⟩
  intro y hy
  have n : H.Negl (-(χ y • ((stationX s).C (emit pilot s) y - parentField s y))) := by
    dominance only [hy.parent, (g.blot hy.quay).kval]
  intro c
  apply (n c).congr
  evt [launch_here hy (χ • parentField s)] with e
  rw [e.self_of_nhds, Pi.smul_apply', smul_sub, neg_sub]

end

/-! ## The latch

We want to insert an encoded field, retaining its witness only after
a certain inlet time. Even with an early-vanishing witness, absence
of a local repair before the inlet is not automatic; to enforce it
we use an increasing envelope. The gate ordering makes it possible
to construct the same envelope on all echoes of a given tape.
-/

namespace Latch

/-! ### Increasing envelope across a gap -/

section
variable [Cur]

def slew (u v : ℝ) := slow 0 / (v-u)

/-- Ramp to the target size, negligible through u, there by v.
u and v separated by at least an inverse subpower. -/
def ramp (c u v t : ℝ) : ℝ :=
  H.val ^ c * K.val ^ min 0 (slew u v * (t-v))

omit [Epoch] in
lemma slew_nn {u v : ℝ} (e : u < v) : 0 ≤ slew u v := by
  unfold slew
  positivity

lemma ramp_pos (c u v t : ℝ) : 0 < ramp c u v t :=
  mul_pos (Hpos c) (Real.rpow_pos_of_pos K.pos _)

lemma ramp_bound (c u v t : ℝ) : ramp c u v t ≤ H.val ^ c :=
  mul_le_of_le_one_right (Hpos c).le
    (Real.rpow_le_one_of_one_le_of_nonpos K.one_lt.le (min_le_left 0 _))

lemma ramp_peak {u v t : ℝ} (c : ℝ) (g : u < v) (h : v ≤ t) : ramp c u v t = H.val ^ c := by
  rw [ramp, min_eq_left (mul_nonneg (slew_nn g) (sub_nonneg.mpr h)), Real.rpow_zero, mul_one]

end

variable {u v : ℋ ℝ}

omit [Epoch] in
lemma slew_bd (g : Gap u v) : K.Bd 0 (slew u v) := by
  have t : K.Bd 0 (Nat.cast (R := ℝ) (slow 0)) := slow_bd 1 (fun x => x 0)
  unfold slew
  dominance only [t, g.lo]

lemma ramp_dom {r t : ℋ ℝ} (h : ∀ ε : ℝ, 0 < ε → Ev (slew u v * (r-t) ≤ ε)) :
    K.g.Dom (ramp c u v r) (ramp c u v t) := by
  intro ε he
  evt [h ε he] with h
  rw [Real.norm_of_nonneg (ramp_pos ..).le, abs_of_pos (ramp_pos ..), ramp, ramp,
    mul_left_comm, ← Real.rpow_add K.pos]
  apply mul_le_mul_of_nonneg_left _ (Hpos c).le
  apply Real.rpow_le_rpow_of_exponent_le K.one_lt.le
  rw [add_min]
  refine le_min ((min_le_left ..).trans (by simpa using he.le)) ((min_le_right ..).trans ?_)
  price only [h]

lemma ramp_step (g : Gap u v) (c : ℝ) : K.g.StepEnv (ramp c u v) where
  pos := .all (fun _ => ramp_pos ..)
  near h := ramp_dom fun ε he => by dominance only [he, h, slew_bd g]
  past h := ramp_dom fun ε he => by
    evt [h, g.lt] with h g
    exact (mul_nonpos_of_nonneg_of_nonpos (slew_nn g) (sub_nonpos.mpr h)).trans he.le

lemma ramp_early (g : Gap u v) {t : ℋ ℝ} (h : Ev (t ≤ u)) :
    H.Negl (ramp c u v t) := by
  intro d
  let n := ⌈Ep.a * (c - d)⌉₊
  have hn := Nat.le_ceil (Ep.a * (c - d))
  have r : Ev (ramp c u v t ≤ H.val ^ c * K.val ^ (-(Ep.a * (c-d)))) := by
    evt [g.lt, h, le_slow 0 (fun _ => n)] with g h e
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le K.one_lt.le
      ((min_le_right ..).trans ?_)) (Hpos c).le
    calc
      _ ≤ slew u v * (u-v) := mul_le_mul_of_nonneg_left (by gcongr) (slew_nn g)
      _ = -(slow 0 : ℝ) := by
        rw [slew, ← neg_sub v, mul_neg, div_mul_cancel₀ _ (sub_ne_zero.mpr g.ne')]
      _ ≤ _ := neg_le_neg (hn.trans (Nat.cast_le.mpr e))
  dominance only [r, Ev.all (ramp_pos c u v t)]

/-! ### Deadlines relative to actual tape queries -/

section
variable [Cur]

/-- Entry marker at the actual tape location in master coordinates. -/
def level (s : Side) (l : Kit.Lens) : ScalF :=
  gate s ∘ land pilot l

def slowest (s : Side) (z : ℝ) (l : Kit.Lens) : Set ℝ :=
  insert 0 {t | ∃ x ∈ (xAlbum l).box, level s l x ≤ z ∧ x 3 = t}

def fastest (s : Side) (z : ℝ) (l : Kit.Lens) : Set ℝ :=
  insert (xAlbum l).hi {t | ∃ x ∈ (xAlbum l).box, z ≤ level s l x ∧ x 3 = t}

/-- Envelope from the last time of a low query (level ≤ a) and the
first time of a high query (level ≥ d), including endpoints for convenience.
Taking sup/inf on the actual tapes automatically respects echoes. -/
def weights (s : Side) (a d c : ℝ) : Weights :=
  fun l => ramp c (sSup (slowest s a l)) (sInf (fastest s d l))

end

variable {d : ℝ} {l : ℋ Kit.Lens} {x : ℋ (X 4)}

section
variable [Underway]

lemma echo_level (s : Side) : Echo Δ (level s) := by
  apply echo_via_land
  cases s
  · obtain ⟨_, p⟩ := passes
    exact p.mono fun p => (p.start _).time
  · exact .all fun z => by simp only [gate, rad_add]

lemma echo_case {F : Type} (f : Case → F)
    (hf : ∀ s hi a b, f ⟨s, hi, a⟩ = f ⟨s, hi, b⟩) :
    Echo Δ (fun l => f (xAlbum l)) := by
  have h : ∀ c d : Case, c.s = d.s → c.hi = d.hi → f c = f d := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl
    apply hf
  exact Ev.mono (Ev.and echo_span echo_hi) fun e j hj l hl =>
    h _ _ (e.1 j hj l hl) (e.2 j hj l hl)

lemma echo_box : Echo Δ (fun l => (xAlbum l).box) :=
  echo_case _ fun _ _ _ _ => rfl

lemma echo_weights (s : Side) (a d c : ℝ) : Echo Δ (weights s a d c) := by
  have e := echo_hi
  have b := echo_box
  have h := echo_level s
  unfold Echo at *
  evt [e, b, h]
  intro j hj l hl
  unfold weights slowest fastest
  rw [e j hj l hl, b j hj l hl, h j hj l hl]

lemma ahead_slowest (k : Cut s l d v) (g : a < d) :
    Ev (v ∈ upperBounds (slowest s a l)) := by
  have h : Ev (∀ x ∈ (xAlbum l).box, level s l x ≤ a → x 3 ≤ v) :=
    Ev.forall_imp.mpr fun _ hx => Ev.imp_iff.mpr fun b =>
      (k.earlier (pilot_ok.halo k.ok hx) (Ahead.gap (.inl b) (Gap.real g))).le
  evt [h, k.positive.le] with h e
  rintro _ (rfl|⟨x, b, r, rfl⟩)
  · exact e
  · exact h x b r

lemma ahead_fastest (k : Cut s l a u) (g : a < d) :
    Ev (u ∈ lowerBounds (fastest s d l)) := by
  have h : Ev (∀ x ∈ (xAlbum l).box, d ≤ level s l x → u ≤ x 3) :=
    Ev.forall_imp.mpr fun _ hx => Ev.imp_iff.mpr fun b =>
      (k.later (pilot_ok.halo k.ok hx) ((Gap.real g).ahead (.inl b))).le
  evt [h, k.room.le] with h e
  rintro _ (rfl|⟨x, b, r, rfl⟩)
  · exact e
  · exact h x b r

end

/-- Separation (proved by comparison with two intermediate cuts). -/
structure Lineup (s : Side) (a d : ℝ) (l : ℋ Kit.Lens) : Prop where
  sep : Gap (sSup (slowest s a l)) (sInf (fastest s d l))
  bottom : Ev (BddAbove (slowest s a l))
  top : Ev (BddBelow (fastest s d l))
  low : a ≤ 1.4
  high : d ≤ 1.4

lemma lineup [Underway] (s : Side) (ha : 1 ≤ a) (gap : a < d) (hd : d ≤ 1.4)
    (hl : Ev l.Ok) : Lineup s a d l := by
  obtain ⟨a', g, e⟩ := exists_between gap
  obtain ⟨d', e', h⟩ := exists_between e
  have r : Icc a d ⊆ Icc 0.17 40 :=
    Icc_subset_Icc (le_trans (by norm_num) ha) (hd.trans (by norm_num))
  obtain ⟨u, k⟩ := exists_cut s hl (a := a') (.all (r ⟨g.le, e.le⟩))
  obtain ⟨v, m⟩ := exists_cut s hl (a := d') (.all (r ⟨(g.trans e').le, h.le⟩))
  have b := ahead_slowest k g
  have t := ahead_fastest m h
  have gu := k.later m.halo ((Gap.real e').ahead (.inr m.near))
  refine ⟨(Ahead.gap (.inl ?_) gu).ahead (.inl ?_), b.mono fun b => ⟨_, b⟩,
    t.mono fun t => ⟨_, t⟩, gap.le.trans hd, hd⟩
  · exact b.mono fun b => csSup_le ⟨_, .inl rfl⟩ b
  · exact t.mono fun t => le_csInf ⟨_, .inl rfl⟩ t

namespace Lineup
variable (h : Lineup s a d l)
include h

lemma step (c : ℝ) : K.g.StepEnv (weights s a d c l) :=
  ramp_step h.sep c

variable [Bed]

omit h in
lemma level_match (v : Stop s l x y) :
    Ev (startX s y = level s l x ∨ 60 < startX s y ∧ 60 < level s l x) := by
  obtain ⟨_, p⟩ := passes
  evt [p, v.cyl, v.maps, v.place] with p hy m e
  unfold level
  rw [Function.comp_apply, ← e]
  exact p.mark_chart hy m

lemma early (v : Stop s l x y) (hy : Ev (startX s y ≤ a)) :
    H.Negl (weights s a d c l (x 3)) := by
  apply ramp_early h.sep
  evt [h.bottom, v.box, level_match v, hy] with b box m hy
  exact le_csSup b (.inr ⟨x, box, m.elim (fun e => e.symm.le.trans hy)
    (fun e => False.elim ((hy.trans h.low).not_gt (lt_trans (by norm_num) e.1))), rfl⟩)

lemma armed (v : Stop s l x y) (hy : Ev (d ≤ startX s y)) :
    Ev (weights s a d c l (x 3) = H.val ^ c) := by
  evt [h.sep.lt, h.top, v.box, level_match v, hy] with g b box m hy
  exact ramp_peak c g (csInf_le b (.inr ⟨x, box, m.elim (fun e => hy.trans e.le)
    (fun e => h.high.trans (le_trans (by norm_num) e.2.le)), rfl⟩))

end Lineup

/-! ### Cutting to tapes -/

def shut [Cur] (s : Side) (a d : ℝ) : ScalF :=
  fun y => Case.rise ((d-a)⁻¹ * (startX s y - a))

lemma shut_start (s : Side) (e : a < d) :
    Launchable s a (shut s a d) := by
  refine Ev.all fun z h => Real.smoothTransition.zero_of_nonpos ?_
  have g : (d-a)⁻¹ * (startX s z - a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h.le)
  price only [g]

lemma shut_on [Bed] (e : a < d) (h : Ev (d ≤ startX s y)) :
    Ev (shut s a d =ᶠ[𝓝 y] 1) := by
  evt [h, start_regX s] with h k
  have g : (a+d)/2 < startX s y := by price only [e, h]
  filter_upwards [k.continuousAt.eventually (le_mem_nhds g)] with z hz
  have t : 1/2 ≤ (d-a)⁻¹ * (startX s z - a) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    change _ ≤ startX s z at hz
    price only [hz]
  exact Real.smoothTransition.one_of_one_le (by price only [t])

lemma shut_glint [Bed] (s : Side) (a d : ℝ) : Glint s 0 0 (shut s a d) := by
  constructor
  · obtain ⟨_, p⟩ := passes
    evt [p]
    intro z
    rw [shut, (p.start _).time z]
    rfl
  · intro y _
    have h := (Bed.mark.start s).all_sym le_rfl y
    simp only [Real.rpow_zero] at h
    simp only [Scale.Sym, Real.rpow_zero]
    apply Case.sym_rise
    exact (((Gauge.Sym.fixed (d-a)⁻¹).mul (h.sub (Gauge.Sym.fixed a))).mono
      (by dominance only)).drift

lemma shut_keep [Bed] (e : d < a) (h : Launchable s a f) :
    Ev (shut s d a • f =ᶠ[𝓝 y] f) := by
  by_cases k : Ev (a ≤ startX s y)
  · evt [shut_on e k] with g
    filter_upwards [g] with z hz
    rw [Pi.smul_apply', hz, Pi.one_apply, one_smul]
  · evt [h.early ((Ev.not_iff.mpr k).mono fun k => lt_of_not_ge k)] with g
    filter_upwards [g] with z hz
    rw [Pi.smul_apply', hz, Pi.zero_apply, smul_zero]

omit [Epoch] in
def slot : Side → Set (X 4)
  | .inner => univ
  | .outer => {z | rad z ∈ Icc 0.25 1.45}

open Classical in
/-- Mask on tape: tape cutoff, spatial cutoff and inlet shutter.
Slot indicator keeps away from chart singularities. -/
def valve [Cur] (s : Side) (d a : ℝ) (l : Kit.Lens) (x : X 4) : ℝ :=
  (if land pilot l x ∈ slot s then 1 else 0) *
  (xAlbum l).tape x *
  liftS s (hoop * shut s d a) l x

omit [Epoch] in
lemma slot_map {z : X 4} (h : z ∈ slot s) :
    maps s (readCylinder s z) ∧ toMaster s (readCylinder s z) = z ∧
    ContinuousAt (readCylinder s) z := by
  cases s
  · exact ⟨trivial, rfl, continuousAt_id⟩
  · have k : rad z ∈ Ioo 0 1.5 :=
      ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
    refine ⟨?_, cross_cross (s := .inner) k, (cross_cAt (k := 0) k.1).continuousAt⟩
    rw [maps, readCylinder, rad_cross k]
    constructor <;> price only [k.1, k.2]

omit [Epoch] in
lemma slot_closed (s : Side) : IsClosed (slot s) := by
  cases s
  · exact isClosed_univ
  · exact isClosed_Icc.preimage continuous_rad

variable [Underway]

lemma slot_visit (v : Stop s l x y) :
    Ev (∀ᶠ z in 𝓝 x, land pilot l z ∈ slot s) := by
  cases s
  · exact .all (.of_forall fun _ => trivial)
  · evt [v.radius, v.land_slide.uc.continuous] with r k
    exact (continuous_rad.continuousAt.comp k).eventually
      (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) r.1) (lt_of_le_of_lt r.2 (by norm_num)))

lemma valve_visit (v : Stop s l x y) (d a : ℝ) :
    Ev (valve s d a l =ᶠ[𝓝 x] (xAlbum l).tape * liftS s (hoop * shut s d a) l) := by
  evt [slot_visit v] with h
  filter_upwards [h] with z hz
  rw [valve, ite_eq_left hz, one_mul, Pi.mul_apply]

lemma valve_blot [Ladder] (v : Stop s l x y) (d a : ℝ) (p : Range b) :
    H.Sym b 0 (valve s d a l) x := by
  have t : H.Sym 0 0 (hoop * shut s d a) y :=
    (hoop_blot y).ksmul₀ ((shut_glint ..).blot v.here)
  exact ((v.tape.kcost p.rise).ksmul₀ (v.liftS_blot (t.kcost p.nn) p.rise p.nn)).congr
    (valve_visit v d a)

lemma valve_core (v : AtCore Δ pilot s l x y) (hy : OnDeck y s) (d a : ℝ) :
    Ev (valve s d a l ∘ recede s l =ᶠ[𝓝 y] shut s d a) := by
  evt [valve_visit v.stop d a, v.stop.converge, v.one hy, v.stop.roundS (hoop * shut s d a),
    hy.hoop] with g k t r h
  change Tendsto (recede s l) (𝓝 y) (𝓝 x) at k
  filter_upwards [k.eventually g, t, r, h] with z gz tz rz hz
  change (xAlbum l).tape (recede s l z) = 1 at tz
  rw [Function.comp_apply] at rz
  rw [Function.comp_apply, gz, Pi.mul_apply, tz, one_mul, rz, Pi.mul_apply, hz,
    Pi.one_apply, one_mul]

lemma echo_tape : Echo Δ (fun l => (xAlbum l).tape) :=
  echo_case _ fun _ _ _ _ => rfl

lemma echo_valve (s : Side) (d a : ℝ) : Echo Δ (valve s d a) := by
  have g := echo_tape
  have k : Echo Δ (liftS s (hoop * shut s d a)) := echo_liftS ((shut_glint s d a).per.mono
    fun h z => congrArg₂ (· * ·) (hoop_per Δ z) (h z)) s
  unfold Echo at *
  evt [g, k, echo_land] with g k e
  intro j hj l hl
  funext z
  unfold valve
  rw [g j hj l hl, k j hj l hl, e j hj l hl]
  cases s <;> simp [slot, rad_add]

/-- If a tape inlet is activated (even at a tape-box boundary), it is on a
visit and sufficiently late for the envelope to be fully armed. -/
lemma active (hd : 1 ≤ d) (e : d < a) (hl : Ev l.Ok)
    (on : Ev (¬ valve s d a l =ᶠ[𝓝 x] 0)) :
    ∃ y : ℋ (X 4), Stop s l x y ∧ Ev (d ≤ startX s y) := by
  let y : ℋ (X 4) := readCylinder s (land pilot l x)
  have facts : Ev (x ∈ (xAlbum l).box ∧ y ∈ quay s ∧ maps s y ∧
      toMaster s y = land pilot l x ∧ d ≤ startX s y) := by
    evt [pilot_ok.sound, on, hl, start_regX s, show
      Ev (StartsX s d (shut s d a)) from shut_start s e] with snd on hl k g
    have hx : x ∈ (xAlbum l).box := by
      by_contra b
      apply on
      filter_upwards [Case.tape_germ_zero (snd.legit.r l hl) (snd.legit.width l hl)
        (fun h => b (interior_subset h))] with z hz
      rw [valve, hz, Pi.zero_apply, mul_zero, zero_mul]
    have c : ContinuousAt (land pilot l) x :=
      (((snd.pocket l hl).emb x hx).comp (continuousAt_const.prodMk_nhds continuousAt_id)).add
        continuousAt_const
    let D := readCylinder s ∘ land pilot l
    have f : ∃ᶠ z in 𝓝 x, valve s d a l z ≠ 0 := not_eventually.mp on
    have g' : ∃ᶠ z in 𝓝 x, land pilot l z ∈ slot s ∧ rad (D z) ≤ 1 ∧ d ≤ startX s (D z) := by
      apply f.mono
      intro z hz
      rw [valve, liftS, Function.comp_apply, Function.comp_apply, Pi.mul_apply,
        mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hz
      exact ⟨of_not_not fun b => hz.1.1 (ite_eq_right b),
        le_of_not_gt fun b => hz.2.1 (hoop_zero b.le),
        le_of_not_gt fun b => hz.2.2 (g _ b)⟩
    obtain ⟨m, p, u⟩ := slot_map ((slot_closed s).mem_of_frequently_of_tendsto
      (g'.mono fun _ => And.left) c)
    have t : Tendsto D (𝓝 x) (𝓝 y) := u.comp c
    have cy : rad y ≤ 1 :=
      isClosed_Iic.mem_of_frequently_of_tendsto (g'.mono fun _ h => h.2.1)
        (continuous_rad.continuousAt.tendsto.comp t)
    have r : d ≤ startX s y :=
      isClosed_Ici.mem_of_frequently_of_tendsto (g'.mono fun _ h => h.2.2)
        (k.continuousAt.tendsto.comp t)
    refine ⟨hx, ?_, m, p, r⟩
    cases s
    · exact ⟨cy, le_trans (by price only [hd]) r⟩
    · exact cy
  simp only [Ev.and_iff] at facts
  obtain ⟨box, hy, m, p, t⟩ := facts
  exact ⟨@y, pilot_ok.visit hy m hl box p, t⟩

/-- Use `Insert.repair`, masking the code. This retains its core
reading, but makes it controlled on all tape queries and with an
increasing envelope. Costs us an arbitrarily small inlet shift. -/
theorem repair [Ladder] (p : Range b) (h : Cor s a b c f)
    {z : ℝ} (hz : 1 ≤ z) (g : z < a) (ha : a ≤ 1.4) :
    ∃ r u : ℋ VecF, Repair s z b c f r u := by
  obtain ⟨d, t, e⟩ := exists_between g
  have line {l : ℋ Kit.Lens} := lineup s hz t (e.le.trans ha) (l := l)
  obtain ⟨τ, k, j⟩ := h.code
  apply Insert.repair (τ := maskBy (valve s d a) τ) (w := weights s z d c)
  refine ⟨p, echo_mask (echo_valve ..) k.echo, echo_weights .., ?_,
    fun hl => (line hl).step _, fun hl => mask_per (k.per hl), ?_, ?_,
    fun v => (line v.ok).early v⟩
  · exact Represents.congr (j.mask fun v hy => valve_core v hy d a)
      fun _ _ => (shut_keep e h.start).mono fun e => e.symm
  · intro l hl x _
    by_cases off : Ev (valve s d a l =ᶠ[𝓝 x] 0)
    · refine Test.DualAt.zero.congr ?_
      evt [off]
      filter_upwards [off] with z hz
      intro ψ
      simp only [maskBy, hz, Pi.zero_apply, zero_smul]
    · obtain ⟨y, v, r⟩ := active (hz.trans t.le) e hl (Ev.not_iff.mpr off)
      apply ((k.warp v).scale p v.toTicket (valve_blot v d a p)).dual.mono
      rw [reel_K]
      dominance only [(line hl).armed (c := c) v r]
  · intro l x y v
    have q : Ev (0 < weights s z d c l (x 3)) := .all (ramp_pos ..)
    have r : Ev (weights s z d c l (x 3) ≤ H.val ^ c) := .all (ramp_bound ..)
    dominance only [q, r]

end Latch

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
