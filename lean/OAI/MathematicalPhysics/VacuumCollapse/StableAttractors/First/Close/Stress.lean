module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Session
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Logic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Macro
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Dyad
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Track
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Entry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.AnchorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Cap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

/-!
# Closing the rough cap perturbation

Compare [V] D10.1. `Entry` gave safety for cap/gauge inversion; now we need
control of cap stress and in particular of the nonlinear cap error.

Write h = bump, q = rise in cap stress, P = initiator (projected command stress).
Solve exactly using three unknowns q,v,w (stress rise, flux and excess):
* q = P - B v
* v = shot(h) + w
* w = react(h,q,v).

Here the last line is bilinear (between h and the pair); the identity comes
from multiplying through by the perturbed metric instead of Taylor expanding
inverse differences. We give all estimates simultaneously at both endpoints and
for (internal-scale) divided differences; see `run_react`.

To estimate w: replace h with the hard wave A in the reaction, and q
and v with the first-order answers for that wave alone. What remains is
precisely the statistically small cap quadratic. See `Tune.split` for
the key identities.

Close a barrier by absorption:
* dFlux (v minus the first-order answer for A) costs R in F(j,-1),
* v costs 1 in sup.

The simultaneous sup is important for the high tame bounds, and B's
smoothing then improves q to power -0.001 in sup.
Gain in the reaction cross-terms relies on the low Lip interpolation bounds
for hard waves and the extra smallness of first derivatives of soft waves.
For hard waves the high norms are treated by **scaled multipliers**, not tame
products. See `soft_react`, `hard_react`.

Thus the cost of both replacements is below budget and w small
(`Duet.excess_F`, also used in the absorption). The final cap
error for the vacuum equation is B applied to w: `Duet.cap_err`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear
attribute [local instance 950] FiniteDimensional.rclike_to_real -- faster synthesis

noncomputable section

attribute [local instance] Run.curr

open Red
open DSS (rpd)

variable [Cut]

/-! ## Algebra -/

section
variable [Trial]

def shot (u : X 4) (a : Met) : Vec :=
  dD (bg u) a (wheel u).S

def react (u : X 4) (a q : Met) (v : Vec) : Vec :=
  dD (bg u) a q - mass u a v

def flux (s : Book) (u : X 4) (x : State) : Vec :=
  subD (bg u + bump s u x) (bg u) (cap (refAt u) (actual s u x))

def rise (s : Book) (u : X 4) (x : State) : Met :=
  cap (refAt u) (actual s u x) - (wheel u).S

def excess (s : Book) (u : X 4) (x : State) : Vec :=
  flux s u x - shot u (bump s u x)

def initiator (u : X 4) (x : State) : Met :=
  project (refAt u) (cmd u x).S

def dFlux (s : Book) (u : X 4) (x : State) : Vec :=
  flux s u x - shot u (hard s u x)

def dRise (s : Book) (u : X 4) (x : State) : Met :=
  initiator u x - (anchor u).B (dFlux s u x)

def tail (s : Book) (u : X 4) (x : State) : Met :=
  wave s u x - hard s u x

variable {u : X 4} {a b : Met}

theorem Seat.shot_add (h : Seat u) (ha : COn 1 a {0}ᶜ) (hb : COn 1 b {0}ᶜ) :
    shot u (a+b) = shot u a + shot u b := by
  simpa [shot] using h.dD_left ha hb 1 1 (wheel u).S

theorem Seat.react_left (h : Seat u) (ha : COn 1 a {0}ᶜ) (hb : COn 1 b {0}ᶜ)
    (c d : ℝ) (q : Met) (v : Vec) :
    react u (c • a + d • b) q v = c • react u a q v + d • react u b q v := by
  unfold react
  rw [h.dD_left ha hb, smul_sub, smul_sub, ← add_sub_add_comm]
  congr 1
  funext
  simp [mass, Mat.mm_add, Mat.add_mv]

theorem Seat.react_add (h : Seat u) (ha : COn 1 a {0}ᶜ) (hb : COn 1 b {0}ᶜ)
    (q : Met) (v : Vec) :
    react u (a+b) q v = react u a q v + react u b q v := by
  simpa using h.react_left ha hb 1 1 q v

theorem react_right (u : X 4) (a q q' : Met) (v v' : Vec) (c d : ℝ) :
    react u a (c • q + d • q') (c • v + d • v') =
      c • react u a q v + d • react u a q' v' := by
  unfold react
  rw [dD_right, smul_sub, smul_sub, ← add_sub_add_comm]
  congr 1
  funext
  simp [mass, Mat.mv_add]

theorem react_sub (u : X 4) (a q q' : Met) (v v' : Vec) :
    react u a (q-q') (v-v') = react u a q v - react u a q' v' := by
  simpa [sub_eq_add_neg] using react_right u a q q' v v' 1 (-1)

theorem react_shot (u : X 4) (a : Met) :
    react u a (-(anchor u).B (shot u a)) (shot u a) = capQuad u a := by
  let f := (anchor u).B (shot u a)
  change dD (bg u) a (-f) - mass u a (shot u a) =
    -(mass u a (shot u a)) - dD (bg u) a f
  have h : dD (bg u) a (-f) = -(dD (bg u) a f) := by
    simpa using dD_right u a f f 0 (-1)
  rw [h]
  abel

theorem Seat.react_slope (h : Seat u) (a q : Bool → Met) (v : Bool → Vec)
    (ha : ∀ k, COn 1 (a k) {0}ᶜ) (d : ℝ) :
    run d .slope (fun k => react u (a k) (q k) (v k)) =
      react u (run d .slope a) (q true) (v true) +
      react u (a false) (run d .slope q) (run d .slope v) := by
  unfold run
  simp only [smul_add, smul_neg, sub_eq_add_neg, ← neg_smul]
  rw [h.react_left (ha _) (ha _), react_right]
  simp only [neg_smul]
  abel

theorem Seat.B_sub (h : Seat u) {v w : Vec}
    (hv : Gear.Has per 6 v) (hw : Gear.Has per 6 w) :
    (anchor u).B (v-w) = (anchor u).B v - (anchor u).B w := by
  simpa [sub_eq_add_neg] using h.B_lin hv hw 1 (-1)

-- Projection of actual stress command around macro.

theorem Seat.project_add_stress (h : Seat u) {q : Met} (hq : Gear.Has per 6 q) :
    project (refAt u) ((wheel u).S + q) = (wheel u).S + project (refAt u) q := by
  have hs := h.ticket.has.snd.snd.snd
  have he : Red.D (bg u) ((wheel u).S + q) = Red.D (bg u) q := by
    funext x
    have he := Red.D_lin (g := bg u) 1 1
      (hs.2.cOn (n := 1) priced x)
      (hq.2.cOn (n := 1) priced x)
    simpa [h.stress] using he
  change (wheel u).S + q - (anchor u).B (Red.D (bg u) ((wheel u).S + q)) = _
  rewrite [he, add_sub_assoc]
  rfl

end

/-! ## Run transport -/

section
open scoped Dominance EvRW StableAttractors.Price
variable [Run] {η j : ℝ} {s : ℋ Book} {u : ℋ (X 4)}
  {x : ℋ State} {d : ℋ ℝ} {z : ℋ (Bool → State)} {r : ℋ ℝ}

omit [Cut] [Run] in
theorem run_congr {E : Type} [AddCommGroup E] [Module ℝ E]
    {v w : ℋ (Bool → E)} (e : ∀ k, Ev (v k = w k)) {i : Probe} :
    Ev (run d i v = run d i w) := by
  evt [e false, e true] with hl hr
  exact congrArg (run d i) (funext fun | false => hl | true => hr)

namespace Here

theorem run_shot (hu : Here u) {a : ℋ (Bool → Met)}
    (hc : ∀ k, Ev (COn 1 (a k) {0}ᶜ)) (d : ℋ ℝ) (i : Probe) :
    Ev (run d i (fun k => shot u (a k)) = shot u (run d i a)) := by
  evt [hu.seat, hc true, hc false] with h ht hf
  exact run_lin _ _ (shot u) fun _ _ => h.dD_left ht hf _ _ _

theorem run_B (hu : Here u) {v : ℋ (Bool → Vec)}
    (hv : ∀ k, Ev (Gear.Has per 6 (v k))) (d : ℋ ℝ) (i : Probe) :
    Ev (run d i (fun k => (anchor u).B (v k)) = (anchor u).B (run d i v)) := by
  evt [hu.seat, hv true, hv false] with h ht hf
  exact run_lin _ _ (anchor u).B (h.B_lin ht hf)

theorem run_project (hu : Here u) {v : ℋ (Bool → Met)}
    (hv : ∀ k, Ev (Gear.Has per (6+1) (v k))) (d : ℋ ℝ) (i : Probe) :
    Ev (run d i (fun k => project (refAt u) (v k)) = project (refAt u) (run d i v)) := by
  have h := hu.run_B (fun k => hu.divergence_reg priced (hv k)) d i
  evt [h, hv true, hv false] with h ht hf
  have e := run_lin (f := v) d i (Red.D (bg u)) fun _ _ => funext fun _ => Red.D_lin _ _
    (ht.2.cOn (n := 1) priced _) (hf.2.cOn (n := 1) priced _)
  change run d i (fun k => v k - (anchor u).B (Red.D (bg u) (v k))) = _
  rewrite [run_sub, h, e]
  rfl

/-- Lifting bilinear estimates to probes: check the cross terms. -/
theorem run_react {P : ℋ Vec → Prop} (hu : Here u)
    {a q : ℋ (Bool → Met)} {v : ℋ (Bool → Vec)}
    (hc : ∀ k, Ev (COn 1 (a k) {0}ᶜ))
    (hp : ∀ {x y : ℋ Vec}, P x → P y → P (x+y))
    (he : ∀ {x y : ℋ Vec}, P x → Ev (x = y) → P y)
    (h : ∀ i j, P (react u (run d i a) (run d j q) (run d j v))) (i : Probe) :
    P (run d i (fun k => react u (a k) (q k) (v k))) := by
  cases i
  · exact h .atLeft .atLeft
  · exact h .atRight .atRight
  apply he (hp (h .slope .atRight) (h .atLeft .slope))
  evt [hu.seat, hc true, hc false] with hs ht hf
  exact (hs.react_slope a q v (by rintro (_|_) <;> assumption) d).symm

theorem run_react_F (hu : Here u)
    {a q : ℋ (Bool → Met)} {v : ℋ (Bool → Vec)}
    (hc : ∀ k, Ev (COn 1 (a k) {0}ᶜ))
    (h : ∀ i l, F j (-1) (react u (run d i a) (run d l q) (run d l v)) r) (i : Probe) :
    F j (-1) (run d i (fun k => react u (a k) (q k) (v k))) r :=
  hu.run_react (P := fun y => F j (-1) y _) hc F.add F.congr h i

end Here

/-! ## Reaction estimates -/

omit [Cut] in
theorem freq_ge : Ev (1 ≤ freq) := .all one_lt_freq.le

section
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Gear Y] [Gear.Lawful Y] {f : ℋ Y}

omit [Cut] in
theorem F.minus (h : F j (-1) f r) : H (-0.495) f r :=
  h.lo.lower priced

omit [Cut] in
theorem F.half (h : F j 0 f r) : H 0.505 f r :=
  h.lo.lower priced

theorem F.has_low (hj : Level j) {t : ℝ} (ht : -1 ≤ t) (h : F j t f r) :
    Ev (Gear.Has per 6 f) :=
  h.hi.has.mono fun h => h.lower (by price only [hj.huge, ht])

end

omit [Run] in
theorem Level.int_shift (hj : Level j) : ∃ i : ℕ, j + -1 = i := by
  exact ⟨⌊j⌋₊-1, by price only [hj.cast_floor, hj.huge]⟩

theorem slowF (hj : Level j) {f : ℋ Met} (hf : ∀ t, H t f r) : F j 0 f r :=
  ⟨hf _, (hf _).mono (by dominance only [hj.huge, N_facts])⟩

namespace Here

variable {a q : ℋ Met} {v : ℋ Vec}

theorem B_minus (hu : Here u) (hj : Level j) (hv : F j (-1) v r) :
    F j 0 ((anchor u).B v) r := by
  have hr := hv.has_low hj le_rfl
  exact ⟨(hu.B_bound hr hv.lo).lower priced,
    (hu.B_bound hr hv.hi).lower priced⟩

/-- Hard estimates. Field of size `b` at scale N costs `b N^0.505`
for multiplication of a pair q,v in F(j,0) × F(j,-1) by this field and
its derivatives in the reaction. Low orders by low Lip interpolation;
high by *scaled* estimates on input and multiplier. -/
theorem hard_dD {b : ℋ ℝ} (hu : Here u) (hj : Level j)
    (ha : Full freq a b) (hq : F j 0 q r) :
    F j (-1) (dD (bg u) a q) (r * b * powN 0.505) := by
  constructor
  · have hc := (hq.has_low hj priced).mono fun h => h.2.cOn (n := 1) priced
    exact (hu.dD_lip freq_ge (ha.jet.lower le_top) ha.echo hq.half hc).lower priced
  · have sc : Scaled (j + -1) freq q r :=
      ⟨freq_ge, hq.half.lower priced,
        (hq.middle (u := j + -1) (by price only [hj.huge]) priced).mono
          (by dominance only [N_facts])⟩
    refine hu.dD_bound (ha.reg 1) (fun B => ?_) (fun i B => ?_)
    · apply (sc.bilin ha B.flip hj.int_shift).hi.mono
      dominance only [N_facts]
    · apply (sc.bilin (ha.rpd freq_ge i) B.flip hj.int_shift).hi.mono
      dominance only [N_facts]

theorem hard_shot {b : ℋ ℝ} (hu : Here u) (hj : Level j) (ha : Full freq a b) :
    F j (-1) (shot u a) (b * powN 0.505) := by
  simpa [shot] using hu.hard_dD hj ha (slowF hj hu.stress_full.slow)

theorem hard_react {b : ℋ ℝ} (hu : Here u) (hj : Level j)
    (ha : Full freq a b) (hq : F j 0 q r) (hv : F j (-1) v r) :
    F j (-1) (react u a q v) (r * b * powN 0.505) := by
  apply (hu.hard_dD hj ha hq).sub
  constructor
  · apply (hu.mass_lip freq_ge (ha.jet.lower le_top) ha.echo hv.minus).weaken priced
    dominance only [N_facts]
  · have sc : Scaled (j + -1) freq v (r * powN 0.495) :=
      ⟨freq_ge,
        (hv.middle priced (by price only [hj.huge])).mono
          (by dominance only [N_facts]), hv.hi.mono (by dominance only [N_facts])⟩
    refine hu.mass_bound fun B => ?_
    apply (sc.bilin ha B.flip hj.int_shift).hi.mono
    dominance only [N_facts]

theorem soft_shot (hu : Here u) (hj : Level j) (ha : F j 1 a r) :
    F j (-1) (shot u a) r :=
  let hr := ha.has_low hj priced
  ⟨hu.divergence_var hr (ha.lo.lower priced),
    hu.divergence_var hr (ha.hi.lower priced)⟩

private theorem soft_term (hj : Level j)
    (ha : H 0 a R) (ha' : H (j + -1) a (R * powN (j-0.505))) (hsa : Sup a 1)
    (hq : F j 0 q (r * powN (-0.495))) (hsq : Sup q (r * powN (-0.001)))
    (B : Mat 4 →L[ℝ] Mat 4 →L[ℝ] ℝ) :
    F j (-1) (fun x => B (a x) (q x)) (r * powN (-1.0005)) := by
  constructor
  · have hc := hq.has_low hj priced
    apply (ha.sup_mul hsq (hc.mono fun h => h.lower priced) B).weaken priced
    dominance only [rad_eq, N_facts]
  · have hq' := hq.middle (u := j + -1) (by price only [hj.huge]) priced
    apply (ha'.tame hq' hsa hsq B (by price only [hj.huge])).mono
    dominance only [rad_eq, N_facts]

/-- Reaction to soft (metric correction) is below budget.

For dD term: low via sup q and L² first derivative of metric correction;
high via tame. For mass term: low via Lip interpolation as first derivative
has a gain; high via tame. -/
theorem soft_react (hu : Here u) (hj : Level j)
    (haX : HX (bg u) j a R)
    (hq : F j 0 q (r * powN (-0.495))) (hsq : Sup q (r * powN (-0.001)))
    (hv : F j (-1) v (r * powN (-0.495))) (hsv : Sup v r) :
    F j (-1) (react u a q v) (r * powN (-1.0005)) := by
  have ha := haX.metric
  have hj1 := haX.jet_one hj.huge
  have hc := hj1.reg (i := 1) le_rfl
  have hp : Ev (1 ≤ powN 0.996) :=
    .all (Real.one_le_rpow one_lt_freq.le (by norm_num))
  have hw := soft_term hj (ha.lo.lower priced) (ha.hi.lower priced)
    (hj1.sup.mono (by dominance only [rad_eq, N_facts])) hq hsq
  have hd := fun i => soft_term hj ((ha.lo.rpd hc i).lower priced)
    ((ha.hi.rpd hc i).lower priced)
    ((hj1.rpd hp i (k := 0) (by simp)).sup.mono (by dominance only [rad_eq, N_facts])) hq hsq
  refine F.sub ⟨hu.dD_bound hc (fun B => (hw B).lo) (fun i B => (hd i B).lo),
    hu.dD_bound hc (fun B => (hw B).hi) (fun i B => (hd i B).hi)⟩ ⟨?_, ?_⟩
  · apply (hu.mass_lip hp hj1 ha.lo.echo hv.minus).weaken priced
    dominance only [rad_eq, N_facts, hp]
  · apply hu.mass_bound
    intro B
    have hh := ha.middle (u := j + -1) (by price only [hj.huge]) priced
    apply (hh.tame hv.hi hj1.sup hsv B (by price only [hj.huge])).mono
    dominance only [rad_eq, N_facts]

private theorem dD_sup_one (hu : Here u)
    (ha : Jet 1 freq a (powN (-1))) (hq : Sup q r) : Sup (dD (bg u) a q) r := by
  apply (hu.dD_sup (ha.reg le_rfl) (ha.sup.mono ?_)
    (fun i => (ha.rpd freq_ge i (k := 0) (by simp)).sup) hq).mono
  all_goals dominance only [N_facts]

theorem react_sup (hu : Here u)
    (ha : Jet 1 freq a (powN (-1))) (hq : Sup q (r * powN (-0.001))) (hv : Sup v r) :
    Sup (react u a q v) (r * powN (-0.001)) :=
  (hu.dD_sup_one ha hq).sub ((hu.mass_sup ha.sup hv).mono (by dominance only [N_facts]))

theorem shot_sup (hu : Here u) (ha : Jet 1 freq a (powN (-1))) : Sup (shot u a) 1 :=
  hu.dD_sup_one ha hu.stress_full.sup

end Here

/-! ## Exact law -/

namespace Tune

theorem cap_law (h : Tune η s u j x) :
    Ev (Gear.Has per j (cap (refAt u) (actual s u x)) ∧
      Red.D (bg u + bump s u x) (cap (refAt u) (actual s u x)) = 0 ∧
      rise s u x = initiator u x - (anchor u).B (flux s u x)) := by
  evt [h.here.seat, h.entry, (h.cmd_norm 6).has] with seat he hc
  have hj := h.level.cast_floor
  obtain ⟨hg, hd, _, heq⟩ := he.toSite.cap_spec (s := j)
    (by price only [h.level.huge]) (by price only [hj])
    (he.has.snd.snd.snd.lower (by price only [hj]))
  refine ⟨hg, hd, ?_⟩
  change _ = project (refAt u) ((wheel u).S+(cmd u x).S) -
    (anchor u).B (flux s u x) at heq
  rw [seat.project_add_stress hc.snd.snd] at heq
  unfold rise initiator
  rw [heq]
  abel

theorem flux_has (h : Tune η s u j x) :
    Ev (Gear.Has per (j + -1) (flux s u x)) := by
  have hd := h.here.divergence_reg (t := j + -1) (by price only [h.level.huge])
    (h.cap_law.mono fun h => h.1.lower priced)
  evt [h.cap_law, hd] with hl hd
  unfold flux
  rw [← D_sub, hl.2.1, zero_sub]
  exact hd.neg

theorem excess_eq (h : Tune η s u j x) :
    Ev (excess s u x = react u (bump s u x) (rise s u x) (flux s u x)) := by
  evt [h.here.seat, h.entry] with seat he
  obtain ⟨_, hg⟩ := he.base
  have hl := seat.subD_eq (δ := bump s u x)
    ⟨_, hg.lower (by price only [h.level.huge, h.level.cast_floor])⟩
    (cap (refAt u) (actual s u x))
  change flux s u x = _ - mass u _ (flux s u x) at hl
  have hr : dD (bg u) (bump s u x) (rise s u x) =
      dD (bg u) (bump s u x) (cap (refAt u) (actual s u x)) - shot u (bump s u x) := by
    simpa [rise, shot, sub_eq_add_neg] using
      dD_right u (bump s u x) (cap (refAt u) (actual s u x)) (wheel u).S 1 (-1)
  unfold excess react
  rw [hr, sub_right_comm, ← hl]

private theorem flux6 (h : Tune η s u j x) : Ev (Gear.Has per 6 (flux s u x)) :=
  h.flux_has.mono fun hf => hf.lower (by price only [h.level.huge])

theorem wave_reg (h : Tune η s u j x) : Ev (COn 1 (wave s u x) {0}ᶜ) := h.wave_full.reg 1

theorem hard_reg (h : Tune η s u j x) : Ev (COn 1 (hard s u x) {0}ᶜ) := h.data.size.reg 1

theorem tail_reg (h : Tune η s u j x) : Ev (COn 1 (tail s u x) {0}ᶜ) := h.data.tail.reg 1

theorem soft_reg (h : Tune η s u j x) : Ev (COn 1 x.2 {0}ᶜ) :=
  (h.X_norm.jet_one h.level.huge).reg (i := 1) le_rfl

/-- Split off hard wave to isolate the hard cap quadratic. -/
theorem split (h : Tune η s u j x) :
    Ev (
      dFlux s u x = excess s u x + shot u (tail s u x) + shot u x.2 ∧
      excess s u x = react u (hard s u x) (dRise s u x) (dFlux s u x) +
        capQuad u (hard s u x) +
        react u (tail s u x) (rise s u x) (flux s u x) +
        react u x.2 (rise s u x) (flux s u x)
    ) := by
  have ha := (h.here.hard_shot h.level h.data.size).has_low h.level le_rfl
  evt [h.here.seat, h.wave_reg, h.hard_reg, h.tail_reg, h.soft_reg, h.excess_eq, h.flux6,
    ha, h.cap_law] with seat hw ha ht hs ex vf va hl
  have a : wave s u x = hard s u x + tail s u x := (add_sub_cancel ..).symm
  constructor
  · unfold excess bump dFlux
    rw [seat.shot_add hw hs, a, seat.shot_add ha ht]
    abel
  · have e : dRise s u x = rise s u x - (-(anchor u).B (shot u (hard s u x))) := by
      unfold dRise dFlux
      rw [seat.B_sub vf va, hl.2.2]
      abel
    rewrite [ex, e]
    unfold dFlux bump
    rw [seat.react_add hw hs, a, seat.react_add ha ht, react_sub, react_shot,
      sub_add_cancel]

theorem error_eq (h : Tune η s u j x) :
    Ev (capErr s u x = (anchor u).B (excess s u x)) := by
  have hs := h.here.soft_shot h.level h.X_norm.metric
  have hw := h.here.hard_shot h.level h.wave_full
  evt [h.here.seat, h.cap_law, h.flux6, hs.has_low h.level le_rfl, hw.has_low h.level le_rfl,
      h.soft_reg, h.wave_reg] with seat hl hf hs hw hcs hcw
  have er : cap (refAt u) (actual s u x) - (wheel u).S =
      initiator u x - (anchor u).B (flux s u x) := hl.2.2
  have ed : dcap (refAt u) (wheel u) (varCell u x) =
      initiator u x - (anchor u).B (shot u x.2) := seat.dcap_eq _
  have eb : (anchor u).B (shot u (wave s u x) + shot u x.2) =
      (anchor u).B (shot u (wave s u x)) + (anchor u).B (shot u x.2) := by
    simpa using seat.B_lin hw hs 1 1
  change (wheel u).S + dcap (refAt u) (wheel u) (varCell u x) -
    (anchor u).B (shot u (wave s u x)) - cap (refAt u) (actual s u x) =
    (anchor u).B (flux s u x - shot u (wave s u x + x.2))
  rw [ed, seat.shot_add hcw hcs, seat.B_sub hf (hw.add hs), eb,
    sub_eq_iff_eq_add.mp er]
  abel

end Tune

/-! ## Infrastructure for absorption -/

section
omit [Cut]

/-- The measurement has a representative modulo subpower losses. -/
def Measure (P : ℋ ℝ → Prop) : Prop :=
  ∃ c : ℋ ℝ, ∀ r, P r ↔ N.g.Dom c r

namespace Measure
variable {P Q : ℋ ℝ → Prop}

theorem and (hp : Measure P) (hq : Measure Q) :
    Measure (fun r => P r ∧ Q r) := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  refine ⟨max |p| |q|, fun r => ?_⟩
  dsimp only
  rw [hp, hq]
  constructor
  · rintro ⟨a, b⟩
    dominance only [a, b]
  · intro h
    constructor <;> dominance only [h]

theorem shift (hp : Measure P) (a : ℝ) : Measure (fun r => P (r * powN a)) := by
  obtain ⟨p, hp⟩ := hp
  refine ⟨p / powN a, fun r => ?_⟩
  dsimp only
  rw [hp]
  constructor <;> intro h <;> dominance only [N_facts, h]

theorem probe {P : Probe → ℋ ℝ → Prop} (h : ∀ i, Measure (P i)) :
    Measure (fun r => ∀ i, P i r) := by
  obtain ⟨c, hc⟩ := (h .atLeft).and ((h .atRight).and (h .slope))
  refine ⟨c, fun r => ?_⟩
  rw [← hc]
  exact ⟨fun h => ⟨h _, h _, h _⟩, fun h i => by cases i; exact h.1; exact h.2.1; exact h.2.2⟩

variable {f : ℋ Vec} {t : ℝ}

theorem sob (h : Ev (Gear.Has per t f)) : Measure (H t f) :=
  ⟨_, fun _ => ⟨H.norm, fun hn => ⟨h, hn⟩⟩⟩

theorem hybrid (hj : 2 ≤ j) (h : Ev (Gear.Has per (j + -1) f)) :
    Measure (F j (-1) f) := by
  obtain ⟨c, hc⟩ := (sob (t := 0.505 + -1) (h.mono fun h => h.lower (by linarith only [hj]))).and
    ((sob h).shift (j-0.505))
  exact ⟨c, fun r => Iff.trans ⟨fun h => ⟨h.lo, h.hi⟩, fun h => ⟨h.1, h.2⟩⟩ (hc r)⟩

theorem pointwise (h : Sup f r) : Measure (Sup f) := by
  let S : ℋ (Set ℝ) := {v | v = 0 ∨ ∃ x, x ≠ 0 ∧ v = ‖f x‖}
  have hb : ∀ b : ℋ ℝ, Sup f b → ∃ c : ℋ ℝ, N.g.Dom c b ∧ Ev (c ∈ upperBounds S) := by
    intro b h
    obtain ⟨c, hc, h⟩ := h.bound
    refine ⟨c, hc, h.mono fun h v hv => ?_⟩
    rcases hv with rfl | ⟨x, hx, rfl⟩
    · exact h.1
    · exact h.2 x hx
  obtain ⟨_, _, hu⟩ := hb r h
  have hl := hu.mono fun h => isLUB_csSup (show S.Nonempty from ⟨0, Or.inl rfl⟩) ⟨_, h⟩
  refine ⟨sSup S, fun b => ⟨fun hf => ?_, fun hc x hx => ?_⟩⟩
  · obtain ⟨c, hc, hu'⟩ := hb b hf
    apply hc.mono_left
    evt [hl, hu']
    have hp : 0 ≤ sSup S := hl.left (Or.inl rfl)
    rw [Real.norm_of_nonneg hp]
    exact (hl.right hu').trans (le_abs_self _)
  · apply hc.mono_left
    evt [hl, hx]
    exact (hl.left (Or.inr ⟨x, hx, rfl⟩)).trans (le_abs_self _)

/-- Absorb a priori losses. -/
theorem absorb (hp : Measure P) (a : ℝ) (ha : a < 0)
    (h : ∀ b : ℋ ℝ, N.g.Dom (1 : ℋ ℝ) b → P b → P (max 1 |b * powN a|)) : P 1 := by
  obtain ⟨c, hc⟩ := hp
  apply (hc _).mpr
  have hh := (hc _).mp (h (max 1 |c|) (by dominance) ((hc _).mpr (by dominance)))
  dominance only [hh, N_facts, ha]

end Measure

end

/-! ## Closing the inequalities -/

namespace Duet
variable (h : Duet η s u j d z)
include h

-- Probe any observable on states.

local notation "test" i:arg f:arg => run d i (fun k => f s u (z k))

theorem flux_reg (i : Probe) :
    Ev (Gear.Has per (j + -1) (test i flux)) := by
  evt [(h.tune true).flux_has, (h.tune false).flux_has] with hr hl
  cases i
  · exact hl
  · exact hr
  · exact (hr.sub hl).smul _

theorem impulse (i : Probe) :
    F j (-1) (run d i (fun k => shot u (hard s u (z k)))) (powN (-0.495)) := by
  evrw [h.here.run_shot (fun k => (h.tune k).hard_reg) d i]
  apply (h.here.hard_shot h.level (h.hard_cost i)).mono
  dominance only [N_facts]

theorem dFlux_reg (i : Probe) : Ev (Gear.Has per (j + -1) (test i dFlux)) := by
  evt [h.flux_reg i, (h.impulse i).hi.has] with hf ha
  unfold dFlux
  rw [run_sub]
  exact hf.sub ha

local notation "start" i:arg => run d i (fun k => initiator u (z k))

theorem starter (i : Probe) (t : ℝ) : H t (start i) R := by
  have ht (k : Bool) := (((h.tune k).cmd_norm (6+1)).snd.snd).has
  have hc (q : ℝ) : H q (run d i (fun k => (cmd u (z k)).S)) R := by
    unfold Cmd.S
    simpa only [run_snd] using (h.cmd_norm i q).snd.snd
  have a := h.here.project_bound (t := max 0 t) (by price only) (hc 10).has (hc _)
  apply (a.lower priced).congr
  exact (h.here.run_project ht d i).mono fun e => e.symm

theorem rise_eq (i : Probe) :
    Ev ((test i rise) = start i - (anchor u).B (test i flux)) := by
  evrw [← h.here.run_B (fun k => (h.tune k).flux6) d i]
  simp only [← run_sub]
  exact run_congr fun k => (h.tune k).cap_law.mono fun h => h.2.2

theorem dRise_eq (i : Probe) :
    Ev ((test i dRise) = start i - (anchor u).B (test i dFlux)) := by
  have hr k : Ev (Gear.Has per (j + -1) (dFlux s u (z k))) := by
    cases k
    · exact h.dFlux_reg .atLeft
    · exact h.dFlux_reg .atRight
  have e := h.here.run_B (fun k => (hr k).mono fun g =>
    g.lower (by price only [h.level.huge])) d i
  evt [e]
  rewrite [← e, ← run_sub]
  rfl

/-- Barrier at loss factor `r` (in usual sense mod subpower loss). -/
def Barrier (_h : Duet η s u j d z) (r : ℋ ℝ) :=
  ∀ i, F j (-1) (test i dFlux) (r * R) ∧ Sup (test i flux) r

theorem measure : Measure (Barrier h) :=
  Measure.probe fun i =>
    ((Measure.hybrid h.level.lower (h.dFlux_reg i)).shift radExp).and
    (Measure.pointwise (H.sup ⟨h.flux_reg i, .refl⟩ (by price only [h.level.huge])))

section
variable (hr : N.g.Dom (1 : ℋ ℝ) r) (hb : Barrier h r)
include hr hb

theorem flux_F (i : Probe) : F j (-1) (test i flux) (r * powN (-0.495)) := by
  apply (((hb i).1.add_max (h.impulse i)).mono (by dominance only [hr, N_facts, rad_eq])).congr
  evt []
  unfold dFlux
  rw [run_sub, sub_add_cancel]

theorem rise_F (i : Probe) : F j 0 (test i rise) (r * powN (-0.495)) := by
  evrw [h.rise_eq i]
  apply F.sub _ (h.here.B_minus h.level (h.flux_F hr hb i))
  exact (slowF h.level (h.starter i)).mono (by dominance only [hr, N_facts, rad_eq])

theorem dRise_F (i : Probe) : F j 0 (test i dRise) (r * R) := by
  evrw [h.dRise_eq i]
  apply F.sub _ (h.here.B_minus h.level (hb i).1)
  exact (slowF h.level (h.starter i)).mono (by dominance only [hr])

theorem rise_sup (i : Probe) : Sup (test i rise) (r * powN (-0.001)) := by
  have f := h.flux_F hr hb i
  apply Sup.congr _ ((h.rise_eq i).mono fun h => h.symm)
  apply Sup.sub
  · exact ((h.starter i 3).sup priced).mono (by dominance only [hr, N_facts, rad_eq])
  · exact h.here.B_sup (f.has_low h.level le_rfl) (hb i).2
      (f.lo.weaken priced (by dominance only [N_facts]))

/-- Given the barrier with loss `r`, excess is below budget modulo the same loss. -/
theorem excess_F (i : Probe) : F j (-1) (test i excess) (r * strict η) := by
  evrw [run_congr (d := d) (i := i) (fun k => (h.tune k).split.mono fun h => h.2)]
  simp only [run_add]
  refine ((F.add ?_ ?_).add ?_).add ?_
  · refine h.here.run_react_F (fun k => (h.tune k).hard_reg) (fun k l => ?_) i
    apply (h.here.hard_react h.level (h.hard_cost k) (h.dRise_F hr hb l) (hb l).1).mono
    dominance only [N_facts, h.tiny, beta_info, rad_eq]
  · exact ((h.cap_quad i).lower h.level.half h.level.le).mono (by dominance only [hr])
  · refine h.here.run_react_F (fun k => (h.tune k).tail_reg) (fun k l => ?_) i
    apply (h.here.hard_react h.level (h.tail_cost k) (h.rise_F hr hb l) (h.flux_F hr hb l)).mono
    dominance only [N_facts, h.tiny, beta_info, rad_eq]
  · refine h.here.run_react_F (fun k => (h.tune k).soft_reg) (fun k l => ?_) i
    apply (h.here.soft_react h.level (h.X_norm k) (h.rise_F hr hb l)
      (h.rise_sup hr hb l) (h.flux_F hr hb l) (hb l).2).mono
    dominance only [N_facts, h.tiny, beta_info, rad_eq]

omit hr hb in
theorem bump_c (k : Bool) : Ev (COn 1 (bump s u (z k)) {0}ᶜ) :=
  (h.tune k).bump_jet.reg le_rfl

theorem excess_sup (i : Probe) : Sup (test i excess) (r * powN (-0.001)) := by
  apply Sup.congr _ (run_congr fun k => (h.tune k).excess_eq.mono fun h => h.symm)
  apply h.here.run_react (P := fun y => Sup y _) h.bump_c Sup.add Sup.congr
  exact fun k l => h.here.react_sup (h.bump_jet k) (h.rise_sup hr hb l) (hb l).2

/-- Barrier improves by a power until loss is subpower. -/
theorem improve : Barrier h (max 1 |r * powN (-η)|) := by
  intro i
  constructor
  · evrw [run_congr (d := d) (i := i) (fun k => (h.tune k).split.mono fun h => h.1)]
    simp only [run_add]
    evrw [h.here.run_shot (fun k => (h.tune k).tail_reg) d i,
      h.here.run_shot (fun k => (h.tune k).soft_reg) d i]
    apply (((h.excess_F hr hb i).add_max (h.here.hard_shot h.level (h.tail_cost i))).add_max
      (h.here.soft_shot h.level (h.X_norm i).metric)).mono
    dominance only [N_facts, h.tiny, beta_info, rad_eq]
  · have a := h.excess_sup hr hb i
    have b := h.here.shot_sup (h.bump_jet i)
    refine ((a.mono (by dominance only [N_facts, h.tiny, beta_info])).add
      (b.mono (by dominance))).congr ?_
    evt [h.here.run_shot h.bump_c d i] with e
    unfold excess
    rw [run_sub, e, sub_add_cancel]

end

theorem barrier : Barrier h 1 :=
  h.measure.absorb (-η) (by price only [h.tiny]) fun _ => h.improve

theorem reduced (i : Probe) : F j (-1) (test i excess) (strict η) :=
  (h.excess_F .refl h.barrier i).mono (by dominance)

end Duet

/-! ## Cap error and stress -/

/-- Cap error below budget (with gain `strict η`). -/
public theorem Duet.cap_err (h : Duet η s u j d z) (i : Probe) :
    F j 0 (run d i (fun k => capErr s u (z k))) (strict η) := by
  have hr (k : Bool) : Ev (Gear.Has per 6 (excess s u (z k))) := by
    cases k
    · exact (h.reduced .atLeft).has_low h.level le_rfl
    · exact (h.reduced .atRight).has_low h.level le_rfl
  apply (h.here.B_minus h.level (h.reduced i)).congr
  evrw [← h.here.run_B hr d i]
  exact run_congr fun k => (h.tune k).error_eq.mono fun e => e.symm

/-- Pointwise control of stress change. -/
public theorem Tune.stress (h : Tune η s u j x) (t : ℋ (X 4)) :
    N.Bd (-η) (Red.cap (refAt u) (actual s u x) t - (wheel u).S t) := by
  have a : Sup (rise s u x) (1 * powN (-0.001)) :=
    h.duet.rise_sup .refl h.duet.barrier .atLeft
  obtain ⟨b, hb, hx⟩ := a.bound
  have hl : Ev (‖Red.cap (refAt u) (actual s u x) t - (wheel u).S t‖ ≤ b) := by
    evt [hx, h.cap_law, h.here.stress_full.echo] with hx hc he
    rcases eq_or_ne t 0 with ht | ht
    · rw [ht, hc.1.1, he.1, sub_zero, norm_zero]
      exact hx.1
    · exact hx.2 t ht
  dominance only [N_facts, hb, hl, h.tiny, beta_info]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
