module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeFlights
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Low
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.High
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Drift.GeoTensorJacSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky

/-!
# Frame handles in the macro canopy

We need chart estimates both in ribbon coordinates and in the aiming
system (planner), where the labels do not yet come from ribbons. Thus
in this file the ray label is an independent variable, in a halo of
the nominal key. High symbol costs are anisotropic here.

* `raw`: the meter for these estimates; `Point` is validity. Use
  `Sun` (macro arc: after mast), `Moon` (early arc: through mast+2),
  or both.
* `Sun.state`, `Moon.z`, `Moon.motion`, `Moon.lateral`:
  trajectories. Sample the fields with Gear: `Sun.g` etc.
* `latch`: sampling time, current or earlier, near the mast.
* `brace`: how the deep wall moves per transverse coordinate; a
  column pair. Gram–Schmidt (`Orth`) for this pair is safe as we
  have a temporal metric, and near the latch the bounds are uniform
  (`Sun.healthy`).
* `Rig.spindle`: orthonormal pair after parallel propagation; symbol
  estimates `Sun.spindle_solid`.
* `roof` is the embedding with independent variables (t, label,
  transverse displacement, effective lift). Thus `Sun.roof_solid`
  prepares embedding estimates including a few transverse derivatives
  for free.

Here we concentrate on estimates; the geometry of the screen and
embedding is taken up in `Signal`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

open Ribbon Set Filter Function Topology

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}

@[expose] section
open StableAttractors.Extensions
open scoped Dominance Price

open Ribbon.Launch
open Ray (Phase)

abbrev Wind := Phase 3
/-- Mixed-clock time (`t` in this file), comoving launch phase. -/
abbrev Port := ℝ × Wind
abbrev Side := Unit ⊕ Fin 3 ⊕ Fin 3

def bill (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X n) := Price D A t eye
/-- High costs `R` except `ℓ⁻¹` for the transverse position label. -/
def meter (D : Reed n) (A : ℋ Rail) : ℋ (Side → ℝ) := (D.high A 0).finalCap

/-- Scope for ruling estimates (`raw`: before composition with a seed). -/
def raw (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ Wind) :
    Scope n Port Side :=
  ⟨D.p, (t, w), bill D A t, meter D A, 1, 190, (3 : ℕ∞)⟩

/-- Companion scope for target events. -/
def face (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (y : ℋ (X 4)) :
    Scope n (X 4) (Fin 4) :=
  ⟨D.p, y, bill D A t, (fun _ => D.R), 1, 190, (3 : ℕ∞)⟩

/-- A ruling sample. -/
structure Point (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ Wind) : Prop extends Ready D A where
  reach : Rail.Reach A t
  near : Fleck w A.key

structure Sun (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ Wind) : Prop extends Point D A t w where
  late : Ev (A.mast ≤ t)

structure Moon (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ Wind) : Prop extends Point D A t w where
  early : Ev (t ≤ A.mast + 2)

variable {t : ℋ ℝ} {w : ℋ Wind}

namespace Ready
variable (h : Ready D A)
include h

theorem power (ht : Rail.Reach A t) {e : ℝ} (he : 0 ≤ e) :
    ordinary.Dom (A.c.s.d t ^ e) 1 := by
  simpa only [Real.one_rpow] using (h.depth ht).rpow
    ((d_pos A t).mono fun a => a.le) (Ev.all zero_le_one) he

variable [Ladder]

theorem bill_gap (t : ℋ ℝ) : Gap D.R (D.high A t).pc (bill D A t) :=
  h.gap (e := 1e-3) (e' := eye) (by norm_num [eye]) (.refl _)

theorem paid (t : ℋ ℝ) : Weaker (D.high A t).pc (bill D A t) :=
  (h.bill_gap t).incl h.unit

theorem pay {I : Type} (c : ℋ (I → ℝ)) (t : ℋ ℝ) (i : Fin n ⊕ I) :
    K.g.Dom (Sum.elim (D.high A t).pc c i) (Sum.elim (bill D A t) c i) := by
  cases i with
  | inl i => exact h.paid t i
  | inr _ => exact .refl

theorem ℓ_budget : K.g.Dom D.R A.c.s.ℓ⁻¹ := by
  have : Ev (D.R ≤ A.c.s.ℓ⁻¹) := by
    evt [h.cap, h.pilot.width] with hc hw
    exact hc.2.trans hw.2
  dominance only [h.R_pos, this]

theorem metered (i : Side) : K.g.Dom D.R (meter D A i) := by
  rcases i with _ | i | _
  · exact .refl
  · refine Fin.cases ?_ (fun _ => h.ℓ_budget) i
    exact .refl
  · exact .refl

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Paired trajectory estimates. -/
theorem collect {j : ℕ∞} {s : ℋ ℝ} {f : ℋ (X n → Port → F)}
    (hh : (D.high A t).Bound K D.p f (t, w) (D.high A t).finalCap s)
    (hl : (D.low A t).Bound K D.p f (t, w) (D.low A t).finalCap s)
    (hc : ordinary.Sym j (f D.p) (t, w) 1 s) :
    ({ raw D A t w with j } : Scope n Port Side).Glide D.R f s where
  high := hh.1.cost (h.pay _ _)
  glide := by simpa only [← div_eq_mul_inv] using! hh.2.cost (h.pay _ _)
  compact := hc
  low := by
    apply (hl.1.lower (show (190 : ℕ∞) ≤ 200 by decide)).cost
    rintro (i | _ | i | i)
    · exact h.paid t i
    · exact .refl
    · refine Fin.cases ?_ ?_ i
      · exact .refl
      · intro j
        change K.g.Dom ((1 : ℝ)⁻¹) 1
        rw [inv_one]
        exact .refl
    · exact .refl

end Ready

/-- Launch at plot base point. -/
abbrev boat (D : Reed n) (A : ℋ Rail) : ℋ Launch := D.plot A D.p

/-! ## Macro phase: trajectories in master coordinates -/

namespace Sun
variable [Steering] (h : Sun D A t w)
include h

theorem high : ArcHigh K (D.plot A) D.p (D.high A t) t w :=
  (h.eligible.arcJets h.reach h.late).1.high (h.eligible.arc h.reach h.late) h.near

theorem low : ArcHigh K (D.plot A) D.p (D.low A t) t w :=
  (h.eligible.arcJets h.reach h.late).2.high (h.eligible.arc h.reach h.late) h.near

theorem calm : ArcLow (boat D A) t w :=
  ((h.eligible.arc h.reach h.late).recenter h.near).low

theorem halo : Fleck ((boat D A).E t w) (A.nominal.E t A.key) := by
  have : Fleck ((boat D A).state t w) (A.nominal.state t A.key) :=
    (h.eligible.arc h.reach h.late).halo h.near
  exact this.fst

variable [Ladder]

theorem state : (raw D A t w).Glide D.R
    (fun q => uncurry (D.plot A q).state) 1 :=
  h.collect h.high.state h.low.state h.calm.state3

theorem B : (raw D A t w).Solid (fun q => uncurry (D.plot A q).B) 1 :=
  (h.collect h.high.B h.low.B h.calm.B3).toSolid

theorem E : (raw D A t w).Glide D.R (fun q => uncurry (D.plot A q).E) 1 where
  toSolid := h.state.fst
  glide := h.state.glide.fst

theorem N : (raw D A t w).Solid (fun q => uncurry (D.plot A q).N) 1 :=
  h.state.snd

end Sun

/-! ## Deep phase: motion with power gain -/

namespace Moon
variable [Steering] (h : Moon D A t w)
include h

theorem high : DeepHigh K (D.plot A) D.p (D.high A t) t w :=
  (h.eligible.deepJets h.reach h.early).1.high (h.eligible.deep h.reach h.early) h.near

theorem low : DeepHigh K (D.plot A) D.p (D.low A t) t w :=
  (h.eligible.deepJets h.reach h.early).2.high (h.eligible.deep h.reach h.early) h.near

theorem calm : DeepLow (boat D A) t w :=
  ((h.eligible.deep h.reach h.early).recenter h.near).low

theorem halo : Fleck ((boat D A).Z t w) (A.zed t) :=
  (h.eligible.deep h.reach h.early).halo h.near

theorem sign : Ev (((boat D A).Z t w).2 0 < 0) :=
  (h.eligible.gain h.reach h.early h.near).1

theorem compact : ordinary.Dom (1 : ℋ ℝ) (((boat D A).Z t w).2 0) :=
  (h.eligible.gain h.reach h.early h.near).2.1

theorem lift_pos : 0 < liftGain := by
  have := (h.eligible.deepJets h.reach h.early).1.valid.bounds
  exact Ev.const_iff.mp (this.mono fun a => a.2.2.1)

theorem shade : ordinary.Dom (A.c.s.d t ^ liftGain) 1 := h.power h.reach h.lift_pos.le

variable [Ladder]

/-- Change of phase from initial, with a depth gain. -/
theorem motion : ({ raw D A t w with j := 1 } : Scope n Port Side).Glide D.R
    (fun q y => (D.plot A q).Z y.1 y.2 - y.2) (A.c.s.d t ^ liftGain) :=
  h.collect (by simpa only [Span.d, @h.toReady.κ_eq] using! h.high.z.1)
    (by simpa only [Span.d, @h.toReady.κ_eq] using! h.low.z.1)
    (h.eligible.gain h.reach h.early h.near).2.2.1

/-- Stronger gain for angular position. -/
theorem lateral : ({ raw D A t w with j := 1 } : Scope n Port Side).Glide D.R
    (fun q y => X.tail ((D.plot A q).Z y.1 y.2 - y.2).1) (A.c.s.d t ^ (0.8 : ℝ)) :=
  h.collect (by simpa only [Span.d, @h.toReady.κ_eq] using! h.high.z.2)
    (by simpa only [Span.d, @h.toReady.κ_eq] using! h.low.z.2)
    (h.eligible.gain h.reach h.early h.near).2.2.2

theorem wind : ordinary.Dom w 1 := by
  have : ordinary.Dom ((boat D A).Z t w - w) 1 :=
    (h.motion.mono h.shade).val
  have hh : ordinary.Dom ((boat D A).Z t w) 1 := h.calm.z3.val
  dominance only [this, hh]

theorem z : (raw D A t w).Glide D.R (fun q => uncurry (D.plot A q).Z) 1 := by
  have hp : (raw D A t w).Glide D.R (fun _ y => y.2) 1 :=
    ((raw D A t w).path_snd.to (fun j => h.metered (.inr j)) .refl).to_glide h.coupon h.wind
  have hm := h.motion.mono h.shade
  refine { compact := h.calm.z3, high := ?_, low := ?_, glide := ?_ }
  · simpa only [uncurry, sub_add_cancel] using! hm.high.add hp.high
  · simpa only [uncurry, sub_add_cancel] using! hm.low.add hp.low
  · simpa only [uncurry, sub_add_cancel] using! hm.glide.add hp.glide

end Moon

theorem Ready.clock [Ladder] (h : Ready D A) (ht : ordinary.Dom t 1) (w : ℋ Wind) :
    (raw D A t w).Glide D.R (fun _ y => y.1) 1 :=
  (raw D A t w).path_fst.to_glide h.coupon ht

/-! ## Host fields used in the canopy -/

namespace Ready

variable [Ladder] (h : Ready D A) {y : ℋ (X 4)}
include h

/-- Collect three tiers for fields in event coordinates (one extra step,
so also available for the derivatives). -/
theorem field {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → X 4 → F)}
    (hh : D.Coated A t y (fun _ => D.R) f 1)
    (hl : ordinary.Sym 214 (f D.p) y 1 1) :
    (face D A t y).step.Glide D.R f 1 := by
  have hh : (D.high A t).Bound K D.p f y (fun _ => D.R) 1 := hh [] (by simp)
  obtain ⟨high, low⟩ := gap_cut (k := 190 + 1) h.unit (h.bill_gap t) (by decide) .refl
    hh.1 (hl.of_ordinary.lower (by decide))
  exact {
    high := high
    low := low
    glide := by simpa only [← div_eq_mul_inv] using! hh.2.cost (h.pay _ _)
    compact := hl.lower (show (3 : ℕ∞) + 1 ≤ 214 by decide)
  }

theorem gPhysical (gear : D.Gear A t y (fun _ => D.R) (fun _ => id))
    (hy : ordinary.Dom y 1) :
    (face D A t y).step.Glide D.R (fun q => (D.plot A q).g) 1 := by
  have hg : (face D A t y).step.Glide D.R (fun q => (D.plot A q).G) 1 :=
    h.field (gear.metric.high [] (by simp)) gear.metric.low
  have hx := (face D A t y).step.path_id.to_glide h.coupon hy
  exact (hx.pair hg).post (fun z => Real.exp (-2 * z.1 0) • z.2) (by fun_prop)

end Ready

theorem Moon.gear [Steering] (h : Moon D A t w) {y : ℋ (X 4)}
    (hy : Fleck y (Ray.event t ((boat D A).Z t w))) :
    D.TailGear A t y :=
  h.eligible.tailGear h.reach h.early (hy.trans ((Fleck.refl _).cons h.halo.fst))

namespace Sun

variable [Ladder] [Steering] (h : Sun D A t w)
include h

theorem field (h' : Moon D A t w)
    {y : ℋ (X 4)} (hy : Fleck y (Ray.event t ((boat D A).Z t w))) :
    (face D A t y).step.Glide D.R (fun q => (D.plot A q).C) 1 := by
  have g := h'.gear hy
  exact h.toReady.field g.map.2 (g.map.1.sym ((g.halo.trans h.halo.symm).bounded h.E.val))

omit [Steering] [Ladder] in
theorem bd : ordinary.Dom t 1 := h.bounded h.reach h.late

omit [Ladder] in
theorem gear : D.Gear A t ((boat D A).E t w) (fun _ => D.R) (fun _ => id) :=
  h.eligible.gear h.reach (fun hf => hf (h.depth_lo h.bd).of_ordinary) h.halo

theorem g : (raw D A t w).Solid (fun q y => (D.plot A q).g ((D.plot A q).E y.1 y.2)) 1 :=
  h.E.path.next (h.gPhysical h.gear h.E.val).down

theorem dg (i : Fin 4) :
    (raw D A t w).Solid (fun q y => pd i (D.plot A q).g ((D.plot A q).E y.1 y.2)) 1 :=
  h.E.path.next ((h.gPhysical h.gear h.E.val).pd_step i .refl .refl)

end Sun

section
omit [Epoch]

theorem cv_ne {x : ℋ ℝ} {a : ℝ} (hx : Cv x a) (h : ordinary.Dom (1 : ℋ ℝ) x) : a ≠ 0 :=
  fun he => cv_zero_iff.mp (he ▸ hx) (by dominance only [h])

theorem dom_ne {x : ℋ ℝ} {a : ℝ} (hx : Cv x a) (ha : a ≠ 0) : ordinary.Dom (1 : ℋ ℝ) x := by
  by_contra h
  have hz : Cv x 0 := cv_zero_iff.mpr (by dominance only [h])
  exact ha (tendsto_nhds_unique hx hz)

theorem Scope.Glide.inverse {d : ℕ} {R : ℋ ℝ} {E I : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Axes E I] {S : Scope n E I}
    {f : ℋ (X n → E → Mat d)} (hf : S.Glide R f 1)
    (hd : ordinary.Dom (1 : ℋ ℝ) (f S.p S.x).det) :
    S.Glide R (fun q x => (f q x).inv) 1 :=
  hf.smooth_at Mat.inv fun _ ha =>
    Mat.smoothAt_inv (cv_ne (ha.post Mat.continuous_det.continuousAt) hd)

theorem det_exp {d : ℕ} {g : ℋ (Mat d)} {t : ℋ ℝ}
    (hg : ordinary.Dom (1 : ℋ ℝ) g.det) (ht : ordinary.Dom t 1) :
    ordinary.Dom (1 : ℋ ℝ) (Real.exp t • g).det := by
  obtain ⟨a, ha⟩ := ht.exists_cv
  have hc : Cv (Real.exp t ^ d) (Real.exp a ^ d) := ha.rexp.pow d
  simpa only [Mat.det_smul, one_mul] using (dom_ne hc (by positivity)).mul hg

end

/-- Christoffel symbols from inverse and metric first jet. -/
def Γ (p : Mat 4 × (Fin 4 → Mat 4)) : Arr3 4 :=
  fun k i j => ∑ l, p.1 k l * (p.2 i j l + p.2 j i l - p.2 l i j) / 2

omit [Epoch] in
theorem smoothΓ : ContDiff ℝ (⊤ : ℕ∞) Γ := by
  unfold Γ; fun_prop

namespace Sun

variable [Ladder] [Steering] (h : Sun D A t w)
include h

theorem det : ordinary.Dom (1 : ℋ ℝ) ((boat D A).g ((boat D A).E t w)).det := by
  refine det_exp h.gear.compact.1 ?_
  have : ordinary.Dom ((boat D A).E t w 0) 1 := (h.E.apply 0).val
  change ordinary.Dom (-2 * (boat D A).E t w 0) 1
  dominance only [this]

theorem inv : (raw D A t w).Solid (fun q y =>
    ((D.plot A q).g ((D.plot A q).E y.1 y.2)).inv) 1 :=
  (h.g.glide_one.inverse h.det).toSolid

theorem null : (raw D A t w).Solid (fun q y => Rig.null (D.plot A q) y.1 y.2) 1 :=
  h.inv.bilinear_one h.N Mat.clmEquiv.toContinuousLinearMap

theorem christ : (raw D A t w).Solid (fun q y =>
    christ (D.plot A q).g ((D.plot A q).E y.1 y.2)) 1 := by
  have hh : (raw D A t w).Solid (fun q y i =>
      pd i (D.plot A q).g ((D.plot A q).E y.1 y.2)) 1 :=
    .pi h.dg
  exact (h.inv.pair hh).post Γ smoothΓ

end Sun

/-! ## The latch -/

/-! Re-express `Rig.latch` and `Rig.weight` in terms of mast alone. The latch
gives the sampling time for Gram–Schmidt. It is no later than
the given time, as needed to pull back estimates (`latch_solid`).
Keep it at the current time until blending is done (weight 1). -/

def hitch (m s : ℝ) := m + (s - m) * Real.smoothTransition (4 - 4 * (s - m))
def weight (m s : ℝ) := Real.smoothTransition (4 * (s - m) - 1)

section
omit [Epoch]

open Real

theorem hitch_id {m s : ℝ} (h : s ≤ m + 0.75) : hitch m s = s := by
  unfold hitch
  rw [smoothTransition.one_of_one_le (by price)]
  ring

theorem hitch_out {m s : ℝ} (h : m + 1 ≤ s) : hitch m s = m := by
  unfold hitch
  rw [smoothTransition.zero_of_nonpos (by price)]
  ring

theorem interval {m s : ℝ} (h : m ≤ s) :
    hitch m s ∈ Icc m (min (m + 1) s) := by
  by_cases he : m + 1 ≤ s
  · rw [hitch_out he]; exact ⟨le_rfl, le_min (by price) h⟩
  rw [min_eq_right (by price)]
  unfold hitch
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by price) (smoothTransition.nonneg _))
  · simpa using (add_le_add_right
      (mul_le_of_le_one_right (sub_nonneg.mpr h) (smoothTransition.le_one (4 - 4 * (s - m)))) m)

theorem deep {m s : ℝ} (h : s ≤ m + 0.25) : weight m s = 0 :=
  smoothTransition.zero_of_nonpos (by price)

theorem bright {m s : ℝ} (h : m + 0.5 ≤ s) : weight m s = 1 :=
  smoothTransition.one_of_one_le (by price)

theorem hitch_smooth : ContDiff ℝ (⊤ : ℕ∞) (uncurry hitch) := by
  unfold uncurry hitch; fun_prop

theorem weight_smooth : ContDiff ℝ (⊤ : ℕ∞) (uncurry weight) := by
  unfold uncurry weight; fun_prop

end

abbrev latch (A : ℋ Rail) (t : ℋ ℝ) : ℋ ℝ := hitch A.mast t

namespace Sun
variable (h : Sun D A t w)
include h

theorem latch_range : Ev (latch A t ∈ Icc A.mast (min (A.mast + 1) t)) :=
  h.late.mono fun he => interval he

theorem latch_time : Ev (latch A t ≤ t) :=
  h.latch_range.mono fun he => he.2.trans (min_le_right ..)

theorem latch_sun : Sun D A (latch A t) w where
  toReady := h.toReady
  near := h.near
  late := h.latch_range.mono fun he => he.1
  reach := by
    refine ⟨_, ?_, Fleck.refl _⟩
    evt [h.latch_range, h.pilot.order] with he hp
    exact ⟨hp.1.trans he.1,
      (he.2.trans (min_le_left ..)).trans (by price only [hp])⟩

theorem latch_moon : Moon D A (latch A t) w where
  toPoint := h.latch_sun.toPoint
  early := h.latch_range.mono fun he => (he.2.trans (min_le_left ..)).trans (by price)

end Sun

namespace Sun

variable [Ladder] (h : Sun D A t w)
include h

theorem window : (raw D A t w).Glide D.R (fun _ y => (A.mast, y.1)) 1 :=
  (Scope.Glide.const h.pilot.mast).pair (h.clock h.bd w)

theorem weightSolid : (raw D A t w).Solid (fun _ y => weight A.mast y.1) 1 :=
  h.window.toSolid.post _ weight_smooth

theorem latch_path :
    (raw D A t w).Path (fun _ y => (hitch A.mast y.1, y.2)) (meter D A) 1 := by
  have ht : (raw D A t w).Glide D.R (fun _ y => hitch A.mast y.1) 1 :=
    h.window.post _ hitch_smooth
  exact ht.path.pair (raw D A t w).path_snd

theorem latch_solid {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X n → Port → F)} {s : ℋ ℝ}
    (hf : (raw D A (latch A t) w).Solid f s) :
    (raw D A t w).Solid (fun q y => f q (hitch A.mast y.1, y.2)) s := by
  have hp : Weaker (bill D A (latch A t)) (bill D A t) :=
    weaker le_rfl (h.cost_past h.latch_time)
  exact h.latch_path.next (hf.weaken hp)

end Sun

/-! ## The comoving plane -/

attribute [local fun_prop] ContDiffAt.xcons ContDiffAt.xtail

section
omit [Epoch]

/-- Tangent map of the comoving plane. -/
def strut (w : Wind) : X 2 →L[ℝ] X 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => X.cons 0 (X.cons (-(X.tail w.2 ⬝ᵥ x) / w.2 0) x)
    map_add' := by
      intro x y
      rw [dotProduct_add, neg_add, add_div, X.cons_add, ← X.cons_add 0 0, add_zero]
    map_smul' := by
      intro r x
      rw [dotProduct_smul, smul_eq_mul, neg_mul_eq_mul_neg, mul_div_assoc,
        X.cons_smul, RingHom.id_apply, ← X.cons_smul r 0, mul_zero]
  }

theorem strut_apply (w : Wind) (x : X 2) :
    strut w x = X.cons 0 (X.cons (-(X.tail w.2 ⬝ᵥ x) / w.2 0) x) := rfl

theorem strut_smooth {w : Wind} (hw : w.2 0 ≠ 0) :
    ∀ᶠ y in 𝓝 w, CAt ⊤ strut y := by
  have ho : IsOpen {w : Wind | w.2 0 ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) strut {w : Wind | w.2 0 ≠ 0} := by
    rw [contDiffOn_clm_apply]
    intro x y hy
    change y.2 0 ≠ 0 at hy
    apply ContDiffAt.contDiffWithinAt
    simp only [strut_apply, dotProduct]
    fun_prop (disch := assumption)
  filter_upwards [ho.mem_nhds hw] with y hy
  exact hc.contDiffAt (ho.mem_nhds hy)

/-- Axis event, in comoving coordinates. -/
def perch (L : Launch) (t : ℝ) (w : Wind) := Ray.event t (L.Z t w)
/-- The affine front in comoving coordinates; `Rig.deepWall` is its refolding. -/
def stage (L : Launch) (t : ℝ) (w : Wind) (x : X 2) :=
  perch L t w + strut (L.Z t w) x

theorem stage_eq (L : Launch) (t : ℝ) (w : Wind) (x : X 2) :
    stage L t w x = X.cons t (plane (L.Z t w) x) := by
  unfold stage perch Ray.event
  rw [strut_apply, ← X.cons_add, add_zero]
  rfl

theorem deepWall_eq (L : Launch) (t : ℝ) (w : Wind) :
    Rig.deepWall L t w = L.C ∘ stage L t w := by
  funext x; simp only [Rig.deepWall, Function.comp_apply, stage_eq]

/-- Tangent map at axis, in master. -/
def brace (L : Launch) (t : ℝ) (w : Wind) : Mat 4 2 := jac (Rig.deepWall L t w) 0

section
variable {L : Launch} {t : ℝ} {w : Wind}

theorem stage_zero : stage L t w 0 = perch L t w := by
  unfold stage; rw [map_zero, add_zero]

theorem deep_zero (h : L.Deep t w) :
    Rig.deepWall L t w 0 = L.E t w := by
  rw [deepWall_eq, Function.comp_apply, stage_zero, E, h.push]
  rfl

theorem deep_deriv (h : L.Deep t w) :
    HasFDerivAt (Rig.deepWall L t w)
      ((fderiv ℝ L.C (perch L t w)).comp (strut (L.Z t w))) 0 := by
  have hd : DifferentiableAt ℝ L.C (stage L t w 0) := by
    rw [stage_zero]
    exact (h.chart t right_mem_uIcc).smooth.differentiableAt (by decide)
  have hi : HasFDerivAt (stage L t w) (strut (L.Z t w)) 0 :=
    (strut (L.Z t w)).hasFDerivAt.const_add _
  rw [deepWall_eq]
  simpa only [stage_zero] using! hd.hasFDerivAt.comp (0 : X 2) hi

end

end

section
variable [Ladder] [Steering]

namespace Moon

theorem struts (h : Moon D A t w) :
    (raw D A t w).Glide D.R (fun q y => strut ((D.plot A q).Z y.1 y.2)) 1 := by
  apply h.z.smooth_at strut
  intro a ha
  have hc : Cv (((boat D A).Z t w).2 0) (a.2 0) :=
    ha.post (f := fun z => z.2 0) (by fun_prop)
  exact (strut_smooth (cv_ne hc h.compact)).self_of_nhds

theorem perch_glide (h : Moon D A t w) (ht : ordinary.Dom t 1) :
    (raw D A t w).Glide D.R (fun q y => perch (D.plot A q) y.1 y.2) 1 :=
  ((h.clock ht w).pair h.z).post (fun p => Ray.event p.1 p.2)
    (by unfold Ray.event; fun_prop)

end Moon

namespace Sun

theorem jac (h : Sun D A t w) (h' : Moon D A t w) :
    (raw D A t w).Solid (fun q y =>
      fderiv ℝ (D.plot A q).C (perch (D.plot A q) y.1 y.2)) 1 :=
  (h'.perch_glide h.bd).path.next
    ((h.field h' (Fleck.refl _)).jet (fun _ => .refl) .refl)

theorem brace_solid (h : Sun D A t w) (h' : Moon D A t w) :
    (raw D A t w).Solid (fun q y => brace (D.plot A q) y.1 y.2) 1 := by
  have hs := (h.jac h').bilinear_one h'.struts.toSolid (ContinuousLinearMap.compL ..)
  refine (hs.clm Mat.clmEquiv.symm.toContinuousLinearMap).congr ?_
  evt [h'.high.deep] with hd
  exact hd.mono fun _ hx => congrArg Mat.ofCLM (deep_deriv hx).fderiv

end Sun
end

/-! ## Gram–Schmidt -/

section
omit [Epoch]

theorem mv_axis {d s : ℕ} (A : Mat d s) (i) :
    A.mv (axis _ i) = A.tp i :=
  funext (A.mv_axis_apply i)

theorem pull_via_tp {d s : ℕ} (g : Mat d) (A : Mat d s) (i j) :
    g.pull A i j = g.bil (A.tp i) (A.tp j) :=
  (g.bil_eq_dot ..).symm

/-- Physical orthonormality. -/
def Square (g : Mat 4) (e : Mat 4 2) : Prop :=
  ∀ i j, g.bil (e.tp i) (e.tp j) = if i = j then 1 else 0

variable {g : Mat 4} {e : Mat 4 2}

theorem square_iff : Square g e ↔ g.pull e = Mat.one 2 := by
  simp only [Square, funext_iff, pull_via_tp, Mat.one_apply]

namespace Orth

theorem safe (hg : Temporal g) (ht : ∀ x, e.mv x 0 = 0)
    (he : ∀ x, e.mv x = 0 → x = 0) : (g.pull e).PosDef where
  symm := hg.lorentz.symm.pull _
  pos x hx := by
    rw [Mat.pull_bil]
    exact hg.pos (fun hm => hx (he x hm)) (by rw [dtCov_dot, ht])

theorem square (h : (g.pull e).PosDef) : Square g (Rig.orth g e) := by
  rw [square_iff, Rig.orth, Mat.pull_mm, h.pull_chol_inv]

/-- Lower triangular cross pairing with positive diagonal. -/
theorem cross (h : (g.pull e).PosDef) (i j : Fin 2) (hij : i ≤ j) :
    g.bil ((Rig.orth g e).tp i) (e.tp j) =
      if i = j then (g.pull e).chol i i else 0 := by
  let C := (g.pull e).chol
  have he : e.tp j = (Rig.orth g e).mv (C.tp j) := by
    rw [← mv_axis, ← mv_axis, Rig.orth, Mat.mm_mv,
      Mat.inv_mv_mv h.det_chol_pos.ne']
  rw [he, ← mv_axis, ← Mat.pull_bil, square_iff.mp (square h), Mat.bil_axis_left, Mat.one_mv]
  split
  · subst i; rfl
  · exact Mat.chol_lower _ (hij.lt_of_ne ‹_›)

theorem inv_reg {x : Mat 2} (h : x.PosDef) :
    CAt ⊤ (fun g => g.chol.inv) x :=
  h.chol_reg.matInv h.det_chol_pos.ne'

theorem reg (h : (g.pull e).PosDef) :
    CAt ⊤ (uncurry Rig.orth) (g, e) :=
  CAt.mm contDiffAt_snd ((inv_reg h).comp (g, e) Mat.smooth_pull.contDiffAt :)

end Orth
end

section
omit [Epoch]

abbrev chart (L : Launch) (t : ℝ) (w : Wind) :=
  jac L.C (perch L t w)
abbrev backdrop (L : Launch) (t : ℝ) (w : Wind) :=
  L.g (L.E t w)

/-- Gram–Schmidt length before normalization. -/
def length (L : Launch) (t : ℝ) (w : Wind) (i : Fin 2) :=
  ((backdrop L t w).pull (brace L t w)).chol i i

variable {L : Launch} {t : ℝ} {w : Wind}

theorem brace_mv (h : L.Deep t w) (x : X 2) :
    (brace L t w).mv x = (chart L t w).mv (strut (L.Z t w) x) := by
  rw [brace, chart, jac_mv, jac_mv, (deep_deriv h).fderiv]
  rfl

theorem deep_clock (h : L.Deep t w) :
    L.T (L.E t w) = dtCov := by
  rw [E, h.push]
  exact ((h.chart t right_mem_uIcc).clock).self_of_nhds

theorem deep_temporal (h : L.Deep t w) : Temporal (backdrop L t w) := by
  have ho := h.runs.endReady.oriented
  change Oriented (L.G (L.E t w)) (L.T (L.E t w)) at ho
  rw [deep_clock h] at ho
  exact ho.smul (Real.exp_pos _)

theorem perch_deep (h : L.Deep t w) : L.Chart (perch L t w) :=
  h.chart t right_mem_uIcc

theorem brace_slice (h : L.Deep t w) (x : X 2) : (brace L t w).mv x 0 = 0 := by
  rw [brace_mv h, chart, jac_mv]
  let P : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hd := (perch_deep h).smooth.differentiableAt (by decide)
  have hP : P.comp (fderiv ℝ L.C (perch L t w)) = P :=
    (P.hasFDerivAt.comp _ hd.hasFDerivAt).unique
      (P.hasFDerivAt.congr_of_eventuallyEq (perch_deep h).time)
  exact DFunLike.congr_fun hP (strut (L.Z t w) x)

/-- The last two comoving coordinates give a left inverse. -/
theorem brace_tail (h : L.Deep t w) (x : X 2) :
    X.tail (X.tail ((chart L t w).inv.mv ((brace L t w).mv x))) = x := by
  rw [brace_mv h, Mat.inv_mv_mv (perch_deep h).det, strut_apply, X.tail_cons, X.tail_cons]

theorem deep_safe (h : L.Deep t w) :
    ((backdrop L t w).pull (brace L t w)).PosDef := by
  apply Orth.safe (deep_temporal h) (brace_slice h)
  intro x hx
  rw [← brace_tail h x, hx, Mat.mv_zero, X.tail_zero, X.tail_zero]

end

/-! ## The determinant when refolding out of comoving coordinates -/

theorem columnScale_pos (A : Rail) (t : ℝ) (i : Fin 4) :
    0 < A.columnScale t i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact zero_lt_one
  · exact Real.rpow_pos_of_pos (Real.exp_pos _) _

theorem refold_det (A : Rail) (L : Loom) (y : X 4) :
    (jac (A.map L) y).det = (A.columns L y).det * ∏ i, A.columnScale (y 0) i := by
  unfold Mat.det
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal]
  exact (div_mul_cancel₀ _ (columnScale_pos A _ j).ne').symm

namespace Ready
variable (h : Ready D A)
include h

theorem range (i : Fin 2) : rates.α i ∈ Icc 0 0.1 := Tariff.alpha h.good i

theorem wt_nonneg (i : Fin 3) : 0 ≤ Wedge.wt rates i :=
  Fin.cases (motive := fun j => 0 ≤ Wedge.wt rates j)
    zero_le_one (fun j => (h.range j).1) i

variable {G : Gauge}

theorem column_lower (ht : G.Dom (1 : ℋ ℝ) (A.c.s.d t)) (i : Fin 4) :
    G.Dom (1 : ℋ ℝ) (A.columnScale t i) := by
  refine Fin.cases ?_ ?_ i
  · exact Gauge.Dom.refl (a := (1 : ℋ ℝ))
  · intro j
    simpa only [Real.one_rpow] using!
      (ht.rpow (Ev.all zero_le_one) ((d_pos A t).mono fun a => a.le) (h.wt_nonneg j))

/-- Refolding: compact determinant lower bound if depth bounded below;
and up to subpowers similarly. -/
theorem chart_lower {y : ℋ (X 4)} (gear : D.TailGear A t y)
    (hy : G.Dom (1 : ℋ ℝ) (A.c.s.d (y 0))) :
    G.Dom (1 : ℋ ℝ) (jac (A.map (D.L D.p)) y).det := by
  simp only [refold_det, Fin.prod_univ_four]
  have hc := h.column_lower hy
  simpa only [one_mul] using!
    ((gear.columns_det.of_ordinary (G := G)).mul
      ((((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)))

end Ready

/-! ## Compact Gram pivots

In the overlap, the positivity in `deep_safe` persists even in a
limit (`healthy`). Indeed the chart derivative is uniformly invertible here
(see `chart_lower`), so the two transverse columns stay independent;
and temporal orientation persists too. This both licenses smooth
composition with Gram–Schmidt at the standard part (`ortho`) and
gives uniform lower bounds on pivots (`length_lower`).
-/

section
omit [Epoch]

variable {x : ℋ (X 4)} {M : ℋ (Mat 4)}

theorem jac_bd {g : ℋ (X 4 → X 4)}
    (hg : ordinary.Drift 1 g x 1 1) :
    ordinary.Dom (jac g x) 1 :=
  (hg.along_jac (l := 0) le_rfl).val

theorem bd_inv (hm : ordinary.Dom M 1) (hd : ordinary.Dom (1 : ℋ ℝ) M.det) :
    ordinary.Dom M.inv 1 := by
  obtain ⟨W, hw⟩ := hm.exists_cv
  have hn := cv_ne (hw.post Mat.continuous_det.continuousAt) hd
  exact (hw.post (Mat.continuousAt_inv hn)).dom

/-- Orientation persists under a nondegenerate limit with timelike margin. -/
theorem oriented_limit {d : ℕ} {G : ℋ (Mat d)} {T : ℋ (X d)} {g : Mat d} {τ : X d}
    (ho : Ev (Oriented G T))
    (hg : Cv G g) (ht : Cv T τ)
    (hd : ordinary.Dom (1 : ℋ ℝ) G.det)
    (hn : ordinary.Dom (1 : ℋ ℝ) (G.inv.bil T T)) :
    Oriented g τ := by
  have hm := cv_ne (hg.post Mat.continuous_det.continuousAt) hd
  have hi : Cv G.inv g.inv := hg.post (Mat.continuousAt_inv hm)
  have hc : Cv (G.inv.bil T T) (g.inv.bil τ τ) :=
    Cv.post (f := fun z => Mat.bil z.1 z.2.1 z.2.2)
      (hi.prodMk_nhds (ht.prodMk_nhds ht)) Mat.smooth_bil.continuous.continuousAt
  refine ⟨isLorentz_of_tendsto hg hm (ho.mono fun a => a.lorentz), ?_⟩
  refine lt_of_le_of_ne ?_ (cv_ne hc hn)
  exact hc.mem_closed (s := Iic 0) isClosed_Iic (ho.mono fun a => a.neg.le)

end

namespace Sun
variable [Ladder] [Steering] (h : Sun D A t w) (h' : Moon D A t w)
include h

theorem oriented {g : Mat 4} {τ : X 4}
    (hg : Cv (backdrop (boat D A) t w) g)
    (ht : Cv ((boat D A).T ((boat D A).E t w)) τ) :
    Oriented g τ := by
  obtain ⟨a, ha⟩ := (h.E.apply 0).val.exists_cv
  change Cv ((boat D A).E t w 0) a at ha
  obtain ⟨G, hG⟩ := h.gear.metric.low.val.exists_cv
  change Cv ((boat D A).G ((boat D A).E t w)) G at hG
  have he : g = Real.exp (-2 * a) • G :=
    tendsto_nhds_unique hg (((tendsto_const_nhds.mul ha).rexp).smul hG)
  rw [he]
  exact (oriented_limit
    (h.calm.runs.mono fun d => d.endReady.oriented) hG ht
    h.gear.compact.1 h.gear.compact.2).smul (Real.exp_pos _)

include h'

theorem temporal {g : Mat 4} (hg : Cv (backdrop (boat D A) t w) g) : Temporal g :=
  h.oriented hg (Cv.congr_ev tendsto_const_nhds (h'.calm.deep.mono fun a => (deep_clock a).symm))

theorem healthy {g : Mat 4} {M : Mat 4 2}
    (hg : Cv (backdrop (boat D A) t w) g)
    (hm : Cv (brace (boat D A) t w) M) : (g.pull M).PosDef := by
  apply Orth.safe (h.temporal h' hg)
  · intro x
    have ht := tendsto_pi_nhds.mp (hm.mv (tendsto_const_nhds (x := x))) 0
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (h'.calm.deep.mono fun a => brace_slice a x)
  intro x hx
  have gear : D.TailGear A t (perch (boat D A) t w) := h'.gear (Fleck.refl _)
  -- Uniformly bounded left inverse at overlap times.
  have hb : ordinary.Dom (chart (boat D A) t w).inv 1 :=
    bd_inv (jac_bd (gear.map.1.lower (by decide))) (h.chart_lower gear (h.depth_lo h.bd))
  obtain ⟨B, hB⟩ := hb.exists_cv
  have hv := hB.mv (hm.mv (tendsto_const_nhds (x := x)))
  have he : X.tail (X.tail (B.mv (M.mv x))) = x :=
    tendsto_nhds_unique_of_eventuallyEq
      (Filter.Tendsto.xtail (Filter.Tendsto.xtail hv))
      tendsto_const_nhds (h'.calm.deep.mono fun a => brace_tail a x)
  rw [← he, hx, Mat.mv_zero, X.tail_zero, X.tail_zero]

theorem ortho : (raw D A t w).Solid (fun q y =>
    Rig.orth (backdrop (D.plot A q) y.1 y.2) (brace (D.plot A q) y.1 y.2)) 1 := by
  refine (h.g.pair (h.brace_solid h')).smooth_at (uncurry Rig.orth) ?_
  rintro ⟨g, e⟩ ha
  exact Orth.reg (h.healthy h' (ha.fst_nhds :) (ha.snd_nhds :))

theorem length_lower (i : Fin 2) :
    Ev (0 < length (boat D A) t w i) ∧ ordinary.Dom (1 : ℋ ℝ) (length (boat D A) t w i) := by
  obtain ⟨g, hg⟩ := h.g.val.exists_cv
  obtain ⟨M, hm⟩ := (h.brace_solid h').val.exists_cv
  have hs := h.healthy h' hg hm
  have hc := Cv.post (hg.pull_vc hm) hs.chol_reg.continuousAt
  have hd := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc i) i
  exact ⟨hd.eventually (lt_mem_nhds (hs.chol_diag_pos i)), dom_ne hd (hs.chol_diag_pos i).ne'⟩

end Sun

/-! ## Screen transport

Use the safe Gram–Schmidt basis in the overlap; represent
in a parallel frame. Evaluate those coefficients at the latch
time, and carry to the time in question. -/

omit [Epoch] in
theorem invertible {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E →L[ℝ] E}
    (hf : ∀ x, f x = 0 → x = 0) : f.IsInvertible :=
  have hi : Injective (⇑f.toLinearMap) := (injective_iff_map_eq_zero f).mpr hf
  ⟨(LinearEquiv.ofBijective _ ⟨hi, LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv,
    rfl⟩

namespace Sun

variable [Ladder] [Steering] (h : Sun D A t w)
include h

theorem Binv : (raw D A t w).Solid
    (fun q y => ((D.plot A q).B y.1 y.2).inverse) 1 := by
  refine h.B.smooth_at ContinuousLinearMap.inverse ?_
  intro F hf
  obtain ⟨c, hc⟩ := h.calm.invert
  have hi : F.IsInvertible := by
    apply invertible
    intro x hx
    have he : ‖x‖ ≤ c * ‖F x‖ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (hf.post (f := fun G => c * ‖G x‖) (by fun_prop))
        (hc.mono fun a => a x)
    simpa [hx] using he
  exact hi.contDiffAt_map_inverse

end Sun

open Rig (spindle)

theorem Sun.spindle_solid [Ladder] [Steering] (h : Sun D A t w) :
    (raw D A t w).Solid (fun q y => spindle (D.plot A q) y.1 y.2) 1 := by
  have sweep : ContDiff ℝ (⊤ : ℕ∞) (fun z : (X 4 →L[ℝ] X 4) × Mat 4 2 =>
      Mat.tp fun i => z.1 (z.2.tp i)) := by unfold Mat.tp; fun_prop
  have basis : (raw D A (latch A t) w).Solid (fun q y => Rig.basis (D.plot A q) y.1 y.2) 1 :=
    (h.latch_sun.Binv.pair (h.latch_sun.ortho h.latch_moon)).post _ sweep
  exact (h.B.pair (h.latch_solid basis)).post _ sweep

/-! ## The canopy roof

In the quadratic piece, the null lift of each screen vector
enters the embedding only via the contraction of the lift
coefficients with the transverse coordinates. Keeping this as
a single extra variable is convenient for macroscopic estimates:
despite the bad lift derivative, this contraction still has a bounded
first derivative on the embedding domain (`Deck.Ride.extra`). -/

open Rig (quadStep)

omit [Epoch] in
theorem mv_slide (e : Mat 4 2) (b s : X 2) (n : X 4) :
    (Mat.tp fun i => e.tp i + s i • n).mv b = e.mv b + (b ⬝ᵥ s) • n := by
  ext
  simp only [Mat.mv, Mat.tp, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Transverse displacement and effective lift (dot with displacement). -/
abbrev Extra := X 2 × ℝ
abbrev House := Port × Extra
abbrev End := Side ⊕ Fin 2 ⊕ Unit

def tent (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (w : ℋ Wind) (b : ℋ Extra) :
    Scope n House End :=
  ⟨D.p, ((t, w), b), bill D A t, Sum.elim (meter D A) (fun _ => D.R), 1, 190, (3 : ℕ∞)⟩

def bow (e : Mat 4 2) (n : X 4) (b : Extra) :=
  e.mv b.1 + b.2 • n

def accel (c : Arr3 4) (u : X 4) : Mat 4 :=
  fun i j => ∑ a, c i a j * u a

/-- Formula for `quadStep` in terms of the Christoffels. -/
def offset (c : Arr3 4) (x u : X 4) : X 4 :=
  x + u - (2 : ℝ)⁻¹ • (accel c u).mv u

/-- Macro wall, with independent effective lift. -/
def canopy (L : Launch) (t : ℝ) (w : Wind) (b : Extra) :=
  quadStep L.g (L.E t w) (bow (spindle L t w) (Rig.null L t w) b)

/-- Blended wall, with independent effective lift. -/
def roof (L : Launch) (t : ℝ) (w : Wind) (b : Extra) :=
  Rig.weight L t • canopy L t w b + (1 - Rig.weight L t) • Rig.deepWall L t w b.1

section
omit [Epoch]

variable (L : Launch) (t : ℝ) (w : Wind)

theorem canopy_eq (lift x : X 2) :
    canopy L t w (x, lift ⬝ᵥ x) = Rig.wall L t w lift x := by
  unfold canopy bow Rig.wall
  rw [dotProduct_comm lift]
  exact congrArg _ (mv_slide (spindle L t w) ..).symm

theorem roof_eq (lift x : X 2) :
    roof L t w (x, lift ⬝ᵥ x) = Rig.sail L t w lift x := by
  rw [roof, canopy_eq]; rfl

theorem bow_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : (Mat 4 2 × X 4) × Extra => bow z.1.1 z.1.2 z.2) := by
  unfold bow Mat.mv; fun_prop

theorem offset_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : (Arr3 4 × X 4) × X 4 => offset z.1.1 z.1.2 z.2) := by
  unfold offset Mat.mv accel; fun_prop

end

variable {b : ℋ Extra}

theorem door :
    (tent D A t w b).Path (fun _ y => y.1) (meter D A) 1 :=
  (tent D A t w b).path_fst

theorem Ready.extra [Ladder] (h : Ready D A) (hb : Fleck b 0) :
    (tent D A t w b).Glide D.R (fun _ y => y.2) 1 :=
  (tent D A t w b).path_snd.to_glide h.coupon (hb.bounded (by dominance only))

omit [Epoch] in
theorem small_clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (E →L[ℝ] F)} {x : ℋ E} (hf : ordinary.Dom f 1)
    (hx : Fleck x 0) : Fleck (f x) 0 := by
  have h : Ev (‖f x‖ ≤ ‖f‖ * ‖x‖) := Ev.all (f.le_opNorm x)
  rw [Fleck.zero_iff] at hx ⊢
  dominance only [hx, hf, h]

theorem Moon.stage_near [Ladder] [Steering] (h : Moon D A t w) {x : ℋ (X 2)}
    (hx : Fleck x 0) : Fleck (stage (boat D A) t w x) (perch (boat D A) t w) := by
  have hn : Fleck (strut ((boat D A).Z t w) x) 0 :=
    small_clm h.struts.val hx
  simpa only [add_zero] using!
    ((Fleck.refl (perch (boat D A) t w)).add hn)

namespace Sun
variable [Ladder] [Steering] (h : Sun D A t w)
include h

theorem canopy_solid (hb : Fleck b 0) :
    (tent D A t w b).Solid (fun q y => canopy (D.plot A q) y.1.1 y.1.2 y.2) 1 :=
  ((door.next (h.christ.pair h.E.toSolid)).pair
    (((door.next (h.spindle_solid.pair h.null)).pair (h.extra hb).toSolid).post _ bow_smooth)
  ).post _ offset_smooth

theorem stage_glide (h' : Moon D A t w) (hb : Fleck b 0) :
    (tent D A t w b).Glide D.R
      (fun q y => stage (D.plot A q) y.1.1 y.1.2 y.2.1) 1 :=
  ((door.glide ((h'.perch_glide h.bd).pair h'.struts)).pair (h.extra hb)).post
    (fun p => p.1.1 + p.1.2 p.2.1) (by fun_prop)

theorem deepWall_solid (h' : Moon D A t w) (hb : Fleck b 0) :
    (tent D A t w b).Solid
      (fun q y => Rig.deepWall (D.plot A q) y.1.1 y.1.2 y.2.1) 1 := by
  refine ((h.stage_glide h' hb).path.next
    (h.field h' (h'.stage_near hb.fst)).down).eq ?_
  exact Ev.all fun q y => congrFun (deepWall_eq ..) _

/-- Unrestricted-label estimates for the main embedding formula `Rig.sail`
(see `roof_eq`). Independent effective lift; through the transition. -/
theorem roof_solid (hb : Fleck b 0) :
    (tent D A t w b).Solid (fun q y => roof (D.plot A q) y.1.1 y.1.2 y.2) 1 := by
  by_cases he : Ev (t ≤ A.mast + 2)
  · exact (((door.next h.weightSolid).pair (h.canopy_solid hb)).pair
      (h.deepWall_solid ⟨h.toPoint, he⟩ hb)).post
        (fun p => p.1.1 • p.1.2 + (1 - p.1.1) • p.2) (by fun_prop)
  apply (h.canopy_solid hb).congr
  rw [← Ev.not_iff] at he
  evt [he]
  have ht : ∀ᶠ z : X n × House in 𝓝 (D.p, (t, w), b), A.mast + 0.5 ≤ z.2.1.1 :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually
      (eventually_ge_nhds (show _ < t by price))
  filter_upwards [ht] with z hz
  have he' : Rig.weight (D.plot A z.1) z.2.1.1 = 1 := bright hz
  simp only [uncurry, roof, he', one_smul, sub_self, zero_smul, add_zero]

end Sun

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
