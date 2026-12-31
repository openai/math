module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout.Fire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Reactor.Ignition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegWaveUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Schauder
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitDials

/-!
# The nonlinear emission solve (version here of PRS VI.D.1, emission lemma)

Secants from the main proof (`Reactor.Frame`); a fixed point argument
on the half-line, with a weighted high-order norm (wave triangle).
No loss of derivatives in applying the fixed point map, though the
correction has lower regularity than the background.

Ordinary uniform estimates:

* `to_tallSolve`: ancient solve + estimate (wave) gives the same in high
  regularity.
* `to_press`: such linear supplies for the appropriate small perturbations
  give the nonlinear chart.

Tracking argument (nonstandard analysis):

* `Track.fire`: with coefficient control, apply the linear seam solver
  to get the linear supplies, hence charts with uniform estimates.
* `fire`: get coefficient control under tracking, so charts.
* `prepared`: get tracking in the application to swaps, and so ordinary
  charts with uniform estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Secant frames are nested products; large NormedSpace / topology instances.

set_option synthInstance.maxSize 512

noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ha Ground Ultra _root_.Set _root_.Filter Micro Speaker EAlg WJ
open Ha.Reactor (Frame pitch order)

open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Fintype I] {k γ n : ℕ} {P : ℝ}

/-! ## Boot and fixed point -/

abbrev tone (k : ℕ) : ℝ := (k - 41 : ℕ)

/-- Solution regularity (treble is the weighted version).
Coefficient control will use one order less (`volume`). -/
abbrev tall (k : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  Tri (pitch k) (order k) T

abbrev treble (k : ℕ) (P : ℝ) (w : ℤ → ℝ) : Gauge (Ground E) :=
  weighted P w (tall k)

/-- Pointwise wave equation in arena. -/
def Sounds (l : Ground (LC I ℝ)) (u : Ground (I → ℝ)) : Prop :=
  ∀ z : V 4, z 0 ∈ arena → (l.uncurry z).resid (WJ.j2 u.uncurry z) = 0

/-- Linear solve and estimate with high regularity. -/
structure TallSolve (l : Ground (LC I ℝ)) (k : ℕ) (P : ℝ) (w : ℤ → ℝ)
    (L : Reading I n) (C : ℝ) : Prop where
  estimate {u} : Supported arena u → Sounds l u → (treble k P w).mem u →
    treble k P w u (C * ‖L (u.pair 0)‖)
  solve (y : V n) : ∃ u, Supported arena u ∧ Sounds l u ∧ L (u.pair 0) = y ∧
    (treble k P w).mem u

def SafeOn (γ : ℕ) (S : Speaker) (T : Set ℝ) : Prop :=
  ∀ z : V 4, z 0 ∈ T → Safe γ (S.u.uncurry z)

def frame (S : Speaker) (v d : Delta) (z : V 4) : Frame :=
  (S.env z, (S.plus v).state2 z, (S.plus d).state z)

/-- Secant operator. Only needs one derivative on the right-end field d;
the principal coefficient is exact there (assuming clip safety).
Use v=0 in the fixed point map. -/
def bandSec (γ : ℕ) (S : Speaker) (v d : Delta) : Ground (LC SymIx ℝ) :=
  curry (Frame.lc γ ∘ frame S v d)

/-- Stock of necessary linear results. -/
def Stock (γ : ℕ) (S : Speaker) (k : ℕ) (P : ℝ) (w : ℤ → ℝ)
    (L : Reading SymIx n) (R C : ℝ) : Prop :=
  ∀ v d : Delta, v.Per arena → Iso k arena v R →
    Supported arena d → tall k arena d R →
    SafeOn γ (S.plus d) arena ∧
    TallSolve (bandSec γ S v d) k P w L C ∧
    TallSolve (S.plus d).cb.lc 72 P w (0 : Reading Ix 0) C

local macro "tone_arith" : tactic => `(tactic|
  (try unfold Machine.threshold
   try unfold pitch
   try unfold order
   try unfold tone
   first | omega | exact_mod_cast (by omega)))

section
variable {w : ℤ → ℝ} {R C : ℝ}

theorem span_arena : Span arena :=
  ⟨convex_Iio _, 0, mem_Iio.mpr (by norm_num), 1, mem_Iio.mpr (by norm_num), zero_ne_one⟩

theorem span_slab (hp : 0 < P) (i : ℤ) : Span (slab P i) :=
  Span.Icc (slab_lt hp i)

theorem origin : (0 : ℝ) ∈ arena :=
  past_arena (mem_Iic.mpr le_rfl)

theorem Weight.treble_valid (hw : Weight w) :
    (treble (E := E) k P w).Valid :=
  hw.valid (fun _ => Tri_valid)

/-! ### Comparisons with price -/

section

variable {u : Ground E}

theorem Price.to_iso (h : Price k P w u R) (hc : u.Class k arena) :
    Iso k arena u R :=
  (Iso_jnorm_iff span_arena hc).mpr ⟨h.nonneg, h.global⟩

variable [FiniteDimensional ℝ E] [RegAPI]

theorem price_treble (hk : 72 ≤ k) (hp : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ {w}, Weight w → ∀ {u : Ground E} {R},
      u.Class k arena → u.Per arena → Price k P w u R →
      treble k P w u (D * R) := by
  obtain ⟨D, hD, h⟩ := Iso_tri (E := E) (pitch k)
  refine ⟨D, hD, fun {w} hw {u R} hc hp' hu =>
    ⟨Tri_of_le (h (Iso_of_le (hu.to_iso hc) (by tone_arith)) hp') le_rfl (by tone_arith),
    fun i hi => ?_⟩⟩
  rw [mul_assoc]
  have hs := slab_arena hp hi
  have hiso : Iso k (slab P i) u (R * w i) :=
    (Iso_jnorm_iff (span_slab hp i) (hc.mono hs)).mpr
      ⟨mul_nonneg hu.nonneg (hw.pos i hi.le).le, hu.slabs i hi⟩
  exact Tri_of_le (h (Iso_of_le hiso (by tone_arith)) (fun t ht => hp' t (hs ht)))
    le_rfl (by tone_arith)

theorem tall_iso (hk : 72 ≤ k) :
    ∃ D : ℝ, 0 < D ∧ ∀ {T} {u : Ground E} {R}, tall k T u R →
      Iso (order k) T u (D * R) := by
  obtain ⟨D, hD, h⟩ := Tri_iso (E := E) (order k)
  exact ⟨D, hD, fun hu => h (Tri_of_le hu (by tone_arith) le_rfl)⟩

theorem tall_class (hk : 72 ≤ k) (hu : tall k arena u R) :
    u.Class (k - 60) arena := by
  obtain ⟨_, _, h⟩ := tall_iso (E := E) hk
  exact Iso_class (Iso_of_le (h hu) (by tone_arith)) isOpen_Iio

theorem treble_price (hk : 72 ≤ k) (hp : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ {w} {u : Ground E} {R},
      treble k P w u R → Price (k - 100) P w u (D * R) := by
  obtain ⟨D, hD, h⟩ := tall_iso (E := E) hk
  refine ⟨D, hD, ?_⟩
  intro w u R hu
  have hc : u.Class (k - 100) arena :=
    (tall_class hk hu.1).of_le (by omega)
  refine ⟨((Iso_jnorm_iff span_arena hc).mp (Iso_of_le (h hu.1) (by tone_arith))).2,
    fun i hi => ?_⟩
  rw [mul_assoc]
  exact ((Iso_jnorm_iff (span_slab hp i) (hc.mono (slab_arena hp hi))).mp
    (Iso_of_le (h (hu.2 i hi)) (by tone_arith))).2

end

/-! ### Bootstrapping -/

section

variable {l : Ground (LC I ℝ)} {u : Ground (I → ℝ)}

theorem sounds_iff : Sounds l u ↔ EqOn (WaveChoice.actual.op l u) 0 arena := by
  unfold Sounds
  rw [← uncurry_j2]
  constructor
  · intro h t ht
    funext x
    rw [WaveChoice.op, WaveChoice.resid_actual]
    simpa only [uncurry_tx] using! h (tx t x) ht
  · intro h z hz
    have hz' := congrFun (h hz) (sp z)
    rw [WaveChoice.op, WaveChoice.resid_actual] at hz'
    exact hz'

theorem sounds_eqn (hu : u.Class 2 arena) :
    Sounds l u ↔ (mkActual l).Eqn hall arena 0 u := by
  have he : EqOn ((mkActual l).op u) (WaveChoice.actual.op l u) arena := by
    intro t ht
    rw [Machine.NoDelay.op_apply (by rfl) hu ht,
      show (mkActual l).damp = 0 from rfl, He.Damp.zero_op, Pi.zero_apply, add_zero]
    rfl
  rw [sounds_iff]
  constructor
  · intro h t ht
    rw [he ht, h ht]
    exact fun _ _ => rfl
  · intro h t ht
    rw [← he ht]
    exact funext fun _ => h t ht (mem_univ _)

end

theorem treble_wave [FiniteDimensional ℝ E] [RegAPI]
    (hk : 72 ≤ k) (hp : 0 < P) {u : Ground E}
    (hu : treble k P w u R) :
    weighted P w (Wave (pitch k)) u R := by
  have hc := tall_class hk hu.1
  have h {T A} (hs : Span T) (ht : T ⊆ arena) (h : tall k T u A) :
      Wave (pitch k) T u A := by
    have cd : u.Class 1 T := (hc.mono ht).of_le (by omega)
    exact Wave_iff.mpr ⟨cd, Tri_ws_zero h,
      Tri_ws_zero (Tri_dt (j := 0) (Tri_of_le h le_rfl (by tone_arith)) cd hs)⟩
  exact ⟨h span_arena Subset.rfl hu.1, fun i hi =>
    h (span_slab hp i) (slab_arena hp hi) (hu.2 i hi)⟩

/-- The linear solve automatically upgrades to high regularity and
weighted bounds there (boost on every slab). -/
theorem to_tallSolve [RegAPI] [TorBoxAPI] [Panel]
    (hk : 72 ≤ k) (hp : 0 < P) (L : Reading I n) (M : ℝ) (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {w} {l : Ground (LC I ℝ)},
      Tri (pitch k - 2 : ℝ) (k - 54) arena l M →
      (∀ t ∈ arena, ∀ x, (l t x).a 0 0 = -1) →
      Ancient (mkActual l) hall P (pitch k) w L C →
      TallSolve l k P w L D := by
  obtain ⟨B, hB, boot⟩ := WaveChoice.boot_actual (I := I) (K := ℝ) (s := pitch k)
    (j := k - 54) M (by tone_arith)
  refine ⟨B * C, mul_pos hB hc, ?_⟩
  intro w l hl hn ha
  have hs : 20 ≤ (pitch k : ℝ) := by tone_arith
  have boost {u} (hu : (mkActual l).Sol hall (pitch k) arena 0 u)
      (hm : (weighted P w (Wave (pitch k))).mem u) :
      treble k P w u (B * C * ‖L (u.pair 0)‖) := by
    have hw := ha.estimate hu hm
    have he := sounds_iff.mp ((sounds_eqn hu.smooth).mpr hu.eqn)
    have g {T A} (hs : Span T) (ht : T ⊆ arena) (h : Wave (pitch k) T u A) :
        tall k T u (B * A) := by
      obtain ⟨-, hw, hd⟩ := Wave_iff.mp h
      refine Tri_of_le (boot hs (hu.smooth.mono ht) hw hd ?_ (Tri_mono hl ht)
        (fun t ht' => hn t (ht ht')) (he.mono ht)) le_rfl (by tone_arith)
      exact Tri_valid.mono Tri_valid.zero (Wave_valid.nonneg h)
    rw [mul_assoc]
    refine ⟨g span_arena Subset.rfl hw.1, fun i hi => ?_⟩
    rw [mul_assoc]
    exact g (span_slab hp i) (slab_arena hp hi) (hw.2 i hi)
  constructor
  · rintro u su he ⟨R, hR⟩
    have hw := treble_wave hk hp hR
    have cd : u.Class 2 arena := (tall_class hk hR.1).of_le (by omega)
    exact boost ⟨⟨_, hw.1⟩, (Panel.fits span_arena hs ⟨_, hw.1⟩).mpr su, cd,
      (sounds_eqn cd).mp he⟩ ⟨_, hw⟩
  · intro y
    obtain ⟨u, hu, hy, hm⟩ := ha.solve y
    exact ⟨u, (Panel.fits span_arena hs hu.wave).mp hu.fits,
      (sounds_eqn hu.smooth).mpr hu.eqn, hy, _, boost hu hm⟩

section

variable {l : Ground (LC I ℝ)} {u v : Ground (I → ℝ)} {L : Reading I n}

theorem TallSolve.mono (h : TallSolve l k P w L C) (hw : Weight w)
    {D : ℝ} (hle : C ≤ D) :
    TallSolve l k P w L D where
  solve := h.solve
  estimate su hu hm := hw.treble_valid.mono (h.estimate su hu hm) (by gcongr)

theorem jet_diff {u v : Ground E} (hu : u.Class 2 arena) (hv : v.Class 2 arena)
    {z : V 4} (hz : z 0 ∈ arena) :
    WJ.j2 (u - v).uncurry z = WJ.j2 u.uncurry z - WJ.j2 v.uncurry z := by
  simp only [← uncurry_j2]
  exact congrFun (hu.j2_sub hv hz) _

theorem Sounds.sub (hu : Sounds l u) (hv : Sounds l v)
    (cu : u.Class 2 arena) (cv : v.Class 2 arena) :
    Sounds l (u - v) := fun z hz => by
  rw [jet_diff cu cv hz, ← LC.residL_apply, map_sub, LC.residL_apply, LC.residL_apply,
    hu z hz, hv z hz, sub_self]

variable [RegAPI] (hk : 72 ≤ k) (hp : 0 < P)
include hk hp

theorem TallSolve.read_zero (h : TallSolve l k P w L C)
    (su : Supported arena u) (hu : Sounds l u) (hm : (treble k P w).mem u)
    (hr : L (u.pair 0) = 0) : EqOn u 0 arena := by
  obtain ⟨D, _, g⟩ := treble_price (E := I → ℝ) hk hp
  have e := g (h.estimate su hu hm)
  rw [hr, norm_zero, mul_zero, mul_zero] at e
  exact e.zero_eq

end

/-! ### Compact ball for the fixed point map -/

def ball (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ)
    (P : ℝ) (w : ℤ → ℝ) (R : ℝ) : Set (Ground E) :=
  {u | Supported arena u ∧ EqOn u 0 arenaᶜ ∧ treble k P w u R}

theorem ball_ne (hw : Weight w) (hR : 0 ≤ R) : (ball E k P w R).Nonempty :=
  ⟨0, fun _ _ _ _ => rfl, fun _ _ => rfl, hw.treble_valid.mono hw.treble_valid.zero hR⟩

theorem ball_convex (hw : Weight w) : Convex ℝ (ball E k P w R) := by
  rintro u ⟨su, zu, hu⟩ v ⟨sv, zv, hv⟩ a b ha hb hab
  refine ⟨fun t ht x hx => ?_, fun t ht => ?_, ?_⟩
  · simp [su t ht x hx, sv t ht x hx]
  · simp [zu ht, zv ht]
  · simpa only [abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul, hab, one_mul] using
      hw.treble_valid.add (hw.treble_valid.smul a hu) (hw.treble_valid.smul b hv)

section

variable [FiniteDimensional ℝ E] [RegAPI] (hk : 72 ≤ k)
include hk

theorem ball_closed : IsClosed (ball E k P w R) := by
  have ht (T : Set ℝ) (A : ℝ) : IsClosed {u : Ground E | tall k T u A} := by
    simp only [tall, Tri_iff, ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun hi => WS_closed ?_ ..
    rw [le_sub_iff_add_le]
    unfold order at hi
    tone_arith
  simp only [ball, Supported, EqOn, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply x).comp (continuous_apply t)) continuous_const)
    (IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply t) continuous_const) ?_)
  change IsClosed {u : Ground E | tall k arena u R ∧
    ∀ i < 0, tall k (slab P i) u (R * w i)}
  simp only [ofPred_and, ofPred_forall]
  exact (ht _ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ => ht ..)

theorem ball_compact (hp : 0 < P) : IsCompact (ball E k P w R) := by
  obtain ⟨D, _, g⟩ := treble_price (E := E) hk hp
  have h : IsCompact {u : Ground E | ∀ t x, u t x ∈ Metric.closedBall 0 (D * R)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall ..
  apply h.of_isClosed_subset (ball_closed hk)
  rintro u ⟨-, zu, hu⟩ t x
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases ht : t ∈ arena
  · exact (g hu).eval ht x
  rw [zu ht, Pi.zero_apply, Pi.zero_apply, norm_zero]
  exact (g hu).nonneg

theorem ball_class (u : ball E k P w R) : u.val.Class 2 arena :=
  (tall_class hk u.property.2.2.1).of_le (by omega)

theorem ball_converge {z : V 4} (hz : z 0 ∈ arena) (u : ball E k P w R) :
    TendsCAt 2 (𝓝 u) (fun v => v.val.uncurry) u.val.uncurry z := by
  obtain ⟨D, _, g⟩ := tall_iso (E := E) hk
  apply TendsCAt.ascoli_of_pointwise (k := 2) (B := D * R)
  · have ha : ∀ᶠ z' in 𝓝 z, z' 0 ∈ arena :=
      ((continuous_apply 0).tendsto z).eventually (isOpen_Iio.eventually_mem hz)
    filter_upwards [tendsto_snd.eventually ha] with ⟨v, z'⟩ hz'
    have hi : Iso 4 arena v.val (D * R) :=
      Iso_of_le (g v.property.2.2.1) (by tone_arith)
    exact ⟨(Iso_class hi isOpen_Iio).at hz', Iso_jnorm hi isOpen_Iio hz'⟩
  · exact .of_forall fun z => tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (continuous_subtype_val.tendsto u) (z 0)) (sp z)

end

theorem jet_limit {ι : Type} {l : Filter ι} {f : ι → V 4 → E} {g : V 4 → E} {z}
    (h : TendsCAt 2 l f g z) :
    Tendsto (fun i => WJ.j2 (f i) z) l (𝓝 (WJ.j2 g z)) := by
  suffices hj : Tendsto (fun a => WJ.j2 (f a.1) a.2) (l ×ˢ 𝓝 z) (𝓝 (WJ.j2 g z)) from
    hj.comp (tendsto_id.prodMk tendsto_const_nhds)
  exact (tends_j2 (k := 2) (r := 0) h le_rfl).tendsto

theorem jet_cont [FiniteDimensional ℝ E] [RegAPI]
    (hk : 72 ≤ k) {z : V 4} (hz : z 0 ∈ arena) :
    Continuous (fun v : ball E k P w R => WJ.j2 v.val.uncurry z) :=
  continuous_iff_continuousAt.mpr fun u => jet_limit (ball_converge hk hz u)

theorem pair_cont [FiniteDimensional ℝ E] [RegAPI] (hk : 72 ≤ k) :
    Continuous (fun u : ball E k P w R => u.val.pair 0) := by
  refine ((continuous_apply 0).comp continuous_subtype_val).prodMk (continuous_pi fun x => ?_)
  have h : Continuous (fun u : ball E k P w R => u.val.j1 0 x) := by
    have g : Continuous (fun u : ball E k P w R => WJ.j1 u.val.uncurry (tx 0 x)) :=
      (jet_cont hk (z := tx 0 x) origin).fst
    simpa only [← uncurry_j1, uncurry_tx] using g
  refine ((continuous_apply 0).comp h.snd).congr fun u => ?_
  exact ((ball_class hk u).of_le (by decide)).grad origin x 0

theorem mic_cont {F : Submodule ℝ (Phase (I → ℝ))} (m : Cold.Mic F n) :
    Continuous m.read := by
  refine continuous_pi fun i => ?_
  obtain ⟨b, x, j, h⟩ := m.point i
  simp only [h]
  cases b
  · exact (continuous_apply j).comp ((continuous_apply x).comp continuous_snd)
  · exact (continuous_apply j).comp ((continuous_apply x).comp continuous_fst)

omit [NormedSpace ℝ E] in
theorem supp_sub {u v : Ground E} (hu : Supported arena u) (hv : Supported arena v) :
    Supported arena (u - v) :=
  fun t ht x hx => sub_eq_zero.mpr ((hu t ht x hx).trans (hv t ht x hx).symm)

section

variable [RegAPI] {l : Ground (LC I ℝ)} {L : Reading I n}
variable (hk : 72 ≤ k) (hp : 0 < P) (hw : Weight w)

include hk hp hw

theorem TallSolve.unique (h : TallSolve l k P w L C)
    {u v} (hu : u ∈ ball (I → ℝ) k P w R) (hv : v ∈ ball (I → ℝ) k P w R)
    (eu : Sounds l u) (ev : Sounds l v)
    (e : L (u.pair 0) = L (v.pair 0)) : u = v := by
  have cu := ball_class hk ⟨u, hu⟩
  have cv := ball_class hk ⟨v, hv⟩
  have he : EqOn (u - v) 0 arena := by
    refine h.read_zero hk hp (supp_sub hu.1 hv.1) (eu.sub ev cu cv)
      ⟨_, hw.treble_valid.sub hu.2.2 hv.2.2⟩ ?_
    have u1 : u.Class 1 arena := cu.of_le (by decide)
    have v1 : v.Class 1 arena := cv.of_le (by decide)
    rw [← (u1.sub v1).trace_eq origin, map_sub, u1.trace_eq origin, v1.trace_eq origin,
      map_sub, e, sub_self]
  funext t
  by_cases ht : t ∈ arena
  · exact sub_eq_zero.mp (he ht)
  · exact (hu.2.1 ht).trans (hv.2.1 ht).symm

theorem TallSolve.solve_ball (h : TallSolve l k P w L C) {y} (hy : C * ‖y‖ ≤ R) :
    ∃! u, u ∈ ball (I → ℝ) k P w R ∧ Sounds l u ∧ L (u.pair 0) = y := by
  refine existsUnique_of_exists_of_unique ?_ (fun u v hu hv =>
    h.unique hk hp hw hu.1 hv.1 hu.2.1 hv.2.1 (hu.2.2.trans hv.2.2.symm))
  obtain ⟨u, su, eu, ey, hm⟩ := h.solve y
  have tu := hw.treble_valid.mono (h.estimate su eu hm) (ey.symm ▸ hy)
  let v : Ground _ := arena.indicator u
  have e : EqOn u v arena := fun _ ht => (indicator_of_mem ht u).symm
  have tv : treble k P w v R :=
    ⟨Tri_congr tu.1 e, fun i hi => Tri_congr (tu.2 i hi) (e.mono (slab_arena hp hi))⟩
  have cu : u.Class 2 arena := (tall_class hk tu.1).of_le (by omega)
  have cv : v.Class 2 arena := (tall_class hk tv.1).of_le (by omega)
  refine ⟨v, ⟨fun t ht => by rw [← e ht]; exact su t ht, fun _ ht =>
    indicator_of_notMem ht u, tv⟩, fun z hz => ?_, ?_⟩
  · have ej : WJ.j2 u.uncurry z = WJ.j2 v.uncurry z := by
      simp only [← uncurry_j2]
      exact congrFun (cu.j2_congr cv span_arena e hz) _
    rw [← ej]
    exact eu z hz
  · rw [← (cu.of_le (by decide)).pair_congr (cv.of_le (by decide)) span_arena e origin, ey]

end

-- Closed graph version on a compact set (as in Reactor).

theorem graph_fix {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] [T2Space X]
    {K : Set X} {G : X → X → Prop} (hne : K.Nonempty) (hcv : Convex ℝ K) (hcp : IsCompact K)
    (hex : ∀ x ∈ K, ∃! y, y ∈ K ∧ G x y)
    (hcl : IsClosed {p : K × K | G p.1 p.2}) :
    ∃ x ∈ K, G x x := by
  choose! f hf using fun x hx => (hex x hx).exists
  have := isCompact_iff_compactSpace.mp hcp
  have hc : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro C hC
    convert isClosedMap_fst_of_compactSpace _ (hcl.inter
      (hC.preimage (continuous_subtype_val.comp continuous_snd))) using 1
    ext x
    constructor
    · exact fun hx => ⟨(x, ⟨_, (hf x x.property).1⟩), ⟨(hf x x.property).2, hx⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨e, hy⟩, rfl⟩
      change f x ∈ C
      exact ((hex x x.property).unique ⟨y.property, e⟩ (hf x x.property)) ▸ (hy : y.val ∈ C)
  obtain ⟨x, hx, e⟩ := schauder hne hcv hcp hc (fun x hx => (hf x hx).1)
  exact ⟨x, hx, by simpa only [e] using (hf x hx).2⟩

/-- Solve the implicit problem: for prescribed reading y,
seek d solving the equation with coefficients l d.
Use a closed-graph fixed point map on the compact convex ball
in pointwise topology. -/
theorem tallSolve_fix [RegAPI] (hk : 72 ≤ k) (hp : 0 < P) (hw : Weight w) (hR : 0 ≤ R)
    {l : Ground (I → ℝ) → Ground (LC I ℝ)} {L : Reading I n} (hL : Continuous L)
    (hc : ∀ d ∈ ball (I → ℝ) k P w R, TallSolve (l d) k P w L C)
    (hl : ∀ z : V 4, z 0 ∈ arena →
      Continuous (fun d : ball (I → ℝ) k P w R => (l d).uncurry z))
    {y} (hy : C * ‖y‖ ≤ R) :
    ∃ d ∈ ball (I → ℝ) k P w R, Sounds (l d) d ∧ L (d.pair 0) = y := by
  apply graph_fix (G := fun d u => Sounds (l d) u ∧ L (u.pair 0) = y)
    (ball_ne hw hR) (ball_convex hw) (ball_compact hk hp)
    (fun d hd => (hc d hd).solve_ball hk hp hw hy)
  simp only [Sounds, ofPred_and, ofPred_forall, ← LC.residL_apply]
  exact IsClosed.inter
    (isClosed_iInter fun z => isClosed_iInter fun hz => isClosed_eq
      (((LC.residL I ℝ).continuous.comp ((hl z hz).comp continuous_fst)).clm_apply
        ((jet_cont hk hz).comp continuous_snd)) continuous_const)
    (isClosed_eq (hL.comp ((pair_cont hk).comp continuous_snd)) continuous_const)

/-! ### Secant identity -/

variable [ClipAPI] {S : Speaker} {L : Reading SymIx n}

def base (S : Speaker) : Ground Frame :=
  curry fun z => (S.env z, S.state2 z, S.state z)

theorem band_eq (h : SafeOn γ S arena) {t : ℝ} (ht : t ∈ arena) (x) :
    Frame.lc γ (base S t x) = S.band.lc t x :=
  (Frame.diag_lc γ (S.env (tx t x)) (S.state2 (tx t x))).trans
    (ClipAPI.lin_eq (h _ ht))

theorem secant (hS : S.u.Class 2 arena)
    {v d : Delta} (cv : v.Class 2 arena) (cd : d.Class 2 arena)
    (sv : SafeOn γ (S.plus v) arena) (sd : SafeOn γ (S.plus d) arena)
    {z : V 4} (hz : z 0 ∈ arena) :
    (S.plus d).F z - (S.plus v).F z =
      ((bandSec γ S v d).uncurry z).resid (WJ.j2 (d - v).uncurry z) := by
  let a := (S.plus v).state2 z
  let b := (S.plus d).state2 z
  let f := frame S v d z
  have e : (clip γ).form.resid b - (clip γ).form.resid a =
      (f.lc γ).resid (b.2 - a.2) + f.recv γ (S.env z - S.env z) :=
    f.wave γ b.2.2
  rw [(ClipAPI.resid_eq (z := b) (sd z hz)).eq_of_nhds,
      (ClipAPI.resid_eq (z := a) (sv z hz)).eq_of_nhds,
      sub_self, map_zero, add_zero] at e
  have ej := jet_diff (hS.add cd) (hS.add cv) hz
  rw [add_sub_add_left_eq_sub] at ej
  rw [bandSec, uncurry_curry, ej]
  exact e

variable [RegAPI]

theorem secant_cont (hk : 72 ≤ k) (hS : S.u.Class 2 arena)
    (γ : ℕ) (v : Delta) (z : V 4) (hz : z 0 ∈ arena) :
    Continuous (fun d : ball (Ten ℝ) k P w R => (bandSec γ S v d).uncurry z) := by
  simp only [bandSec, uncurry_curry]
  have hc : Continuous (fun d : ball (Ten ℝ) k P w R => (S.plus d).state z) := by
    change Continuous (fun d : ball (Ten ℝ) k P w R =>
      (S.env z, WJ.j1 (S.plus d).u.uncurry z))
    refine continuous_const.prodMk (continuous_iff_continuousAt.mpr fun u => ?_)
    exact (jet_limit ((hS.at hz).tendsCAt.add (ball_converge hk hz u))).fst_nhds
  have hf : Continuous (fun d : ball (Ten ℝ) k P w R => frame S v d z) :=
    (continuous_const (y := S.env z)).prodMk
      ((continuous_const (y := (S.plus v).state2 z)).prodMk hc)
  exact (Frame.lc_cd γ).continuous.comp hf

/-! ### Chart -/

/-- Chart reduction. Using the stock of linear solves,
do a fixed point argument for existence.
For the difference estimate apply the corresponding linear bound
directly to the difference. -/
theorem to_press (hk : 72 ≤ k) (hp : 0 < P)
    (hL : Continuous L) (hR : 0 < R) (hC : 0 < C) :
    ∃ r D : ℝ, 0 < r ∧ 0 < D ∧
      ∀ {γ S w}, S.u.Class 2 arena → Weight w →
        Stock γ S k P w L R C → Press k P S w L r D := by
  obtain ⟨A, hA, buy⟩ := price_treble (E := Ten ℝ) hk hp
  obtain ⟨B, hB, sell⟩ := treble_price (E := Ten ℝ) hk hp
  let r := min (min R (R / A)) (R / C)
  have hr : r ≤ R := (min_le_left ..).trans (min_le_left ..)
  have hrA : A * r ≤ R := (le_div_iff₀' hA).mp ((min_le_left ..).trans (min_le_right ..))
  refine ⟨r, B * C, by unfold r; positivity, mul_pos hB hC, ?_⟩
  intro γ S w hS hw stock
  have from_zero := fun d => stock 0 d (fun _ _ _ _ => rfl) (Iso_valid.mono Iso_valid.zero hR.le)
  have tall_enough {d} (hd : S.Plays k arena d) (pd : Price k P w d r) :
      treble k P w d R :=
    hw.treble_valid.mono (buy hw hd.cd hd.per pd) hrA
  constructor
  · intro y hy
    obtain ⟨d, hd, eqn, ey⟩ := tallSolve_fix hk hp hw hR.le hL
      (fun d hd => (from_zero d hd.1 hd.2.2.1).2.1) (secant_cont hk hS γ 0)
      ((le_div_iff₀' hC).mp (hy.trans (min_le_right ..)))
    have s0 := (from_zero 0 (fun _ _ _ _ => rfl) (Tri_valid.mono Tri_valid.zero hR.le)).1
    obtain ⟨sd, tallSolve, -⟩ := from_zero d hd.1 hd.2.2.1
    have cd := tall_class hk hd.2.2.1
    refine ⟨d, ⟨hd.1, cd.of_le (by omega), Tri_per hd.2.2.1,
      fun z hz => ClipAPI.safe_good (sd z hz), fun z hz => ?_⟩, ey, ?_⟩
    · have e := secant hS Class.zero (cd.of_le (by omega)) s0 sd hz
      rw [plus_zero, sub_zero, eqn z hz] at e
      exact sub_eq_zero.mp e
    · rw [mul_assoc, ← ey]
      exact sell (tallSolve.estimate hd.1 eqn ⟨_, hd.2.2⟩)
  · intro d v hd hv pd pv
    have td := tall_enough hd pd
    have tv := tall_enough hv pv
    have sv := (from_zero v hv.supp tv.1).1
    obtain ⟨sd, tallSolve, -⟩ := stock v d hv.per (Iso_valid.mono (pv.to_iso hv.cd) hr) hd.supp td.1
    rw [mul_assoc]
    refine sell (tallSolve.estimate (supp_sub hd.supp hv.supp) (fun z hz => ?_)
      ⟨_, hw.treble_valid.sub td tv⟩)
    rw [← secant hS (hv.cd.of_le (by omega)) (hd.cd.of_le (by omega)) sv sd hz,
      hd.eqn z hz, hv.eqn z hz, sub_self]
  · intro d c _ hd pd hc per supp pc e
    obtain ⟨sd, tallSolve, -⟩ :=
      stock d d hd.per (Iso_valid.mono (pd.to_iso hd.cd) hr) hd.supp (tall_enough hd pd).1
    rw [mul_assoc]
    refine sell (tallSolve.estimate supp (fun z hz => ?_) ⟨_, buy hw hc per pc⟩)
    have diag : (bandSec γ S d d).uncurry z = (S.plus d).band.lc.uncurry z :=
      band_eq sd hz (sp z)
    rw [diag, e z hz]
  · intro d c _ hd pd hc per supp pc e
    obtain ⟨_, _, g⟩ := price_treble (E := Ix → ℝ) le_rfl hp
    exact (from_zero d hd.supp (tall_enough hd pd).1).2.2.read_zero le_rfl hp supp e
      ⟨_, g hw (hc.of_le (by decide)) per (pc.of_le (by decide))⟩ rfl

end

/-!
## Variation of coefficients

Back to nonstandard analysis. We assemble the hypotheses for `to_press`
on the basis of estimates on coefficients (the `Control` condition).
-/

abbrev window (P : ℝ) : Set ℝ := Ioo (-1) (P + 1)

abbrev volume (k : ℕ) (T : Set ℝ) : Gauge (Ground E) :=
  Tri (tone k) (k - 53) T

abbrev Coeff (I : Type) := Ground (LC I ℝ)

abbrev bandView (S : Speaker) := S.band.lc
abbrev cbView (S : Speaker) := S.cb.lc

/-- Control of coefficients l about background S.
The last field applies at any center i where S converges to a station W.
Thus on each fixed nearby past window we have approximation by
the corresponding frozen coefficients `view W`. -/
structure Control (k : ℕ) (P : ℝ) (S : Hy Speaker) (view : Speaker → Coeff I)
    (l : Hy (Coeff I)) : Prop where
  high : l ≲g[volume k arena] 1
  cushion : Cushion (tone k) arena l
  shift (i : Hy ℤ) : Ev (i < 0) → Cushion (tone k) (window P) (l.advance (i * P))
  close {i : Hy ℤ} {W : Speaker} {β : ℝ} : W.Station k P β →
    Converge k uf (fun _ => S.advance (i * P)) W univ →
    ∀ j : ℤ, Ev (i + j < 0) →
      l.advance (((i + j : ℤ) : ℝ) * P) - view W ≺₀g[volume k (window P)] 1

section

/-- A scale for overspill. -/
def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_near {N : Hy ℕ} (h : Near atTop N) :
    Near (𝓝 0) (scale N) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.comp h

/-- Window enlargement: high infinitesimal approximation on each
standard window gives the same throughout some oversized window. -/
theorem wider {X : Type} [AddCommGroup X] [Module ℝ X]
    {q : Gauge X} (hq : q.Valid)
    (i : Hy ℤ) (f : Hy (ℤ → X)) (h : ∀ j : ℤ, Ev (i + j < 0) → f (i + j) ≺₀g[q] 1) :
    ∃ R : Hy ℤ, (∀ j : ℤ, Ev (j ≤ R)) ∧
      ∀ b : Hy ℤ, Ev (|b - i| ≤ R ∧ b < 0) → f b ≺₀g[q] 1 := by
  have hv : EvValid q := Ev.of_forall hq
  obtain ⟨N, hN, hn⟩ := overspill (fun n => ∀ j ∈ Icc (-(n : ℤ)) n, i + j < 0 →
      q (f (i + j)) (scale n)) fun n => by
        exact (finite_Icc ..).eventually_all.mpr fun j _ =>
          ev_imp.mpr fun e => hv.little_one.mp (h j e) _ (scale_pos _)
  refine ⟨Nat.cast N, fun j => ?_, fun b hb => hv.little_one.mpr fun ε hε => ?_⟩
  · filter_upwards [near_atTop.mp hN j.toNat] with _ hj using by omega
  · filter_upwards [hn, hb, (scale_near hN).eventually (ge_mem_nhds hε)] with _ hn hb he
    have g := hn (b - i) (abs_le.mp hb.1)
    rw [add_sub_cancel] at g
    exact hq.mono (g hb.2) he

variable {S : Hy Speaker} {view : Speaker → Coeff I} {l : Hy (Coeff I)} {W : Speaker}
variable {w : Hy (ℤ → ℝ)} {β s : ℝ}

omit [Fintype I] in
theorem mk_advance (l : Coeff I) (t : ℝ) :
    (mkActual l).advance t = mkActual (l.advance t) := by
  simp only [mkActual, Machine.advance, Delay.periodic_off.advance]
  rfl

theorem to_upper [RegAPI] [Panel] {v : Coeff I} (hk : 600000 ≤ k)
    (hv : (mkActual v).Post hall P (tone k)) (hs : s ≤ tone k + 1)
    (hc : Cushion (tone k) (window P) l)
    (he : l - v ≺₀g[volume k (window P)] 1) :
    (mkActual v).Upper hall P (tone k) s (mkActual l) (Icc 0 P) :=
  Panel.upper hv hs hc
    (Icc_subset_Ioo (by norm_num) (lt_add_one _))
    (he.tri_of_le (by tone_arith) (by omega)).tri_iso
    he.tri_ws_zero

variable [DecidableEq I] [Panel]

theorem Control.center [RegAPI] (h : Control k P S view l) (hk : 600000 ≤ k)
    (hs : s ≤ tone k + 1) {i : Hy ℤ} (hg : Signal k P S w i W β)
    (hf : Frozen (mkActual (view W)) hall P (tone k) s β) :
    Center hall P (tone k) s (mkActual l) w i (mkActual (view W)) β := by
  obtain ⟨R, hR, e⟩ := wider Tri_valid i (fun j => l.advance (j * P) - view W)
    (h.close hg.station hg.converge)
  refine ⟨hf, ⟨R, hR, fun b hb => ?_⟩, hg.rate⟩
  simp only [mk_advance]
  exact to_upper hk hf.post hs (h.shift _ (hb.mono fun x => x.2)) (e b hb)

/-- Getting our linear solves from the seam solver + upgrade:
coefficient control here gives sufficiently good frozen comparisons
on oversized windows (see `Control.center`). -/
theorem Control.tallSolve [RegAPI] [TorBoxAPI] [API] {L : Reading I n} {q : ℕ}
    (h : Control k P S view l)
    (hk : 600000 ≤ k) (hp : 0 < P) (hw : Ev (Weight w))
    (hq : 72 ≤ q) (hq' : q ≤ k)
    (hL : Bounded L)
    (hf : ∀ {W β}, W.Station k P β →
      Frozen (mkActual (view W)) hall P (tone k) (pitch q) β)
    (head : ∃ W β, Signal k P S w 0 W β ∧
      InjOn L (past (mkActual (view W)) hall P (pitch q) β))
    (tail : ∀ i : Hy ℤ, Deep i → ∃ W β, Signal k P S w i W β ∧
      ∃ K : Reading I n, Bounded K ∧
        SurjOn K (past (mkActual (view W)) hall P (pitch q) β) univ) :
    ∃ C : ℝ, Ev (TallSolve l q P w L C) := by
  have hs : (pitch q : ℝ) ≤ tone k + 1 := by tone_arith
  have hr := Panel.regular (by tone_arith) h.cushion
  have hwlk : Walk hall P (tone k) (pitch q) (mkActual l) w L := by
    refine ⟨by tone_arith, hs, hL, ?_, Ev.of_forall Delay.periodic_off.aligned, hw, ?_, ?_⟩
    · obtain ⟨_, e⟩ := hr
      exact e.mono fun x => x.ready.mono past_arena
    · obtain ⟨W, β, g, hi⟩ := head
      exact ⟨_, _, h.center hk hs g (hf g.station), hi⟩
    · intro i hi
      obtain ⟨W, β, g, hm⟩ := tail i hi
      exact ⟨_, _, h.center hk hs g (hf g.station), hm⟩
  obtain ⟨_, hc, ha⟩ := API.solve hwlk (Ev.of_forall ⟨rfl, rfl⟩) hr
  obtain ⟨M, -, hm⟩ := Tri_evValid.bound_one.mp h.high
  obtain ⟨D, -, g⟩ := to_tallSolve hq hp L M hc
  obtain ⟨_, -, good, safe⟩ := h.cushion.safe
  refine ⟨D, ?_⟩
  filter_upwards [ha, hm, safe] with _ ha hm safe
  refine g (Tri_of_le hm (by linarith only [hs]) (by omega)) (fun t ht x => ?_) ha
  obtain ⟨u, hu, e⟩ := safe t ht x
  rw [e]
  exact (good u hu).goodA.2

/-! ### Station properties -/

theorem posts (hk : 600000 ≤ k) (h : W.Station k P β) :
    W.band.Post hall P (tone k) ∧ W.cb.Post hall P (tone k) := by
  obtain ⟨a, b, -⟩ := Panel.panel (r := tone k) h.valid h.periodic (by omega)
    h.period_ge (by tone_arith) (by tone_arith)
  exact ⟨a.post, b.post⟩

omit [Panel] in
theorem cold_low (hk : 600000 ≤ k) (h : W.Station k P β) :
    W.band.Cold hall P 32 0 := by
  exact_mod_cast h.can.cold 32 le_rfl (by omega)

variable [Cold.API]

theorem has_mic (hk : 600000 ≤ k) (h : W.Station k P β) (hn : W.rank P β = n) :
    Nonempty (Cold.Mic (W.Fast P β) n) :=
  Cold.API.exists_mic
    (Cold.API.fd (posts hk h).1 ⟨_, Panel.accepts⟩ (cold_low hk h) h.pos) hn

/-- Using the spectral relay: same past space at high level. -/
theorem frozen_band (hk : 600000 ≤ k) (h : W.Station k P β) :
    Frozen W.band hall P (tone k) (pitch k) β ∧
    past W.band hall P (pitch k) β = W.Fast P β := by
  have post := (posts hk h).1
  have cold := h.can.cold (pitch k) (by tone_arith) (by tone_arith)
  obtain ⟨gap, eq⟩ := Cold.API.higher post ⟨_, Panel.accepts⟩ (cold_low hk h)
    h.pos h.can.gap (by tone_arith) (by tone_arith) cold
  exact ⟨⟨post, cold.mono h.pos.le, gap⟩, eq⟩

variable [RegAPI] [API] {L : Reading SymIx n}

theorem Track.band_tallSolve [TorBoxAPI] (h : Track k P S w L)
    {l : Hy (Coeff SymIx)} (hc : Control k P S bandView l) :
    ∃ C : ℝ, Ev (TallSolve l k P w L C) := by
  have hk := h.level
  obtain ⟨W, β, g, m, rfl⟩ := h.head
  refine hc.tallSolve hk (zero_lt_one.trans_le h.per) h.weight (by omega) le_rfl m.bound
    (fun s => (frozen_band hk s).1)
    ⟨_, _, g, ?_⟩ (fun i hi => ?_)
  · change InjOn m.read (past W.band ..)
    rw [(frozen_band hk g.station).2]
    exact m.bij.injOn
  · obtain ⟨V, b, s, hn⟩ := h.tail i hi
    obtain ⟨p⟩ := has_mic hk s.station hn
    refine ⟨_, _, s, p.read, p.bound, ?_⟩
    change SurjOn p.read (past V.band ..) _
    rw [(frozen_band hk s.station).2]
    exact p.bij.surjOn

omit [Cold.API] in
theorem Track.cb_tallSolve [TorBoxAPI] (h : Track k P S w L)
    {l : Hy (Coeff Ix)} (hc : Control k P S cbView l) :
    ∃ C : ℝ, Ev (TallSolve l 72 P w (0 : Reading Ix 0) C) := by
  have hk := h.level
  have hz : Bounded (0 : Reading Ix 0) :=
    ⟨1, one_pos, fun e => by
      rw [LinearMap.zero_apply, norm_zero, one_mul]
      exact Phase.gauge_valid.nonneg e⟩
  have eq : (pitch 72 : ℝ) = 32 := by norm_num [pitch]
  refine hc.tallSolve hk (zero_lt_one.trans_le h.per) h.weight le_rfl (by omega) hz ?_ ?_ ?_
  · intro W β s
    rw [eq]
    refine ⟨(posts hk s).2, s.can.cb_cold.mono s.pos.le, ?_⟩
    change Cold.Gap W.cb _ _ _
    rw [Cold.Gap, Green.Gap, s.can.cb_zero]
    exact disjoint_bot_left
  · obtain ⟨W, β, g, -⟩ := h.head
    refine ⟨_, _, g, ?_⟩
    have e : past (mkActual (cbView W)) hall P 32 β = ⊥ := g.station.can.cb_zero
    rw [eq, e]
    exact injOn_singleton ..
  · intro i hi
    obtain ⟨W, β, g, -⟩ := h.tail i hi
    exact ⟨_, _, g, 0, hz, fun _ _ => ⟨0, Submodule.zero_mem _, Subsingleton.elim ..⟩⟩

/-- Rank persistence through stationary convergence.
Here control is for the unperturbed coefficients themselves. -/
theorem Control.rank (hc : Control k P S bandView (bandView S))
    (hk : 600000 ≤ k) {b : Hy ℝ}
    (h : W.Station k P β) (hs : ∀ [UIdx], S.Station k P b)
    (conv : Converge k uf (fun _ => S.advance ((0 : ℤ) * P)) W univ)
    (hb : Near (𝓝 β) b) :
    Ev (S.rank P b = W.rank P β) := by
  obtain ⟨m⟩ := has_mic hk h rfl
  have hp : ∀ [UIdx], S.band.Post hall P (tone k) := (posts hk hs).1
  have hf : Frozen W.band hall P (tone k) 32 β :=
    ⟨(posts hk h).1, (cold_low hk h).mono h.pos.le, h.can.gap⟩
  have ht : 32 ≤ tone k + 1 := by tone_arith
  have eh (j : ℤ) [UIdx] : (bandView S).advance (j * P) = bandView S :=
    advance_of_periodic (hp.periodic.lc.int_mul j)
  have cush := hc.shift (-1) (Ev.of_forall (by intro; decide))
  have cl := hc.close (i := 0) h conv (-1) (Ev.of_forall (by intro; decide))
  simp only [eh] at cush cl
  have hu := to_upper hk (v := bandView W) hf.post ht cush cl
  have bij := API.persist (by norm_num) ht hf m.bound m.bij hp hu hb (Ev.of_forall hs.pos.le)
  filter_upwards [bij] with _ e
  have hj : Function.Bijective (m.read.domRestrict (S.Fast P b)) := by
    refine ⟨fun u v h => Subtype.ext (e.injOn u.property v.property h), fun y => ?_⟩
    obtain ⟨u, hu, hy⟩ := e.surjOn (mem_univ y)
    exact ⟨⟨u, hu⟩, hy⟩
  exact (LinearEquiv.ofBijective _ hj).finrank_eq.trans
    ((Module.finrank_pi ℝ).trans (Fintype.card_fin _))

variable [TorBoxAPI] [ClipAPI]

/-- Uniform chart lemma with coefficient-control hypotheses. -/
theorem Track.fire (h : Track k P S w L) (γ : ℕ)
    (hyp : ∀ v d : Hy Delta, Ev (v.Per arena) → v ≺₀g[Iso k arena] 1 →
      Ev (Supported arena d) → d ≺₀g[tall k arena] 1 →
        Ev (SafeOn γ (S.plus d) arena) ∧
        Control k P S bandView (bandSec γ S v d) ∧
        Control k P S cbView ((S.plus d).cb.lc)) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ Ev (Press k P S w L R C) := by
  suffices hs : ∃ n : ℕ, Ev (Stock γ S k P w L (scale n) (n + 1)) by
    have hk := h.level
    obtain ⟨j, hj⟩ := hs
    obtain ⟨_, _, -, m, rfl⟩ := h.head
    obtain ⟨r, D, hr, hD, g⟩ := to_press (k := k) (C := j + 1) (by omega)
      (zero_lt_one.trans_le h.per) (mic_cont m) (scale_pos j) (by positivity)
    refine ⟨r, D, hr, hD, ?_⟩
    filter_upwards [h.valid, h.weight, hj] with _ hv hw st
    exact g ((hv.cd.of_le (by omega)).mono (Iio_subset_Iio (by norm_num))) hw st
  by_contra! hn
  obtain ⟨N, hN, bad⟩ := overspill
    (fun n => ¬Stock γ S k P w L (scale n) (n + 1))
    (fun n => ev_not.mpr (hn n))
  apply ev_not.mp bad
  refine ev_forall.mpr fun v => ev_forall.mpr fun d =>
    ev_imp.mpr fun per => ev_imp.mpr fun hv => ev_imp.mpr fun supp => ev_imp.mpr fun hd => ?_
  have tiny {q : Gauge Delta} {x : Hy Delta} (hx : Ev (q x (scale N))) :
      x ≺₀g[q] 1 := by
    exact ⟨scale N, hx, Reactor.tiny_iff.mpr (scale_near hN)⟩
  obtain ⟨safe, band, cb⟩ := hyp v d per (tiny hv) supp (tiny hd)
  obtain ⟨A, hA⟩ := h.band_tallSolve band
  obtain ⟨B, hB⟩ := h.cb_tallSolve cb
  have hi : Near atTop ((N : ℝ) + 1) :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [safe, h.weight, hA, hB, near_atTop.mp hi A, near_atTop.mp hi B]
    with _ s w' a b ha hb
  exact ⟨s, a.mono w' ha, b.mono w' hb⟩

end

/-! ## Coefficient control -/

/-! ### High composition -/

/-- Composition in the high triangle:
factor the difference through the infinitesimal u−v,
bound the multiplier by Moser estimates. -/
theorem high_difference [RegAPI] [MoserAPI] [TorBoxAPI]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {u v : Hy (Ground E)} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hk : 600000 ≤ k) (hv : v ≲g[volume k arena] 1)
    (hu : u - v ≺₀g[volume k arena] 1) :
    (fun t x => f (u t x) - f (v t x)) ≺₀g[volume k arena] 1 := by
  have h : u ≲g[volume k arena] 1 := by
    simpa only [sub_add_cancel] using Tri_evValid.add hu.bound hv
  have p := h.tri_prod hv
  obtain ⟨R, -, hR⟩ := Iso_evValid.bound_one.mp
    ((p.tri_of_le (by tone_arith) (by tone_arith)).tri_iso (k := 0))
  obtain ⟨d, e, -⟩ := Reactor.delta_spec hf
  refine GBound.tri_of_ws fun i hi => ?_
  have hs : 5 / 2 < tone k - i := by
    have : (i : ℝ) + 3 ≤ tone k := by tone_arith
    linarith only [this]
  have g := (p.tri_ws le_rfl hi).ws_comp hs (isCompact_closedBall 0 R)
    (hR.mono fun h t ht x => Metric.mem_closedBall.mpr
      (by rw [dist_zero_right]; exact Iso_eval h ht x))
    (fun _ _ => d.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  have b := (hu.tri_ws le_rfl hi).ws_bilin g (ContinuousLinearMap.apply ℝ F)
    (t := tone k - i)
    (.inl ⟨by linarith only [hs], le_rfl, le_rfl, by push_cast; linarith only [hs]⟩)
  simp only [mul_one] at b
  exact b.congr (Ev.of_forall (funext fun _ => funext fun _ => (e ..).symm))

/-! ### Differences of actual vs base coefficients -/

def cw (γ : ℕ) (f : Frame) : LC Ix ℝ :=
  Reduced.cw (f.2.2.1, clipValue γ f.2.2.2.1, f.2.2.2.2)

section

variable [ClipAPI]

theorem cw_cd (γ : ℕ) : ContDiff ℝ ∞ (cw γ) :=
  contDiff_iff_contDiffAt.mpr fun _ => Reduced.cw_cd
    (contDiff_snd.snd.fst.prodMk (((ClipAPI.clips γ).cd.comp
      contDiff_snd.snd.snd.fst).prodMk contDiff_snd.snd.snd.snd)).contDiffAt
    ((ClipAPI.clips γ).good _)

variable {S : Speaker} {t : ℝ}

theorem cw_eq (f : Frame) (h : Safe γ f.2.2.2.1) :
    cw γ f = Reduced.cw f.2.2 := by
  rw [cw, (ClipAPI.clips γ).eq _ h]

theorem sec_principal {v d : Delta} (h : SafeOn γ (S.plus d) arena)
    (ht : t ∈ arena) (x) :
    (bandSec γ S v d t x).a = Reduced.psym ((S.plus d).u t x) :=
  congrArg Reduced.psym (((ClipAPI.clips γ).eq _ (h (tx t x) ht)).trans (uncurry_tx ..))

end

variable {S : Hy Speaker} {v d : Hy Delta}

/-- Infinitesimal perturbations induce infinitesimal difference in the
secant frame. We exploit the asymmetry between v and d here. -/
theorem frame_small [RegAPI] (hk : 600000 ≤ k)
    (hs : Ev (S.u.Class 2 arena)) (pv : Ev (v.Per arena))
    (hv : v ≺₀g[Iso k arena] 1) (hd : d ≺₀g[tall k arena] 1) :
    curry (frame S v d) - base S ≺₀g[volume k arena] 1 := by
  have cv : Ev (v.Class 2 arena) := by
    filter_upwards [hv.mem] with _ ⟨_, hv⟩
    exact Iso_class (Iso_of_le hv (by omega)) isOpen_Iio
  have cd : Ev (d.Class 1 arena) := by
    filter_upwards [hd.mem] with _ ⟨_, hd⟩
    exact (tall_class (by omega) hd).of_le (by omega)
  have jv : v.j2 ≺₀g[volume k arena] 1 := by
    have e := (hv.iso_of_le (show k - 1 + 1 ≤ k by omega)).iso_tri pv
    exact ((e.tri_of_le le_rfl (by omega)).tri_j2 (j := k - 53) cv
      (Ev.of_forall span_arena)).tri_of_le (by rw [le_sub_iff_add_le]; tone_arith) le_rfl
  have jd : d.j1 ≺₀g[volume k arena] 1 :=
    ((hd.tri_of_le le_rfl (by tone_arith)).tri_j1 (j := k - 53) cd
      (Ev.of_forall span_arena)).tri_of_le (by rw [le_sub_iff_add_le]; tone_arith) le_rfl
  have h0 : (0 : Hy (Ground Reduced.Param)) ≺₀g[volume k arena] 1 := Tri_evValid.zero
  refine (h0.tri_prod ((h0.tri_prod jv).tri_prod (h0.tri_prod jd))).tri_congr ?_
  filter_upwards [hs, cv, cd] with _ cs cv cd t ht
  funext x
  have z : (0 : Reduced.Param) = S.env (tx t x) - S.env (tx t x) := (sub_self _).symm
  refine Prod.ext z (Prod.ext (Prod.ext z ?_) (Prod.ext z ?_))
  · exact (sub_eq_iff_eq_add'.mpr (congrFun (cs.j2_add cv ht) x)).symm
  · exact (sub_eq_iff_eq_add'.mpr (congrFun ((cs.of_le (by decide)).j1_add cd ht) x)).symm

theorem differences [RegAPI] [MoserAPI] [TorBoxAPI] [ClipAPI]
    (hk : 600000 ≤ k) (hs : Ev (S.u.Class 2 arena))
    (pv : Ev (v.Per arena)) (hv : v ≺₀g[Iso k arena] 1) (hd : d ≺₀g[tall k arena] 1)
    (hb : base S ≲g[volume k arena] 1)
    (safe : Ev (SafeOn γ S arena)) (safe' : Ev (SafeOn γ (S.plus d) arena)) :
    (bandSec γ S v d - bandView S ≺₀g[volume k arena] 1) ∧
    ((S.plus d).cb.lc - cbView S ≺₀g[volume k arena] 1) := by
  have e := frame_small hk hs pv hv hd
  constructor
  · refine (high_difference (Frame.lc_cd γ) hk hb e).tri_congr ?_
    filter_upwards [safe] with _ s t ht
    exact funext fun x => congrArg (_ - ·) (band_eq s ht x)
  · refine (high_difference (cw_cd γ) hk hb e).tri_congr ?_
    filter_upwards [safe, safe'] with _ s s' t ht
    exact funext fun x => congrArg₂ (· - ·)
      (cw_eq (curry (frame S v d) t x) (s' (tx t x) ht))
      (cw_eq (base S t x) (s (tx t x) ht))

/-! ### Local readings from convergence -/

theorem sp_shift (z : V 4) (a) (x : V 3) :
    sp (z + tx a x) = sp z + x :=
  congrArg (sp z + ·) (sp_tx a x)

theorem joint {v : Hy (V 4)} {y : V 4} (h : Near (𝓝 y) v)
    {X : Type} [TopologicalSpace X] {f : Hy (V 4 → X)} {x : X}
    (hf : Tendsto (fun p => @f p.1 p.2) (uf ×ˢ 𝓝 y) (𝓝 x)) : Near (𝓝 x) (f v) :=
  hf.comp (tendsto_id.prodMk h)

/-- Given convergence on slabs after shifting,
get jet control even at moving points (use torus representatives). -/
theorem see {T : Set ℝ} (ho : IsOpen T) {u : Hy (Ground E)}
    (hp : Ev (u.Per T)) (z : Hy (V 4)) (hz : Ev (z 0 ∈ T))
    (a : Hy ℝ) {K : Set ℝ} (hc : IsCompact K) (hb : Ev (z 0 - a ∈ K))
    {f : V 4 → E}
    (hf : TendsCOn k uf (fun _ => (u.advance a).uncurry) f univ) :
    ∃ y : V 4, Near (𝓝 (f y)) (u.uncurry z) ∧
      Near (𝓝 (jnorm k f y)) (jnorm k u.uncurry z) := by
  obtain ⟨n, hn⟩ := ev_exists.mp (Ev.of_forall (exists_norm_add_grid_le (sp z)))
  let b : Hy (V 4) := tx (-a) (grid n)
  have hm : Ev (z + b ∈ (txCLE 3) '' (K ×ˢ Metric.closedBall 0 (1 / 2))) := by
    filter_upwards [hb, hn] with _ hb hn
    refine ⟨((z + b) 0, sp (z + b)), ⟨hb, Metric.mem_closedBall.mpr ?_⟩, tx_sp (z + b)⟩
    rw [dist_zero_right, sp_shift]
    exact hn
  obtain ⟨y, -, hy⟩ := ((hc.prod (isCompact_closedBall ..)).image
    (txCLE 3).continuous).exists_near hm
  have he : Ev ((fun w => (u.advance a).uncurry (w + b)) =ᶠ[𝓝 z] u.uncurry) := by
    filter_upwards [hz, hp] with _ hz hp
    filter_upwards [((continuous_apply 0).tendsto z).eventually (ho.eventually_mem hz)] with w hw
    change u (w 0 + -a + a) (sp (w + b)) = _
    rw [neg_add_cancel_right, sp_shift, hp _ hw]
    rfl
  have g := hf y trivial
  have g₁ : Near (𝓝 (f y)) ((u.advance a).uncurry (z + b)) :=
    joint hy g.tendsto
  have g₂ : Near (𝓝 (jnorm k f y)) (jnorm k (u.advance a).uncurry (z + b)) :=
    joint hy (g.tendsto_jnorm le_rfl)
  exact ⟨y, g₁.congr (he.mono fun e => e.eq_of_nhds),
    g₂.congr (he.mono fun e => (jnorm_comp_add_right ..).symm.trans (jnorm_congr e))⟩

/-! ### Observing the background -/

/-- Tracking without ranks or weights. -/
structure Motion (k : ℕ) (P : ℝ) (S : Hy Speaker) : Prop where
  level : 600000 ≤ k
  pos : 0 < P
  valid : Ev (S.Valid k arena)
  find (i : Hy ℤ) : Ev (i ≤ 0) →
    ∃ W β, W.Station k P β ∧ Converge k uf (fun _ => S.advance (i * P)) W univ

variable {view : Speaker → Ground E}

/-- A local observable of the background, such as the frame.
We only use observations commuting with time advancement. -/
structure Observer (k : ℕ) (view : Speaker → Ground E) : Prop where
  cd {T S} : S.Valid k T → IsOpen T → (view S).Class (k - 2) T
  per {T S} : S.Valid k T → IsOpen T → (view S).Per T
  shift (S : Speaker) (t : ℝ) : (view S).advance t = view (S.advance t)
  flow {W : Speaker} {S : Hy Speaker} :
    W.Valid k univ → Converge k uf (fun _ => S) W univ →
    TendsCOn (↑(k - 2 : ℕ)) uf (fun _ => (view S).uncurry) (view W).uncurry univ

/-- Sampling anywhere in the arena: comparison with
some standard model. -/
theorem Observer.sample (h : Observer k view) (m : Motion k P S)
    (z : Hy (V 4)) (hz : Ev (z 0 ∈ arena)) :
    ∃ W, W.Valid k univ ∧ ∃ y : V 4,
      Near (𝓝 ((view W).uncurry y)) ((view S).uncurry z) ∧
      Near (𝓝 (jnorm (k - 2) (view W).uncurry y)) (jnorm (k - 2) (view S).uncurry z) := by
  have hi : Ev (∃ i : ℤ, i ≤ 0 ∧ z 0 - i * P ∈ Icc 0 (max P 2)) := by
    filter_upwards [hz] with _ hz
    rcases le_total (z 0) 0 with hn | hn
    · obtain ⟨i, hi, lo, up⟩ := exists_slab m.pos hn
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul] at up
      exact ⟨i, hi.le, sub_nonneg.mpr lo,
        (sub_le_iff_le_add'.mpr up).trans (le_max_left ..)⟩
    · refine ⟨0, le_rfl, ?_⟩
      rw [Int.cast_zero, zero_mul, sub_zero]
      exact ⟨hn, (mem_Iio.mp hz).le.trans (le_max_right ..)⟩
  obtain ⟨i, hi⟩ := ev_exists.mp hi
  obtain ⟨W, _, hw, hc⟩ := m.find i (hi.mono fun a => a.1)
  refine ⟨W, hw.valid, see isOpen_Iio
    (m.valid.mono fun v => h.per v isOpen_Iio) z hz (i * P) isCompact_Icc
    (hi.mono fun a => a.2) ?_⟩
  simp only [h.shift]
  exact h.flow hw.valid hc

theorem Observer.bound [RegAPI] [FiniteDimensional ℝ E]
    (h : Observer k view) (m : Motion k P S) :
    view S ≲g[volume k arena] 1 := by
  have hk := m.level
  have g : view S ≲g[Iso (k - 2) arena] 1 := by
    refine GBound.iso_of_jet_rel (Ev.of_forall span_arena) fun z hz => ⟨?_, ?_⟩
    · filter_upwards [m.valid, hz] with _ v hz using (h.cd v isOpen_Iio).at hz
    · obtain ⟨_, -, _, -, b⟩ := h.sample m z hz
      obtain ⟨C, -, hc⟩ := b.bounded
      exact Budget.base.of_bound (bound_one_iff.mpr ⟨C, hc.mono fun a => a.le⟩)
  exact ((g.iso_of_le (by omega)).iso_tri (k := k - 41)
    (m.valid.mono fun v => h.per v isOpen_Iio)).tri_of_le le_rfl (by omega)

theorem span_window (hp : 0 < P) : Span (window P) :=
  Span.Ioo (by linarith)

theorem maps_window (hp : 0 < P) {i : ℤ} (hi : i < 0) :
    MapsTo (· + i * P) (window P) arena := by
  intro t ht
  change _ < (2 : ℝ)
  have : (i : ℝ) * P ≤ -1 * P :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ -1 by omega)) hp.le
  linarith only [this, ht.2]

theorem Observer.close [RegAPI] [FiniteDimensional ℝ E]
    (h : Observer k view) (m : Motion k P S)
    {W : Speaker} {i : Hy ℤ} (hw : W.Valid k univ) (hi : Ev (i < 0))
    (hc : Converge k uf (fun _ => S.advance (i * P)) W univ) :
    (view S).advance (i * P) - view W ≺₀g[volume k (window P)] 1 := by
  let u : Hy (Ground E) := (view S).advance (i * P) - view W
  have cv : TendsCOn (↑(k - 2 : ℕ)) uf (fun _ => (u.advance 0).uncurry) 0 univ := by
    simp only [u, advance_zero_time, h.shift]
    intro z hz
    have e := h.flow hw hc z hz
    simpa only [sub_self] using! e.sub e.contDiffAt.tendsCAt
  have per : Ev (u.Per (window P)) := by
    filter_upwards [m.valid, hi] with _ v hi t ht
    exact (h.per v isOpen_Iio _ (maps_window m.pos hi ht)).sub (h.per hw isOpen_univ t trivial)
  have g : u ≺₀g[Iso (k - 2) (window P)] 1 := by
    refine GBound.iso_of_jet_rel (Ev.of_forall (span_window m.pos)) fun z hz => ⟨?_, ?_⟩
    · filter_upwards [m.valid, hi, hz] with _ v hi hz using
        (((h.cd v isOpen_Iio).advance (maps_window m.pos hi)).sub
          ((h.cd hw isOpen_univ).mono (subset_univ _))).at hz
    · obtain ⟨_, -, b⟩ := see isOpen_Ioo per z hz 0 isCompact_Icc
        (hz.mono fun a => (sub_zero (z 0)).symm ▸ Ioo_subset_Icc_self a) cv
      rw [jnorm_zero_fun] at b
      exact Reactor.tiny_iff.mpr b
  have hk := m.level
  exact ((g.iso_of_le (by omega)).iso_tri (k := k - 41) per).tri_of_le le_rfl (by omega)

/-! ### Uniform safety -/

theorem u_observer : Observer k Speaker.u where
  cd h _ := h.cd.of_le (Nat.sub_le ..)
  per h _ := h.per
  shift _ _ := rfl
  flow _ h := (h.of_le (Nat.sub_le ..)).u

def InCompact (K : Set (Ten ℝ)) (W : Speaker) : Prop :=
  ∀ z : V 4, z 0 ∈ arena → W.u.uncurry z ∈ K

/-- Uniform safety of background and small perturbations:
each sample is infinitely close to the value at a point of some
standard model, giving bounds via a fixed compact exhaustion. -/
theorem Motion.compact [RegAPI] (m : Motion k P S) :
    ∃ K : Set (Ten ℝ), IsCompact K ∧ (∀ x ∈ K, Reduced.Good x) ∧
      Ev (InCompact K S) ∧
      ∀ d : Hy Delta, d ≺₀g[tall k arena] 1 → Ev (InCompact K (S.plus d)) := by
  let U := {x | Reduced.Good x}
  have ho : IsOpen U := Reduced.isOpen_good
  have := ho.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K (n) := Subtype.val '' C n
  have cp (n) : IsCompact (K n) := (C.isCompact n).image continuous_subtype_val
  have key {n x} (hx : x ∈ K n) : K (n + 1) ∈ 𝓝 x := by
    obtain ⟨_, h, rfl⟩ := hx
    exact ho.isOpenMap_subtype_val.image_mem_nhds
      (mem_interior_iff_mem_nhds.mp (C.subset_interior_succ n h))
  have hb : ∃ n, Ev (InCompact (K n) S) := by
    refine uniformize (fun n z => z 0 ∈ arena → S.u.uncurry z ∈ K n) ?_ ?_
    · exact Ev.of_forall (fun _ _ _ e h hz => image_mono (C.subset e) (h hz))
    · intro z
      by_cases hz : Ev (z 0 ∈ arena)
      · obtain ⟨W, hw, y, b, -⟩ := u_observer.sample m z hz
        obtain ⟨n, hn⟩ := C.exists_mem ⟨_, hw.good y trivial⟩
        exact ⟨n + 1, ev_imp.mpr fun _ => b.eventually (key ⟨_, hn, rfl⟩)⟩
      · exact ⟨0, ev_imp.mpr fun e => (hz e).elim⟩
  obtain ⟨n, hn⟩ := hb
  refine ⟨_, cp (n + 1), ?_, hn.mono fun h z hz =>
    mem_of_mem_nhds (key (h z hz)), fun d hd =>
      ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hk := m.level
  have hi := (hd.tri_of_le (by tone_arith) (by tone_arith)).tri_iso (k := 0)
  have near : Near (𝓝 0) (d.uncurry z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Iso_evValid.little_one.mp hi (ε / 2) (half_pos hε), hz] with _ b hz
    rw [dist_zero_right]
    exact (Iso_eval b hz _).trans_lt (half_lt_self hε)
  have mem : Ev (S.u.uncurry z ∈ K n) := by
    filter_upwards [hn, hz] with _ h hz using h z hz
  obtain ⟨x, hx, h⟩ := (cp n).exists_near mem
  have g := h.add near
  rw [add_zero] at g
  exact g.eventually (key hx)

theorem band_observer (hk : 600000 ≤ k) : Observer k bandView := by
  have r : k - 2 + 2 ≤ k := by omega
  constructor
  · exact fun v _ => v.band_cd r
  · exact fun v => v.band_per
  · exact fun S t => congrArg Machine.lc (advance_band S t).symm
  · exact fun v h z _ => h.band r trivial (v.good z trivial)

theorem cb_observer (hk : 600000 ≤ k) : Observer k cbView := by
  have r : k - 2 + 1 ≤ k := by omega
  constructor
  · exact fun v _ => v.cb_cd r
  · exact fun v => v.cb_per
  · exact fun S t => congrArg Machine.lc (advance_cb S t).symm
  · exact fun v h z _ => h.cb r trivial (v.good z trivial)

theorem base_observer (hk : 600000 ≤ k) : Observer k base := by
  have r : k - 2 + 2 ≤ k := by omega
  have s := Nat.le_of_succ_le r
  constructor
  · intro T S v _ t ht x
    rw [base, uncurry_curry]
    have hz : (tx t x) 0 ∈ T := ht
    exact (v.env_cd s hz).prodMk ((v.state2_cd r hz).prodMk (v.state_cd s hz))
  · exact fun v ho => per_of_translate v ho fun e =>
      Prod.ext e.env (Prod.ext e.state2 e.state)
  · intro S t
    rw [← curry_uncurry ((base S).advance _), advance_uncurry, base, uncurry_curry, base]
    simp only [advance_env, advance_state2, advance_state]
  · intro _ _ _ h z _
    simp only [base, uncurry_curry]
    have hz : z 0 ∈ (univ : Set ℝ) := trivial
    exact (h.env s hz).prodMk ((h.state2 r hz).prodMk (h.state s hz))

theorem advance_period {S : Speaker} (h : S.Periodic P) (j : ℤ) :
    S.advance (j * P) = S := by
  rw [← zsmul_eq_mul]
  exact Speaker.Periodic.advance ⟨h.u.zsmul j, h.p.zsmul j⟩

theorem offset {W : Speaker} {i : Hy ℤ} (hw : W.Periodic P)
    (hc : Converge k uf (fun _ => S.advance (i * P)) W univ) (j : ℤ) :
    Converge k uf (fun _ => S.advance (((i + j : ℤ) : ℝ) * P)) W univ := by
  simpa only [Speaker.advance_advance, advance_period hw, Int.cast_add, add_mul, add_comm] using
    hc.advance (mapsTo_univ (· + (j : ℝ) * P) univ)

/-! ### Cushion on the arena and each window -/

theorem vol_advance {R : Hy ℝ → Hy ℝ → Prop} {u : Hy (Ground E)}
    {T : Set ℝ} {a : Hy ℝ} (hm : Ev (MapsTo (· + a) T arena))
    (h : GBound R (volume k arena) u 1) :
    GBound R (volume k T) (u.advance a) 1 :=
  h.map (hm.mono fun m _ b => Tri_iff.mpr fun i hi => WS_advance (Tri_iff.mp b i hi) m)

/-- For control it suffices to have high approximation by
some observable of the background, and principal symbol conditions. -/
theorem Observer.control [RegAPI] {v : Speaker → Coeff I}
    (h : Observer k v) (m : Motion k P S)
    {W : Hy Speaker} (hw : Ev (W.Valid 2 arena))
    {K : Set (Ten ℝ)} (hc : IsCompact K) (hg : ∀ u ∈ K, Reduced.Good u)
    (hm : Ev (InCompact K W))
    {l : Hy (Coeff I)}
    (ha : Ev (∀ t ∈ arena, ∀ x, (l t x).a = Reduced.psym (W.u t x)))
    (he : l - v S ≺₀g[volume k arena] 1) :
    Control k P S v l := by
  have hk := m.level
  have high : l ≲g[volume k arena] 1 := by
    simpa only [sub_add_cancel] using Tri_evValid.add he.bound (h.bound m)
  have cu {T : Set ℝ} (hs : Span T) (ho : IsOpen T)
      (b : Hy ℝ) (hb : Ev (MapsTo (· + b) T arena)) :
      Cushion (tone k) T (l.advance b) := by
    have p := vol_advance hb high
    refine ⟨hs, ho, ?_, (p.tri_of_le (by tone_arith) (by tone_arith)).tri_iso, p.tri_ws_zero,
      ⟨K, hc, hg, ?_⟩, ?_⟩
    · filter_upwards [p.mem] with _ ⟨_, e⟩ using Tri_per e
    · filter_upwards [hb, hm, ha] with _ s c a t ht x
      exact ⟨_, by simpa only [uncurry_tx] using c (tx _ x) (s ht), a _ (s ht) x⟩
    · filter_upwards [hb, hw, ha] with _ s w a z hz e
      have w' := w.advance s
      exact ⟨_, w'.good z hz, a _ (s hz) _, w'.inflow z hz e⟩
  refine ⟨high, ?_, fun i hi => cu (span_window m.pos) isOpen_Ioo _
    (hi.mono fun z => maps_window m.pos z), ?_⟩
  · simpa only [advance_zero_time] using
      cu span_arena isOpen_Iio 0 (Ev.of_forall (fun ht => by simpa only [add_zero] using ht))
  · intro i V β hv cv j hi
    have g := h.close m hv.valid hi (offset hv.periodic cv j)
    have d := vol_advance (hi.mono fun z => maps_window m.pos z) he
    exact (Tri_evValid.add d g).congr (Ev.of_forall (sub_add_sub_cancel ..))

theorem Track.motion {w : Hy (ℤ → ℝ)} {L : Reading SymIx n} (h : Track k P S w L) :
    Motion k P S := by
  refine ⟨h.level, zero_lt_one.trans_le h.per,
    h.valid.mono (fun v => v.mono (Iio_subset_Iio (by norm_num))), fun i hi => ?_⟩
  rcases deep_or hi with d | ⟨j, -, e⟩
  · obtain ⟨_, _, g, -⟩ := h.tail i d
    exact ⟨_, _, g.station, g.converge⟩
  · obtain ⟨_, _, g, -⟩ := h.head
    have a := offset g.station.periodic g.converge j
    simp only [zero_add] at a
    refine ⟨_, _, g.station, a.u.congr (fun z _ => ?_) (by intros; rfl),
      a.p.congr (fun z _ => ?_) (by intros; rfl)⟩ <;>
      filter_upwards [tendsto_fst.eventually e] with z hz <;> rw [hz]

/-- Uniform chart theorem under tracking.
For coefficient control of secant and subsidiary operators,
use the corresponding observables at the background,
and high-order approximation. -/
public theorem fire [API] [Panel] [Cold.API] [RegAPI] [TorBoxAPI] [MoserAPI] [ClipAPI] :
    FireAPI where
  fire {k _ P S _ _} h := by
    have m := h.motion
    have hk := m.level
    obtain ⟨K, cp, good, mem, mem'⟩ := m.compact
    obtain ⟨γ, safe⟩ := (ClipAPI.eventually_safe cp good).exists
    refine h.fire γ fun v d pv hv supp hd => ?_
    have s : Ev (SafeOn γ S arena) := mem.mono fun e z hz => safe _ (e z hz)
    have ed := mem' d hd
    have sd : Ev (SafeOn γ (S.plus d) arena) := ed.mono fun e z hz => safe _ (e z hz)
    have vs : Ev (S.Valid 2 arena) := m.valid.mono fun e => e.of_le (by omega)
    have vd : Ev ((S.plus d).Valid 2 arena) := by
      filter_upwards [vs, hd.mem, supp, ed] with _ a ⟨_, b⟩ su e
      exact a.plus su ((tall_class (by omega) b).of_le (by omega)) (Tri_per b)
        (fun z hz => good _ (e z hz))
    have high := (base_observer hk).bound m
    obtain ⟨b, c⟩ := differences hk (vs.mono fun e => e.cd) pv hv hd high s sd
    refine ⟨sd, (band_observer hk).control m vd cp good ed ?_ b,
      (cb_observer hk).control m vd cp good ed ?_ c⟩
    · exact sd.mono fun e _ ht x => sec_principal e ht x
    · exact Ev.of_forall (fun t _ x => congrArg Reduced.psym (uncurry_tx (S.plus d).u t x))

theorem rank [API] [Panel] [Cold.API] [RegAPI]
    (hk : 600000 ≤ k) {b : Hy ℝ} {W : Speaker} {β : ℝ}
    (h : W.Station k P β) (hs : ∀ [UIdx], S.Station k P b)
    (conv : Converge k uf (fun _ => S) W univ) (hb : Near (𝓝 β) b) :
    Ev (S.rank P b = W.rank P β) := by
  have c (i : Hy ℤ) : Converge k uf (fun _ => S.advance (i * P)) W univ := by
    have e [UIdx] := advance_period hs.periodic i
    simpa only [e] using conv
  have m : Motion k P S :=
    ⟨hk, zero_lt_one.trans_le h.period_ge,
      Ev.of_forall (hs.valid.mono (subset_univ _)), fun i _ => ⟨_, _, h, c i⟩⟩
  obtain ⟨_, cp, good, mem, -⟩ := m.compact
  refine Control.rank ((band_observer hk).control m (m.valid.mono fun v => v.of_le (by omega))
    cp good mem ?_ ?_) hk h hs (c 0) hb
  · exact Ev.of_forall (fun t _ x => congrArg Reduced.psym (uncurry_tx S.u t x))
  · simp only [sub_self]
    exact Tri_evValid.zero

/-! ## Applying the chart construction to swaps -/

variable {H : ℕ} {W : unitInterval → Speaker} {β : unitInterval → ℝ}

/-- Rank is constant on the score by local persistence. -/
theorem score_rank [API] [Panel] [Cold.API] [RegAPI]
    (hk : 600000 ≤ H) (h : Score H P W β) (x : unitInterval) :
    (W x).rank P (β x) = (W 0).rank P (β 0) := by
  let r (a) := (W a).rank P (β a)
  have g (a) : ∀ᶠ y in 𝓝 a, r y = r a :=
    eventually_iff_near.mpr fun y hy =>
      rank hk (h.station a) (h.station y) ((h.cont a).reindex hy)
        ((h.tempo.tendsto a).comp hy)
  have hl : IsLocallyConstant r :=
    fun _ => isOpen_iff_mem_nhds.mpr fun a ha => (g a).mono fun y e =>
      show r y ∈ _ from e.symm ▸ (ha : r a ∈ _)
  exact hl.apply_eq_of_preconnectedSpace ..

theorem tends_of_seq {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → V 4 → E} {g : V 4 → E} {z}
    (hg : ContDiffAt ℝ k g z)
    (h : ∀ s : ℕ → ι, Tendsto s atTop l → TendsCAt k atTop (f ∘ s) g z) :
    TendsCAt k l f g z := by
  refine ⟨hg, fun hi hn => eventually_iff_seq_eventually.mpr fun p hp => ?_,
    fun i hi => tendsto_iff_seq_tendsto.mpr fun p hp => ?_⟩
  · exact (tendsto_id.prodMk (tendsto_snd.comp hp)).eventually
      ((h _ (tendsto_fst.comp hp)).eventually_contDiffAt hi hn)
  · exact ((h _ (tendsto_fst.comp hp)).tendsto_jet i hi).comp
      (tendsto_id.prodMk (tendsto_snd.comp hp))

abbrev tune (σ : ℕ → ℤ → unitInterval) (a : unitInterval) : Filter (ℕ × ℤ) :=
  (atTop ×ˢ atBot) ⊓ comap (fun p => σ p.1 p.2) (𝓝 a)

variable {T : ℝ} {B : Speaker} {A : ℕ → Speaker} {σ : ℕ → ℤ → unitInterval}
variable (hs : Swap H P T W B A σ)
include hs

theorem move (h : Score H P W β) (a : unitInterval) :
    Converge H (tune σ a) (fun p => (A p.1).advance (p.2 * P)) (W a) univ := by
  have seq (s : ℕ → ℕ × ℤ) (ht : Tendsto s atTop (tune σ a)) :
      Converge H atTop (fun i => (A (s i).1).advance ((s i).2 * P)) (W a) univ := by
    obtain ⟨p, q⟩ := tendsto_inf.mp ht
    exact hs.tracks _ (tendsto_fst.comp p) _ (tendsto_snd.comp p) a (tendsto_comap_iff.mp q)
  exact ⟨fun z _ => tends_of_seq ((h.station a).valid.cd.at trivial)
    (fun s ht => (seq s ht).u z trivial),
    fun z _ => tends_of_seq ((h.station a).valid.pcd.at trivial)
      (fun s ht => (seq s ht).p z trivial)⟩

variable {i : Hy ℕ} {j : Hy ℤ} {a : unitInterval}

theorem consistent (hi : Near atTop i) (ha : Near (𝓝 a) (σ i j)) (q : ℤ) :
    Near (𝓝 a) (σ i (j + q)) := by
  have close (d : Hy ℤ) : Near (𝓝 0) (dist (σ i (d + 1)) (σ i d)) := by
    intro s hs'
    let f (i : ℕ) (j : ℤ) := dist (σ i (j + 1)) (σ i j)
    have b (i) : ∃ j, f i j ∈ s → ∀ j, f i j ∈ s := by
      by_cases e : ∀ j, f i j ∈ s
      · exact ⟨0, fun _ => e⟩
      obtain ⟨j, hj⟩ := not_forall.mp e
      exact ⟨j, fun h => (hj h).elim⟩
    choose g hg using b
    exact (((hs.step g).comp hi).eventually hs').mono (fun _ x => hg i x d)
  induction q using Int.induction_on with
  | zero => simpa only [add_zero] using ha
  | succ q ih =>
    simp only [← add_assoc]
    apply Tendsto.congr_dist ih
    simpa only [dist_comm] using! close (j + q)
  | pred q ih =>
    apply Tendsto.congr_dist ih
    simpa only [add_assoc, sub_add_cancel] using! close (j + (-(q : ℤ) - 1))

variable (h : Score H P W β)
include h

theorem receive {d : Hy ℤ} (hk : k ≤ H)
    (hi : Near atTop i) (hj : Near atBot (j + d)) (ha : Near (𝓝 a) (σ i (j + d))) :
    Signal k P ((A i).advance (j * P)) (meter P β σ i j) d (W a) (β a) := by
  refine ⟨(h.station a).of_le hk, ?_, fun q hq => ?_⟩
  · have hp : Near (tune σ a) (i, j + d) :=
      tendsto_inf.mpr ⟨Tendsto.prodMk hi hj, tendsto_comap_iff.mpr ha⟩
    simp only [Speaker.advance_advance]
    simpa only [Function.comp_def, Int.cast_add, add_mul, add_comm] using
      (((move hs h a).reindex hp).of_le hk)
  · have e : Near (𝓝 (Real.exp (β a * P))) (Real.exp (β (σ i (j + d + q)) * P)) :=
      (((h.tempo.tendsto a).comp (consistent hs hi ha q)).mul_const P).rexp
    refine e.congr ?_
    filter_upwards [hq] with _ hd
    rw [meter_step _ _ _ hd, mul_div_cancel_left₀ _ (meter_pos _ _ _ _).ne', add_assoc]

/-- Tracking at the desired seam under a swap.
For tracking far out in the tail use moving-frame convergence at
the standard part of the current schedule parameter (`move`),
and the fact that finitely many schedule steps don't change that
standard part (`consistent`). -/
theorem swap_track [API] [Panel] [Cold.API] [RegAPI]
    (m : Cold.Mic ((W 0).Fast P (β 0)) n) (hn : (W 0).rank P (β 0) = n)
    (hk : 600000 ≤ k) (hK : k ≤ H)
    (hi : Near atTop i) (hj : Near atBot j) (ha : Near (𝓝 0) (σ i j)) :
    Track k P ((A i).advance (j * P)) (meter P β σ i j) m.read := by
  have hp := (h.station 0).period_ge
  refine ⟨hk, hp, ?_, Ev.of_forall (weight_meter _ _ _ h),
    ⟨_, _, receive hs h hK hi (by simpa only [add_zero]) (by simpa only [add_zero]), m, rfl⟩,
    fun d hd => ?_⟩
  · obtain ⟨q, hq⟩ := exists_int_lt (min 0 (T - 3))
    filter_upwards [tendsto_atBot.mp hj q] with _ hj
    refine ((hs.new i).valid.of_le hK).advance (fun t ht => ?_)
    have hb : (j : ℝ) < min 0 (T - 3) := (Int.cast_le.mpr hj).trans_lt hq
    obtain ⟨h₀, h₁⟩ := lt_min_iff.mp hb
    have h₂ := mul_le_mul_of_nonpos_left hp h₀.le
    exact mem_Iio.mpr (by linarith [mem_Iio.mp ht])
  · have hjd : Near atBot (j + d) := by
      refine tendsto_atBot.mpr fun q => ?_
      filter_upwards [tendsto_atBot.mp hj q, hd 0] with _ e f using
        (add_le_of_nonpos_right f).trans e
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_near (Ev.of_forall (mem_univ (σ i (j + d))))
    exact ⟨_, _, receive hs h hK hi hjd ha,
      (score_rank (hk.trans hK) h a).trans hn⟩

omit h in
theorem double_eventually {p : ℕ × ℤ → Prop} (g : ∀ᶠ x in tune σ 0, p x) :
    ∀ᶠ j in atBot, ∀ᶠ i in atTop, p (i, j) := by
  obtain ⟨_, u, _, v, e⟩ := eventually_inf.mp g
  obtain ⟨_, ui, _, uj, up⟩ := eventually_prod_iff.mp u
  filter_upwards [uj] with j hj
  filter_upwards [ui, (hs.fixed j).eventually (eventually_comap.mp v)] with i hi hv
  exact e (i, j) ⟨up hi hj, hv _ rfl⟩

omit hs h in
/-- Ordinary uniform chart theorem for swaps. Use a
countably generated filter where the schedule parameter approaches
its initial endpoint, to get uniformity. -/
public theorem prepared [FireAPI] [API] [Panel] [Cold.API] [RegAPI] : PreparedAPI where
  prepare {H k n P T W β S A σ} m h hs hn hk hK := by
    let p (j : ℕ) (x : ℕ × ℤ) :=
      Press k P ((A x.1).advance (x.2 * P)) (meter P β σ x.1 x.2) m.read
        ((j + 1 : ℝ)⁻¹) (j + 1)
    have unif : ∃ j, ∃ s ∈ tune σ 0, Ev (∀ x ∈ s, p j x) := by
      refine uniformize_near (fun n x => p n x) ?_ (fun x hx => ?_)
      · refine Ev.of_forall ?_
        intro _ x i j hij g
        exact Press.weaken g (weight_meter _ _ _ h) (by gcongr) (by gcongr)
      obtain ⟨a, b⟩ := tendsto_inf.mp hx
      obtain ⟨R, C, hr, -, g⟩ := FireAPI.fire (swap_track hs h m hn hk hK
        (tendsto_fst.comp a) (tendsto_snd.comp a) (tendsto_comap_iff.mp b))
      obtain ⟨j, hj⟩ := exists_nat_gt (max R⁻¹ C)
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hj.trans (lt_add_one _)).le
      exact ⟨j, g.mono fun e => e.weaken (weight_meter _ _ _ h)
        ((inv_le_comm₀ (by positivity) hr).mpr h₁) h₂⟩
    obtain ⟨j, _, u, e⟩ := unif
    obtain ⟨_, e⟩ := e.exists
    have b : ∀ᶠ x in tune σ 0, p j x := mem_of_superset u (fun x hx => e x hx)
    exact ⟨_, _, by positivity, by positivity, double_eventually hs b⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Snout.fire SmoothBranching.PRS.Snout.prepared

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Snout
