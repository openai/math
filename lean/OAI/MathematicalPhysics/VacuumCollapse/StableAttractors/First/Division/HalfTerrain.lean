module

import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfCylinderAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division.HalfDivision
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Parametrix.HalfLaurent
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Trilinear symbol rules on an annulus

Part of the angular null division.
Setup for `divide`. We transport the rules of affordability to **non-periodic**
symbols on the annulus. Periodization then recedes from view. Also begin setting
up fast oscillation tests in frequency: amplitude depending on auxiliary angle
w, to be evaluated at w=turn/θ (turn separable as in `Mix`).

Names:

* `Board`: bundles inputs to `divide` (except test function).
  `ok` means affordable in non-periodic setting.
* `Live z f`: z in closed support.
* `Terrain`: x in annulus, normalized frequencies of order one (up to subpower).
* `Look`, `Wide`: description of angle function; admissible lifted amplitude.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division

set_option autoImplicit false

open scoped Dominance

open Semi
open Gauge
open Torus hiding Slow D
open scoped Accelerate
attribute [local instance] Run.curr
set_option synthInstance.maxSize 512 -- for the finite product spaces

variable [Run]

def high (p : Port → ℝ) := max (p 0) (p 1)

def low (p : Port → ℝ) := min (p 0) (min (p 1) (p 2))

def spread (p : Port → ℝ) := high p - p 0

/-- Target extra expense in `Rules` (can be negative; then we are seeking a gain). -/
def fee (p : Port → ℝ) := 2 * spread p - low p

/-- Setting for `divide`, omitting the test φ. -/
structure Board where
  g : ℋ Met
  climate : Roll.Climate g
  p : Port → ℝ
  pos : ∀ i, 0 < p i
  tri : p 0 ≤ max (p 1) (p 2) ∧ p 1 ≤ max (p 0) (p 2) ∧ p 2 ≤ max (p 0) (p 1)
  t : ℋ (Port → ℝ)
  ht : ∀ i, N.Mag (p i) (t i)
  T : ℋ ℝ
  hT : N.Mag (high p) T
  S : ℋ (Finset (Z 4))
  M : ℋ (Z 4 → X 4 → Op)
  rest : Restore g S M
  Ω : (ℋ Tri) → Prop
  rules : Rules Ω t (fee p) S M

def roll (a : Tri) : Tri :=
  fun z => a (Beam.torCell z.1, z.2)

/-- Affordable even upon paying a scalar factor of expense r. -/
def Board.ok (b : Board) (r : ℝ) (a : ℋ Tri) :=
  ∀ m : ℋ ℝ, N.Bd r m → b.Ω (roll (m • a))

variable {b : Board}

namespace Board.ok

variable {r s : ℝ} {a c : ℋ Tri}

lemma zero : b.ok r (fun _ => 0) := by
  intro m _
  change b.Ω (roll (m • (0 : Tri)))
  simp only [smul_zero]
  exact b.rules.zero

lemma add (ha : b.ok r a) (hc : b.ok r c) : b.ok r (fun z => a z + c z) := by
  intro m hm
  change b.Ω (roll (m • (a + c)))
  simp only [smul_add]
  exact b.rules.add (ha m hm) (hc m hm)

lemma neg (ha : b.ok r a) : b.ok r (fun z => -a z) := by
  intro m hm
  change b.Ω (roll (m • -a))
  simp only [smul_neg]
  exact b.rules.neg (ha m hm)

lemma scale (ha : b.ok r a) {u : ℋ ℝ} (hu : N.Bd (r-s) u) :
    b.ok s (fun z => u • a z) := by
  intro m hm
  change b.Ω (roll (m • u • a))
  simp only [smul_smul]
  exact ha _ (by dominance only [hm, hu])

lemma soft (ha : b.ok r a) {u : ℋ ℝ} (hu : Soft u) : b.ok r (fun z => u • a z) :=
  ha.scale (by rw [sub_self]; exact Scale.Bd.zero_iff.mpr hu)

lemma sub (ha : b.ok r a) (hc : b.ok r c) : b.ok r (fun z => a z - c z) := by
  simpa only [sub_eq_add_neg] using ha.add hc.neg

lemma congr (ha : b.ok r a) (h : ∀ z : ℋ Desk, Ev (a z = c z)) : b.ok r c :=
  fun m hm => b.rules.congr (ha m hm) <|
    (Ev.forall_iff.mpr h).mono fun he =>
      congrArg (fun v => roll (m • v)) (funext he)

lemma finset {J : Type} [Nonempty J] {s : ℋ (Finset J)}
    (a : ℋ (J → Tri)) (hs : N.Bd 0 (Nat.cast (R := ℝ) s.card))
    (ha : ∀ j : ℋ J, Ev (j ∈ s) → b.ok r (a j)) :
    b.ok r (fun z => ∑ j ∈ s, a j z) := by
  intro m hm
  apply b.rules.congr (b.rules.sum (a := fun j => roll (m • a j)) hs
    (fun j hj => ha j hj m hm))
  evt []
  funext z
  rw [Finset.sum_apply]
  simp only [roll, Pi.smul_apply, Finset.smul_sum]

lemma sum {J : Type} [Fintype J] {a : J → ℋ Tri} (ha : ∀ j, b.ok r (a j)) :
    b.ok r (fun z => ∑ j, a j z) := by
  simpa only [Finset.sum_fn] using
    seq_sum_induction (s := Finset.univ) (f := fun j => a j) (b.ok r) add zero (fun j _ => ha j)

end Board.ok

lemma Board.bounds (b : Board) (i : Port) : low b.p ≤ b.p i ∧ b.p i ≤ high b.p := by
  fin_cases i <;> simp [low, high, b.tri.2.2]

lemma Board.spread_nn (b : Board) : 0 ≤ spread b.p :=
  sub_nonneg.mpr (b.bounds 0).2

lemma Board.low_pos (b : Board) : 0 < low b.p :=
  lt_min (b.pos _) (lt_min (b.pos _) (b.pos _))

/-! ### Live support -/

section

variable {P : Type} [TopologicalSpace P] {E : Type} [Zero E]

def Live (z : ℋ P) (f : ℋ (P → E)) : Prop :=
  Ev (z ∈ tsupport f)

variable {z : ℋ P} {f : ℋ (P → E)}

omit [Run] in
lemma live_of_nz (h : Ev (f z ≠ 0)) : Live z f :=
  h.mono fun h => subset_tsupport _ h

omit [Run] in
lemma Live.mem [Nonempty P] (h : Live z f) {K : ℋ (Set P)}
    (hc : Ev (IsClosed K))
    (he : ∀ y : ℋ P, Ev (f y ≠ 0) → Ev (y ∈ K)) :
    Ev (z ∈ K) := by
  have hs : Ev (∀ y, f y ≠ 0 → y ∈ K) :=
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr (he y)
  unfold Live at h
  evt [h, hs, hc]
  exact closure_minimal hs hc h

variable [Nonempty P] {F : Type} [SeminormedAddCommGroup F] {L : P → F}

lemma Live.bd (h : Live z f) (hL : Continuous L)
    (he : ∀ y : ℋ P, Ev (f y ≠ 0) → N.Bd 0 (L y)) :
    N.Bd 0 (L z) := fun c hc =>
  h.mem (Ev.all (isClosed_le hL.norm continuous_const)) fun y hy => he y hy c hc

lemma Live.mag (h : Live z f) (hL : Continuous L)
    (he : ∀ y : ℋ P, Ev (f y ≠ 0) → N.Mag 0 (L y)) :
    N.Mag 0 (L z) :=
  ⟨h.bd hL fun y hy => (he y hy).1, fun c hc =>
    h.mem (Ev.all (isClosed_le continuous_const hL.norm)) fun y hy => (he y hy).2 c hc⟩

end

/-! ### Terrain -/

abbrev Lift := Desk × X 3

def ann := {x : X 4 | len x ∈ Set.Icc (1/2) 2}

/-- `deep` requests the extra lower bound on spatial frequency,
for using angle cuts there. -/
structure Terrain (deep : Prop) (z : ℋ Desk) : Prop where
  here : Ev (z.1 ∈ ann)
  belt : Belt z.2
  tail : deep → ∀ i, N.Mag 0 (freqAt i z.2).tail

def freqAtL (i : Port) : Desk →L[ℝ] X 4 :=
  (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (i, j)).comp (.snd ..)

lemma Live.terrain {P : Type} [TopologicalSpace P] [Nonempty P]
    {E : Type} [Zero E] {z : ℋ P} {f : ℋ (P → E)}
    {d : Prop} {L : P → Desk}
    (h : Live z f) (hL : Continuous L)
    (he : ∀ y : ℋ P, Ev (f y ≠ 0) → Terrain d (L y)) :
    Terrain d (L z) where
  here := h.mem
    (Ev.all ((isClosed_Icc.preimage continuous_len).preimage hL.fst))
    (fun y hy => (he y hy).here)
  belt i := h.mag ((freqAtL i).continuous.comp hL) fun y hy => (he y hy).belt i
  tail hd i :=
    h.mag ((X.tailL _).continuous.comp ((freqAtL i).continuous.comp hL))
      fun y hy => (he y hy).tail hd i

namespace Terrain
variable {d : Prop} {z : ℋ Desk}

lemma soft (hz : Terrain d z) : Soft z := by
  refine Dom.prodMk ?_ (Dom.pi ?_)
  · have h : Ev (‖z.1‖ ≤ 2) := hz.here.mono fun h => (norm_le_len _).trans h.2
    dominance only [h]
  · rintro ⟨i, j⟩
    exact (Scale.Bd.zero_iff.mp (hz.belt i).1).clm (.proj j)

private lemma mag_perturb {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Desk →L[ℝ] E) (h : N.Mag 0 (L z)) {c : ℝ} {y : ℋ Desk}
    (hc : c < 0) (hy : N.Bd c y) :
    N.Mag 0 (L (z+y)) := by
  simp only [map_add]
  apply h.add
  exact Scale.not_lo_iff.mpr ⟨c, hc, Scale.Bd.of_dom (hy.dom.clm L)⟩

lemma add_small (hz : Terrain d z)
    {c : ℝ} {y : ℋ Desk} (hc : c < 0) (hy : N.Bd c y) (hy0 : Ev (y.1 = 0)) :
    Terrain d (z+y) where
  here := (hz.here.and hy0).mono fun h => by simpa only [Prod.fst_add, h.2, add_zero] using h.1
  belt i := mag_perturb (freqAtL i) (hz.belt i) hc hy
  tail hd i := mag_perturb ((X.tailL _).comp (freqAtL i)) (hz.tail hd i) hc hy

end Terrain

/-! ### Fast tests -/

/-- Evaluate a lifted amplitude at an auxiliary argument. -/
def run (F : Desk → X 3) (θ : ℝ) (a : Lift → Sheet) : Tri :=
  fun z => a (z, θ⁻¹ • F z)

/-- Scale θ and angle function F with fresh jets on the relevant terrain,
for evaluating lifts at F/θ. Such evaluations of wide amplitudes satisfy
the basic affordability rules below (including shift, total frequency). -/
structure Look (b : Board) (deep : Prop)
    (F : ℋ (Desk → X 3)) (θ : ℋ ℝ) : Prop where
  soft : Soft θ
  lo : N.Lo (-(low b.p)/2) θ
  fresh (z : ℋ Desk) : Terrain deep z → Fresh z F
  separates : Ev (∃ g h : X 3 → X 3, ∀ z,
    F z = g (freqAt 1 z.2).tail + h (freqAt 2 z.2).tail)

def Base (d : Prop) (q : ℋ Lift) : Prop :=
  Terrain d q.1 ∧ Soft q.2

lemma Base.soft {d} {q : ℋ Lift} (h : Base d q) : Soft q :=
  h.1.soft.prodMk h.2

/-- Ordinary class of lifted amplitude, with given support criterion K. -/
structure Wide (K : (ℋ Lift) → Prop) (a : ℋ (Lift → Sheet)) : Prop where
  fresh (q : ℋ Lift) : Fresh q a
  here {q : ℋ Lift} : Live q a → K q

lemma Wide.mono {K K' : (ℋ Lift) → Prop} {a : ℋ (Lift → Sheet)}
    (ha : Wide K a) (h : ∀ q, K q → K' q) : Wide K' a :=
  ⟨ha.fresh, fun {_} hq => h _ (ha.here hq)⟩

lemma Wide.of_nz {d} {a : ℋ (Lift → Sheet)}
    (hl : ∀ q : ℋ Lift, Ev (a q ≠ 0) → Base d q)
    (hf : ∀ q : ℋ Lift, Base d q → Fresh q a) :
    Wide (Base d) a := by
  have h (q : ℋ Lift) (hq : Live q a) : Base d q :=
    ⟨hq.terrain continuous_fst fun y hy => (hl y hy).1,
      Scale.Bd.zero_iff.mp (hq.bd continuous_snd fun y hy =>
        Scale.Bd.zero_iff.mpr (hl y hy).2)⟩
  exact ⟨fun q => Fresh.of_tsupport fun hq => hf q (h q hq), fun {q} => h q⟩

lemma Wide.maps {a c : ℋ (Lift → Sheet)} {K} (ha : Wide K a)
    (hs : Ev (∀ q, q ∉ tsupport a → c q = 0))
    (hf : ∀ q : ℋ Lift, Live q a → K q → Fresh q c) :
    Wide K c := by
  have hl {q : ℋ Lift} (hq : Live q c) : Live q a := by
    unfold Live at hq ⊢
    evt [hs, hq]
    exact closure_minimal (Function.support_subset_iff'.mpr hs) (isClosed_tsupport _) hq
  exact ⟨fun q => Fresh.of_tsupport fun h => hf q (hl h) (ha.here (hl h)),
    fun {_} h => ha.here (hl h)⟩

/-! ### Periodization on central annulus -/

omit [Run] in
private lemma two_lt : 2 < Real.pi := by linarith only [Real.pi_gt_three]

omit [Run] in
lemma ann_lt {x} (hx : x ∈ ann) : ‖x‖ < Real.pi :=
  lt_of_le_of_lt ((norm_le_len _).trans hx.2) two_lt

variable {d : Prop} {a : ℋ (Lift → Sheet)} {F : ℋ (Desk → X 3)} {θ m : ℋ ℝ}

private def curtain (a : Lift → Sheet) (q : X 4 × Freq × X 3) :=
  a ((Beam.torCell q.1, q.2.1), q.2.2)

private lemma Wide.curtain_fresh (ha : Wide (Base d) a) (q : ℋ (X 4 × Freq × X 3)) :
    Fresh q (curtain a) := by
  let L := (ContinuousLinearEquiv.prodAssoc ℝ (X 4) Freq (X 3)).symm.toContinuousLinearMap
  let v : ℋ Lift := ((Beam.torCell q.1 - q.1, 0), 0)
  apply ((ha.fresh (L q + v)).translate.comp (fixed_fits L q)).congr
  have h : Ev (∀ y, a y ≠ 0 → y.1.1 ∈ ann) := Ev.forall_iff.mpr fun y =>
    Ev.imp_iff.mpr fun hy => (ha.here (live_of_nz hy)).1.here
  evt [h]
  filter_upwards [continuousAt_fst.eventually (Beam.torCell_local two_lt q.1)] with y hy
  change a ((Beam.torCell y.1, _), _) =
    a ((y.1 + (Beam.torCell q.1 - q.1), y.2.1 + 0), y.2.2 + 0)
  rw [add_zero, add_zero]
  rcases hy with he | ⟨h₁, h₂⟩
  · rw [he]
  · have zero (x : X 4) (hx : 2 < ‖x‖) : a ((x, y.2.1), y.2.2) = 0 :=
      Classical.byContradiction fun hn => hx.not_ge ((norm_le_len _).trans (h _ hn).2)
    rw [zero _ h₁, zero _ h₂]

namespace Look
variable (h : Look b d F θ)
include h

lemma mix (ha : Wide (Base d) a) (hm : N.Bd (fee b.p) m) :
    Mix (fee b.p) (roll (m • run F θ a)) := by
  obtain ⟨g, hg⟩ := Ev.exists_iff.mp h.separates
  obtain ⟨f, he⟩ := Ev.exists_iff.mp hg
  refine ⟨θ⁻¹ • g, θ⁻¹ • f, m • curtain a, ?_, ?_, ?_, ?_⟩
  · intro q
    simpa only [mul_one] using! (Sym.const hm.dom).smul (ha.curtain_fresh q)
  · evt []
    intro y x k
    simp only [Pi.smul_apply, curtain, Beam.torCell_per x k]
  · intro q hq
    have hw := ha.here (q := ((Beam.torCell q.1, q.2.1), q.2.2))
      (live_of_nz (hq.mono fun hq he => hq (by simp [curtain, he])))
    exact ⟨hw.1.belt, hw.2⟩
  · evt [he]
    intro z
    simp only [roll, Pi.smul_apply, run, curtain, he, smul_add]

lemma ok (ha : Wide (Base d) a) : b.ok (fee b.p) (run F θ a) :=
  fun _ hm => b.rules.mix (h.mix ha hm)

lemma total_ok (ha : Wide (Base d) a) (n : D) :
    b.ok (fee b.p) (total b.t n (run F θ a)) := by
  intro m hm
  apply b.rules.congr (b.rules.total n (h.mix ha hm))
  evt []
  funext z
  exact smul_comm _ m _

lemma shift_ok (ha : Wide (Base d) a) (i : Port) :
    b.ok (fee b.p) (shift b.S b.M i (b.t i) (run F θ a)) := by
  intro m hm
  apply b.rules.congr (b.rules.shift i (h.mix ha hm))
  evt []
  funext z
  simp only [roll, shift, Pi.smul_apply]
  rw [smul_comm m, Finset.smul_sum (r := m)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm m]
  have hw : wave (lat k) (Beam.torCell z.1) = wave (lat k) z.1 :=
    per_wave k _ _
  rw [hw]
  congr 1
  funext p
  simp [put, Finset.smul_sum, mul_assoc]

end Look

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Division
