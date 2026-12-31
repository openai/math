module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Operator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMassDiff -- internal
import Mathlib.MeasureTheory.Integral.IntegralEqImproper -- internal
import Mathlib.MeasureTheory.SpecificCodomains.Pi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

-- internal

/-!
# WKB launch: evaluation on the ground [V] M3

Given the formal profiles on the launch tube (`Engine.Part`), generate
the response required by `Ride.Sends`. Main theorem at end
(`Engine.Floor.sound`). The integral primitive with diagonal upper limit
is used in both directions, allowing us to shoot a single phase branch
instead of two.

A retarded (or negatively oriented advanced) primitive with kernel
cut off inside the WKB tube. We treat differentiation by translating
the integration variable. This keeps all terms for the size and
nonstationary estimates under the integral, so the only boundary
contribution that needs separate analysis is for the equation.

Roadmap (namespace `Pinned.Ground`):
* `Box`, `Tray`: kernel regularity and support, differentiation under
  the integral.
* `settles`: operator on the integral. Includes expansion of the transpose
  and the contribution from the diagonal.
* `Voucher`: criterion for a successful launch kernel. Includes oscillatory
  testing at fixed launch time; `Clip` handles the Fubini argument.
* `Plays`: evaluating a profile along the background phase with
  optional carrier modulation. `plays_run`, `plays_line` compute profiles
  for the equation and boundary kernels. `face` handles the launch trace.
* `cost_hops`: profiles with sufficient splitting order for boundedness
  after a desired number of derivatives of the actual response.
* `quiet`: the nonstationary estimate at fixed launch time. Compose
  with a slide: background oscillations absent, conormal derivative
  costs compensated. Gap is valid even for the corrected phase.
* `paid`: profiles produce a voucher.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
noncomputable section

open Wave ER

-- begin internal

namespace Ground
open scoped Est PD TensRing
open Set Filter Topology MeasureTheory Operator
open scoped EstAuto Accelerate FastAdditive

/-! ## The integral calculus -/

section

abbrev Ix := Unit ⊕ Fin 4
abbrev Ix.s : Ix := .inl ()
abbrev Ix.x (i : Fin 4) : Ix := .inr i

/-- Scalar kernel on (launch time, spacetime). -/
abbrev Seed := Base → ℂ

def mark (i : Fin 4) : ℂ := if i = 0 then 1 else 0

/-- Derivative after translating launch time by current time. -/
def step (i : Fin 4) (f : Seed) : Seed :=
  fun y => pd (Ix.x i) f y + mark i * pd Ix.s f y

def steps : List (Fin 4) → Seed → Seed
  | [], f => f
  | i :: w, f => step i (steps w f)

def half (T : Bool) (t : ℝ) : Set ℝ := if T then Ici t else Iic t

def sign (T : Bool) : ℂ := if T then -1 else 1

/-- Oriented primitive to the diagonal. -/
def prim (T : Bool) (f : Seed) (x : X 4) : ℂ :=
  sign T * ∫ s in half T (x 0), f (s, x)

def shift (f : Seed) (x : X 4) (s : ℝ) := f (s+x 0, x)

/-- Regular over `A`, globally supported in a ball. -/
structure Box (A : Set (X 4)) (C : ℝ) (k : ℕ∞) (f : Seed) : Prop where
  reg : COn k f (Prod.snd ⁻¹' A)
  bound (y) : y ∈ tsupport f → ‖y‖ ≤ C

variable {A : Set (X 4)} {C : ℝ} {k l : ℕ∞} {f : Seed}
  {x : X 4} {T : Bool}

theorem supp_pd (i : Ix) : tsupport (pd i f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ _

theorem supp_step (i) : tsupport (step i f) ⊆ tsupport f :=
  (tsupport_add ..).trans (union_subset (supp_pd _) (tsupport_mul_subset_right.trans (supp_pd _)))

theorem supp_steps (w) : tsupport (steps w f) ⊆ tsupport f := by
  induction w with
  | nil => simp [steps]
  | cons _ _ ih => exact (supp_step _).trans ih

theorem prim_shift : prim T f = fun x => sign T * ∫ s in half T 0, shift f x s := by
  funext x
  have e : (· + x 0) ⁻¹' half T (x 0) = half T 0 := by
    ext; cases T <;> simp [half]
  simp only [prim, shift, ← e]
  rw [← (measurePreserving_add_right volume (x 0)).setIntegral_preimage_emb
    (Homeomorph.addRight (x 0)).measurableEmbedding]

theorem shift_pd (i) (s : ℝ) (hf : CAt 1 f (s+x 0, x)) :
    pd i (fun x => shift f x s) x = shift (step i f) x s := by
  unfold shift step
  pdiff
  simp [Fintype.sum_sum_type, apply_ite Complex.ofReal, ite_mul, mark,
    eq_comm (a := (0 : Fin 4)) (b := i), add_comm]

theorem mem_half {s t : ℝ} : s ∈ half T t ↔ order T s t := by cases T <;> rfl

def gate (T : Bool) : Set Base := {y | order T y.1 (y.2 0)}

theorem gate_closed : IsClosed (gate T) := by
  cases T
  · exact isClosed_le continuous_fst ((continuous_apply 0).comp continuous_snd)
  · exact isClosed_le ((continuous_apply 0).comp continuous_snd) continuous_fst

namespace Box
open scoped EO

theorem time (h : Box A C k f) (y : Base) (hy : y ∈ tsupport f) : |y.1| ≤ C :=
  (show ‖y.1‖ ≤ ‖y‖ from le_max_left ..).trans (h.bound y hy)

theorem support (h : Box A C k f) (hx : x ∈ tsupport (prim T f)) :
    ∃ s, (s, x) ∈ tsupport f ∧ order T s (x 0) := by
  have hc : IsCompact (tsupport f) :=
    (isCompact_closedBall 0 C).of_isClosed_subset (isClosed_tsupport _)
      (fun y hy => by simpa using h.bound y hy)
  have hmem : x ∈ Prod.snd '' (tsupport f ∩ gate T) := by
    apply closure_minimal _ (((hc.inter_right gate_closed).image continuous_snd).isClosed) hx
    intro x hx
    have hn := right_ne_zero_of_mul hx
    obtain ⟨s, hs, hf⟩ := exists_ne_zero_of_setIntegral_ne_zero hn
    exact ⟨(s, x), ⟨subset_closure hf, mem_half.mp hs⟩, rfl⟩
  obtain ⟨⟨s, y⟩, hy, rfl⟩ := hmem
  exact ⟨s, hy⟩

theorem lower (h : Box A C k f) (hl : l ≤ k) : Box A C l f :=
  ⟨fun _ hy => CAt.lower (h.reg _ hy) hl, h.bound⟩

theorem pd' (h : Box A C k f) (hl : l+1 ≤ k) (i) : Box A C l (pd i f) :=
  ⟨fun _ hy => CAt.pd (h.reg _ hy) i hl, fun y hy => h.bound y (supp_pd i hy)⟩

theorem step' (h : Box A C k f) (hl : l+1 ≤ k) (i) : Box A C l (step i f) :=
  ⟨fun _ hy => ((h.pd' hl _).reg _ hy).add (contDiffAt_const.mul ((h.pd' hl _).reg _ hy)),
   fun y hy => h.bound y (supp_step i hy)⟩

theorem steps' (h : Box A C k f) (w) (hl : l + w.length ≤ k) :
    Box A C l (steps w f) := by
  induction w generalizing l with
  | nil => exact h.lower (by simpa using hl)
  | cons _ _ ih => exact (ih (l := l+1) (by rw [List.length_cons] at hl; enat_omega)).step' le_rfl _

theorem jet (h : Box A C k f) (T : Bool) (hx : x ∈ A) :
    IntJet k (volume.restrict (half T 0)) (shift f) x := by
  let r := |x 0| + 1
  apply intJet_compact_support (isCompact_Icc (a := -(C+r)) (b := C+r))
  · intro s _
    exact (h.reg (s+x 0, x) hx).comp (f := fun z : X 4 × ℝ => (z.2 + z.1 0, z.1)) _ (by fun_prop)
  · filter_upwards [((continuous_apply 0).abs.continuousAt (x := x)).eventually
      (gt_mem_nhds (show |x 0| < r by simp [r]))] with z hz
    intro s hs
    obtain ⟨l, u⟩ := abs_le.mp (h.time (s+z 0, z) (subset_closure hs))
    constructor <;> linarith [(abs_lt.mp hz).1, (abs_lt.mp hz).2]

theorem prim_reg (h : Box A C k f) (T : Bool) : COn k (prim T f) A := by
  rw [prim_shift]
  exact fun _ hx => contDiffAt_const.mul (h.jet T hx).reg

theorem prim_pd (h : Box A C 1 f) (hx : x ∈ A) (i) :
    pd i (prim T f) x = prim T (step i f) x := by
  have hm := h.jet T hx
  rw [prim_shift, prim_shift]
  have hr := hm.reg
  pdiff
  have e := hm.pds [i] (by simp)
  rw [pds_cons, pds_nil] at e
  rw [e]
  simp only [pds_cons, pds_nil, shift_pd i _ (h.reg _ hx)]

theorem prim_pds (hA : IsOpen A) (h : Box A C k f) (w) (hl : w.length ≤ k)
    (hx : x ∈ A) : pds w (prim T f) x = prim T (steps w f) x := by
  induction w generalizing x with
  | nil => simp [steps]
  | cons i w ih =>
    rw [List.length_cons] at hl
    exact (pd_congr i ((hA.eventually_mem hx).mono fun _ => ih (by enat_omega))).trans
      ((h.steps' _ (by enat_omega)).prim_pd hx i)

theorem int (h : Box A C k f) (hx : x ∈ A) : Integrable (fun s => f (s, x)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact continuous_iff_continuousAt.mpr fun s =>
      (h.reg (s, x) hx).continuousAt.comp (f := fun s => (s, x)) (by fun_prop)
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (fun s hs => abs_le.mp (h.time (s, x) (subset_closure hs)))

theorem deriv (h : Box A C 1 f) (hx : x ∈ A) (s : ℝ) :
    HasDerivAt (fun s => f (s, x)) (pd Ix.s f (s, x)) s := by
  have h1 := CAt.diff1 (h.reg (s, x) hx)
  exact h1.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem ftc (h : Box A C 1 f) (hx : x ∈ A) :
    prim T (pd Ix.s f) x = f (start x) := by
  have hi := (h.pd' (l := 0) (by decide) Ix.s).int hx
  unfold prim sign half start
  cases T <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [integral_Iic_of_hasDerivAt_of_tendsto' (m := 0) (fun s _ => h.deriv hx s) hi.integrableOn]
    · ring
    refine tendsto_const_nhds.congr' ((eventually_lt_atBot (-C)).mono fun s hs => Eq.symm ?_)
    exact not_ne_iff.mp fun hn => hs.not_ge (abs_le.mp (h.time (s, x) (subset_closure hn))).1
  · rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0)
      (fun s _ => h.deriv hx s) hi.integrableOn]
    · ring
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop C).mono fun s hs => Eq.symm ?_)
    exact not_ne_iff.mp fun hn => hs.not_ge (abs_le.mp (h.time (s, x) (subset_closure hn))).2

/-- The alternative, unshifted formula we need just twice, to find
the diagonal term. -/
theorem once (h : Box A C 1 f) (hx : x ∈ A) (i) :
    pd i (prim T f) x = prim T (pd (Ix.x i) f) x + mark i * f (start x) := by
  rw [h.prim_pd hx, ← h.ftc (T := T) hx]
  have hi j := (h.pd' (l := 0) (by decide) j).int hx
  unfold prim step
  rw [integral_add (hi _).integrableOn ((hi _).const_mul _).integrableOn, integral_const_mul]
  ring

theorem twice (hA : IsOpen A) (h : Box A C 2 f) (hx : x ∈ A) (i j) :
    pd i (pd j (prim T f)) x =
      prim T (pd (Ix.x i) (pd (Ix.x j) f)) x +
      mark i * pd (Ix.x j) f (start x) +
      mark j * pd (Ix.x i) f (start x) +
      mark i * mark j * pd Ix.s f (start x) := by
  have hd : Box A C 1 (pd (Ix.x j) f) := h.pd' (by decide) _
  have hr := hd.prim_reg T x hx
  -- Trace derivative = shift derivative at shift zero.
  let traced (y) := f (start y)
  have ht : CAt 2 traced x := (h.reg _ hx).comp _ (by unfold start; fun_prop)
  have dt : pd i traced x = step i f (start x) := by
    simpa only [traced, start, shift, zero_add] using shift_pd i 0 ((h.lower (by decide)).reg _ hx)
  rw [pd_congr i ((hA.eventually_mem hx).mono fun _ hy =>
    (h.lower (by decide)).once (T := T) hy j)]
  change pd i (fun y => _ + mark j * traced y) x = _
  pdiff
  rw [hd.once hx, dt, step]
  ring

end Box

/-! ## Expanded operator

With coefficients as in `Pinned.Operator`. `expand` allows either
direction (`T` indicates transpose), and in the transpose case collects
coefficients of target derivatives — here just
a pointwise identity (`adjoint_eq`). -/

abbrev Seeds := IdS → Seed

section
variable (T : Bool) (L : Equation)

def low (i : Fin 4) (n m : IdS) (x : X 4) : ℂ :=
  if T then
    (if n = m then 2 * ∑ j, pd j (top L i j) x else 0) - drift L i m n x
  else drift L i n m x

def pot (n m : IdS) (x : X 4) : ℂ :=
  if T then
    (if n = m then ∑ i, ∑ j, pd i (pd j (top L i j)) x else 0) -
    (∑ i, pd i (drift L i m n) x) + mass L m n x
  else mass L n m x

structure Nice (L : Equation) (x : X 4) : Prop where
  top (i j) : CAt 2 (Operator.top L i j) x
  symm (i j) : Operator.top L i j =ᶠ[𝓝 x] Operator.top L j i
  drift (i n m) : CAt 1 (Operator.drift L i n m) x

def expand (u : Field) (x : X 4) (n : IdS) : ℂ :=
  (∑ i, ∑ j, top L i j x * pd i (pd j (part u n)) x) +
  (∑ i, ∑ m, low T L i n m x * pd i (part u m) x) +
  (∑ m, pot T L n m x * u x m)

/-- Expanded operator as in `expand`, but acting on the integrand
(spacetime variables only). -/
def run (u : Seeds) (n : IdS) (y : Base) : ℂ :=
  (∑ i, ∑ j, top L i j y.2 * pd (Ix.x i) (pd (Ix.x j) (u n)) y) +
  (∑ i, ∑ m, low T L i n m y.2 * pd (Ix.x i) (u m) y) +
  (∑ m, pot T L n m y.2 * u m y)

/-- Boundary term, to be evaluated on the diagonal. -/
def line (u : Seeds) (n : IdS) (y : Base) : ℂ :=
  pd Ix.s (u n) y + 2 * (∑ i, top L i 0 y.2 * pd (Ix.x i) (u n) y) +
  (∑ m, low T L 0 n m y.2 * u m y)

def response (u : Seeds) : Field := fun x n => prim T (u n) x

end

variable {L : Equation} {u : Field} (n : IdS)

theorem top_zero : top L 0 0 x = 1 := by simp [top, WP.ell, X.cons]

theorem top_mix (i) : top L 0 i x = top L i 0 x := by
  cases i using Fin.cases <;> simp [top, WP.ell, X.cons]

theorem pair_rule (i j : Fin 4) {a b : X 4 → ℂ} (ha : CAt 2 a x) (hb : CAt 2 b x) :
    pds [i, j] (fun y => a y * b y) x =
      a x * pd i (pd j b) x + pd i (pd j a) x * b x +
      pd i a x * pd j b x + pd j a x * pd i b x := by
  simp only [pds_cons, pds_nil]
  pdiff
  ring

-- Exposes Kronecker deltas for tensor algebra. Used when only m is bound;
-- match n on the left to avoid rewriting the result.

theorem delta (n m : IdS) {R : Type*} [Semiring R] (a : R) :
    (if n = m then a else 0) = a * (if m = n then 1 else 0) := by
  simp [eq_comm]

theorem adjoint_eq (h : Nice L x) (hu : CAt 2 u x) :
    adjoint L u x n = expand true L u x n := by
  have hb (m) : CAt 2 (part u m) x := by unfold part; est
  have hd (i m) : pd i (fun y => drift L i m n y * part u m y) x =
      pd i (drift L i m n) x * u x m + drift L i m n x * pd i (part u m) x :=
    pd_mul i ((h.drift i m n).diff le_rfl) ((hb m).diff (by decide))
  rw [adjoint_apply]
  simp only [hd, pair_rule _ _ (h.top _ _) (hb _), expand, low, pot, ↓reduceIte]
  simp only [delta n, part]
  have hs (i j k) : pd k (top L i j) x = pd k (top L j i) x :=
    pd_congr _ (h.symm _ _)
  tens_ring [hs]

variable {F : Seeds}

structure PartInt (T : Bool) (x : X 4) (g : ℝ → ℂ) (z : ℂ) : Prop where
  int : IntegrableOn g (half T (x 0))
  eq : sign T * ∫ s in half T (x 0), g s = z

theorem PartInt.mul {g z} (a : ℂ) (h : PartInt T x g z) :
    PartInt T x (fun s => a * g s) (a * z) :=
  ⟨h.int.const_mul _, by rw [integral_const_mul, ← h.eq]; ring⟩

theorem PartInt.add {g z g' z'} (h : PartInt T x g z) (h' : PartInt T x g' z') :
    PartInt T x (fun s => g s + g' s) (z+z') :=
  ⟨h.int.add h'.int, by rw [integral_add h.int h'.int, mul_add, h.eq, h'.eq]⟩

theorem PartInt.sum {ι : Type} [Fintype ι] {g : ι → ℝ → ℂ} {z : ι → ℂ}
    (h : ∀ i, PartInt T x (g i) (z i)) :
    PartInt T x (fun s => ∑ i, g i s) (∑ i, z i) := by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ PartInt.add ⟨integrable_zero .., by simp⟩ fun i _ => h i

theorem Box.partInt (h : Box A C k f) (hx : x ∈ A) (T) :
    PartInt T x (fun s => f (s, x)) (prim T f x) :=
  ⟨(h.int hx).integrableOn, rfl⟩

theorem prim_run (h : ∀ m, Box A C 2 (F m)) (hx : x ∈ A) :
    prim T (run T L F n) x =
      (∑ i, ∑ j, top L i j x * prim T (pd (Ix.x i) (pd (Ix.x j) (F n))) x) +
      (∑ i, ∑ m, low T L i n m x * prim T (pd (Ix.x i) (F m)) x) +
      ∑ m, pot T L n m x * prim T (F m) x := by
  have hd m := (h m).pd' (l := 1) (by decide)
  simp only [prim, run]
  apply PartInt.eq
  apply PartInt.add
  · apply PartInt.add
    · exact PartInt.sum fun i => PartInt.sum fun j => PartInt.mul _
        (((hd n _).pd' (l := 0) (by decide) _).partInt hx T)
    · exact PartInt.sum fun i => PartInt.sum fun m => PartInt.mul _ ((hd m _).partInt hx T)
  · exact PartInt.sum fun m => PartInt.mul _ ((h m).partInt hx T)

theorem response_eq (hA : IsOpen A) (h : ∀ m, Box A C 2 (F m)) (hx : x ∈ A) :
    expand T L (response T F) x n = prim T (run T L F n) x + line T L F n (start x) := by
  have h1 m := (h m).lower (l := 1) (by decide)
  rw [prim_run n h hx]
  unfold expand part response line
  simp only [Box.twice hA (h _) hx, Box.once (h1 _) hx, mark, start]
  tens_ring [top_zero (L := L) (x := x), top_mix (L := L) (x := x)]

theorem response_reg (h : ∀ m, Box A C k (F m)) :
    COn k (response T F) A :=
  fun x hx => contDiffAt_pi.mpr fun m => (h m).prim_reg T x hx

theorem supp_response (h : ∀ m, Box A C k (F m)) (hx : x ∈ tsupport (response T F)) :
    ∃ m s, (s, x) ∈ tsupport (F m) ∧ order T s (x 0) := by
  by_contra hc
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hx
  have hm m : prim T (F m) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hh => hc ⟨m, (h m).support hh⟩
  exact (eventually_all.mpr hm).mono fun _ hh => funext hh

theorem off_support (y) (hy : y ∉ ⋃ m, tsupport (F m)) :
    line T L F n y = 0 ∧ run T L F n y = 0 := by
  have he (m) : F m =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun hs => hy (mem_iUnion.mpr ⟨m, hs⟩)
  have e m : F m y = 0 := (he m).self_of_nhds
  have e' i m : pd i (F m) y = 0 := (pds_congr [i] (he m)).trans (pds_zero _)
  have e'' i j m : pd i (pd j (F m)) y = 0 := (pds_congr [i, j] (he m)).trans (pds_zero _)
  simp [line, run, e, e', e'']

theorem supp_both : tsupport (line T L F n) ∪ tsupport (run T L F n) ⊆
    ⋃ m, tsupport (F m) := by
  have hc : IsClosed (⋃ m, tsupport (F m)) := isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  exact union_subset
    (closure_minimal (fun y hn => by_contra fun hy => hn (off_support n y hy).1) hc)
    (closure_minimal (fun y hn => by_contra fun hy => hn (off_support n y hy).2) hc)

theorem supp_run {y} (h : y ∈ tsupport (run T L F n)) : ∃ m, y ∈ tsupport (F m) :=
  mem_iUnion.mp (supp_both n (.inr h))

theorem supp_line {y} (h : y ∈ tsupport (line T L F n)) : ∃ m, y ∈ tsupport (F m) :=
  mem_iUnion.mp (supp_both n (.inl h))

/-- Direct or transpose operator on the integral. Away from the
support we need no assumptions on the coefficients. -/
theorem settles (hA : IsOpen A) (h : ∀ m, Box A C 2 (F m)) (hx : x ∈ A)
    (hn : ∀ m s, (s, x) ∈ tsupport (F m) → Nice L x) :
    direction T L (response T F) x n =
      prim T (run T L F n) x + line T L F n (start x) := by
  by_cases hi : Nice L x
  · rw [← response_eq n hA h hx]
    have hr := response_reg (T := T) h x hx
    cases T
    · exact forward_apply hr n
    · exact adjoint_eq _ hi hr
  · have off s : (s, x) ∉ ⋃ m, tsupport (F m) := by
      rw [mem_iUnion]
      exact fun ⟨m, hs⟩ => hi (hn m s hs)
    have z : response T F =ᶠ[𝓝 x] 0 := by
      rw [← notMem_tsupport_iff_eventuallyEq]
      intro hs
      obtain ⟨m, s, hs, -⟩ := supp_response h hs
      exact hi (hn m s hs)
    have ed : direction T L (response T F) x = 0 := by
      cases T
      · exact forward_local z
      · exact adjoint_local z
    have hz s := off_support (T := T) (L := L) n _ (off s)
    simp [ed, prim, start, fun s => (hz s).1, fun s => (hz s).2]

/-! ## Restriction and Fubini -/

/-- Test restriction away from the diagonal in the kernel's support.
Thus no discontinuity from the half-line indicator in `joint`. -/
structure Clip (A : Set (X 4)) (γ : ℝ → X 4) (b : ℝ → ℂ) (f : Seed) : Prop where
  weight : Continuous b
  compact : HasCompactSupport b
  curve : ∀ t ∈ tsupport b, ContinuousAt γ t
  area : MapsTo γ (tsupport b) A
  diag : ∀ t ∈ tsupport b, start (γ t) ∉ tsupport f

def joint (T : Bool) (γ : ℝ → X 4) (b : ℝ → ℂ) (f : Seed) (z : ℝ × ℝ) :=
  b z.1 * (half T (γ z.1 0)).indicator (fun s => f (s, γ z.1)) z.2

variable {γ : ℝ → X 4} {b : ℝ → ℂ}

namespace Clip

theorem weight_point {z} (hz : z ∈ tsupport (joint T γ b f)) :
    z.1 ∈ tsupport b :=
  map_mem_closure continuous_fst hz (fun _ hn => left_ne_zero_of_mul hn)

theorem path (h : Clip A γ b f) {z} (hz : z ∈ tsupport (joint T γ b f)) :
    ContinuousAt (fun z : ℝ × ℝ => (z.2, γ z.1)) z :=
  continuousAt_snd.prodMk ((h.curve _ (weight_point hz)).comp continuousAt_fst)

theorem point (h : Clip A γ b f) {z} (hz : z ∈ tsupport (joint T γ b f)) :
    (z.2, γ z.1) ∈ tsupport f ∩ gate T := by
  apply ((isClosed_tsupport _).inter gate_closed).closure_subset
  refine (h.path hz).continuousWithinAt.mem_closure hz ?_
  intro y hy
  have hn := right_ne_zero_of_mul hy
  obtain ⟨hi, hf⟩ := indicator_apply_ne_zero.mp hn
  exact ⟨subset_closure hf, mem_half.mp hi⟩

theorem near (h : Clip A γ b f) {z} (hz : z ∈ tsupport (joint T γ b f)) :
    joint T γ b f =ᶠ[𝓝 z] fun y => b y.1 * f (y.2, γ y.1) := by
  have hn : z.2 ≠ γ z.1 0 := fun e => h.diag _ (weight_point hz)
    (by unfold start; rw [← e]; exact (h.point hz).1)
  have hc : ContinuousAt (fun y : ℝ × ℝ => γ y.1 0) z :=
    (continuous_apply _).continuousAt.comp (h.path hz).snd
  have ho : ∀ᶠ y in 𝓝 z, y.2 ∈ half T (γ y.1 0) := by
    have hm := (h.point hz).2
    cases T
    · exact (continuousAt_snd.eventually_lt hc (lt_of_le_of_ne hm hn)).mono fun _ h => h.le
    · exact (hc.eventually_lt continuousAt_snd (lt_of_le_of_ne hm hn.symm)).mono fun _ h => h.le
  exact ho.mono fun y hy => by rw [joint, indicator_of_mem hy]

theorem int (h : Clip A γ b f) (hf : Box A C k f) :
    Integrable (joint T γ b f) (volume.prod volume) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_of_tsupport fun z hz => ?_
    exact ((h.weight.comp continuous_fst).continuousAt.mul
      ((hf.reg _ (h.area (weight_point hz))).continuousAt.comp (h.path hz))).congr (h.near hz).symm
  · exact (h.compact.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
      (fun z hz => ⟨weight_point hz, abs_le.mp (hf.time _ (h.point hz).1)⟩)

theorem inner (t : ℝ) :
    sign T * (∫ s, joint T γ b f (t, s)) = b t * prim T f (γ t) := by
  have hm : MeasurableSet (half T (γ t 0)) := by cases T <;> simp [half]
  simp only [joint, integral_const_mul, integral_indicator hm, prim]
  ring

theorem int_left (h : Clip A γ b f) (hf : Box A C k f) :
    Integrable (fun t => b t * prim T f (γ t)) := by
  simp_rw [← inner]
  exact (h.int hf).integral_prod_left.const_mul _

theorem exchange (h : Clip A γ b f) (hf : Box A C k f) :
    (∫ t, b t * prim T f (γ t)) =
      sign T * ∫ s in Icc (-C) C, ∫ t, joint T γ b f (t, s) := by
  simp_rw [← inner]
  rw [integral_const_mul, integral_integral_swap (f := fun t s => joint T γ b f (t, s)) (h.int hf)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro s hs
  have : ∀ t, joint T γ b f (t, s) = 0 :=
    fun t => not_ne_iff.mp fun hn => hs (abs_le.mp (hf.time _ (h.point (subset_closure hn)).1))
  simp [this]

theorem slice (h : Clip A γ b f) {s t}
    (ht : t ∈ tsupport (fun t => joint T γ b f (t, s))) :
    t ∈ tsupport b ∧ (s, γ t) ∈ tsupport f ∧
      (fun t => joint T γ b f (t, s)) =ᶠ[𝓝 t] fun t => b t * f (s, γ t) := by
  have hc : Continuous (fun t : ℝ => (t, s)) := by fun_prop
  have hz : (t, s) ∈ tsupport (joint T γ b f) := tsupport_comp_subset_preimage _ hc ht
  exact ⟨weight_point hz, (h.point hz).1, hc.continuousAt.eventually (h.near hz)⟩

end Clip

end

/-! ## Hyper-bounds -/

section

variable {G : Gauge} {A : Set (X 4)} {C : ℝ} {r : ℋ ℝ} {K : Scale}
  {f : ℋ Seed} {x : ℋ (X 4)} {T : Bool}

theorem dom_int (g : ℋ (ℝ → ℂ)) (h : ∀ s : ℋ ℝ, G.Dom (g s) r)
    {z : ℋ ℂ} (hz : Ev (z = sign T * ∫ s in Icc (-C) C, g s)) : G.Dom z r := by
  have hi : G.Dom (∫ s in Icc (-C) C, g s) r :=
    (Gauge.Dom.setIntegral (f := g) (Ev.all isCompact_Icc.measure_lt_top)
      (fun s _ => h s)).trans (Gauge.Dom.refl.const_mul _)
  simpa only [one_mul] using ((Gauge.Dom.const (sign T)).mul hi).congr (hz.mono Eq.symm)

/-- All finite orders eventually, with fixed support bound. -/
def Tray (A : Set (X 4)) (C : ℝ) (f : ℋ Seed) : Prop :=
  ∀ k : ℕ, Ev (Box A C k f)

namespace Tray

theorem steps' (h : Tray A C f) (w) : Tray A C (steps w f) := by
  intro k
  evt [h (k+w.length)] with hk
  exact hk.steps' w (by simp)

theorem smooth (h : Tray A C f) (hx : Ev (x ∈ A)) (T) : UCAt ⊤ (prim T f) x := by
  intro n _
  evt [hx, h n] with hx h
  exact h.prim_reg _ _ hx

theorem jet (hA : IsOpen A) (h : Tray A C f) (hx : Ev (x ∈ A)) (T w) :
    Ev (pds w (prim T f) x = prim T (steps w f) x) := by
  evt [hx, h w.length] with hx h
  exact h.prim_pds hA w le_rfl hx

theorem bound (h : Tray A C f) (hcost : ∀ s : ℋ ℝ, G.Dom (f (s, x)) r) (T) :
    G.Dom (prim T f x) r := by
  refine dom_int (C := C) (T := T) ((half T (x 0)).indicator (fun s => f (s, x))) ?_ ?_
  · intro s
    refine (hcost s).mono_left ?_
    evt []
    simp only [indicator]
    split
    · exact le_rfl
    · simp
  · evt [h 0] with h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_indicator]
    · rfl
    · cases T <;> simp [half]
    · intro s hs
      simp [not_ne_iff.mp (show ¬ f (s, x) ≠ 0 from
        fun hn => hs (abs_le.mp (h.time _ (subset_closure hn)))), indicator]

theorem cost (hA : IsOpen A) (h : Tray A C f) (hx : Ev (x ∈ A)) (T w)
    (hw : ∀ s : ℋ ℝ, G.Dom (steps w f (s, x)) r) :
    G.Dom (pds w (prim T f) x) r := by
  refine ((h.steps' w).bound hw T).mono_left ?_
  evt [h.jet hA hx T w] with e
  rw [e]

end Tray

/-! ## Launch voucher -/

/-- Relative support. -/
def Hot (R : Ride) (A : Set (X 4)) (f : ℋ Seed) :=
  Ev (∀ y ∈ tsupport f, y.2 ∈ A → y ∈ R.live)

def weight (r : Burst) [Cur] (q : ℝ) (bias : ℝ → ℂ) (t : ℝ) : ℂ :=
  bias t * expi (-(q*t)/r.b)

/-- Kernel criterion to pay for a launch. Requirements:
* cut off to live support, with regularity there;
* shifted derivatives polynomial;
* after applying the equation, shifted derivatives negligible;
* diagonal contribution to the equation = desired burst, up to tiny;
* for each launch time, shifted derivatives have negligible integrals
  against slide tests (with the half-line mask).
-/
structure Voucher (R : Ride) (K : Scale) (A : Set (X 4)) (calm : ℋ (Set Base)) (L : ℋ Equation)
    (r : Burst) (T : Bool) (k : ℕ∞) (F : ℋ Seeds) : Prop where
  geom : ∃ a m, R.Geometry K a r m A
  nice : Ev (∀ y ∈ R.core, Nice L y.2)
  cut (n) : Ev (Function.support (F n) ⊆ R.live)
  smooth (n) (y : ℋ Base) : Ev (y ∈ R.core) → UCAt ⊤ (F n) y
  smooth_run (n) (y : ℋ Base) : Ev (y ∈ R.core) → UCAt ⊤ (run T L F n) y
  size (w) : w.length ≤ k → ∃ a : ℝ, ∀ n (y : ℋ Base), Ev (y ∈ R.core) →
    K.g.Dom (steps w (F n) y) (K.val ^ a)
  fee (w) : w.length ≤ k → ∀ n (y : ℋ Base), Ev (y ∈ R.core) →
    K.Negl (steps w (run T L F n) y)
  face (n) (x : ℋ (X 4)) : Ev (start x ∈ R.core) → ∀ a : ℝ,
    K.g.Sym k (fun v => line T L F n (start v) - r.force v n) x 1 (K.val ^ a)
  quiet (w) : w.length ≤ k → ∀ n (γ : ℋ (ℝ → X 4)) (q : ℋ ℝ) (bias : ℋ (ℝ → ℂ)),
    R.Slide K A calm γ q bias → ∀ s : ℋ ℝ,
    K.Negl (∫ t, joint T γ (weight r q bias) (steps w (F n)) (t, s))

variable {R : Ride}

theorem Hot.subset (h : Hot R A f) {g : ℋ Seed} (hg : Ev (tsupport g ⊆ tsupport f)) :
    Hot R A g := by
  evt [h, hg]
  exact fun y hy => h _ (hg hy)

theorem Hot.steps' (h : Hot R A f) (w) : Hot R A (steps w f) :=
  h.subset (Ev.all (fun hx => supp_steps w hx))

theorem hot {a m} (r : Burst) (hg : R.Geometry K a r m A)
    (h : Ev (Function.support f ⊆ R.live)) : Hot R A f := by
  evt [h, hg.safe, hg.dark] with h s d
  intro y hy ha
  exact ⟨s y (closure_mono h hy) ha,
    closure_minimal (fun _ hx => (h hx).2) d.isClosed_compl hy⟩

theorem Hot.out {y : ℋ Base} (h : Hot R A f) (hy : Ev (y.2 ∈ A))
    (hz : ¬ Ev (y ∈ R.core)) : Ev (f =ᶠ[𝓝 y] 0) := by
  evt [h, hy, Ev.not_iff.mpr hz] with h hy hz
  exact notMem_tsupport_iff_eventuallyEq.mp fun hn => hz (h _ hn hy).1

theorem Hot.tray (h : Hot R A f)
    (hb : Ev (∀ y ∈ tsupport f, ‖y‖ ≤ C))
    (hf : ∀ y : ℋ Base, Ev (y ∈ R.core) → UCAt ⊤ f y) : Tray A C f := by
  intro k
  have hr : Ev (COn k f (Prod.snd ⁻¹' A)) := by
    refine Ev.forall_imp.mpr (fun y hy => ?_)
    by_cases hz : Ev (y ∈ R.core)
    · exact hf y hz k le_top
    evt [h.out hy hz] with e
    exact contDiffAt_const.congr_of_eventuallyEq e
  evt [hb, hr]
  exact ⟨hr, hb⟩

theorem Hot.cost {y : ℋ Base} (h : Hot R A f) (hy : Ev (y.2 ∈ A))
    (hf : Ev (y ∈ R.core) → G.Dom (f y) r) : G.Dom (f y) r := by
  by_cases hz : Ev (y ∈ R.core)
  · exact hf hz
  exact Gauge.Dom.zero.congr ((h.out hy hz).mono fun e => e.self_of_nhds.symm)

variable {b : Burst} {L : ℋ Equation} {k : ℕ∞} {F : ℋ Seeds} {calm : ℋ (Set Base)}
  {γ : ℋ (ℝ → X 4)} {q : ℋ ℝ} {bias : ℋ (ℝ → ℂ)}

theorem weight_subset (r : Burst) [Cur] (q : ℝ) (bias : ℝ → ℂ) :
    tsupport (weight r q bias) ⊆ tsupport bias :=
  tsupport_mul_subset_left

theorem Hot.clip (h : Hot R A f) (hs : R.Slide K A calm γ q bias) (b : Burst) :
    Ev (Clip A γ (weight b q bias) f) := by
  obtain ⟨_, hb⟩ := hs.span
  have hc : Ev (∀ t ∈ tsupport bias, ContinuousAt γ t) :=
    Ev.forall_imp.mpr fun t ht => (hs.curve t ht).1.continuous
  evt [h, hb, hc, hs.area, hs.diag, hs.bias_continuous] with h hb hc ha hd hw
  have e := weight_subset b q bias
  exact {
    weight := hw.mul (by unfold expi; fun_prop)
    compact := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (e.trans hb)
    curve := fun _ ht => hc _ (e ht)
    area := fun _ ht => ha (e ht)
    diag := fun _ ht hy => hd _ (e ht) (h _ hy (ha (e ht)))
  }

namespace Voucher

variable (h : Voucher R K A calm L b T k F)
include h

theorem source (n) : Hot R A (F n) := by
  obtain ⟨_, _, hg⟩ := h.geom
  exact hot b hg (h.cut n)

theorem allhot : Ev (∀ n y, y ∈ tsupport (F n) → y.2 ∈ A → y ∈ R.live) :=
  Ev.forall_finite.mpr h.source

theorem run_hot (n) : Hot R A (run T L F n) := by
  evt [h.allhot] with e
  intro y hy
  obtain ⟨m, hm⟩ := supp_run n hy
  exact e m y hm

theorem trays : ∃ C : ℝ, (∀ n, Tray A C (F n)) ∧ (∀ n, Tray A C (run T L F n)) := by
  obtain ⟨_, _, hg⟩ := h.geom
  obtain ⟨C, hc⟩ := hg.bounded
  have hb : Ev (∀ n y, y ∈ tsupport (F n) → ‖y‖ ≤ C) := by
    have hcut := Ev.forall_finite.mpr h.cut
    evt [hc, hcut]
    intro n y hy
    exact closure_minimal (fun _ hx => hc _ (hcut n hx).1)
      (isClosed_le continuous_norm continuous_const) hy
  refine ⟨C, fun n => (h.source n).tray (hb.mono fun e => e n) (h.smooth n),
    fun n => (h.run_hot n).tray ?_ (h.smooth_run n)⟩
  evt [hb]
  intro y hy
  obtain ⟨m, hm⟩ := supp_run n hy
  exact hb m y hm

theorem boxes (d : ℕ) : ∃ C : ℝ, Ev (∀ n, Box A C d (F n)) := by
  obtain ⟨C, hc, _⟩ := h.trays
  exact ⟨C, Ev.forall_finite.mpr (fun n => hc n d)⟩

theorem area_open : IsOpen A := by
  obtain ⟨_, _, hg⟩ := h.geom
  exact hg.area_open

theorem face_all (n) (hx : Ev (x ∈ A)) (a : ℝ) :
    K.g.Sym k (fun v => line T L F n (start v) - b.force v n) x 1 (K.val ^ a) := by
  by_cases hc : Ev (start x ∈ R.core)
  · exact h.face n x hc a
  obtain ⟨_, _, hg⟩ := h.geom
  apply Gauge.Sym.zero.congr
  evt [h.allhot, hg.fit, hx, Ev.not_iff.mpr hc] with hot fit hx hc
  have ho : start x ∉ tsupport (line T L F n) := by
    intro hn
    obtain ⟨m, hm⟩ := supp_line n hn
    exact hc (hot m _ hm hx).1
  have hz : x ∉ tsupport b.a := fun hm => hc (fit hm).1
  have hs : ContinuousAt start x := by unfold start; fun_prop
  filter_upwards [hs.eventually (notMem_tsupport_iff_eventuallyEq.mp ho),
    notMem_tsupport_iff_eventuallyEq.mp hz] with v hv hv'
  simp [hv, Burst.force, hv']

theorem run_tiny (n) (hx : Ev (x ∈ A)) (a : ℝ) :
    K.g.Sym k (prim T (run T L F n)) x 1 (K.val ^ a) := by
  obtain ⟨_, _, hr⟩ := h.trays
  refine Gauge.Sym.of_one_cost (((hr n).smooth hx T).lower le_top) (fun w hw _ => ?_)
  exact (hr n).cost h.area_open hx T w fun _ =>
    ((h.run_hot n).steps' w).cost hx fun hy => (h.fee w hw n _ hy a).dom

theorem residual (hx : Ev (x ∈ A)) (a : ℝ) :
    K.g.Sym k (direction T L (response T F) - b.force) x 1 (K.val ^ a) := by
  refine Gauge.Sym.pi fun n =>
    ((h.run_tiny n hx a).add (h.face_all n hx a)).congr ?_
  obtain ⟨_, hf⟩ := h.boxes 2
  evt [hx, h.nice, h.allhot, hf] with hx hn hot hf
  filter_upwards [h.area_open.eventually_mem hx] with y hy
  simp only [Pi.sub_apply]
  rw [settles n h.area_open hf hy, add_sub_assoc]
  exact fun m s hs => hn (s, y) (hot m _ hs hy).1

theorem jet (w) : Ev (∀ x ∈ A, ∀ n,
    pds w (response T F) x n = prim T (steps w (F n)) x) := by
  obtain ⟨_, hf⟩ := h.boxes w.length
  evt [hf]
  intro x hx n
  rw [← pds_apply w (response_reg hf x hx)]
  exact (hf n).prim_pds h.area_open w le_rfl hx

theorem volume_cost (w) (hw : w.length ≤ k) (hx : Ev (x ∈ A)) :
    K.Modt (pds w (response T F) x) := by
  obtain ⟨_, hf, _⟩ := h.trays
  obtain ⟨a, ha⟩ := h.size w hw
  refine ⟨a, Scale.Bd.of_dom (Gauge.Dom.pi fun n =>
    (((hf n).steps' w).bound (fun _ => ((h.source n).steps' w).cost hx (ha n _)) T).congr ?_)⟩
  evt [hx, h.jet w] with hx e
  exact (e _ hx n).symm

theorem sound (w) (hw : w.length ≤ k) (hs : R.Slide K A calm γ q bias) :
    K.Negl (∫ t, weight b q bias t • pds w (response T F) (γ t)) := by
  obtain ⟨C, hf, _⟩ := h.trays
  intro a
  refine Scale.Bd.of_dom (Gauge.Dom.pi fun n =>
    dom_int (T := T) (C := C) (fun s => ∫ t, joint T γ (weight b q bias) (steps w (F n)) (t, s))
      (fun s => (h.quiet w hw n γ q bias hs s a).dom) ?_)
  have hf' : Ev (∀ m, Box A C 0 (steps w (F m))) :=
    Ev.forall_finite.mpr (fun m => (hf m).steps' w 0)
  have hc : Ev (∀ m, Clip A γ (weight b q bias) (steps w (F m))) :=
    Ev.forall_finite.mpr (fun m => ((h.source m).steps' w).clip hs b)
  evt [hf', hc, h.jet w] with hf' hc hj
  have e : (fun t => weight b q bias t • pds w (response T F) (γ t)) =
      fun t m => weight b q bias t * prim T (steps w (F m)) (γ t) := by
    funext t m
    by_cases ht : weight b q bias t = 0
    · simp [ht]
    simp [hj _ ((hc m).area (subset_closure ht))]
  rw [e, eval_integral]
  · exact (hc n).exchange (hf' n)
  · exact fun m => (hc m).int_left (hf' m)

/-- The voucher gives the single-branch launch. -/
theorem sends : R.Sends K A calm L b T k (response T F) where
  support := by
    obtain ⟨_, hf⟩ := h.boxes 0
    evt [hf, h.allhot] with hf hot
    intro x hx hs
    obtain ⟨m, s, hm, ho⟩ := supp_response hf hs
    exact ⟨s, hot m _ hm hx, ho⟩
  smooth x hx d _ := by
    obtain ⟨_, hf⟩ := h.boxes d
    evt [hx, hf]
    exact response_reg hf _ hx
  size w hw _ hx := h.volume_cost w hw hx
  residual _ hx := h.residual hx
  quiet w hw _ _ _ hs := h.sound w hw hs

end Voucher

end

/-! ## A nonstationarity lemma -/

section
open scoped VDom

/-- Beat a phase `r/b` against a tone of frequency `τ/b`. -/
def melody (b : ℝ) (r : ℝ → ℝ) (τ : ℝ) := fun t => (r t - τ*t)*b⁻¹

variable {K : Scale} {b τ : ℋ ℝ} {r : ℋ (ℝ → ℝ)}

theorem beat_gap (hb : Ev (0 < b)) (hw : ¬ K.Lo 0 b)
    {t : ℋ ℝ} (hf : K.g.Sym ⊤ r t 1 1) (hg : K.Lo 0 (pd () r t - τ)) :
    let φ : ℋ (ℝ → ℝ) := melody b r τ
    UCAt ⊤ φ t ∧ K.g.Sym ⊤ (SP.grd φ) t 1 ‖SP.grd φ t‖ ∧ ¬ K.g.Dom (SP.grd φ t) 1 := by
  intro φ
  have e : Ev ((fun t => SP.grd φ t ()) =ᶠ[𝓝 t] fun t => (pd () r t - τ)*b⁻¹) := by
    evt [hf.uc 1 le_top] with hc
    filter_upwards [hc.eventually (by decide)] with y hy
    change CAt 1 r y at hy
    change pd () (fun t => (r t - τ*t)*b⁻¹) y = _
    pdiff
    simp
  have ej : Ev (SP.grd φ t () = (pd () r t - τ)*b⁻¹) :=
    e.mono fun hy => hy.self_of_nhds
  refine ⟨?_, Gauge.Sym.pi ?_, ?_⟩
  · intro d _
    evt [hf.uc d le_top] with hc
    change CAt _ (fun t => (r t - τ*t)*b⁻¹) t
    est
  · rintro ⟨⟩
    refine Gauge.Sym.congr ?_ e
    have hx : K.g.Sym ⊤ (pd () r) t 1 1 := by simpa using hf.pd () (l := ⊤) le_top
    have hτ : K.g.Dom τ ‖pd () r t - τ‖ := by vdom [hg, hx.val]
    have hd : K.g.Dom (1 : ℋ ℝ) ‖pd () r t - τ‖ := by vdom [hg]
    refine (((hx.mono hd).sub (Gauge.Sym.const hτ)).mul
      (Gauge.Sym.const (Gauge.Dom.refl (a := b⁻¹)))).mono ?_
    vdom [ej]
  · have ee : Ev (pd () r t - τ = SP.grd φ t () * b) := by
      evt [ej, hb]
      rw [ej, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
    vdom [ee, hg, hw]

/-- Integral negligible if, after removing a beating exponential, we
have a polynomial-size symbol; `r` pays unit (subpower), `b` power small,
`τ` unrestricted except for a gap from resonance. -/
theorem beat (hb : Ev (0 < b)) (hw : ¬ K.Lo 0 b)
    {F : ℋ (ℝ → ℂ)} {A : ℋ ℝ} {C : ℝ} (hA : K.Modt A)
    (hc : Ev (tsupport F ⊆ Icc (-C) C))
    (loc : ∀ t : ℋ ℝ, Ev (t ∈ tsupport F) →
      K.g.Sym ⊤ r t 1 1 ∧ K.Lo 0 (pd () r t - τ) ∧
      K.g.Sym ⊤ (fun t => expi (-melody b r τ t) * F t) t 1 A) :
    K.Negl (∫ t, F t) := by
  let φ : ℋ (ℝ → ℝ) := melody b r τ
  let amp : ℋ (ℝ → ℂ) := fun t => expi (-φ t) * F t
  have e : Ev (SP.osc φ amp = ∫ t, F t) := by
    evt []
    simp [SP.osc, SP.cis, amp, expi, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  have good (t : ℋ ℝ) (ht : Ev (t ∈ tsupport amp)) :=
    loc t (ht.mono fun h => tsupport_mul_subset_right h)
  have gap (t : ℋ ℝ) ht := beat_gap (r := r) (t := t) hb hw (good t ht).1 (good t ht).2.1
  have hsub : Ev (tsupport amp ⊆ Icc (-C) C) :=
    hc.mono fun h => tsupport_mul_subset_right.trans h
  refine Scale.Negl.congr ?_ e
  refine SP.negl_osc_iso (φ := φ) (a := amp) (B := 1) (A := A) (Ev.all one_pos) ?_ ?_ hA
    (fun t ht => (good t ht).2.2)
    (fun t ht => ⟨(gap t ht).1, (gap t ht).2.1⟩)
    (fun t ht => (gap t ht).2.2)
  · exact hsub.mono fun h => isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h
  · refine ⟨0, Scale.Bd.zero_iff.mpr
      ((Gauge.Dom.const (volume.real (Icc (-C) C))).mono_left ?_)⟩
    evt [hsub]
    simpa only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      measureReal_mono (μ := volume) hsub isCompact_Icc.measure_lt_top.ne

end

/-! ## Modulated evaluation of germs -/

open Pinned.Germ Filter.Germ

section

variable (B : Engine)

/-- `f` given by evaluating profile `v`, with modulation `ω`. -/
def Plays (ω : ℋ Seed) (v : B.R) (f : ℋ Seed) : Prop :=
  Ev (∀ y ∈ B.core, f y = ω y * B.eval v y)

def freq : B.R := c ((B.r.b : ℂ)⁻¹)

def carrier (p : B.R) [Cur] : Seed :=
  fun y => Complex.exp (Complex.I * (B.r.b : ℂ)⁻¹ * B.eval p y)

def baseD : Ix → B.R → B.R
  | .inl _ => ds
  | .inr i => B.D i

/-- Profile derivative with carrier on. -/
def key (p : B.R) (i : Ix) (v : B.R) : B.R :=
  baseD B i v + ι * freq B * baseD B i p * v

def hop (p : B.R) (i : Fin 4) (v : B.R) : B.R :=
  key B p (Ix.x i) v + c (mark i) * key B p Ix.s v

/-- Actual integrand. -/
def seed (p : B.R) (z : B.Vec) [Cur] : Seeds :=
  fun n => B.core.indicator (fun y => carrier B p y * B.eval (B.b * z n) y)

/-- Profile for the wave operator output. -/
def leak (p : B.R) (z : B.Vec) : B.Vec :=
  fun n => B.W p z n - freq B * B.eik p * z n

variable {B}
variable {ω f g : ℋ Seed} {v w p : B.R} {z : B.Vec} {y : ℋ Base}
variable {L : ℋ Equation} {k : ℕ∞} {A : Set (X 4)} (h : B.Floor L k A)

namespace Plays

theorem near (a : Plays B ω v f) (hy : Ev (y ∈ B.core)) :
    Ev (f =ᶠ[𝓝 y] (fun y => ω y * B.eval v y)) := by
  evt [a, hy, B.valid.core] with a hy o
  exact (o.eventually_mem hy).mono a

theorem of_eq (a : Ev (∀ y ∈ B.core, B.eval v y = f y)) :
    Plays B 1 v f := by
  evt [a]
  simpa using (fun y hy => (a y hy).symm)

theorem zero : Plays B ω 0 (fun _ => 0) := by
  evt [rep_zero (P := B.page)] with e
  intro y hy
  rw [Engine.eval, e _ hy, mul_zero]

theorem const (B : Engine) (d : ℋ ℂ) :
    Plays B 1 (c d) (fun _ => d) := by
  apply of_eq
  evt [rep_c (P := B.page) d] with e
  intro y hy
  exact e _ hy

theorem add (a : Plays B ω v f) (b : Plays B ω w g) :
    Plays B ω (v+w) (fun y => f y + g y) := by
  evt [a, b, rep_add v w] with a b e
  intro y hy
  rw [a y hy, b y hy]
  unfold Engine.eval
  rw [e _ hy, mul_add]

theorem sub (a : Plays B ω v f) (b : Plays B ω w g) :
    Plays B ω (v-w) (fun y => f y - g y) := by
  evt [a, b, rep_sub v w] with a b e
  intro y hy
  rw [a y hy, b y hy]
  unfold Engine.eval
  rw [e _ hy, mul_sub]

theorem mul (a : Plays B 1 v f) (b : Plays B ω w g) :
    Plays B ω (v*w) (fun y => f y * g y) := by
  evt [a, b, rep_mul v w] with a b e
  intro y hy
  rw [a y hy, b y hy, Pi.one_apply, one_mul]
  unfold Engine.eval
  rw [e _ hy, mul_left_comm]

theorem twice (a : Plays B ω v f) : Plays B ω (2*v) (fun y => 2*f y) := by
  simpa only [two_mul] using a.add a

theorem sum {ι : Type} {v : ι → B.R} {g : ℋ (ι → Seed)} {s : Finset ι}
    (a : ∀ i, Plays B ω (v i) (g i)) :
    Plays B ω (∑ i ∈ s, v i) (fun y => ∑ i ∈ s, g i y) := by
  rw [← sum_fn₂]
  exact sum_induction₂ _ add zero fun i _ => a i

end Plays

theorem lift_shift (Φ : X 4 → ℝ) (K : ℝ) (g : Point → ℂ)
    (y : Base) (hΦ : CAt 1 Φ y.2) (hg : CAt 1 g (y, K * Φ y.2)) (i : Ix) :
    pd i (fun y => g (y, K * Φ y.2)) y =
      pd (.inl i) g (y, K * Φ y.2) +
      K * ((i.elim (fun _ => 0) (fun j => pd j Φ y.2) : ℝ) : ℂ) *
        pd (.inr ()) g (y, K * Φ y.2) := by
  pdiff
  cases i <;> simp [Fintype.sum_sum_type, apply_ite Complex.ofReal, ite_mul]

include h

theorem smooth_eval (v : B.R) (hy : Ev (y ∈ B.core)) : UCAt ⊤ (B.eval v) y := by
  intro d _
  evt [hy, h.phi y hy d le_top, v.rep_reg d] with hy hp hv
  unfold Engine.eval Engine.fast
  exact (hv _ (show _ from hy)).comp _ (by fun_prop)

theorem pd_eval (v : B.R) (i) (hy : Ev (y ∈ B.core)) :
    Ev (pd i (B.eval v) y = B.eval (baseD B i v) y) := by
  have hl : Ev (pd i (B.eval v) y =
      pd (.inl i) v.rep (B.fast y) +
      B.K.val * ((i.elim (fun _ => 0) (fun j => pd j B.Φ y.2) : ℝ) : ℂ) *
        pd (.inr ()) v.rep (B.fast y)) := by
    evt [hy, h.phi y hy 1 le_top, v.rep_reg 1] with hy hp hv
    exact lift_shift _ _ _ y hp (hv _ hy) i
  cases i with
  | inl u =>
    evt [hy, hl, rep_dif (.inl (.inl u)) v] with hy hl e
    simp only [Sum.elim_inl, Complex.ofReal_zero, mul_zero, zero_mul, add_zero] at hl
    exact hl.trans (e _ hy).symm
  | inr j =>
    unfold baseD Engine.D
    rw [B.toBook.k_eq]
    have he := (rep_dif (.inl (.inr j)) v).add
      (((rep_c (Complex.ofReal B.K.val)).mul (h.dphi j)).mul (rep_dif (.inr ()) v))
    evt [hy, hl, he]
    exact hl.trans (he _ hy).symm

theorem Plays.pd_plain (a : Plays B 1 v f) (i) : Plays B 1 (baseD B i v) (pd i f) := by
  refine Ev.forall_imp.mpr (fun y hy => ?_)
  evt [a.near hy, pd_eval h v i hy] with e he
  simp only [Pi.one_apply, one_mul] at *
  exact (pd_congr i e).trans he

theorem Plays.pd_key (a : Plays B (carrier B p) v f) (i) :
    Plays B (carrier B p) (key B p i v) (pd i f) := by
  refine Ev.forall_imp.mpr (fun y hy => ?_)
  have he := (rep_self (baseD B i v)).add
    ((((rep_c Complex.I).mul (rep_c ((B.r.b : ℂ)⁻¹))).mul (rep_self (baseD B i p))).mul
      (rep_self v))
  evt [hy, a.near hy, pd_eval h v i hy, pd_eval h p i hy, smooth_eval h v hy 1 le_top,
       smooth_eval h p hy 1 le_top, he] with hy e hv hp dv dp he
  rw [pd_congr i e]
  unfold carrier
  pdiff
  rw [hv, hp]
  unfold Engine.eval key freq
  rw [he _ hy]
  ring

theorem Plays.step_key (a : Plays B (carrier B p) v f) (i) :
    Plays B (carrier B p) (hop B p i v) (step i f) :=
  (a.pd_key h _).add ((Plays.const B _).mul (a.pd_key h _))

theorem Plays.smooth (a : Plays B 1 v f) (hy : Ev (y ∈ B.core)) : UCAt ⊤ f y := by
  intro d _
  evt [a.near hy, smooth_eval h v hy d le_top] with e dv
  simp only [Pi.one_apply, one_mul] at e
  exact dv.congr_of_eventuallyEq e

theorem Plays.smooth_key (a : Plays B (carrier B p) v f) (hy : Ev (y ∈ B.core)) : UCAt ⊤ f y := by
  intro d _
  evt [a.near hy, smooth_eval h v hy d le_top, smooth_eval h p hy d le_top] with e dv dp
  apply ContDiffAt.congr_of_eventuallyEq _ e
  unfold carrier
  fun_prop

/-! ### Landing the coefficients -/

theorem Plays.slice {g : ℋ (X 4 → ℂ)} (a : Plays B 1 v (fun y => g y.2))
    (hy : Ev (y ∈ B.core)) : UCAt ⊤ g y.2 := by
  intro d _
  evt [a.smooth h hy d le_top] with s
  exact ContDiffAt.comp (f := fun x => (y.1, x)) y.2 s (by fun_prop)

theorem Plays.diff {g : ℋ (X 4 → ℂ)} (a : Plays B 1 v (fun y => g y.2)) (i) :
    Plays B 1 (B.D i v) (fun y => pd i g y.2) := by
  refine Ev.forall_imp.mpr (fun y hy => ?_)
  evt [hy, a.pd_plain h (.inr i), a.slice h hy 1 le_top] with hy d s
  refine Eq.trans ?_ (d y hy)
  pdiff
  simp

theorem landed_top (i j) :
    Plays B 1 (B.a i j) (fun y => top L i j y.2) := Plays.of_eq (h.a i j)

theorem landed_drift (i n m) :
    Plays B 1 (B.drift i n m) (fun y => drift L i n m y.2) := Plays.of_eq (h.drift i n m)

theorem landed_low (i n m) :
    Plays B 1 (B.first i n m) (fun y => low B.transpose L i n m y.2) := by
  unfold Engine.first low
  split
  · apply Plays.sub _ (landed_drift h i m n)
    split
    · exact (Plays.sum fun j => (landed_top h i j).diff h j).twice
    · exact Plays.zero
  · exact landed_drift h i n m

theorem landed_pot (n m) :
    Plays B 1 (B.potential n m) (fun y => pot B.transpose L n m y.2) := by
  have hm (n m) : Plays B 1 (B.mass n m) (fun y => mass L n m y.2) := Plays.of_eq (h.mass n m)
  unfold Engine.potential pot
  split
  · apply Plays.add _ (hm _ _)
    apply Plays.sub _ (Plays.sum fun i => (landed_drift h i m n).diff h i)
    split
    · exact Plays.sum fun i => Plays.sum fun j => ((landed_top h i j).diff h j).diff h i
    · exact Plays.zero
  · exact hm _ _

theorem landed : Ev (∀ y ∈ B.core, Nice L y.2) := by
  refine Ev.forall_imp.mpr (fun y hy => ?_)
  have ht : Ev (∀ i j, CAt 2 (top L i j) y.2) :=
    Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j =>
      (landed_top h i j).slice h hy 2 le_top
  have hd : Ev (∀ i n m, CAt 1 (drift L i n m) y.2) :=
    Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun n => Ev.forall_finite.mpr fun m =>
      (landed_drift h i n m).slice h hy 1 le_top
  have hs : Ev (∀ i j, top L i j =ᶠ[𝓝 y.2] top L j i) := by
    refine Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr fun j => ?_
    have e := landed_top h i j
    rw [h.symm i j] at e
    evt [e.near hy, (landed_top h j i).near hy] with a b
    have hc : ContinuousAt (fun x => (y.1, x)) y.2 := by fun_prop
    exact hc.eventually (a.trans b.symm)
  evt [ht, hd, hs]
  exact ⟨ht, hs, hd⟩

omit h in
theorem sow (B : Engine) (p : B.R) (z : B.Vec) (n) :
    Plays B (carrier B p) (B.b * z n) (seed B p z n) :=
  Ev.all fun _ hy => indicator_of_mem hy _

omit h in
theorem cut (hp : B.Part p z) (n) : Ev (Function.support (seed B p z n) ⊆ B.ride.live) := by
  evt [(hp.support n).mul_left B.b] with e
  intro y hn
  have hy : y ∈ B.core := by
    by_contra hy
    exact hn (indicator_of_notMem hy _)
  refine ⟨hy, fun hd => hn ?_⟩
  rw [seed, indicator_of_mem hy, Engine.eval, e (B.fast y) hy hd, mul_zero]

/-! ### Conjugation identity -/

theorem undo : freq B * B.b = 1 := by
  rw [freq, Engine.b, ← c_mul, ← c_one]
  apply c_eq
  evt [h.burst.b] with hb
  exact inv_mul_cancel₀ (by exact_mod_cast hb.ne')

omit h in
theorem d_const (i) (r : ℋ ℂ) : baseD B i (c r) = 0 := by
  cases i <;> simp [baseD, ds, Engine.D, dx, wheel]

omit h in
theorem d_add (i) (v w : B.R) :
    baseD B i (v+w) = baseD B i v + baseD B i w := by
  cases i <;> simp [baseD, ds, Engine.D, dx, wheel]
  ring

omit h in
theorem d_mul (i) (v w : B.R) :
    baseD B i (v*w) = baseD B i v * w + v * baseD B i w := by
  cases i <;> simp [baseD, ds, Engine.D, dx, wheel, dif_mul]
  ring

omit h in
theorem d_b (i) : baseD B i B.b = 0 := d_const _ _

theorem key_b (i) (p v : B.R) :
    key B p i (B.b * v) = B.b * baseD B i v + ι * (baseD B i p * v) := by
  rw [key, d_mul, d_b]
  linear_combination (ι * baseD B i p * v) * undo h

/-- Formal conjugation by the carrier `exp(i p / b)`, on `b z`:
applying the wave operator gives `leak = W(p,z) − eik(p) z / b`. -/
theorem contract (p : B.R) (z : B.Vec) (n) :
    (∑ i, ∑ j, B.a i j * key B p (Ix.x i) (key B p (Ix.x j) (B.b * z n))) +
      (∑ i, ∑ m, B.first i n m * key B p (Ix.x i) (B.b * z m)) +
      (∑ m, B.potential n m * (B.b * z m)) =
    leak B p z n := by
  have hi : ∀ i, baseD B i ι = 0 := fun _ => d_const _ _
  have hι : (ι : B.R) * ι = -1 := ι_mul
  simp only [key_b h]
  simp only [key, d_add, d_mul, d_b, hi]
  simp only [leak, Engine.W, Engine.wave, Engine.driftOp, Engine.wind, Engine.shift,
    Engine.eik, baseD, delta n]
  tens_ring [h.symm, undo h, hι]

theorem tag (p : B.R) (z : B.Vec) (n) :
    key B p Ix.s (B.b * z n) +
      2 * (∑ i, B.a i 0 * key B p (Ix.x i) (B.b * z n)) +
      (∑ m, B.first 0 n m * (B.b * z m)) =
    B.edge p z n := by
  simp only [key_b h, baseD, Engine.edge, Engine.wind]
  tens_ring [h.symm]

theorem plays_run (p : B.R) (z : B.Vec) (n) :
    Plays B (carrier B p) (leak B p z n) (run B.transpose L (seed B p z) n) := by
  rw [← contract h]
  have u := sow B p z
  refine Plays.add (Plays.add ?_ ?_) ?_
  · exact Plays.sum fun i => Plays.sum fun j =>
      (landed_top h i j).mul (((u n).pd_key h (Ix.x j)).pd_key h (Ix.x i))
  · exact Plays.sum fun i => Plays.sum fun m =>
      (landed_low h i n m).mul ((u m).pd_key h (Ix.x i))
  · exact Plays.sum fun m => (landed_pot h n m).mul (u m)

theorem plays_line (p : B.R) (z : B.Vec) (n) :
    Plays B (carrier B p) (B.edge p z n) (line B.transpose L (seed B p z) n) := by
  rw [← tag h]
  have u := sow B p z
  refine Plays.add (Plays.add ?_ (Plays.twice ?_)) ?_
  · exact (u n).pd_key h Ix.s
  · exact Plays.sum fun i => (landed_top h i 0).mul ((u n).pd_key h (Ix.x i))
  · exact Plays.sum fun m => (landed_low h 0 n m).mul (u m)

/-! ### Boundary residual -/

def launch (B : Engine) [Cur] (x : X 4) := expi (B.r.p ⬝ᵥ x / B.r.b)

theorem line_trace (hp : B.Part p z) (n) (q : ℝ) :
    ∃ f : ℋ (X 4 → ℂ), B.Data B.G (B.ε q) f ∧
      Ev (∀ x ∈ B.diag, line B.transpose L (seed B p z) n (start x) -
        B.r.force x n = launch B x * f x) := by
  obtain ⟨f, hf, hd⟩ := hp.edge n q
  refine ⟨f, hd, ?_⟩
  evt [hf, hp.plane, plays_line h p z n] with hf e pl
  intro x hx
  have el : carrier B p (start x) = launch B x := by
    unfold launch expi carrier Engine.eval Engine.fast
    rw [e x hx, Complex.ofReal_div]
    congr 1
    ring
  rw [pl _ hx, el, Engine.eval, Engine.fast, hf x hx]
  simp [launch, Burst.force, mul_add]

theorem launch_sym (x : ℋ (X 4)) :
    ∃ d : ℝ, 0 ≤ d ∧ B.G.Sym ⊤ (launch B) x (fun _ => B.K.val ^ d) 1 := by
  obtain ⟨a, ha⟩ := h.burst.budget
  let d := max 0 a
  refine ⟨d, le_max_left .., ?_⟩
  have hw : B.K.Wander d 0 (fun x => (B.r.p ⬝ᵥ x) * B.r.b⁻¹) x := by
    apply Gauge.Drift.kof_pd
    · intro n _
      evt []
      est
    · intro i
      rw [zero_add]
      have hi : B.G.Dom (B.r.p i) 1 := h.burst.bounded.of_ordinary.mono_left
        (Ev.all (norm_le_pi_norm _ i))
      have hz : B.G.Dom (B.r.p i * B.r.b⁻¹) (B.K.val ^ d) := by
        simpa only [one_mul] using hi.mul_real (ha.mono (le_max_right 0 a)).dom
      refine (Gauge.Sym.const hz).congr ?_
      evt []
      filter_upwards with y
      pdiff
      simp only [zero_dotProduct, zero_add]
      congr 1
      change _ ⬝ᵥ Pi.single i 1 = _
      simp
  simp only [Scale.Wander, Real.rpow_zero] at hw
  refine hw.phase.congr ?_
  evt []
  filter_upwards with y
  simp [launch, expi, div_eq_mul_inv, mul_comm]

theorem face (hp : B.Part p z) (n) (x : ℋ (X 4)) (hx : Ev (start x ∈ B.core)) (a : ℝ) :
    B.G.Sym k (fun v => line B.transpose L (seed B p z) n (start v) - B.r.force v n)
      x 1 (B.K.val ^ a) := by
  obtain ⟨d, hd, hlaunch⟩ := launch_sym h x
  have hd1 : B.G.Dom (1 : ℋ ℝ) (B.K.val ^ d) :=
    ((Scale.Bd.zero_iff.mpr Gauge.Dom.refl).mono hd).dom
  have hq (q : ℝ) : B.K.Sym d (-q)
      (fun v => line B.transpose L (seed B p z) n (start v) - B.r.force v n) x := by
    obtain ⟨f, hf, e⟩ := line_trace h hp n q
    have hf' := hf x hx
    refine Gauge.Sym.congr (f := fun v => launch B v * f v) ?_ ?_
    · simpa only [Book.ε, one_mul] using hlaunch.mul (hf'.cost (fun _ => hd1))
    · evt [e, hx, B.valid.core] with e hx o
      have cs : ContinuousAt start x := by unfold start; fun_prop
      exact (cs.eventually (o.eventually_mem hx)).mono fun v hv => e v hv
  refine Gauge.Sym.of_one_cost ((hq 0).1.lower le_top) (fun w hw _ => ?_)
  exact ((((hq (d*w.length-a)).kpds w).kval).mono (by linarith)).dom

end

/-! ## Estimates on the ground -/

section
variable {B : Engine} {p v : B.R} {z : B.Vec} {a m : ℝ}
variable {y : ℋ Base} {f : ℋ Seed}
variable {L : ℋ Equation} {k : ℕ∞} {A : Set (X 4)}

def hops (B : Engine) (p : B.R) : List (Fin 4) → B.R → B.R
  | [], v => v
  | i :: l, v => hop B p i (hops B p l v)

theorem Plays.hops (h : B.Floor L k A) (hf : Plays B (carrier B p) v f) (l) :
    Plays B (carrier B p) (Ground.hops B p l v) (steps l f) := by
  induction l with
  | nil => exact hf
  | cons _ _ ih => exact ih.step_key h _

variable (h : B.Floor L k A) (hp : B.Part p z)

def Rate (B : Engine) (d : ℝ) : Prop :=
  0 ≤ d ∧ Bill B.G (freq B) (-d) B.level 0

section
include h

/-- Ground differentiation costs at most one splitting order and
one family order, maintaining tail order zero as long as splitting
orders are nonnegative (or irrelevant). -/
theorem base_cost (hv : Bill B.G v a m 0) (hm : ¬ B.Flat → m ∈ Icc 1 (B.level+1)) (i) :
    Bill B.G (baseD B i v) (a-1) (m-1) 0 := by
  cases i with
  | inl => simp only [baseD]; cash
  | inr i => simp only [baseD, Engine.D]; cash [h.cost i]

theorem level_len {l : List (Fin 4)} (hl : l.length ≤ k) (nf : ¬ B.Flat) :
    (l.length : ℝ) ≤ B.level-1 := by
  obtain ⟨n, hn, hm⟩ := h.level.resolve_left nf
  have : (l.length : ℝ) ≤ n := by exact_mod_cast hl.trans hn
  linarith

theorem exists_rate : ∃ d, Rate B d := by
  obtain ⟨a, ha⟩ := h.burst.budget
  refine ⟨max a 0, le_max_right .., Bill.const ?_⟩
  simp only [Book.ε, neg_neg]
  refine (ha.mono (le_max_left a 0)).dom.mono_left ?_
  evt []
  simp

theorem cost_b : Bill B.G B.b 0 B.level 0 := by
  obtain ⟨d, hd, ha⟩ := Scale.not_lo_iff.mp h.burst.wave
  apply Bill.const
  unfold Book.ε; simp only [neg_zero]
  exact ((ha.mono hd.le).dom).mono_left (Ev.all (by simp))

include hp

/-- Loss `d` (packet inverse wavelength) plus 1 (background frequency).
Also costs just one splitting order. -/
theorem cost_key {d} (hd : Rate B d) (hv : Bill B.G v a m 0)
    (hm : ¬ B.Flat → m ∈ Icc 1 (B.level+1)) (i) :
    Bill B.G (key B p i v) (a-(d+1)) (m-1) 0 := by
  unfold key
  cash [hd.1, hd.2, base_cost h hv hm i, base_cost h hp.phase (by ledger) i]

/-- Covered through order `k`: this is why `Engine.Floor.level` (or
absence of the tail issue) is required. -/
theorem cost_hops {d} (hd : Rate B d) (l) (hl : l.length ≤ k)
    (hv : Bill B.G v a (B.level-1) 0) :
    Bill B.G (hops B p l v) (a-(d+1)*l.length) (B.level-1-l.length) 0 := by
  induction l with
  | nil => simpa [hops] using hv
  | cons i l ih =>
    have le := level_len h hl
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at le hl ⊢
    have t := ih (le_self_add.trans hl)
    simp only [hops, hop, mul_add, mul_one]
    cash [cost_key h hp hd t (by ledger)]

theorem seed_cost (n) : Bill B.G (B.b * z n) 0 (B.level-1) 0 := by
  cash [cost_b h, hp.amplitude n]

theorem leak_cost (n) : Bill B.G (leak B p z n) a (B.level-1) 0 := by
  obtain ⟨d, hd⟩ := exists_rate h
  unfold leak
  cash [hp.W n a, hd.2, hp.eik (a+d), hp.amplitude n]

end

/-! ### After evaluation -/

theorem tail_cost (hv : Bill B.G v a m 0) (y : ℋ Point) (hy : Ev (y.1 ∈ B.tail)) :
    B.G.Sym ⊤ v.rep y (B.cost y) (B.ε a) := by
  simpa using hv.tail y hy

theorem eval_cost (hv : Bill B.G v a m 0) (hy : Ev (y ∈ B.core)) :
    B.G.Dom (B.eval v y) (B.ε a) := by
  by_cases hl : Ev (y ∈ B.low)
  · exact (hv.split.low (y := B.fast y) hy hl).val
  · exact (tail_cost hv (B.fast y) (hy.and (Ev.not_iff.mpr hl))).val

def song (B : Engine) (p : B.R) [Cur] (y : Base) := (B.eval p y).re

include hp in
theorem carrier_song :
    Ev (∀ y ∈ B.core, carrier B p y = expi (song B p y / B.r.b)) := by
  evt [p.real_rep hp.real] with e
  intro y hy
  have : (song B p y : ℂ) = B.eval p y := by
    apply Complex.ext <;> simp [song, Engine.eval, e (B.fast y) hy]
  unfold carrier expi
  rw [Complex.ofReal_div, this]
  congr 1
  ring

include hp in
theorem plays_cost (hv : Bill B.G v a m 0) (hf : Plays B (carrier B p) v f) (hy : Ev (y ∈ B.core)) :
    B.G.Dom (f y) (B.ε a) := by
  refine (eval_cost hv hy).mono_left ?_
  evt [hy, hf, carrier_song hp] with hy hf e
  rw [hf y hy, e y hy]
  simp [expi, Complex.norm_exp, -Complex.ofReal_div]

include h hp in
theorem size (w) (hw : w.length ≤ k) :
    ∃ a : ℝ, ∀ n (y : ℋ Base), Ev (y ∈ B.core) →
      B.G.Dom (steps w (seed B p z n) y) (B.K.val ^ a) := by
  obtain ⟨d, hd⟩ := exists_rate h
  exact ⟨_, fun n _ hy => plays_cost hp
    (cost_hops h hp hd w hw (seed_cost h hp n)) ((sow B p z n).hops h w) hy⟩

include h hp in
/-- The profile order paid for by the formal eikonal and transport
residual bounds translates to any-order smallness **even for** the
shifted derivatives. -/
theorem tiny (w) (hw : w.length ≤ k) (n) (hy : Ev (y ∈ B.core)) :
    B.K.Negl (steps w (run B.transpose L (seed B p z) n) y) := by
  obtain ⟨d, hd⟩ := exists_rate h
  intro a
  have hd' := plays_cost hp (cost_hops h hp hd w hw
    (leak_cost (a := -a+(d+1)*w.length) h hp n)) ((plays_run h p z n).hops h w) hy
  exact Scale.Bd.of_dom (by simpa [Book.ε] using hd')

/-! ### Nonstationarity on a slide -/

section
variable {γ : ℋ (ℝ → X 4)} {τ : ℋ ℝ} {bias : ℋ (ℝ → ℂ)}
variable (hs : B.ride.Slide B.K A B.still γ τ bias)
variable {t s : ℋ ℝ} (ht : Ev (t ∈ tsupport bias ∧ (s, γ t) ∈ B.ride.live))

include hs ht in
/-- Along a slide in a still region: no frequency or tail losses.
Circle suppressed; curve estimates offset tail costs of spacetime
derivatives. -/
theorem slide_eval (hv : Bill B.G v a m 0) :
    B.G.Sym ⊤ (fun t => B.eval v (s, γ t)) t 1 (B.ε a) := by
  have g := hs.curve t (ht.mono fun h => h.1)
  let lane : ℋ (ℝ → Point) := fun t => ((s, γ t), 0)
  have hc := ht.mono fun h => h.2.1
  have e : Ev ((fun t => B.eval v (s, γ t)) =ᶠ[𝓝 t] v.rep ∘ lane) := by
    evt [g.uc.continuous, ht, hs.clear, B.valid.core, B.open_still, v.fine.rigid] with
      cg ht clr op os r
    have st := clr t ht.1 s ht.2
    have cy : ContinuousAt (fun t => (s, γ t)) t := continuousAt_const.prodMk cg
    filter_upwards [cy.eventually (op.eventually_mem ht.2.1), cy.eventually (os.eventually_mem st)]
      with u hu hs
    simpa only [zero_add, Engine.eval, Engine.fast, lane, Function.comp_apply] using
      r _ hu 0 (B.K.val * B.Φ (γ u)) (.inr hs)
  apply Gauge.Sym.congr _ e
  by_cases hl : Ev ((s, γ t) ∈ B.low)
  · apply Gauge.Sym.comp (hv.split.low (y := lane t) hc hl)
    exact (((Gauge.Drift.const _).prodMk g).prodMk (Gauge.Drift.const _)).fits_one
  · have hy : Ev ((lane t).1 ∈ B.tail) := hc.and (Ev.not_iff.mpr hl)
    apply Gauge.Sym.comp (tail_cost hv (lane t) hy)
    apply Gauge.Fits.of_inv
    rintro ((s' | i) | θ)
    · exact Gauge.Drift.const _
    · have hwt := hs.cost t s (by evt [ht, hy]; exact ⟨ht.1, ht.2, hy⟩) i
      refine hwt.mono (Gauge.Dom.of_le ?_)
      evt [Book.scale hy] with pos
      rw [Book.cost, Real.rpow_neg pos.1.le, inv_inv]
      exact le_rfl
    · exact Gauge.Drift.const _

include hp hs ht in
theorem slide_song :
    B.G.Sym ⊤ (fun t => song B p (s, γ t)) t 1 1 := by
  simpa [song] using (slide_eval hs ht hp.phase).clm Complex.reCLM

include h hp hs ht in
/-- The slide tests a frequency separated from the nominal phase
derivative; this gap persists with the corrected phase. -/
theorem slide_gap :
    B.K.Lo 0 (pd () (fun t => song B p (s, γ t)) t - τ) := by
  obtain ⟨d, hd, hclose⟩ := hp.close
  let base : ℋ (ℝ → ℝ) := fun t => B.ψ (s, γ t)
  let corrected : ℋ (ℝ → ℝ) := fun t => song B p (s, γ t)
  have hc := ht.mono fun e => e.2.1
  have cg := (hs.curve t (ht.mono fun e => e.1)).uc 1 le_top
  have close : B.G.Sym ⊤ (corrected-base) t 1 (B.ε d) := by
    refine ((slide_eval hs ht hclose).clm Complex.reCLM).congr ?_
    evt [hc, cg, B.valid.core, rep_sub p B.old, h.old] with hc cg o e ho
    have cy : ContinuousAt (fun t => (s, γ t)) t :=
      continuousAt_const.prodMk cg.continuousAt
    filter_upwards [cy.eventually (o.eventually_mem hc)] with u hu
    simp only [Pi.sub_apply, corrected, base, song, Engine.eval]
    rw [e _ hu, ho _ hu, Complex.reCLM_apply, Complex.sub_re, Complex.ofReal_re]
    rfl
  have hψ : Ev (CAt 1 B.ψ (s, γ t)) := by
    evt [hc, B.valid.core, h.old, smooth_eval h B.old hc 1 le_top] with hc o e smo
    have v : CAt 1 (fun y => (B.eval B.old y).re) (s, γ t) :=
      Complex.reCLM.contDiff.contDiffAt.comp _ smo
    refine v.congr_of_eventuallyEq ?_
    filter_upwards [o.eventually_mem hc] with y hy
    rw [Engine.eval, e _ hy, Complex.ofReal_re]
    rfl
  have gap : B.K.Lo 0 (pd () base t - τ) := by
    refine (hs.gap t s ht).congr ?_
    evt [cg, hψ]
    unfold base Ride.dψ Engine.ride
    pdiff
    simp [Fintype.sum_sum_type, dotProduct, mul_comm, show deriv γ t = pd () γ t from rfl]
  have small : ¬ B.K.Lo 0 (pd () (corrected-base) t) :=
    Scale.not_lo_iff.mpr ⟨-d, by linarith, Scale.Bd.of_dom (by
      simpa [Book.ε] using ((close.pd () (l := ⊤) le_top).val))⟩
  refine (gap.add small).congr ?_
  have base_s : Ev (CAt 1 base t) := by
    evt [cg, hψ]
    unfold base
    est
  have corrected_s : Ev (CAt 1 corrected t) := (slide_song hp hs ht).uc 1 le_top
  evt [base_s, corrected_s]
  change _ = pd () corrected t - τ
  simp only [Pi.sub_def]
  rw [pd_sub _ corrected_s.diff1 base_s.diff1]
  ring

include h hp hs in
theorem quiet (s : ℋ ℝ) (hv : Bill B.G v a m 0)
    (hf : Plays B (carrier B p) v f) (hf' : Hot B.ride A f) :
    B.K.Negl (∫ t, joint B.transpose γ (weight B.r τ bias) f (t, s)) := by
  let F : ℋ (ℝ → ℂ) := fun t => joint B.transpose γ (weight B.r τ bias) f (t, s)
  have hloc : Ev (∀ t ∈ tsupport F,
      (t ∈ tsupport bias ∧ (s, γ t) ∈ B.ride.live) ∧
      F =ᶠ[𝓝 t] fun t => weight B.r τ bias t * f (s, γ t)) := by
    evt [hf'.clip hs B.r, hf'] with c h
    intro t ht
    obtain ⟨wt, pt, near⟩ := c.slice ht
    exact ⟨⟨weight_subset B.r τ bias wt, h _ pt (c.area wt)⟩, near⟩
  obtain ⟨C, hc⟩ := hs.span
  obtain ⟨d, hd⟩ := hs.weight
  refine beat (τ := τ) (r := fun t => song B p (s, γ t)) (F := F)
    (A := B.K.val ^ d * B.ε a) (C := C) h.burst.b h.burst.wave
    (((B.K.pow_mag d).1.mul (B.K.pow_mag (-a)).1).modt) ?_ ?_
  · evt [hc, hloc]
    exact fun t ht => hc (hloc t ht).1.1
  · intro t ht
    have ht' := (ht.and hloc).mono fun h => (h.2 _ h.1).1
    refine ⟨slide_song hp hs ht', slide_gap h hp hs ht', ?_⟩
    -- On this slice, the demodulated integrand has germ bias * eval v.
    refine ((hd t s ht').mul (slide_eval hs ht' hv)).congr ?_
    evt [ht, hloc, hf, carrier_song hp, B.valid.core,
      (hs.curve t (ht'.mono fun e => e.1)).uc.continuous] with ht loc hf e o cg
    obtain ⟨⟨_, live⟩, near⟩ := loc t ht
    have cy : ContinuousAt (fun t => (s, γ t)) t := continuousAt_const.prodMk cg
    filter_upwards [near, cy.eventually (o.eventually_mem live.1)] with u hn hu
    rw [hn, hf _ hu, e _ hu]
    have em : expi (-melody B.r.b (fun t => song B p (s, γ t)) τ u) *
        expi (-(τ*u)/B.r.b) * expi (song B p (s, γ u) / B.r.b) = 1 := by
      simp only [expi, melody, ← Complex.exp_add]
      rw [← Complex.exp_zero]
      congr 1
      push_cast
      ring
    unfold weight
    linear_combination (bias u * B.eval v (s, γ u)) * em

end

include h hp in
theorem paid : Voucher B.ride B.K A B.still L B.r B.transpose k (seed B p z) where
  geom := by obtain ⟨a, ha⟩ := h.geom; exact ⟨_, _, ha⟩
  nice := landed h
  cut := cut hp
  smooth n _ := (sow B p z n).smooth_key h
  smooth_run n _ := (plays_run h p z n).smooth_key h
  size := size h hp
  fee w hw n _ := tiny h hp w hw n
  face := face h hp
  quiet w hw n γ q bias hs s := by
    obtain ⟨d, hd⟩ := exists_rate h
    obtain ⟨_, g⟩ := h.geom
    exact quiet h hp hs s (cost_hops h hp hd w hw (seed_cost h hp n))
      ((sow B p z n).hops h w) ((hot B.r g (cut hp n)).steps' w)

end

end Ground

-- end internal

namespace Engine

/-- Given the landing hypotheses (`Floor`), formal launch profiles yield
an actual response. -/
public theorem Floor.sound {B : Engine} {L : ℋ (LinearEq IdS)} {k : ℕ∞}
    {area : Set (X 4)} {p : B.R} {z : B.Vec}
    (h : B.Floor L k area) (hp : B.Part p z) :
    ∃ u : ℋ Field, B.ride.Sends B.K area B.still L B.r B.transpose k u := /-impl-/
  ⟨_, (Ground.paid h hp).sends⟩

end Engine

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
