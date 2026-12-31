module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScatterBareLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScreenAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.API
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Helicity reduction and the stationary screen rule

For a fixed row of a valid gate, we pass from scalar integrals to
matrix-valued ones by summing over assignments of input helicities.
Apart from an all-positive entry, every summand costs an extra negative
channel from among the uncrossed leaves (otherwise a helicity rule
sets it to zero). We apply this to both the matrix operations and their
differences; in particular one-dimensional stationary phase for a
screen mismatch applies componentwise *with* the extra channel cost.

This yields sharp comparisons once the principal integral formula
is known (assembly in Normalize):

* For the split estimates, mount at receipt. Remove the small phase
  using an integral whose weights have a small sup bound; no derivative
  estimate is needed. Thus stationary approximation applies with the
  nominal weight only. Both here and for comparison with the central
  (constant-weight) kernel, we retain the helicity gain.
* For the insertion law (localized LF variation), take the arc
  coefficient at the nominal LF state *without* first removing the
  phase. Thanks to the helicity gain we can first project to a scalar
  operation. The only varying quantity in this operation is a phase
  linear in the arc parameter; since its slope decays by a power, we
  only need the elementary plot lemma identifying its degree-one
  coefficient. This gives a new scalar kernel as claimed.

Private implementation file of the scatter assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Scatter

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open scoped Dominance Price

open Ep (K χ)
open MeasureTheory

/-! ## Scalar stationary phase -/

section
section
variable (g : Gate) (k : Addr)

/-- Allow any output label, for print endpoints too. -/
def line (ρ : X 3 → X 3) (w : X 4 → ℂ) (u : Addr → X 3 → ℂ) (y : X 3) : ℂ :=
  ∫ t, g.integrand k w u ((g.label (g.recipe.row k).out).rayAt (ρ y) t)

/-- Stationary approximation to `line` times K^(χ/2). -/
def point (ρ : X 3 → X 3) (τ : X 4) (w : X 4 → ℂ) (u : Addr → X 3 → ℂ) (y : X 3) : ℂ :=
  let L := g.label (g.recipe.row k).out
  L.screenCoeff τ * g.integrand k w u ((L.screen τ).mv (ρ y))

abbrev receipt : X 3 → X 3 :=
  (g.tx (g.recipe.row k).out).back

end

variable [Epoch] {g : ℋ Gate} {k : ℋ Addr} {ρ : ℋ (X 3 → X 3)} {τ : ℋ (X 4)}
variable {c d m δ : ℝ}

section
variable {u : ℋ (Addr → X 3 → ℂ)} {w : ℋ (X 4 → ℂ)}

abbrev Input (g : ℋ Gate) (k : ℋ Addr) (c d : ℝ) (u : ℋ (Addr → X 3 → ℂ)) :=
  RowCost (g.recipe.row k) c (fun i p => K.Rapid d p (u i))

theorem screen_mag (h : RowValid g k) (hs : ScreenOK g τ) :
    K.Mag 0 (τ ⬝ᵥ (g.label (g.recipe.row k).out).ray) :=
  ⟨by simpa using hs.bd.dot h.out.ray.1, hs.lo h.out_port⟩

omit [Epoch] in
private theorem linear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℋ E} {a b : ℝ} (hp : K.Bd a p) (ha : a - d ≤ b) (z : ℋ E) (t : ℋ ℝ) :
    K.Wander d b (fun r => z + r • p) t := by
  have hl : K.Bd a (ContinuousLinearMap.toSpanSingleton ℝ p) :=
    hp.mono_left (Ev.all (ContinuousLinearMap.norm_toSpanSingleton p).le)
  exact .add (.const _) (((Gauge.Drift.kid t).kmap hl).kmono (by price only [ha]))

private theorem term_sym (h : RowValid g k) {i : ℋ Addr} (hi : Ev (i ∈ (g.recipe.row k).inputs))
    (hd : 0 ≤ d) (hu : K.Rapid d c (u i))
    (z p : ℋ (X 4)) (hp : K.Bd 0 p) (t : ℋ ℝ) :
    K.Sym d (-c) (fun r => g.term k u i (z + r • p)) t := by
  let v : ℋ (X 3 → ℂ) := fun x => g.inputScalar true k i (u i x)
  have hv : K.Rapid d c v := by
    by_cases b : Ev ((g.recipe.row k).tone 1 i < 0)
    · exact hu.star.congr (by evt [b]; funext; simp [v, Gate.inputScalar, b])
    · exact hu.congr (by evt [Ev.not_iff.mpr b] with b; funext; simp [v, Gate.inputScalar, b])
  change K.Sym _ _ (fun r => v ((g.label i).proj.mv (z + r • p))) _
  simp only [Mat.mv_add, Mat.mv_smul]
  exact (linear ((h.label hi).proj.mv₀ hp) (by price only) _ _).kthen (hv.band.all_sym hd _)

omit [Epoch] in
theorem Input.tails (hu : Input g k c d u) :
    RowCost (g.recipe.row k) c (fun i p => K.Tails p (u i)) :=
  hu.map fun _ _ _ h => h.tails

private theorem factor_sym (h : RowValid g k) (hd : 0 ≤ d) (hu : Input g k c d u)
    (z p : ℋ (X 4)) (hp : K.Bd 0 p) (t : ℋ ℝ) :
    K.Sym d (-c) (fun r => g.factors k u (z + r • p)) t := by
  let F : ℋ (Addr → ℝ → ℂ) := fun i r => g.term k u i (z + r • p)
  have bound : K.Sym d (-c) (∏ i ∈ (g.recipe.row k).inputs, F i) t :=
    RowCost.product (fun a f => K.Sym d (-a) f t)
      (by rw [neg_zero]; exact .kfixed 1)
      (fun hx hy => (hx.kmul hy).kmono (by price only))
      (fun hx le e => (hx.kmono (neg_le_neg le)).congr
        (by evt [e]; rw [e]))
      h.card (hu.map fun _ hi _ hf => term_sym h hi hd hf z p hp t)
  apply bound.congr
  evt [h.factors u] with e
  exact Filter.Eventually.of_forall fun r => by dsimp only; rw [e, Finset.prod_apply]

private def amp (w : X 4 → ℂ) (a : ℝ) (b : X 4) (z : X 4) : ℂ :=
  w z * Complex.exp (Complex.I * (a + b ⬝ᵥ z : ℝ))

omit [Epoch] in
private theorem amp_sym (hd : 0 ≤ d) (hw : (View.all K (X 4)).Band 0 d 0 w)
    (a : ℋ ℝ) {b : ℋ (X 4)} (hb : K.Bd d b)
    (z p : ℋ (X 4)) (hp : K.Bd 0 p) (t : ℋ ℝ) :
    K.Sym d 0 (fun r => amp w a b (z + r • p)) t := by
  have wander : K.Wander d 0 (fun r => a + b ⬝ᵥ (z + r • p)) t := by
    simp only [dotProduct_add, dotProduct_smul, ← add_assoc]
    exact linear (hb.dot hp) (by price only) _ _
  exact ((linear hp (by price only) z t).kthen (hw.all_sym hd _)).kmul₀ wander.kcis

omit [Epoch] in
private theorem quad (he : 0 ≤ m)
    (f : ℋ (ℝ → ℂ)) (hi : Ev (Integrable f))
    (hf : ∀ t : ℋ ℝ, K.Sym (m/4) (-c) f t)
    (r : ℋ ℝ) (hr : K.Mag 0 r) :
    K.Bd (-(c+m/2))
      (K.val ^ (m/2) • SP.osc (fun t => Real.pi * (K.val ^ m * r^2) * t^2) f -
       SP.cis (Real.pi/4) / (|r| : ℝ) * f 0) := by
  have hp : Ev (0 < K.val ^ m * r^2) := by
    evt [hr.2.ne_zero] with h
    exact mul_pos (Real.rpow_pos_of_pos K.pos _) (sq_pos_of_ne_zero h)
  have rt : K.Mag (m/2) (Real.sqrt (K.val ^ m * r^2)) := by dominance only [hr, hp]
  have eq := SP.dom_quad (g := K.g) (B := K.val ^ (m/4)) (A := K.val ^ (-c))
    hp (by dominance only [rt, he]) hi (fun t => (hf t).lower le_top)
  apply Scale.Bd.congr
    (Scale.Bd.of_dom (((Gauge.Dom.refl (a := K.val ^ (m/2))).smul eq).trans
      (by dominance only [rt])))
  evt []
  have p := Real.rpow_pos_of_pos K.pos m
  rw [smul_sub, Real.sqrt_mul p.le, Real.sqrt_sq_eq_abs,
      Real.sqrt_eq_rpow, ← Real.rpow_mul K.pos.le, mul_one_div]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
  have : (↑(K.val ^ (m/2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos K.pos _).ne'
  field_simp

/-- Approximate `line` at the stationary point for the screen part of
the phase; toss the residual phase into the amplitude. After scaling,
error cost χ/2 above input cost. -/
theorem stationary (h : RowValid g k) (he : 0 ≤ χ)
    (hs : SingleScreen (χ/4) g k τ) (hw : (View.all K (X 4)).Band 0 (χ/4) 0 w)
    (hu : Input g k c (χ/4) u) :
    K.Pays (c + χ/2)
      (K.val ^ (χ/2) • line g k ρ w u - point g k ρ τ w u) := by
  intro y
  obtain ⟨a, b, hb, mm⟩ := hs.mismatch
  let L : ℋ Label := g.label (g.recipe.row k).out
  let z : ℋ (X 4) := (L.screen τ).mv (ρ y)
  let F : ℋ (X 4 → ℂ) := fun x => amp w a b x * g.factors k u x
  let f : ℋ (ℝ → ℂ) := fun t => F (z + t • L.ray)
  let t₀ : ℋ ℝ := -(τ ⬝ᵥ L.lift.mv (ρ y)) / (τ ⬝ᵥ L.ray)
  have zshift [Cur] (t : ℝ) : z + t • L.ray = L.rayAt (ρ y) (t₀ + t) := by
    rw [show z = _ from Label.screen_mv ..]
    simp only [Label.rayAt, t₀, add_smul, add_assoc]
  have hi : Ev (Integrable f) := by
    have hF : K.Tails (c+0) F := by
      refine (h.factors_tails hu.tails).weighted (w := amp w a b) ?_ ?_
      · intro x
        rw [neg_zero]
        apply (hw.bd.all_val x).mono_left
        evt []; simp [amp, Complex.norm_exp]
      · evt [Scale.band_cont hw] with hc
        unfold amp; fun_prop
    evt [(h.valid.ray h.key hF (ρ y)).integrable] with i
    simp only [f, zshift]
    exact i.comp_add_left _
  have he4 : 0 ≤ χ/4 := by price only [he]
  have hf : ∀ t : ℋ ℝ, K.Sym (χ/4) (-c) f t :=
    fun t => (amp_sym he4 hw a hb z L.ray h.out.ray.1 t).kmul₀
      (factor_sym h he4 hu z L.ray h.out.ray.1 t)
  have hr := screen_mag h hs.toScreenOK
  apply (quad he f hi hf _ hr).congr
  evt [mm, hr.2.ne_zero] with mm hr
  let phase := fun t : ℝ => Real.pi * (K.val ^ χ * (τ ⬝ᵥ L.ray)^2) * t^2
  have per (t : ℝ) :
      SP.cis (phase t) • f t = g.integrand k w u (z + t • L.ray) := by
    have mz : τ ⬝ᵥ z = 0 := Label.dot_screen hr _
    have e : g.mismatch k (z + t • L.ray) =
        (a + b ⬝ᵥ (z + t • L.ray)) + phase t := by
      rw [mm, Quad4.screen_eval, dotProduct_add τ, mz, dotProduct_smul, smul_eq_mul]
      unfold phase; ring
    rw [Gate.integrand, e, Complex.ofReal_add, mul_add, Complex.exp_add, smul_eq_mul]
    unfold SP.cis f F amp; ring
  simp only [Pi.sub_apply, Pi.smul_apply]
  change _ • SP.osc phase f - L.screenCoeff τ * f 0 =
    _ • line g k ρ w u y - L.screenCoeff τ * g.integrand k w u z
  have f0 : f 0 = g.integrand k w u z := by simpa [phase, SP.cis] using per 0
  rw [f0]
  simp only [SP.osc, per, zshift]
  rw [integral_add_left_eq_self (fun t => g.integrand k w u (L.rayAt (ρ y) t))]
  rfl

theorem line_integrable (h : RowValid g k) (hu : Input g k c d u)
    (hw : K.Pays m w) (hc : Ev (Continuous w)) :
    Ev (∀ y, Integrable (fun t =>
      g.integrand k w u ((g.label (g.recipe.row k).out).rayAt y t))) :=
  Ev.forall_iff.mpr fun _ => (h.valid.ray h.key
    (h.valid.integrand h.key hw hc hu.tails) _).integrable

theorem line_sub (h : RowValid g k) (hu : Input g k c d u)
    {w' : ℋ (X 4 → ℂ)} (hw : K.Pays m w) (hc : Ev (Continuous w))
    (hw' : K.Pays m w') (hc' : Ev (Continuous w')) :
    Ev (line g k ρ w u - line g k ρ w' u = line g k ρ (w-w') u) := by
  evt [line_integrable h hu hw hc, line_integrable h hu hw' hc'] with h h'
  funext y
  rw [Pi.sub_apply, line, line, ← integral_sub (h _) (h' _)]
  simp only [line, Gate.integrand, Pi.sub_apply, sub_mul]

end

/-! ## Summing helicities -/

section
variable (r : Far.Row)

abbrev Weight := X 4 → HV r → Hel → ℂ

/-- One scalar operation per assignment. -/
abbrev Table := HV r → Hel → (Addr → X 3 → ℂ) → X 3 → ℂ

/-- Run a table on full amplitudes. -/
def run (T : Table r) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  fun y h => ∑ v, T v h (slice r v u) y

/-- All-positive. -/
abbrev white : HV r := fun _ => .pos
/-- Negative at the conjugated leaf only. -/
abbrev dark : HV r := fun i => if Far.sign i < 0 then .neg else .pos
def forbidden (v : HV r) (h : Hel) : Prop :=
  (v = white r ∧ h = .neg) ∨ v = dark r

omit [Epoch]

private theorem slice_white (u) : slice r (white r) u = fun i x => u i x .pos := by
  funext i x; simp [slice, white, slot]

/-- Every non-leading input that is not forbidden has a negative
helicity on a positive-frequency leaf. -/
private theorem wrong {v : HV r} (hw : v ≠ white r) (hd : v ≠ dark r) :
    ∃ j, 0 < Far.sign j ∧ v j = .neg := by
  by_contra! h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  have pos (k : Fin r.n) (hk : k.val+1 ≠ r.n) : v k = .pos := by
    cases e : v k
    · rfl
    · exact (h k (by simp [Far.sign, hk]) e).elim
  have last : j.val+1 = r.n := by
    by_contra hn; exact hj (pos j hn)
  apply hd
  funext k
  by_cases hk : k.val+1 = r.n
  · have : k = j := by omega
    rw [this]
    cases e : v j
    · exact (hj e).elim
    · simp [dark, Far.sign, last]
  · simp [dark, Far.sign, hk, pos k hk]

theorem run_sub (T S : Table r) (u) : run r T u - run r S u = run r (T-S) u := by
  funext y h
  simp [run]

theorem run_smul (x : ℝ) (T : Table r) (u) : x • run r T u = run r (x • T) u := by
  funext y h
  simp only [run, Pi.smul_apply, Finset.smul_sum]

end

local notation "R" => g.recipe.row k
variable {u : ℋ (Addr → X 3 → Amp)} {T : ℋ (Table (g.recipe.row k))}

omit [Epoch] in
theorem cost_slice (hu : ColorInput R c d δ u) (v : ℋ (HV R)) :
    Input g k c d (slice R v u) :=
  RowCost.map hu fun _ _ _ h => channel_rapid h.1 _

theorem boost_slice (h : RowValid g k) (hu : ColorInput R c d δ u) {v : ℋ (HV R)}
    (hw : Ev (v ≠ white R)) (hb : Ev (v ≠ dark R)) :
    Input g k (c + δ) d (slice R v u) := by
  obtain ⟨i, e⟩ := Ev.exists_iff.mp (show Ev (∃ i ∈ (R).inputs,
      0 < (R).tone 1 i ∧ slot R v i = .neg) from by
    evt [h.wf, hw, hb] with hf hv hd
    obtain ⟨j, hj, ej⟩ := wrong _ hv hd
    exact ⟨_, (R).leaf_mem j, by rwa [hf.tone_leaf, mul_one], (slot_leaf _ hf.inj v j).trans ej⟩)
  refine RowCost.boost hu (Ev.and_iff.mp e).1 ?_ (fun _ _ _ _ h => channel_rapid h.1 _)
  intro j hj _ hy
  apply (channel_rapid hy.1 (slot R v j)).renew
  have hpos : Ev (0 < (R).tone 1 j) := by evt [hj, e]; rw [hj]; exact e.2.1
  intro x
  exact (hy.2 hpos x).congr (by evt [hj, e]; rw [hj, e.2.2])

omit [Epoch] in
theorem thin_slice (ht : RowThin g k m u) (v : ℋ (HV R)) :
    RowThin g k m (slice R v u) := by
  obtain ⟨i, hi, l, hl, h⟩ := ht
  exact ⟨i, hi, l, hl, fun y hy d => (h y hy d).coord _⟩

/-- Helicity reduction on scalar estimates. Any extra gains (e.g.
thin support, or a small coefficient) can be included in m. -/
theorem reduction (h : RowValid g k) (hu : ColorInput R c d δ u)
    (hz : Ev (∀ v o, forbidden R v o → T v o = 0))
    (hb : ∀ (v : ℋ (HV R)) (o : ℋ Hel) (p : ℝ),
      Input g k p d (slice R v u) → K.Pays (p+m) (T v o (slice R v u))) :
    ScalarComparison (c+m) δ (run R T u)
      (T (white R) .pos (fun i y => u i y .pos)) := by
  constructor
  · exact fun y => .pi fun o => hv_sum h (fun v => hb v o c (cost_slice hu v) y)
  intro y
  refine .pi fun o => ?_
  let pos : ℋ ℂ := if o = .pos then T (white R) .pos (fun i y => u i y .pos) y else 0
  let f : ℋ (HV R → ℂ) :=
    fun v => T v o (slice R v u) y - if v = white R then pos else 0
  apply (hv_sum h (f := f) (d := -(c+m+δ)) ?_).congr
  · evt []
    change (∑ v, (T v o (slice R v u) y - if v = white R then pos else 0)) =
      (∑ v, T v o (slice R v u) y) - pos
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  intro v
  by_cases hw : Ev (v = white R)
  · apply Scale.Bd.zero.congr
    evt [hw, hz]
    dsimp only [f, pos]; rw [hw, slice_white]
    cases o with
    | pos => simp
    | neg => simp [hz _ _ (.inl ⟨rfl, rfl⟩)]
  have hv := Ev.not_iff.mpr hw
  by_cases hd : Ev (v = dark R)
  · apply Scale.Bd.zero.congr
    evt [hd, hv, hz]
    dsimp only [f]; rw [ite_eq_right hv, hz _ _ (.inr hd)]; simp
  apply ((hb v o (c+δ) (boost_slice h hu hv (Ev.not_iff.mpr hd)) y).mono (by price only)).congr
  evt [hv]; dsimp only [f]; rw [ite_eq_right hv, sub_zero]

end

/-! ## Full amplitude operations

Use the same two operations (line, point), channel by channel, on amplitude
inputs. A weight, now depending also on the helicities involved, is used
for the scalar operations. If obeying the helicity rule we can apply
`reduction` to obtain scalar comparisons (stability of positive helicity).
-/

section

section
variable (g : Gate) (k : Addr)
local notation "R" => g.recipe.row k

/-- Full line operation. -/
def lines (ρ : X 3 → X 3) (W : Weight R) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.collision k).scatterWith W (g.mismatch k) (u ∘ (R).leaf) ∘ ρ

/-- Full point operation. -/
def points (ρ : X 3 → X 3) (τ : X 4) (W : Weight R) (u : Addr → X 3 → Amp) : X 3 → Amp :=
  (g.collision k).screenWith W (g.mismatch k) τ (u ∘ (R).leaf) ∘ ρ

/-- Line table. -/
def jobs (ρ : X 3 → X 3) (W : Weight R) : Table R :=
  fun v o => line g k ρ (fun z => W z v o)

/-- Point table. -/
def spots (ρ : X 3 → X 3) (τ : X 4) (W : Weight R) : Table R :=
  fun v o => point g k ρ τ (fun z => W z v o)

theorem lines_eq (hr : Function.Injective (R).leaf) (ρ W u) :
    lines g k ρ W u = run R (jobs g k ρ W) u := by
  funext y o
  rw [lines, Function.comp_apply]
  simp only [Collision.scatterWith, slice_factors g k hr]
  rfl

theorem points_eq (hr : Function.Injective (R).leaf) (ρ τ W u) :
    points g k ρ τ W u = run R (spots g k ρ τ W) u := by
  funext y o
  simp only [points, Function.comp_apply, Collision.screenWith, run, spots, point,
    slice_factors g k hr, Finset.mul_sum, Gate.integrand]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (g.collision k).out = g.label (R).out from rfl]
  ring

theorem points_sub (ρ τ W V u) :
    points g k ρ τ W u - points g k ρ τ V u = points g k ρ τ (W-V) u := by
  funext y o
  simp only [points, Pi.sub_apply, Function.comp_apply, Collision.screenWith,
    sub_mul, Finset.sum_sub_distrib, mul_sub]

theorem lines_scale (hr : Function.Injective (R).leaf) (ρ W u)
    (s : Addr → ℝ) :
    lines g k ρ W (fun i => s i • u i) =
      (∏ i ∈ (R).inputs, s i) • lines g k ρ W u := by
  let x := ∏ i ∈ (R).inputs, s i
  have fac (z v) :
      (g.collision k).factor ((fun i => s i • u i) ∘ (R).leaf) z v =
        x * (g.collision k).factor (u ∘ (R).leaf) z v := by
    unfold x Far.Row.inputs Collision.factor
    rw [Finset.prod_image hr.injOn, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp_apply, Pi.smul_apply, Complex.real_smul]
    unfold Far.signAct
    split
    · simp
    · rfl
  funext y o
  simp only [lines, Pi.smul_apply, Function.comp_apply, Collision.scatterWith, fac,
    Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  congr 1
  funext t
  exact mul_left_comm _ _ _

/-- Constant ideal weight (includes transmission factor). -/
def central : Weight R := fun _ v o =>
  (g.tx (R).out).coeff o * (g.collision k).coeff v o

theorem central_lines : g.central k = lines g k (receipt g k) (central g k) := by
  funext u y o
  simp only [Gate.central, Tx.send, Collision.scatter, lines, Function.comp_apply,
    Collision.scatterWith, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  simp only [central, mul_assoc]

theorem central_points (τ) : g.onScreen k τ = points g k (receipt g k) τ (central g k) := by
  funext u y o
  simp only [Gate.onScreen, Tx.send, Collision.screen, points, Function.comp_apply,
    Collision.screenWith, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [receipt, central]; ring

end

variable {c d m δ b : ℝ}

theorem compare_congr {u v : ℋ (X 3 → Amp)} {z : ℋ (X 3 → ℂ)}
    (he : Ev (u = v)) (h : ScalarComparison c δ v z) : ScalarComparison c δ u z :=
  ⟨h.1.congr (he.mono Eq.symm), h.2.congr (by evt [he]; rw [he])⟩

variable [Epoch] {g : ℋ Gate} {k : ℋ Addr} {ρ : ℋ (X 3 → X 3)} {τ : ℋ (X 4)}
variable {u : ℋ (Addr → X 3 → Amp)}
variable {W V : ℋ (Weight (g.recipe.row k))}
local notation "R" => g.recipe.row k

/-- Weight obeying the helicity selection rule. -/
structure Paints (r : ℋ Far.Row) (b : ℝ) (W : ℋ (Weight r)) : Prop where
  zero : Ev (∀ v o, forbidden r v o → ∀ z, W z v o = 0)
  cont : Ev (∀ v o, Continuous (fun z => W z v o))
  pays (v : ℋ (HV r)) (o : ℋ Hel) : K.Pays b (fun z => W z v o)

omit [Epoch] in
private theorem jobs_zero (hw : Paints R b W) :
    Ev (∀ v o, forbidden R v o → jobs g k ρ W v o = 0) := by
  evt [hw.zero] with e
  intro v o h
  funext u y
  simp [jobs, line, Gate.integrand, e _ _ h]

omit [Epoch] in
private theorem spots_zero (hw : Paints R b W) :
    Ev (∀ v o, forbidden R v o → spots g k ρ τ W v o = 0) := by
  evt [hw.zero] with e
  intro v o h
  funext u y
  simp [spots, point, Gate.integrand, e _ _ h]

/-- Allow an extra gain from thinness when computing at receipt. -/
def Gain (g : ℋ Gate) (k : ℋ Addr) (ρ : ℋ (X 3 → X 3)) (m : ℝ)
    (u : ℋ (Addr → X 3 → Amp)) : Prop :=
  m = 0 ∨ (Ev (ρ = receipt g k) ∧ RowThin g k m u)

theorem color_line (h : RowValid g k) (hu : ColorInput R c d δ u)
    (hw : Paints R b W) (hm : Gain g k ρ m u) :
    ScalarComparison (c+m+b) δ (lines g k ρ W u)
      (jobs g k ρ W (white R) .pos (fun i y => u i y .pos)) := by
  rw [add_assoc]
  apply compare_congr (h.wf.mono fun r => lines_eq g k r.inj ρ W u)
  apply reduction h hu (jobs_zero hw)
  intro v o p hs
  rcases hm with rfl | ⟨er, ht⟩
  · rw [zero_add]
    exact fun y => (h.valid.ray h.key (h.valid.integrand h.key
      (hw.pays v o) (hw.cont.mono fun e => e _ _) hs.tails) (ρ y)).integral
  · rw [add_comm m, ← add_assoc]
    exact (h.valid.scalar_thin h.key (hw.pays v o) (hw.cont.mono fun e => e _ _)
      hs.tails (thin_slice ht v)).congr (by evt [er]; rw [er]; rfl)

theorem lines_sub (h : RowValid g k) (hu : ColorInput R c d δ u)
    (hw : Paints R b W) (hv : Paints R b V) (ρ : ℋ (X 3 → X 3)) :
    Ev (lines g k ρ W u - lines g k ρ V u = lines g k ρ (W-V) u) := by
  have e : Ev (∀ i o,
      ((jobs g k ρ W - jobs g k ρ V) i o (slice R i u)) =
        jobs g k ρ (W-V) i o (slice R i u)) :=
    Ev.forall_dep.mpr fun i => Ev.forall_iff.mpr fun o =>
      line_sub h (cost_slice hu i)
        (hw.pays i o) (hw.cont.mono fun f => f _ _)
        (hv.pays i o) (hv.cont.mono fun f => f _ _)
  evt [e, h.wf] with e r
  simp only [lines_eq g k r.inj, run_sub]
  funext y o
  simp only [run, e]

theorem line_diff (h : RowValid g k) (hu : ColorInput R c d δ u)
    (hw : Paints R 0 W) (hv : Paints R 0 V) (diff : Paints R b (W-V)) (hm : Gain g k ρ m u) :
    ScalarComparison (c+m+b) δ (lines g k ρ W u - lines g k ρ V u)
      (jobs g k ρ (W-V) (white R) .pos (fun i y => u i y .pos)) :=
  compare_congr (lines_sub h hu hw hv ρ) (color_line h hu diff hm)

theorem color_point (h : RowValid g k) (hu : ColorInput R c d δ u)
    (hs : ScreenOK g τ) (hw : Paints R b W) (ρ : ℋ (X 3 → X 3)) :
    ScalarComparison (c+b) δ (points g k ρ τ W u)
      (spots g k ρ τ W (white R) .pos (fun i y => u i y .pos)) := by
  apply compare_congr (h.wf.mono fun r => points_eq g k r.inj ρ τ W u)
  apply reduction h hu (spots_zero hw)
  intro v o p he y
  have hz := h.valid.integrand h.key (hw.pays v o) (hw.cont.mono fun e => e _ _) he.tails
  exact ((Label.screenCoeff_mag (screen_mag h hs)).1.mul (hz.pays _)).mono (zero_add _).le

theorem color_stationary (h : RowValid g k) (he : 0 ≤ χ)
    (hu : ColorInput R c (χ/4) δ u) (hs : SingleScreen (χ/4) g k τ)
    (hw : Paints R 0 W)
    (hb : ∀ (v : ℋ (HV R)) (o : ℋ Hel), (View.all K (X 4)).Band 0 0 0 (fun z => W z v o))
    (ρ : ℋ (X 3 → X 3)) :
    ScalarComparison (c+χ/2) δ
      (K.val ^ (χ/2) • lines g k ρ W u - points g k ρ τ W u)
      ((K.val ^ (χ/2) • jobs g k ρ W - spots g k ρ τ W)
        (white R) .pos (fun i y => u i y .pos)) := by
  apply compare_congr _ (reduction h hu _ _)
  · evt [h.wf] with r
    rw [lines_eq g k r.inj, points_eq g k r.inj, run_smul, run_sub]
  · evt [jobs_zero (ρ := ρ) hw, spots_zero (ρ := ρ) (τ := τ) hw] with i j
    intro v o hf
    simp [i v o hf, j v o hf]
  · intro v o p hu
    exact stationary h he hs ((hb v o).widen (by price only [he])) hu

theorem receipt_negl (h : RowValid g k) (hl : Ev ((R).out ∈ g.links))
    (hu : ColorInput R c d δ u) (hw : Paints R b W)
    {y : ℋ (X 3)} (hy : ¬ K.Bd 0 y) :
    K.Negl (lines g k (receipt g k) W u y) := by
  apply Scale.Negl.congr _ (h.wf.mono fun r =>
    congrFun (lines_eq g k r.inj _ _ _).symm y)
  exact fun a => .pi fun o => hv_sum h (fun v =>
    (h.valid.scalar h.key hl (hw.pays v o)
      (hw.cont.mono fun e => e _ _) (cost_slice hu v).tails).negl y hy a)

end

/-! ## Reading and mounting -/

open Ep (SplitGood)

variable [Epoch] {g : ℋ Gate} {k : ℋ Addr}
variable {δ d w c m b : ℝ}
variable {u : ℋ (Addr → Profile)}

abbrev Fits (g : ℋ Gate) (k : ℋ Addr) (δ w c : ℝ) (u : ℋ (Addr → Profile)) :=
  RowCost (g.recipe.row k) c (fun i p => Fit (g.consumes i) δ w p (u i))

theorem Fits.reads [SplitGood] (hu : Fits g k δ w c u) (hd : 0 ≤ δ) :
    ColorInput (g.recipe.row k) c w δ (g.reads u) :=
  hu.map fun _ _ _ f =>
    ⟨(f.rapid.read _).renew (f.read hd), fun _ => f.neg⟩

theorem reads_thin [SplitGood] (ht : RowThin g k m u) :
    RowThin g k m (g.reads u) := by
  obtain ⟨i, hi, l, hl, h⟩ := ht
  exact ⟨i, hi, l, hl, fun y hy =>
    Socket.read_negl (g.consumes i) (h y hy)⟩

omit [Epoch] in
theorem widen {r : ℋ Far.Row} {v : ℋ (Addr → X 3 → Amp)}
    (hv : ColorInput r c w δ v) (hw : w ≤ d) :
    ColorInput r c d δ v :=
  RowCost.map hv fun _ _ _ h => ⟨h.1.mono hw le_rfl, h.2⟩

theorem compare_mount (s : ℋ Socket) {v : ℋ (X 3 → Amp)} {z : ℋ (X 3 → ℂ)}
    (hc : ScalarComparison c δ v z) :
    Split s δ c (s.mount v) := by
  refine .mount (fun y => (hc.1 y).coord .pos) ?_
  exact fun y => ((hc.2 y).coord .neg).congr (Ev.all (by simp))

/-! ## Painting: weight operations -/

omit [Epoch] in section
variable {r : ℋ Far.Row} {W V : ℋ (Weight r)}

theorem paints (hb : ∀ (v : ℋ (HV r)) (o : ℋ Hel),
    (View.all K (X 4)).Band 0 0 0 (fun z => W z v o))
    (hf : Ev (∀ z, W z (white r) .neg = 0))
    (hd : Ev (∀ z o, W z (dark r) o = 0)) :
    Paints r 0 W := by
  constructor
  · evt [hf, hd]
    rintro v o (⟨rfl, rfl⟩ | rfl)
    · exact hf
    · exact fun z => hd z _
  · exact Ev.forall_dep.mpr fun v => Ev.forall_iff.mpr fun o => Scale.band_cont (hb v o)
  · intro v o z; rw [neg_zero]; exact (hb v o).bd.all_val z

/-- Modulate by unit phase. -/
def tint {r : Far.Row} (φ : X 4 → ℝ) (W : Weight r) : Weight r :=
  fun z v o => Complex.exp (Complex.I * φ z) * W z v o

variable {φ : ℋ (X 4 → ℝ)}

theorem Paints.tinting (hw : Paints r b W) (hc : Ev (Continuous φ)) :
    Paints r b (tint φ W) := by
  constructor
  · evt [hw.zero] with e
    intro v o h z
    rw [tint, e _ _ h, mul_zero]
  · evt [hw.cont, hc] with h hc
    intro v o
    exact Continuous.mul (by fun_prop) (h v o)
  · intro v o z
    exact (hw.pays v o z).mono_left (Ev.all (by simp [tint, Complex.norm_exp]))

theorem difference (hw : Paints r 0 W) (hv : Paints r 0 V)
    (hp : ∀ (v : ℋ (HV r)) (o : ℋ Hel), K.Pays b (fun z => W z v o - V z v o)) :
    Paints r b (W-V) := by
  refine ⟨?_, ?_, hp⟩
  · evt [hw.zero, hv.zero] with e f
    intro v o h z
    simp [e _ _ h, f _ _ h]
  · evt [hw.cont, hv.cont] with e f
    exact fun v o => (e v o).sub (f v o)

theorem tint_close (hw : Paints r 0 W) (hc : Ev (Continuous φ)) (hp : K.Pays m φ) :
    Paints r m (tint φ W - W) := by
  apply difference (hw.tinting hc) hw
  intro v o z
  have t : K.Bd (-m) (Complex.exp (Complex.I * φ z) - 1) :=
    (hp z).mono_left (Ev.all Real.norm_exp_I_mul_ofReal_sub_one_le)
  exact ((t.mul (hw.pays v o z)).mono (by price only)).congr
    (Ev.all (by intro; rw [sub_mul, one_mul]; rfl))

end

local notation "R" => g.recipe.row k
local notation "W" => g.weight k
local notation "s" => g.receiver k
local notation "ρ₀" => receipt g k

theorem glue {r : ℋ Socket} {f : ℋ Profile} {v z : ℋ (X 3 → Amp)}
    (hf : Split r δ c (f - r.mount v)) (hv : Split r δ c (r.mount (v - z))) :
    Split r δ c (f - r.mount z) :=
  (hf.add hv).congr (by evt []; rw [map_sub, sub_add_sub_cancel])

/-! ## First variation -/

open Complex (I)

omit [Epoch] in
private theorem slope {x : ℋ ℝ} (hx : K.Bd (-0.001) x) :
    K.Negl (K.pcoeff .arc (fun t => Complex.exp (I * (t*x : ℝ))) 1 - I * x) := by
  have hp : K.Plot .arc (fun t => Complex.exp (I * (t*x : ℝ))) := by
    simpa only [mul_comm] using
      Scale.plot_phase_linear (m := .arc) (hx.fine (by price only))
  apply hp.pcoeff_one_of_linear 0 0
  intro r hr
  have hz : K.Bd (r - 0.001) (K.val ^ r • (I * x)) := by
    dominance only [hx, K.const_bd I]
  have hs : Ev (‖K.val ^ r • (I * x)‖ ≤ 1) := by
    simpa using hz 0 (by price only [hr])
  apply Scale.Bd.mono_left
    (show K.Bd (0+2*r) (‖K.val ^ r • (I * x)‖^2) from by dominance only [hz])
  evt [hs]
  rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    Complex.ofReal_mul, mul_left_comm, ← Complex.real_smul]
  exact (Complex.norm_exp_sub_one_sub_id_le hs).trans (le_abs_self _)

/-- Vary a scalar line operation through a small linear phase;
identify arc coefficient up to arbitrary cost. -/
private theorem line_variation (h : RowValid g k) {v : ℋ (Addr → X 3 → ℂ)}
    (hv : Input g k c d v)
    {col : ℋ (X 4 → ℂ)} (hc : Ev (Continuous col)) (hp : K.Pays 0 col)
    {M : ℋ (X 4 → ℝ)} (hm : Ev (Continuous M)) (hq : K.Pays 0.001 M)
    (ρ : ℋ (X 3 → X 3)) (b : ℝ) :
    K.Pays (c+b) (K.pcoeff .arc (fun t =>
      line g k ρ (fun z => Complex.exp (I * (t*M z : ℝ)) * col z) v) 1 -
      line g k ρ (fun z => col z * I * M z) v) := by
  let e : ℋ (X 4 → ℝ → ℂ) := fun z t => Complex.exp (I * (t*M z : ℝ))
  let f : ℋ (ℝ → X 4 → ℂ) := fun t z => e z t * col z
  let f₁ : ℋ (X 4 → ℂ) := fun z => col z * K.pcoeff .arc (e z) 1
  let f₂ : ℋ (X 4 → ℂ) := fun z => col z * I * M z
  -- First pull the pcoeff inside; this gives f₁.
  have eq : Ev (K.pcoeff .arc (fun t => line g k ρ (f t) v) 1 = line g k ρ f₁ v) := by
    simp only [funext_iff, Ev.forall_iff]
    intro y
    let z : ℋ (ℝ → X 4) := (g.label (R).out).rayAt (ρ y)
    let F : ℋ (ℝ → ℝ → ℂ) := fun t r => g.integrand k (f t) v (z r)
    have hi (t : ℋ ℝ) : Ev (Integrable (F t)) :=
      (line_integrable h hv (w := f t)
        (fun x => (hp x).mono_left (Ev.all (by simp [f, e, Complex.norm_exp])))
        (by evt [hc, hm]; unfold f e; fun_prop)).mono fun a => a _
    evt [Scale.pcoeff_integral (K := K) (m := .arc) (fun t _ => hi t) 1] with eq
    rw [Scale.pcoeff_apply]
    change K.pcoeff .arc (fun t => ∫ r, F t r) 1 = _
    rw [eq, line]
    apply integral_congr_ae
    filter_upwards with r
    let C := col (z r) * Complex.exp (I * g.mismatch k (z r)) * g.factors k v (z r)
    have he : (fun t => F t r) = (fun t => C • e (z r) t) := by
      funext t
      unfold F Gate.integrand f C
      rw [smul_eq_mul]; ring
    rw [he, Scale.pcoeff_smul, smul_eq_mul]
    change _ = g.integrand k f₁ v (z r)
    unfold C Gate.integrand f₁; ring
  -- With negligible cost replace f₁ by f₂.
  have diff (a : ℝ) : K.Pays a (f₁ - f₂) :=
    fun z => (((hp z).mul (slope (hq z) (-a))).mono (by price only)).congr
      (by evt []; rw [mul_sub, ← mul_assoc]; rfl)
  have p₂ : K.Pays 0 f₂ := by
    intro z; unfold f₂
    dominance only [hp z, hq z, K.const_bd I]
  have p₁ : K.Pays 0 f₁ :=
    ((diff 0).add p₂).congr (Ev.all (sub_add_cancel ..))
  have c₁ : Ev (Continuous f₁) := by
    evt [hc, hm]; unfold f₁ Scale.pcoeff e; fun_prop
  have c₂ : Ev (Continuous f₂) := by
    evt [hc, hm]; unfold f₂; fun_prop
  have pays : K.Pays (c+b) (line g k ρ (f₁-f₂) v) :=
    fun y => (h.valid.ray h.key (h.valid.integrand h.key (diff b)
      (by evt [c₁, c₂]; exact c₁.sub c₂) hv.tails) (ρ y)).integral
  apply pays.congr
  evt [eq, line_sub (ρ := ρ) h hv p₁ c₁ p₂ c₂] with eq es
  rw [← es, ← eq]

private def lift [Cur] (r : Socket) : (X 3 → ℂ) →ₗ[ℝ] Profile :=
  (r.mount.restrictScalars ℝ).comp (show (X 3 → ℂ) →ₗ[ℝ] (X 3 → Amp) from {
    toFun := fun f y h => if h = .pos then f y else 0
    map_add' := fun _ _ => by funext y h; cases h <;> simp
    map_smul' := fun _ _ => by funext y h; cases h <;> simp
  })

private theorem mounted (r : ℋ Socket) {f : ℋ (X 3 → ℂ)} (hf : K.Pays c f) :
    Split r δ c (lift r f) :=
  Split.mount (u := fun y h => if h = .pos then f y else 0) hf .zero

private theorem leading {r : ℋ Socket} {f : ℋ Profile}
    {v : ℋ (X 3 → Amp)} {z : ℋ (X 3 → ℂ)}
    (hf : Split r 0.95 (c + 0.007) (f - r.mount v))
    (hc : ScalarComparison c 0.95 v z) :
    Split r 0.91 (c + 0.005) (f - lift r z) :=
  glue (z := fun y h => if h = .pos then z y else 0) (hf.mono (by price only) (by price only))
    (.mount (fun y => ((hc.2 y).coord .pos).mono (by price only))
      (fun y => ((hc.2 y).coord .neg).mono (by price only)))

/-- Insertion formula from sharp phased control throughout an arc. -/
theorem first [SplitGood] (h : RowValid g k) (pn : Paints R 0 W)
    {M : ℋ (X 4 → ℝ)} (hm : Ev (Continuous M)) (hq : K.Pays 0.001 M)
    {e : ℋ LF} {j : ℋ ℤ}
    (ha : ∀ t : ℋ ℝ, K.Bd 0 t →
      Split s 0.95 (c + 0.007)
        (g.bare (t • e) j k u - (s).mount (lines g k ρ₀ (tint (t • M) W) (g.reads u))))
    (hu : Fits g k 0.95 w c u) :
    Split s 0.91 (c + 0.005)
      (K.pcoeff .arc (fun t => g.bare (t • e) j k u) 1 -
        (s).liftPos (g.scalar k (fun z => g.color k z * I * M z) (g.readPos u))) := by
  let F : ℋ (ℝ → Profile) := fun t => g.bare (t • e) j k u
  let L : ℋ (ℝ → X 3 → ℂ) := fun t =>
    line g k ρ₀ (fun z => Complex.exp (I * (t*M z : ℝ)) * g.color k z) (g.readPos u)
  have col := hu.reads (by price only)
  have hs (t : ℋ ℝ) (ht : K.PlotDom .arc t) :
      Split s 0.91 (c + 0.005) (F t - lift s (L t)) := by
    apply leading (ha t ht)
    have ht : Ev (Continuous (t • M)) := hm.mono fun h => h.const_smul _
    simpa only [add_zero] using! color_line (ρ := ρ₀) h col (pn.tinting ht) (.inl rfl)
  have hs₁ : Split s 0.91 (c + 0.005)
      (K.pcoeff .arc F 1 - lift s (K.pcoeff .arc L 1)) := by
    simpa only [Scale.pcoeff_sub, Scale.pcoeff_map] using
      Split.pcoeff (u := fun t => F t - lift s (L t)) hs 1
  have hv : Input g k c w (g.readPos u) := by
    simpa only [slice_white] using! cost_slice col (white R)
  apply (hs₁.add (mounted s (line_variation h hv
    (pn.cont.mono fun a => a (white R) .pos) (pn.pays _ _) hm hq ρ₀ _))).congr
  evt []
  rw [map_sub]
  exact sub_add_sub_cancel ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Scatter
