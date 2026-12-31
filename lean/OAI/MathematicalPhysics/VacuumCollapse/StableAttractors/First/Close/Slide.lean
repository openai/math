module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Pulse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorStep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTaylorMore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobMassSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

/-!
# Sliding

Estimating continuous differences and differences of differences,
by sliding along some intervals. The basic mechanism: to compare
endpoints, interpolate and work at a generic point, charging a
derivative in that direction to `extra` (a factor in the multi-variable
symbol bound). We use this to handle
divided differences between states. **Arbitrarily small** secant scales!

We need this for Taylor coefficients. Recall from `Close.Pulse`:

* `pulse`: two-jet in units of `freq`, vanishing at the basepoint
  (for fields as here).
* For such a jet `a`, `jump g a` is the nonlinear Einstein increment
  over jet `g`, and `gap g a = d(g+a)−d(g)` its derivative in `a`
  (here `d` gives the columns of the Einstein derivative).
* We're going to use `g` the macro pulse.

For hard perturbations `a,b,c` (pulses of size `N⁻¹`, derivatives
charged `p ≳ N`), we estimate

```
step := jump g b − jump g a − (gap g c) (b−a) = delta (b−a)
delta := average d(g+·) on [a,b], minus d(g+c).
```

So the gap at `c` is the “frozen” coefficient. For `delta` use Taylor
to gain smallness according to how far `c` is from `a,b`; then for `step`
use product estimate with `b−a` in scaled Sobolev.

Main results: `gap_pair`, `rem_pair` (fourth-order Taylor remainder),
`step_scaled` (FTC error). “Taylor” = `taylor_step` via `pair`, to zero-th order
for `delta` and third order for `rem_pair`. This itself estimates remainders
by integrating derivatives over segments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

open scoped Dominance

attribute [local instance] Run.curr

open Tay Gauge
open Filter Topology
open scoped Matrix.Norms.Elementwise EstAuto

variable [Run]

/-! ## Auxiliary-variable estimates -/

/-- Straight-line interpolation from left to right. -/
@[expose] def path {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (f g : Y) (t : ℝ) : Y := f + t • (g-f)

omit [Run] in
theorem path_zero {Y : Type} [AddCommGroup Y] [Module ℝ Y] (f g : Y) : path f g 0 = f := by
  simp [path]

omit [Run] in
theorem path_one {Y : Type} [AddCommGroup Y] [Module ℝ Y] (f g : Y) : path f g 1 = g := by
  simp [path]

@[expose] def unit (t : ℋ ℝ) : Prop := Ev (t ∈ Set.Icc (0:ℝ) 1)

@[expose] def extra {ι : Type} (c : ι → ℝ) (r : ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim c (fun _ => r)

section
open scoped Est
variable {Y ι Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ι] [Axes Y ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {y : ℋ Y} {c : ℋ (ι → ℝ)} {r s t : ℋ ℝ}

theorem extra_lift {f : ℋ (Y → Z)} (h : N.g.Sym ⊤ f y c s) :
    N.g.Sym ⊤ (fun z => f z.1) (y, t) (extra c r) s :=
  h.comp (f := Prod.fst) (x := (y, t)) Fits.fst_proj

theorem extra_slice {f : ℋ (Y × ℝ → Z)} (h : N.g.Sym ⊤ f (y, t) (extra c r) s) :
    N.g.Sym ⊤ (fun z => f (z, t)) y c s :=
  h.comp (f := fun z => (z, t)) (Fits.id.prodMk (Fits.const t))

/-- Gain the path derivative factor by taking endpoint difference. -/
theorem slide {f : ℋ (Y × ℝ → Z)}
    (h : ∀ t : ℋ ℝ, unit t → N.g.Sym ⊤ f (y, t) (extra c r) s) :
    N.g.Sym ⊤ (fun z => f (z, 1) - f (z, 0)) y c (s*r) := by
  apply sym_step f (fun t ht => (h t ht).uc)
  intro t ht
  apply (extra_slice ((h t ht).pd (.inr ()) le_top)).congr
  evt [(h t ht).uc 1 le_top] with h
  exact ((continuousAt_id.prodMk continuousAt_const).eventually h.ev_nat).mono
    (fun z hz => (pd_inr _ hz.diff1).symm)

@[expose] def Short (r : ℋ ℝ) : Prop := Ev (0 < r) ∧ N.g.Dom r 1

omit [Run] in
theorem unit_zero : unit 0 := Ev.all (by simp)

omit [Run] in
theorem unit_one : unit 1 := Ev.all (by simp)

omit [Fintype ι] in
theorem extra_snd (hr : Short r) (ht : unit t) :
    N.g.Sym ⊤ Prod.snd (y, t) (extra c r) r⁻¹ := by
  have hs : Ev (0 ≤ t) ∧ Ev (t ≤ 1) := ⟨Ev.mono ht And.left, Ev.mono ht And.right⟩
  have hv : N.g.Sym ⊤ (fun z => z) t (fun _ => r) r⁻¹ := by
    have hd : N.g.Dom t r⁻¹ := by dominance only [hr.1, hr.2, hs]
    est [hr.1]
  exact hv.comp (f := Prod.snd) (x := (y, t)) Fits.snd_proj

/-- If `g−f` gains `r`, we gain `r` per path derivative on interpolation. -/
theorem path_sym {f g : ℋ (Y → Z)} (hr : Short r) (ht : unit t)
    (hf : N.g.Sym ⊤ f y c s)
    (hg : N.g.Sym ⊤ (g-f) y c (s*r)) :
    N.g.Sym ⊤ (fun z => path (f z.1) (g z.1) z.2) (y, t) (extra c r) s :=
  (extra_lift hf).add (((extra_snd hr ht).smul (extra_lift hg)).mono (by dominance only))

theorem path_sym_run {f : ℋ (Bool → Y → Z)} (hr : Short r) (ht : unit t)
    (hf : ∀ i, N.g.Sym ⊤ (run r i f) y c s) :
    N.g.Sym ⊤ (fun z => path (f false z.1) (f true z.1) z.2) (y, t) (extra c r) s := by
  refine path_sym hr ht (hf .atLeft) ?_
  apply (((Gauge.Sym.const (P := N.g) (Dom.refl (a := r))).smul (hf .slope)).mono
    (by dominance only)).congr
  evt [hr.1] with hr
  unfold run
  simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  exact EventuallyEq.rfl

/-- Bound the endpoints and divided difference. -/
theorem slide_run {f : ℋ (Y × ℝ → Z)}
    (h : ∀ t : ℋ ℝ, unit t → N.g.Sym ⊤ f (y, t) (extra c r) s)
    {g : ℋ (Bool → Y → Z)}
    (he : Ev (∀ z, g false z = f (z, 0) ∧ g true z = f (z, 1)))
    (i : Probe) :
    N.g.Sym ⊤ (run r i g) y c s := by
  cases i
  · exact (extra_slice (h _ unit_zero)).congr (he.mono fun h => .of_forall fun z => (h z).1)
  · exact (extra_slice (h _ unit_one)).congr (he.mono fun h => .of_forall fun z => (h z).2)
  · apply (((Gauge.Sym.const (Dom.refl (a := r⁻¹))).smul (slide h)).mono
      (by dominance only)).congr
    evt [he]
    exact Eventually.of_forall fun z => by simp [run, (he z).1, (he z).2]

theorem sym_average [CompleteSpace Z] {f : ℋ (Y × ℝ → Z)}
    (h : ∀ t : ℋ ℝ, unit t → N.g.Sym ⊤ f (y, t) (extra c r) s) :
    N.g.Sym ⊤ (fun z => ∫ t : ℝ in 0..1, f (z, t)) y c s := by
  have ht : ∀ t : ℋ ℝ, Ev (t ∈ Set.uIcc 0 1) → unit t := fun t ht => by
    simpa only [unit, Set.uIcc_of_le zero_le_one] using ht
  exact (sym_intervalIntegral
    (fun t ht' => (h t (ht t ht')).uc)
    (f := fun z t => f (z, t))
    (fun t ht' => extra_slice (h t (ht t ht')))).mono (by dominance only)

end

/-! ## Field secants -/

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p q r s δ : ℋ ℝ} {v w : ℋ (Bool → X 4 → Y)}

/-- Pair of fields with jet bounds at frequency scale `p`, size `r`.
Secant with scale `δ` obeys same bounds as values. -/
@[expose] def PairFull (δ p : ℋ ℝ) (v : ℋ (Bool → X 4 → Y)) (r : ℋ ℝ) : Prop :=
  ∀ i, Full p (run δ i v) r

omit [Run] in
theorem Echo.run_pair [Trial] {v : Bool → X 4 → Y} (h : ∀ k, Echo (v k)) (δ : ℝ) (i : Probe) :
    Echo (run δ i v) := by
  cases i
  · exact h _
  · exact h _
  · exact ((h true).sub (h false)).post (δ⁻¹ • ·) (smul_zero _)

namespace PairFull

theorem zeros : PairFull δ p (fun _ => fun _ => (0 : Y)) r :=
  fun i => Full.zero.congr (.all (run_zero δ i).symm)

theorem side (hv : PairFull δ p v r) (k : Bool) : Full p (v k) r := by
  cases k
  · exact hv .atLeft
  · exact hv .atRight

theorem echoes (hv : PairFull δ p v r) : Ev (∀ k, Echo (v k)) := by
  evt [(hv.side false).echo, (hv.side true).echo] with h j
  exact fun | false => h | true => j

theorem add (hv : PairFull δ p v r) (hw : PairFull δ p w r) :
    PairFull δ p (fun k => v k + w k) r :=
  fun i => ((hv i).add (hw i)).congr (.all (run_add ..).symm)

theorem sub (hv : PairFull δ p v r) (hw : PairFull δ p w r) :
    PairFull δ p (fun k => v k - w k) r :=
  fun i => ((hv i).sub (hw i)).congr (.all (run_sub ..).symm)

theorem mono (hv : PairFull δ p v r) (h : N.g.Dom r s) : PairFull δ p v s :=
  fun i => (hv i).mono h

theorem scale (hv : PairFull δ p v r) (h : N.g.Dom p q) : PairFull δ q v r :=
  fun i => (hv i).scale h

theorem congr (hv : PairFull δ p v r) (he : Ev (∀ k, v k = w k)) : PairFull δ p w r :=
  fun i => (hv i).congr (he.mono fun h => congrArg (run δ i) (funext h))

end PairFull

abbrev both (v : Bool → X 4 → Y) (z : X 4 × ℝ) : Y :=
  path (v false z.1) (v true z.1) z.2

theorem PairFull.path (hv : PairFull δ p v r) (hδ : Short δ)
    {x : ℋ (X 4)} (hx : Ev (x ≠ 0)) {t : ℋ ℝ} (ht : unit t) :
    N.g.Sym ⊤ (both v) (x, t) (extra (fun _ => p/len x) δ) r :=
  path_sym_run hδ ht fun i => (hv i).jet x hx

omit [Run] in
theorem path_sub (a b c d : Y) (t : ℝ) :
    path a b t - path c d t = path (a-c) (b-d) t := by
  simp only [path, smul_sub]
  abel

end

/-! ## Gap estimates -/

namespace Pulse

@[expose] def delta (g h k c : Jt ℝ) : Rows :=
  ∫ t : ℝ in 0..1, d (g + path h k t) - d (g+c)

section
variable [Cut] {u x : ℋ (X 4)}

omit [Cut] in
private theorem path_small {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : ℋ Y} {t : ℋ ℝ} (ht : unit t) (ha : N.g.Dom a (powN (-1)))
    (hb : N.g.Dom b (powN (-1))) :
    N.g.Dom (path a b t) (powN (-1)) := by
  have h : Ev (0 ≤ t) ∧ Ev (t ≤ 1) := ⟨Ev.mono ht And.left, Ev.mono ht And.right⟩
  exact ha.add (((Dom.refl (a := t)).smul (hb.sub ha)).trans (by dominance only [h]))

section
open scoped EvRW
variable {Y ι : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [Fintype ι] [Axes Y ι]
  {y : ℋ Y} {c : ℋ (ι → ℝ)} {r : ℋ ℝ}
  {g a b j : ℋ (Y → Jt ℝ)}

local notation "cost" => powN (-1)

/-- Taylor step between hard perturbations a,b at resolution r. -/
private theorem pair (hu : Here u) (hx : Ev (x ≠ 0))
    (he : Ev (g y = pulse (bg u) x))
    (hg : N.g.Sym ⊤ g y c 1)
    (ha : N.g.Sym ⊤ a y c cost) (hb : N.g.Sym ⊤ b y c cost)
    (hd : N.g.Sym ⊤ (b-a) y c r)
    (n : ℕ) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Jt ℝ → Z)
    (hf : ∀ j : ℋ (Jt ℝ), N.g.Dom j 1 →
      N.g.Dom (1 : ℋ ℝ) (met j).det → N.g.Sym ⊤ f j 1 1) :
    N.g.Sym ⊤ (fun z => f ((g+b) z) - (tape n f ((g+a) z)).evalAt ((g+a) z) ((g+b) z))
      y c (r^(n+1)) := by
  have budget : N.g.Dom cost 1 := by dominance only [N_facts]
  have h1 := ha.mono budget
  have h2 := hb.mono budget
  have res := taylor_step (f := f) n (hg.add h1).drift hd (h2.sub h1).drift ?_
  · simpa only [Pi.add_apply, Pi.sub_apply, add_add_sub_cancel] using res
  intro t ht
  simp only [Pi.sub_apply, add_assoc]
  have m := path_small ht ha.val hb.val
  apply hf _ (hg.val.add (m.trans budget))
  evrw [he]
  exact (hu.sound_pulse hx m).det

private theorem delta_sym (hu : Here u) (hx : Ev (x ≠ 0))
    (he : Ev (g y = pulse (bg u) x))
    (hg : N.g.Sym ⊤ g y c 1)
    (ha : N.g.Sym ⊤ a y c cost) (hb : N.g.Sym ⊤ b y c cost)
    (hj : N.g.Sym ⊤ j y c cost)
    (hda : N.g.Sym ⊤ (a-j) y c r) (hdb : N.g.Sym ⊤ (b-j) y c r) :
    N.g.Sym ⊤ (fun z => delta (g z) (a z) (b z) (j z)) y c r := by
  apply sym_average (r := 1)
    (f := fun z => d (g z.1 + path (a z.1) (b z.1) z.2) - d (g z.1 + j z.1))
  intro t ht
  have hs : Short 1 := ⟨.all zero_lt_one, .refl⟩
  have h := pair (g := fun z => g z.1) hu hx he (extra_lift hg) (extra_lift hj)
    (path_sym hs ht ha ((hb.sub ha).mono (by dominance only)))
    (r := r) ?_ 0 d (fun _ => d_est)
  · simpa only [tape_zero_evalAt, zero_add, pow_one, Pi.add_apply] using h
  apply (path_sym hs ht hda ((hdb.sub hda).mono (by dominance only))).congr
  evt []
  refine Eventually.of_forall fun z => ?_
  simpa [path] using path_sub (a z.1) (b z.1) (j z.1) (j z.1) z.2

end
end

section
variable [Cut] [Trial]

@[expose] def deltaF (u : X 4) (a b c : Field) (x : X 4) : Rows :=
  delta (pulse (bg u) x) (a x) (b x) (c x)

end

variable [Cut] {u : ℋ (X 4)} {p δ : ℋ ℝ}

structure Arena (u : ℋ (X 4)) (δ p : ℋ ℝ) : Prop where
  here : Here u
  short : Short δ
  large : N.g.Dom freq p

abbrev Hard (δ p : ℋ ℝ) (a : ℋ (Bool → Field)) : Prop := PairFull δ p a (powN (-1))

namespace Arena
variable {a b c : ℋ (Bool → Field)} {r : ℋ ℝ}

theorem bg_echo (h : Arena u δ p) : Ev (Echo (pulse (bg u))) :=
  (h.here.pulse_bg h.large).echo

/-- Use `slide_run` (for the secant), `sym_average` (for the FTC coefficient),
`pair` (coefficient difference by Taylor). -/
theorem delta_pair (h : Arena u δ p)
    (ha : Hard δ p a) (hb : Hard δ p b) (hc : Hard δ p c)
    (hda : PairFull δ p (fun k => a k - c k) r)
    (hdb : PairFull δ p (fun k => b k - c k) r) :
    PairFull δ p (fun k => deltaF u (a k) (b k) (c k)) r := by
  intro i
  constructor
  · evt [ha.echoes, hb.echoes, hc.echoes, h.bg_echo] with ha hb hc hg
    exact Echo.run_pair (fun k => ((hg.pair (ha k)).pair ((hb k).pair (hc k))).post
      (fun z => delta z.1.1 z.1.2 z.2.1 z.2.2) (by simp [delta, path])) _ _
  intro x hx
  apply slide_run (f := fun z => delta (pulse (bg u) z.1) (both a z) (both b z) (both c z)) ?_
    (.all (by simp [deltaF, both, path_zero, path_one]))
  intro t ht
  exact delta_sym h.here hx (.all rfl)
    (extra_lift ((h.here.pulse_bg h.large).jet x hx))
    (ha.path h.short hx ht) (hb.path h.short hx ht) (hc.path h.short hx ht)
    ((hda.path h.short hx ht).congr (.all (Eventually.of_forall fun _ => path_sub ..)))
    ((hdb.path h.short hx ht).congr (.all (Eventually.of_forall fun _ => path_sub ..)))

theorem gap_pair (h : Arena u δ p) (ha : Hard δ p a) :
    PairFull δ p (fun k => gapF u (a k)) (powN (-1)) := by
  apply (h.delta_pair ha ha PairFull.zeros (ha.sub .zeros) (ha.sub .zeros)).congr
  evt []
  intro k
  ext x
  simp [gapF, gap, deltaF, delta, path]

theorem rem_pair (h : Arena u δ p) (ha : Hard δ p a) :
    PairFull δ p (fun k => remF u (a k)) (powN (-4)) := by
  intro i
  constructor
  · evt [ha.echoes, h.bg_echo] with ha hg
    exact Echo.run_pair (fun k => (hg.pair (ha k)).post
      (fun z => remainder z.1 z.2) (by simp [remainder, dE, quad, cub])) _ _
  intro x hx
  apply slide_run (f := fun z => remainder (pulse (bg u) z.1) (both a z)) ?_
    (.all (by simp [remF, both, path_zero, path_one]))
  intro t ht
  have b := ha.path h.short hx ht
  have e := pair (g := fun z => pulse (bg u) z.1) (y := (x, t)) h.here hx (.all rfl)
    (extra_lift ((h.here.pulse_bg h.large).jet x hx))
    (a := 0) .zero b (b.sub .zero) 3 E (fun _ => E_est)
  simp only [remainder_tape]
  simp only [Pi.add_apply, Pi.zero_apply, add_zero] at e
  exact e.mono (by dominance only [N_facts])

end Arena

/-! ## Fundamental-theorem estimate -/

open ContinuousLinearMap

section
omit [Cut] [Run]

-- Hide the large finite sum from whnf under coercions.

private theorem contraction (ι : Type) [Fintype ι] :
    ∃ C : (ι → ℝ) →L[ℝ] (ι → Mat 4) →L[ℝ] Mat 4,
      ∀ u f, C u f = ∑ i, u i • f i := by
  refine ⟨∑ i, (lsmul ℝ ℝ).bilinearComp (proj i) (proj i), fun u f => ?_⟩
  simp only [sum_apply]
  rfl

def contract : Jt ℝ →L[ℝ] Rows →L[ℝ] Mat 4 :=
  (contraction Slot).choose

theorem contract_eq (u : Jt ℝ) (f : Rows) :
    contract u f = ∑ i, u i • f i :=
  (contraction Slot).choose_spec u f

theorem contract_d (u g : Jt ℝ) : contract u (d g) = dE g u := by
  simp only [contract_eq, dE, cx_real]

theorem step_identity {g a b : Jt ℝ} (c : Jt ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, (met (g + path a b t)).det ≠ 0) :
    jump g b - jump g a - contract (b-a) (gap g c) =
    contract (b-a) (delta g a b c) := by
  rw [← Set.uIcc_of_le zero_le_one] at h
  let F (t : ℝ) := g + path a b t
  have hd (t) : HasDerivAt F (b-a) t := by
    unfold F path
    simpa using ((((hasDerivAt_id' t).smul_const (b-a)).const_add a).const_add g)
  have hc : ContinuousOn (fun t => d (F t)) (Set.uIcc 0 1) := fun t ht =>
    ((d_smooth (h t ht)).continuousAt.comp (f := F) (hd t).continuousAt).continuousWithinAt
  have hE (t) (ht : t ∈ Set.uIcc 0 1) :
      HasDerivAt (E ∘ F) (contract (b-a) (d (F t))) t := by
    rw [contract_d, ← fderiv_E]
    exact ((E_smooth (h t ht)).diff le_top).hasFDerivAt.comp_hasDerivAt t (hd t)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt hE
    ((contract (b-a)).continuous.comp_continuousOn hc).intervalIntegrable
  rw [intervalIntegral_comp_comm _ hc.intervalIntegrable] at e
  simp only [Function.comp_apply, F, path_one, path_zero] at e
  rw [gap, delta, intervalIntegral.integral_sub hc.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul, map_sub (contract (b-a)),
    map_sub (contract (b-a)), e,
    contract_d _ g, (dE_linear g).map_sub]
  unfold jump
  abel

end

/-- The error per dyadic nonlinear increment in pulse units. -/
@[expose] def step [Trial] (u : X 4) (a b c : Field) (x : X 4) : Mat 4 :=
  jump (pulse (bg u) x) (b x) - jump (pulse (bg u) x) (a x) -
    contract (b x-a x) (gapF u c x)

private theorem event_step (hu : Here u)
    {a b c : ℋ Field} (ha : Full p a (powN (-1))) (hb : Full p b (powN (-1))) :
    Ev (∀ x, step u a b c x = contract (b x-a x) (deltaF u a b c x)) := by
  refine Ev.forall_iff.mpr fun x => ?_
  by_cases hx : Ev (x = 0)
  · evt [ha.echo, hb.echo, hx] with ha hb hx
    simp [step, hx, ha.1, hb.1]
  have hx' : Ev (x ≠ 0) := Ev.not_iff.mpr hx
  have h : Ev (∀ t ∈ Set.Icc (0:ℝ) 1,
      (met (pulse (bg u) x + path (a x) (b x) t)).det ≠ 0) :=
    Ev.forall_imp.mpr fun t ht =>
      (hu.sound_pulse hx' (path_small ht (ha.sup x hx') (hb.sup x hx'))).temporal.mono
        fun h => h.lorentz.det
  evt [h]
  dsimp only [step, gapF, deltaF]
  exact step_identity _ h

end Pulse

theorem Scaled.bilin_pair {Y Y' Z : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {t : ℝ} {p δ r s : ℋ ℝ} {a : ℋ (Bool → X 4 → Y)} {b : ℋ (Bool → X 4 → Y')}
    (ha : ∀ i, Scaled t p (run δ i a) r)
    (hb : PairFull δ p b s)
    (B : Y →L[ℝ] Y' →L[ℝ] Z) (ht : ∃ i : ℕ, t = i) (i : Probe) :
    Scaled t p (run δ i (fun k x => B (a k x) (b k x))) (r*s) := by
  cases i with
  | atLeft => exact (ha .atLeft).bilin (hb .atLeft) B ht
  | atRight => exact (ha .atRight).bilin (hb .atRight) B ht
  | slope =>
    apply (((ha .atRight).bilin (hb .slope) B ht).add
      ((ha .slope).bilin (hb .atLeft) B ht)).congr
    evt []
    funext x
    simp [run, ← smul_add]

namespace Pulse
variable [Cut] {u : ℋ (X 4)} {p δ : ℋ ℝ}

/-- Cost of the fundamental-theorem remainder at both levels, including secants.
Differences from `c` estimate the gaps between coefficients. -/
theorem Arena.step_scaled (h : Arena u δ p)
    {t : ℝ} (ht : ∃ i : ℕ, t = i)
    {a b c : ℋ (Bool → Field)} {r s : ℋ ℝ}
    (ha : Hard δ p a) (hb : Hard δ p b) (hc : Hard δ p c)
    (hda : PairFull δ p (fun k => a k - c k) r)
    (hdb : PairFull δ p (fun k => b k - c k) r)
    (hd : ∀ i, Scaled t p (run δ i (fun k => b k - a k)) s) (i : Probe) :
    Scaled t p (run δ i (fun k => step u (a k) (b k) (c k))) (s*r) := by
  apply (Scaled.bilin_pair hd (h.delta_pair ha hb hc hda hdb) contract ht i).congr
  have he (k : Bool) := event_step (c := c k) h.here (ha.side k) (hb.side k)
  evt [he false, he true] with hf ht
  dsimp only [Pi.sub_apply]
  symm
  exact congrArg (run δ i) (funext fun | false => funext hf | true => funext ht)

end Pulse

namespace Pulse

omit [Run]
variable [Cut] [Trial]

theorem step_eq (u : X 4) (a b c : Field) :
    freq^2 • step u a b c =
      nonlinear u b - nonlinear u a -
        freq^2 • (fun x => contract (b x-a x) (gapF u c x)) := by
  funext x
  simp only [step, nonlinear, Pi.sub_apply, Pi.smul_apply, smul_sub]

theorem step_zero (u : X 4) (a b : Field) :
    freq^2 • step u a b 0 = nonlinear u b - nonlinear u a := by
  rw [step_eq]
  funext x
  simp [gapF, gap]

end Pulse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close
