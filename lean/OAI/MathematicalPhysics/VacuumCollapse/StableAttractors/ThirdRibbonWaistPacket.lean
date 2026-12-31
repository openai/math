module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonWaistPotential
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Shutter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinChief
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcOnFiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Packet from annular waist

Implementation file.

Construct incoming beam with prescribed real circular waist via backward propagation.
Lin chief/replay results show diffraction and that the actual leading packet `shot`
has the correct waist to negligible error. To focus the geometry by controlling
derivatives of a map over a short but nontrivial time interval, we also need the
time derivative there. The pointwise Fermi identities imply the real time derivative
is tiny on the waist slice. A single mean value estimate in time thus gives a sharp
comparison of intensity and its derivative to the annular model on our whole slab.
Main lemmas: `WC.incomingOK`, `WC.dispersed`, `WC.shot_diff`, `WC.intensity_twin`.

Here our slab `Disk` covers transverse coordinates up to ℓ^.88 (a little larger than
the beam), and |t| ≤ ℓ. We mostly use two derivative costs: the core costs (ℓ⁻¹ in
transverse directions, R otherwise) consistent with propagation, and the "hollow"
costs (also ℓ⁻¹ in time) consistent with restricting to this slab.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate
namespace Ribbon.Test
open scoped Dominance
open Gauge Filter Set Topology ER Profile WaistGeom

variable {P ι E F κ : Type} {N : ℕ}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [axP : Axes P ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Route coordinate wires or constants; no cost condition needed on a constant. -/
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Fits.route {G : Gauge} {k : ℕ∞} {m : Mask ι} {p : ℋ P}
    {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {f : ℋ (P → E)} [Fintype κ]
    (h : ∀ j, (∃ i, (∀ [Cur], d j = c i) ∧ ∀ [Cur] y, Axes.coord j (f y) = Axes.coord i y) ∨
        (∃ r : ℋ ℝ, ∀ [Cur] y, Axes.coord j (f y) = r)) :
    G.Fits k f p c d m := by
  refine Fits.of_scaled ?_ fun j => ?_
  · have hc : UCAt k (fun y => Axes.repr E (f y)) p := by
      refine UCAt.pi fun j => ?_
      change UCAt k (fun y => Axes.coord j (f y)) p
      rcases h j with ⟨i, _, e⟩ | ⟨r, e⟩ <;> simp only [e]
      · exact .of_ev (.all (Axes.coord i).contDiff.contDiffAt)
      · exact UCAt.const _
    simpa using hc.clm (Axes.repr E).symm.toContinuousLinearMap
  rcases h j with ⟨i, hc, e⟩ | ⟨r, e⟩
  · simp only [e, hc]; exact Fits.id.scaled i
  · simp only [e]; exact Drift.const _

variable (T : Test ι)

-- Symbol and Fits bounds with parameter-plus-fibre as the domain,
-- hence using the left mask (squarefree in parameters here).

abbrev JS (p : ℋ P) (x : ℋ E) (c : ℋ (κ → ℝ)) (s : ℋ ℝ) (f : ℋ (P × E → F)) :=
  T.K.g.Sym ⊤ f (p, x) (Sum.elim (T.w 0) c) s Mask.simple.left

abbrev JF {μ : Type} [Axes F μ] (p : ℋ P) (x : ℋ E)
    (c : ℋ (κ → ℝ)) (d : ℋ (μ → ℝ)) (f : ℋ (P × E → F)) :=
  T.K.g.Fits ⊤ f (p, x) (Sum.elim (T.w 0) c) d Mask.simple.left

/-- Waist context: basic hypotheses, without Fermi. -/
structure WC (p : ℋ P) (g : ℋ (P → Tube)) (a : ℋ (P → Ann N)) : Prop
    extends T.Shuttered where
  geo : T.Geometry p g
  ann : T.AnnOK p a

abbrev coreCap [Cur] := T.s.core T.R

abbrev peak [Cur] := T.s.lam / Real.sqrt T.s.ℓ / Real.sqrt T.s.r

abbrev amp [Cur] (x : X 4) := T.s.dt (x 3) * T.peak * T.taper (x 0)

variable {T} {p : ℋ P} {g : ℋ (P → Tube)} {a : ℋ (P → Ann N)}
  {u t : ℋ ℝ} {x : ℋ (X 4)}

lemma u_fit : T.JF p x T.coreCap (fun _ => T.R) (fun z => z.2 0) :=
  Fits.route fun _ => .inl ⟨.inr 0, rfl, fun _ => rfl⟩

lemma init_fit : T.JF p x T.coreCap (Fin.init T.coreCap) (fun z => Fin.init z.2) :=
  Fits.route fun i => .inl ⟨.inr (Fin.castSucc i), rfl, fun _ => rfl⟩

lemma key_fit : T.JF p x T.coreCap (fun _ => T.R) (fun z => axisKey z.2) :=
  Fits.route fun
    | .inl _ => .inl ⟨.inr 0, rfl, fun _ => rfl⟩
    | .inr _ => .inl ⟨.inr 3, rfl, fun _ => rfl⟩

lemma snoc_fit (y : ℋ (X 3)) (t r : ℋ ℝ) :
    T.K.g.Fits ⊤ (fun z : P × X 3 => (Fin.snoc z.2 t : X 4)) (p, y)
      (Sum.elim (T.w r) (Fin.init T.coreCap)) T.coreCap Mask.simple.left := by
  refine Fits.route fun i => ?_
  cases i using Fin.lastCases with
  | last => exact .inr ⟨t, fun _ => rfl⟩
  | cast i => exact .inl ⟨.inr i, rfl, fun z => by simp⟩

/-! ## Boundary data for the paraxial equation -/

namespace WC
variable (h : T.WC p g a)
include h

lemma peak_pos : Ev (0 < T.peak) := by
  unfold peak
  dominance only [h.sep, h.lam_pos]

lemma taper_pos (u : ℋ ℝ) :
    Ev (0 < T.taper u) ∧ T.K.g.Dom (T.taper u) 1 := by
  have : Ev (T.s.ℓ ^ 1000 ≤ T.taper u ∧ T.taper u ≤ 1) :=
    h.taper_mag.mono fun h => h _
  obtain ⟨hl, hr⟩ := Ev.and_iff.mp this
  have hp : Ev (0 < T.taper u) := by
    evt [hl, h.ℓ_pos] with hl hp
    exact (pow_pos hp _).trans_le hl
  exact ⟨hp, by dominance only [hp, hr]⟩

omit h in
lemma dt_pos (s : Span) (t : ℝ) : 0 < s.dt t :=
  Real.rpow_pos_of_pos (Real.exp_pos _) _

omit h in
lemma dt_zero (s : Span) : s.dt 0 = 1 := by simp [Span.dt, Span.d]

private lemma axial : Axial T.amp := by
  evt [h.peak_pos, h.taper_mag, h.ℓ_pos] with hp ht hl
  intro x
  exact ⟨mul_pos (mul_pos (dt_pos _ _) hp)
    ((pow_pos hl _).trans_le (ht _).1), rfl⟩

private lemma both : T.BothWays ((g p).ttLead T.s) T.amp := by
  intro u r t hr ht
  change T.K.g.Dom _ (T.s.dt t * T.peak * T.taper u / (T.s.dt r * T.peak * T.taper u))
  refine (show T.K.g.Dom _ (T.s.dt t / T.s.dt r) from h.geo.tt hr ht).trans ?_
  dominance only [h.peak_pos, h.taper_pos u]

lemma shutter :
    T.JS p x T.coreCap (T.taper (x 0)) (fun z => Shutter.χ T.s.r (z.2 0)) ∧
    T.JS p x T.coreCap (T.taper (x 0)^2 / T.s.r) (fun z => Shutter.W T.s.r (z.2 0)) := by
  have hf := u_fit (T := T) (p := p) (x := x)
  have hr := Shutter.reg h.good
  have he : T.K.g.Dom (Shutter.T T.s.r T.s.ℓ (x 0)) (T.taper (x 0)) :=
    Dom.refl.congr_right (by evt [h.taper_eq] with h; rw [h])
  have hc (i : Unit) : T.K.g.Dom T.s.r⁻¹ T.R := by dominance only [h.sep]
  constructor
  · refine Sym.comp (g := Shutter.χ T.s.r) ?_ hf
    exact ((hr.χ_sym _).cost hc).mono he
  · refine Sym.comp (g := Shutter.W T.s.r) ?_ hf
    exact ((hr.W_sym _).cost hc).mono (by
      dsimp only
      dominance +defeq only [he])

lemma xx_sym {ρ : ℋ ℝ} (hx : T.K.g.Dom (xx x) ρ) (hr : T.K.g.Dom T.s.ℓ ρ) :
    T.JS p x T.coreCap ρ (fun z => xx z.2) := by
  refine Sym.pi fun i => Sym.fibreCoord (tx i) ?_ (hx.clm (Axes.coord i))
  simp only [coreCap, Span.core, ixt_tx]
  dominance +defeq only [hr, h.ℓ_pos]

lemma dy_est {b : ℋ ℝ} (hb : T.K.g.Dom (1 : ℋ ℝ) b)
    (hx : T.K.g.Dom (xx x) (T.s.ℓ * b)) :
    T.JS p x T.coreCap b (fun z => dy T.s z.2) := by
  have hz := h.xx_sym hx (by dominance only [hb])
  exact ((Sym.const (Dom.refl (a := T.s.ℓ⁻¹))).smul hz).mono (by dominance)

variable [fι : Fintype ι]
include fι

lemma coefficients_c (hx : T.Label (x 0)) :
    T.JS p x T.coreCap (T.s.ℓ ^ (0.015:ℝ)) (fun z => (a z.1).c (z.2 0)) :=
  u_fit.wire (h.ann.c _ hx)

lemma coefficients (hx : T.Label (x 0)) :
    T.JS p x T.coreCap 1 (fun z => coeff (a z.1) (z.2 0)) := by
  refine Sym.pi ?_
  intro i
  cases i using Fin.cases with
  | zero => exact h.ann.w.liftLeft
  | succ i =>
    simp only [coeff, Fin.cons_succ]
    exact ((h.coefficients_c hx).apply i).mono (by dominance only [h.sep])

omit h fι in
lemma rotate {f : ℋ (P → X 2)} {O : ℋ (P → Mat 2)} {c : ℋ (ι → ℝ)} {m : Mask ι} {s : ℋ ℝ}
    {G : Gauge} (hO : G.Sym ⊤ O p c 1 m) (hf : G.Sym ⊤ f p c s m) :
    G.Sym ⊤ (fun z => (O z).tp.mv (f z)) p c s m := by
  refine Sym.pi fun i => ?_
  unfold Mat.mv
  refine Sym.sum _ fun j _ => ?_
  exact (((hO.apply j).apply i).mul (hf.apply j)).mono (by dominance)

omit h fι in
lemma dy_cont (s : Span) : Continuous (dy s) := by
  unfold dy xx; fun_prop

omit fι in
lemma waist_zero_r2 (hx : Ev (r2 (dy T.s x) < 4 ∨ 16 < r2 (dy T.s x))) :
    Ev ((fun z : P × X 4 => (a z.1).waist T.s (z.2 0) (xx z.2)) =ᶠ[𝓝 (p, x)] (fun _ => 0)) := by
  evt [hx, h.ann.orth] with hx ho
  have hc : ContinuousAt (fun z : P × X 4 => r2 (dy T.s z.2)) (p, x) :=
    (r2_reg _).continuousAt.comp ((dy_cont T.s).comp continuous_snd).continuousAt
  have hi : ∀ᶠ z : P × X 4 in 𝓝 (p, x), shell (r2 (dy T.s z.2)) = 0 := by
    rcases hx with hx | hx
    · exact (hc.eventually (gt_mem_nhds hx)).mono fun _ he => shell_inner he.le
    · exact (hc.eventually (lt_mem_nhds hx)).mono fun _ he => shell_outer he.le
  filter_upwards [hi, (continuous_fst.tendsto (p, x)).eventually ho] with z hz ho
  simp only [dy] at hz
  simp only [Ann.waist, Ann.normProfile, Ann.profile, shape,
    r2_mv (O := (a z.1).O.tp) (orth_tp ho), hz, zero_mul, mul_zero]

-- Arbitrary target size: only need compare on the shuttered beam support.

private lemma waist_est {r : ℋ ℝ} (hx : T.Label (x 0))
    (hr : Ev (|x 0| ≤ T.s.r / 2) → T.K.g.Dom (xx x) T.s.ℓ →
      T.K.g.Dom (T.peak * T.taper (x 0)) r) :
    T.JS p x T.coreCap r (fun z => (a z.1).waist T.s (z.2 0) (xx z.2)) := by
  by_cases hu : Ev (|x 0| ≤ T.s.r / 2)
  swap
  · refine Sym.zero.congr ?_
    evt [Ev.not_iff.mpr hu, h.r_pos] with hx hr
    have hc : ContinuousAt (fun z : P × X 4 => |z.2 0|) (p, x) := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (not_le.mp hx))] with z hz
    simp only [Ann.waist, Ann.normProfile, Shutter.χ_eq_zero hr hz.le, zero_mul, mul_zero]
  by_cases hy : Ev (r2 (dy T.s x) ≤ 16)
  swap
  · exact Sym.zero.congr (h.waist_zero_r2
      ((Ev.not_iff.mpr hy).mono fun hz => .inr (not_le.mp hz)))
  have hxx : T.K.g.Dom (xx x) T.s.ℓ := by
    have hb : Ev (‖T.s.ℓ⁻¹ • xx x‖^2 ≤ 16) := hy.mono fun hz => (r2_ge _).trans hz
    dominance only [hb, h.ℓ_pos]
  refine Sym.mono ?_ (hr hu hxx)
  have hs := shape_sym (r := 4) (h.coefficients hx)
    (rotate h.ann.O.liftLeft (h.dy_est Dom.refl (by dominance only [hxx]))) (by
      evt [hy, h.ann.orth] with hy ho
      dsimp only
      apply le_of_sq_le_sq _ (by norm_num)
      refine (r2_ge _).trans ?_
      rw [r2_mv (O := (a p).O.tp) (orth_tp ho.self_of_nhds)]
      exact hy.trans (by norm_num))
  exact (Sym.const Dom.refl).mul ((h.shutter.1.mul hs).mono (by dominance))

omit fι h in
lemma snoc_xx (y : X 3) (t : ℝ) : xx (Fin.snoc y t) = X.tail y := by
  ext i; fin_cases i <;> rfl

private lemma short : T.Bdry p (fun v => (a v).short T.s) 0 T.amp := by
  intro y hy j
  let x : ℋ (X 4) := Fin.snoc y 0
  have hx : T.Label (x 0) := hy.mono fun hy => hy.1
  have hw : T.JS p x T.coreCap (T.amp x * (T.s.rc x * T.s.rh x) ^ j)
      (fun z => (a z.1).waist T.s (z.2 0) (xx z.2)) := by
    refine h.waist_est hx fun hu hxx => ?_
    have he : Ev (max (|x 0| - T.s.r) 0 = 0) := by
      evt [hu, h.r_pos] with hu hp; exact max_eq_right (by linarith only [hu, hp])
    unfold amp
    change T.K.g.Dom _ (T.s.dt 0 * _ * _ * _)
    have hc : T.K.g.Dom (1 : ℋ ℝ) (T.s.rc x) := by
      unfold Span.rc; dominance +zeta +defeq only [he, h.sep, hxx]
    have hr : T.K.g.Dom (1 : ℋ ℝ) (T.s.rh x) := by
      unfold Span.rh; dominance only [h.sep, hxx]
    simp only [dt_zero, one_mul]
    dominance +zeta +defeq only [hc, hr]
  refine (((snoc_fit y 0 0).wire hw).clm Complex.ofRealCLM).congr ?_
  evt []
  exact Eventually.of_forall fun z => by
    dsimp only [Ann.short]; rw [snoc_xx]; rfl

/-! ## Propagation and replay -/

lemma ready : T.Ready p (fun v => (g v).ttLead T.s) := h.geo.ready_tt h.toValid

private lemma circular : T.Circular p (fun v => (g v).ttLead T.s) :=
  h.geo.circular h.toValid

private lemma direct_results :
    T.Mode p (fun v => (a v).direct T.s (g v)) (fun x => T.amp x * T.R ^ 100) ∧
    (∀ n : ℕ, T.Bdry p (fun v y => (a v).direct T.s (g v) (Fin.snoc y 0) - (a v).short T.s y) 0
      (fun x => T.amp x * T.K.val ^ (-(n : ℤ)))) ∧
    ∀ x : ℋ (X 4), T.In x →
      Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), ∀ ψ : ℝ,
        ((g z.1).ttLead T.s).apply T.s
          (fun v => ph v.2 * (a z.1).direct T.s (g z.1) v.1) (z.2, ψ) = 0) :=
  h.ready.chief h.toValid h.circular h.waistTime h.axial (.inr ⟨h.uniform, h.both⟩) h.short

variable {lift : ℋ (P → Four ℂ)}

omit fι h in
private lemma chief_eq (a : Ann N) (s : Span) (g : Tube) (L : Four ℂ) :
    g.chief s (a.incoming s g L) =
      (g.ttLead s).chief s s.lo (fun y => a.direct s g (Fin.snoc y s.lo)) := by
  unfold Tube.chief
  congr 1
  funext y
  dsimp only [Ann.incoming, Ann.early]
  rw [Complex.real_smul, mul_div_cancel₀]
  exact_mod_cast (dt_pos s s.lo).ne'

private lemma replay (n : ℕ) :
    T.Mode p (fun v x =>
      (g v).chief T.s ((a v).incoming T.s (g v) (lift v)) x - (a v).direct T.s (g v) x)
      (fun x => T.amp x * T.K.val ^ (-(n : ℤ))) := by
  simp only [chief_eq]
  exact h.ready.chief_replay h.toValid h.circular h.waistTime h.axial h.uniform h.both h.short n

omit fι in
lemma peak_size : T.K.g.Dom T.peak (T.s.ℓ ^ (1.5:ℝ) * T.R) := by
  unfold peak Span.lam
  dominance only [h.sep]

private lemma early (y : ℋ (X 3)) (hy : Ev (T.s.Cross (Fin.snoc y T.s.lo))) (k : ℕ) :
    let x : ℋ (X 4) := Fin.snoc y T.s.lo
    T.J p (fun v => (a v).early T.s (g v)) y T.s.lo (Fin.init T.coreCap)
      (T.peak * T.taper (x 0) * T.R ^ 100 * (T.s.rc x * T.s.rh x) ^ k) := by
  intro x
  have hx : T.In x := ⟨hy, h.lo⟩
  have hw := (snoc_fit y T.s.lo T.s.lo).wire (h.direct_results.1 x hx k)
  refine (((Sym.const (Dom.refl (a := (T.s.dt T.s.lo)⁻¹))).smul hw).mono ?_).congr ?_
  · unfold amp
    change T.K.g.Dom ((T.s.dt T.s.lo)⁻¹ * (T.s.dt T.s.lo * _ * _ * _ * _)) _
    dominance! only
  evt []
  exact Eventually.of_forall fun z => by
    simp [Ann.early, Complex.real_smul, div_eq_mul_inv, mul_comm]

lemma incomingOK (hl : T.LiftOK p lift) :
    T.IncomingOK p (fun v => (a v).incoming T.s (g v) (lift v)) := by
  constructor
  · intro y hy k
    refine Sym.pi fun i => ?_
    unfold LiftOK at hl
    refine (((hl.apply i).cost (h.uniform h.waistTime h.lo)).liftLeft.mul (h.early y hy k)).mono ?_
    dsimp only [inRad]
    dominance +defeq only [h.sep, h.peak_size]
  · intro y hy k
    refine (h.early y hy k).mono ?_
    dsimp only [inRad]
    dominance +defeq only [h.sep, h.peak_size]
  · exact fun _ _ _ => Sym.zero

/-! ## Diffraction -/

private lemma short_diff (hu : T.Label u) (y : ℋ (X 2)) (n : ℕ) :
    T.K.g.Sym ⊤ (fun z => (a p).short T.s (Fin.cons u (T.s.ℓ • z)))
      y (fun _ => 1) (T.peak / (1 + ‖y‖)^n) := by
  let x : ℋ (X 4) := ixt u (T.s.ℓ • y) 0
  have hw : T.JS p x T.coreCap (T.peak / (1 + ‖y‖)^n)
      (fun z => (a z.1).waist T.s (z.2 0) (xx z.2)) := by
    refine h.waist_est hu fun _ hb => ?_
    simp only [x, xx_ixt] at hb
    dominance! only [hb, h.ℓ_pos, h.taper_pos (x 0)]
  have hf : T.K.g.Fits ⊤ (fun z => ixt u (T.s.ℓ • z) 0) y (fun _ => 1) T.coreCap := by
    refine Fits.of_inv ?_
    intro i
    cases i using tx_cases with
    | zero => exact Drift.const _
    | last => exact Drift.const _
    | tx i =>
      simp only [Axes.coord_pi, ixt_tx, Pi.smul_apply, coreCap, Span.core, inv_inv]
      refine Drift.of_linear (T.s.ℓ • (Axes.coord i : X 2 →L[ℝ] ℝ)) ?_
      intro j
      simp only [smul_apply, Axes.coord_axis, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      split <;> dominance
  refine ((hw.onFiber.comp (f := fun z => ixt u (T.s.ℓ • z) 0) hf).clm
    Complex.ofRealCLM).congr ?_
  evt []
  exact Eventually.of_forall fun z => by
    rfl

omit fι in
lemma pow20 : ∃ n : ℕ, T.K.g.Dom (T.K.val ^ (-(n : ℤ))) (T.s.ℓ ^ 20) := by
  obtain ⟨b, hb⟩ := h.good.ℓ_inv
  obtain ⟨n, hn⟩ := exists_nat_gt (20*b)
  exact ⟨n, by dominance only [hb, hn, h.ℓ_pos]⟩

lemma dispersed (L : ℋ (Four ℂ)) :
    T.Dispersed (g p) ((g p).chief T.s ((a p).incoming T.s (g p) L)) := by
  intro u t ht
  have hu : T.Label u := ht.label
  have hs := h.axisPt_in hu h.waistTime
  have bw := h.geo.tt hs ht
  -- Waist depth factor dt(0) = 1
  obtain ⟨D, v, hD, hj, hb, hv, hn, hd⟩ :=
    h.ready.diffraction h.toValid (W := T.s.dt t) hs ht (bw.trans (by
      change T.K.g.Dom (T.s.dt t / T.s.dt 0) _
      simp only [dt_zero, div_one]; exact Dom.refl)) (h.short_diff hu)
  -- Transfer from direct propagation by replay (paying for the diffraction weight F).
  refine ⟨D, v, hD, hj, hb, hv, hn, fun y hy => ?_⟩
  have hy' := h.xx_bd hy
  simp only [xx_ixt] at hy'
  have hz : T.K.g.Dom y T.s.ℓ⁻¹ := by dominance only [hy', h.ℓ_pos]
  have hdot : T.K.g.Dom (v ⬝ᵥ y) T.s.ℓ⁻¹ := by
    simp only [dotProduct, Fin.sum_univ_two]
    apply Dom.add <;>
      exact ((hn.clm (Axes.coord _)).mul (hz.clm (Axes.coord _))).trans (by dominance)
  let F : ℋ ℝ := 1 + (v ⬝ᵥ y)^2 + (‖y‖ / T.s.B)^2
  let x : ℋ (X 4) := ixt u (T.s.ℓ • y) t
  obtain ⟨n, he⟩ := h.pow20
  have err := (h.replay (lift := fun _ => L) n x hy 0).val
  simp only [pow_zero, mul_one] at err
  change T.K.g.Dom ((g p).chief T.s ((a p).incoming T.s (g p) L) x -
    (a p).direct T.s (g p) x)
    (T.s.dt t * T.peak * T.taper u * T.K.val ^ (-(n:ℤ))) at err
  have direct : T.K.g.Dom (‖(a p).direct T.s (g p) x‖^2)
      ((T.peak * T.s.dt t)^2 / D / F) := hd y trivial
  have hp : Ev (0 < F) := by evt []; unfold F; positivity
  have hf : T.K.g.Dom F (T.s.ℓ⁻¹ ^ 2) := by
    unfold F; dominance +defeq only [hdot, hz, h.sep]
  have ans : T.K.g.Dom (‖(g p).chief T.s ((a p).incoming T.s (g p) L) x‖^2)
      ((T.peak * T.s.dt t)^2 / D / F) := by
    dominance +defeq only [err, direct, hp, hD, he, h.sep, hb, hf, h.taper_pos u]
  refine ans.congr_right ?_
  evt []
  dsimp only [F, peak]; ring

end WC

/-! ## Dependence of incoming data only on tube germs -/

lemma early_vanish (a : Ann N) {s : Span} (g : Tube) {y : X 3}
    (hr : 0 < s.r) (hy : s.r / 2 ≤ |y 0|) :
    a.early s g y = 0 := by
  have hd : a.direct s g (Fin.snoc y s.lo) = 0 := by
    refine Lead.chief_zero _ s _ _ fun x _ => ?_
    have e : (Fin.snoc y s.lo : X 4) 0 = y 0 := rfl
    simp [Ann.short, Ann.waist, Ann.normProfile, e, Shutter.χ_eq_zero hr hy]
  rw [Ann.early, hd, zero_div]

lemma Agree.same_incoming (hT : T.Shuttered) (hg : T.Geometry p g)
    {g' : ℋ (P → Tube)} (he : T.Agree p g g') (N : ℕ) :
    Ev (∀ a : Ann N, ∀ L, a.incoming T.s (g p) L = a.incoming T.s (g' p) L) := by
  have ray : Ev (∀ u, |u| ≤ 8*T.s.r → ∀ t ∈ uIcc 0 T.s.lo, ∀ᶠ τ in 𝓝 t,
      let z := (u, τ)
      let r := (g p).ttLead T.s
      let r' := (g' p).ttLead T.s
      r.M z = r'.M z ∧ r.L z = r'.L z ∧ r.N z = r'.N z ∧ r.D z = r'.D z) := by
    refine Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu =>
      Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    have hx := hT.axisPt_in hu (hT.waistTime.seg hT.lo ht)
    evt [he.tube _ hx, he.base _ hx, (hg.emb _ hx).fib 0] with hx hb hc
    have ex := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hx
    have eb := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hb
    have ec := (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hc
    dsimp only [id] at ex eb ec
    have ht' : Tendsto (fun τ => axisPt (u, τ)) (𝓝 t) (𝓝 (axisPt (u, t))) :=
      (axisPt_continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [ht'.eventually ec, ht'.eventually ex.eventually_nhds,
      ht'.eventually (ec.self_of_nhds.continuousAt.eventually eb.eventually_nhds)] with τ c x b
    exact axial_congr _ c.continuousAt x (b.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) _
  evt [ray, hT.r_pos] with ray hr
  intro a L
  have eh : a.early T.s (g p) = a.early T.s (g' p) := by
    funext y
    rcases le_total (T.s.r / 2) (|y 0|) with hy | hy
    · rw [early_vanish a _ hr hy, early_vanish a _ hr hy]
    · unfold Ann.early
      apply congrArg (· / _)
      exact Lead.chief_congr _ _ _ (ray (y 0) (by linarith only [hy, hr])) (fun _ _ => rfl)
  unfold Ann.incoming; rw [eh]

/-! ## Estimates on the thin slab -/

abbrev diskRadius (T : Test ι) : ℋ ℝ := T.s.ℓ ^ (0.88 : ℝ)

structure Disk (T : Test ι) (x : ℋ (X 4)) : Prop where
  label : T.Label (x 0)
  rad : Ev (‖xx x‖ ≤ T.diskRadius)
  time : Ev (|x 3| ≤ T.s.ℓ)

def dropT (x : X 4) : X 4 := ixt (x 0) (xx x) 0

lemma drop_fit : T.JF p x T.hollowCap T.hollowCap (fun z => dropT z.2) := by
  refine Fits.route fun i => ?_
  cases i using tx_cases with
  | zero => exact .inl ⟨.inr 0, rfl, fun _ => rfl⟩
  | tx i => exact .inl ⟨.inr (tx i), rfl, fun _ => by simp [dropT, ixt_tx, xx]⟩
  | last => exact .inr ⟨0, fun _ => rfl⟩

namespace WC
variable (h : T.WC p g a)
include h

omit h in
lemma disk_ixt {z : ℋ (X 2)} (hu : T.Label u)
    (hz : Ev (‖z‖ ≤ T.diskRadius)) (ht : Ev (|t| ≤ T.s.ℓ)) :
    T.Disk (ixt u z t) :=
  ⟨hu, by simpa only [xx_ixt], ht⟩

lemma disk_drop (hx : T.Disk x) : T.Disk (dropT x) :=
  disk_ixt hx.label hx.rad (by dominance +defeq only [h.ℓ_pos])

lemma slabOrd (ht : Ev (|t| ≤ T.s.ℓ)) : ordinary.Dom t 1 := by
  dominance only [h.sep, ht]

lemma depth (ht : Ev (|t| ≤ T.s.ℓ)) :
    T.K.g.Dom (T.s.d t) 1 ∧ T.K.g.Dom (1 : ℋ ℝ) (T.s.d t) ∧
    Ev (0 < T.s.d t) ∧ T.K.g.Dom (T.s.dt t) 1 := by
  have z := h.slabOrd ht
  have f : ordinary.Dom (t - 0) 1 := by simpa
  have g : ordinary.Dom (0 - t) 1 := by dominance only [z]
  refine ⟨?_, ?_, Ev.all (Real.exp_pos _), ?_⟩
  · simpa [Span.d] using h.d_near f
  · simpa [Span.d] using h.d_near g
  · simpa [Span.dt, Span.d] using h.depth_near f h.good.m_bound

lemma slabAt (ht : Ev (|t| ≤ T.s.ℓ)) : T.At t := by
  refine h.buffer h.waistTime ?_ ?_
  · have : Ev (T.s.d T.s.lo < T.s.d t) := by dominance only [h.depth ht, h.good.lo_deep]
    evt [this, h.κ_pos] with e hp
    exact (lt_of_mul_lt_mul_left (Real.exp_lt_exp.mp e) hp.le).le
  · unfold Span.width
    dominance only [ht, h.sep]

lemma inside (hx : T.Disk x) : T.In x := by
  have hw : Ev (T.diskRadius ≤ T.s.width) := by
    unfold diskRadius Span.width; dominance only [h.sep]
  refine ⟨?_, h.slabAt hx.time⟩
  evt [show Ev _ from hx.label, hx.rad, hw] with hl hr hw
  exact ⟨hl, hr.trans hw⟩

lemma coreH (i) : T.K.g.Dom (T.coreCap i) (T.hollowCap i) := by
  cases i using tx_cases with
  | zero => exact Dom.refl
  | last => change T.K.g.Dom T.R T.s.ℓ⁻¹; dominance only [h.sep]
  | tx _ =>
    simp only [coreCap, Span.core, hollowCap, ixt_tx]
    exact Dom.refl

variable {s r : ℋ ℝ}

lemma toZero {f : ℋ (P × E → F)} {x : ℋ E} {c : ℋ (κ → ℝ)}
    (ht : T.At t)
    (hf : T.K.g.Sym ⊤ f (p, x) (Sum.elim (T.w t) c) s Mask.simple.left) :
    T.JS p x c s f :=
  hf.cost (by rintro (i | i); exact h.uniform ht h.waistTime i; exact Dom.refl)

lemma weaken {f : ℋ (P × X 4 → F)} (hf : T.JS p x T.coreCap s f) :
    T.JS p x T.hollowCap s f :=
  hf.cost (by rintro (i | i); exact Dom.refl; exact h.coreH i)

/-- Trade the short time scale for a gain in size, given the gain on the
waist slice. -/
lemma step [Fintype ι] {f : ℋ (P × X 4 → F)} (hx : T.Disk x)
    (h0 : T.JS p x T.hollowCap s (fun z => f (z.1, dropT z.2)))
    (hm : ∀ t : ℋ ℝ, Ev (|t| ≤ T.s.ℓ) → T.JS p (ixt (x 0) (xx x) t) T.coreCap r f)
    (hs : T.K.g.Dom (T.s.ℓ * (r * T.R)) s) :
    T.JS p x T.hollowCap s f := by
  suffices hd : T.JS p x T.hollowCap s (fun z => f z - f (z.1, dropT z.2)) from
    (hd.add h0).congr (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  refine fibre_difference (s := r) (a := Prod.snd)
    (Fits.snd_proj.cost_right h.coreH) (drop_fit.cost_right h.coreH) ?_ ?_
  · intro u hu
    have ht : Ev (|u * x 3| ≤ T.s.ℓ) := by
      evt [hu, hx.time] with hu ht
      rw [abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans ht
    refine (hm _ ht).here ?_
    evt []
    dsimp only [dropT]
    congr 1
    ext i
    cases i using tx_cases <;> simp [ixt_tx, ixt_zero, ixt_last, xx]
  · intro i
    cases i using tx_cases with
    | zero => exact ⟨0, by simpa [dropT, ixt_zero] using Sym.zero, by dominance only⟩
    | tx i => exact ⟨0, by simpa [dropT, ixt_tx, xx] using Sym.zero, by dominance only⟩
    | last =>
      refine ⟨T.s.ℓ, ?_, hs⟩
      simp only [dropT, Axes.coord_pi, Pi.sub_apply, ixt_last, sub_zero]
      refine Sym.fibreCoord 3 ?_ ?_
      · change T.K.g.Dom _ (T.s.ℓ⁻¹ * T.s.ℓ)
        dominance only [h.ℓ_pos]
      · change T.K.g.Dom (x 3) _
        dominance only [hx.time]

end WC

/-! ## Comparing the shot to the datum

`shot` is the solver's leading diffraction profile (for the incoming
data built from our annulus); `datum` is the model profile extended
constantly in time. The intermediary is `direct`, propagated from
the waist. -/

abbrev seedSize (T : Test ι) [Cur] (x : X 4) :=
  T.s.ℓ ^ (1.5:ℝ) * T.taper (x 0)

abbrev shot (T : Test ι) [Cur] (g : P → Tube) (a : P → Ann N) (L : P → Four ℂ) (v : P) :=
  (g v).chief T.s ((a v).incoming T.s (g v) (L v))

abbrev datum (T : Test ι) [Cur] (a : P → Ann N) (v : P) (x : X 4) :=
  (a v).waist T.s (x 0) (xx x)

namespace WC
variable [fι : Fintype ι] (h : T.WC p g a) (L : ℋ (P → Four ℂ))
include h fι

private lemma direct_est (hx : T.Disk x) :
    T.JS p x T.coreCap (T.seedSize x * T.R ^ 102) (fun z => (a z.1).direct T.s (g z.1) z.2) := by
  refine (h.toZero (h.inside hx).2 (h.direct_results.1 _ (h.inside hx) 0)).mono ?_
  dsimp only [amp, seedSize]
  dominance +defeq only [h.sep, h.peak_size, h.depth hx.time]

private lemma replay_est (hx : T.Disk x) :
    T.JS p x T.coreCap (T.seedSize x * T.s.ℓ ^ 2)
      (fun z => T.shot g a L z.1 z.2 - (a z.1).direct T.s (g z.1) z.2) := by
  obtain ⟨n, he⟩ := h.pow20
  refine (h.toZero (h.inside hx).2 (h.replay n _ (h.inside hx) 0)).mono ?_
  dsimp only [amp, seedSize]
  dominance +defeq only [h.sep, h.peak_size, h.depth hx.time, he]

lemma shot_est (hx : T.Disk x) :
    T.JS p x T.coreCap (T.seedSize x * T.R ^ 102) (fun z => T.shot g a L z.1 z.2) := by
  refine (((h.replay_est L hx).mono ?_).add (h.direct_est hx)).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))
  dominance only [h.sep]

lemma datum_est (hx : T.Disk x) :
    T.JS p x T.coreCap (T.seedSize x * T.R ^ 102) (fun z => T.datum a z.1 z.2) := by
  refine h.waist_est hx.label fun _ _ => ?_
  unfold seedSize; dominance +defeq only [h.sep, h.peak_size]

omit h fι in
private lemma drop_eq (x : X 4) : Fin.snoc (Fin.init x) 0 = dropT x := by
  ext i; fin_cases i <;> rfl

private lemma direct_diff (hx : T.Disk x) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ * T.R ^ 104)
      (fun z => (a z.1).direct T.s (g z.1) z.2 - T.datum a z.1 z.2) := by
  refine h.step (r := T.seedSize x * T.R ^ 102) hx ?_ ?_ (by dominance only [h.sep])
  · obtain ⟨n, he⟩ := h.pow20
    have hw := h.direct_results.2.1 n (Fin.init x) (by
      simp only [drop_eq]
      exact (h.inside (h.disk_drop hx)).1) 0
    refine ((h.weaken (init_fit.wire hw)).mono ?_).congr ?_
    · simp only [drop_eq, amp, dropT, ixt_last, ixt_zero, dt_zero, seedSize]
      dominance +defeq only [he, h.sep, h.peak_size]
    evt []
    exact Eventually.of_forall fun _ => by
      dsimp only [datum, Ann.short]
      rw [← drop_eq, snoc_xx]; rfl
  · intro t ht
    have hy := disk_ixt hx.label hx.rad ht
    exact (h.direct_est hy).sub ((h.datum_est hy).clm Complex.ofRealCLM)

lemma shot_diff (hx : T.Disk x) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ * T.R ^ 104)
      (fun z => T.shot g a L z.1 z.2 - T.datum a z.1 z.2) := by
  refine (((h.weaken (h.replay_est L hx)).mono ?_).add (h.direct_diff hx)).congr
    (Ev.all (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm))
  dominance only [h.sep]

/-! ## Real part of the time derivative

At time zero the equation plus Fermi identities force this to be
a sum of small terms depending only on the imaginary part (the
`recoil` expression). We already control the full jet of that
expression. -/

private lemma direct_im (hx : T.Disk x) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ * T.R ^ 104)
      (fun z => ((a z.1).direct T.s (g z.1) z.2).im) :=
  ((h.direct_diff hx).clm Complex.imCLM).congr (Ev.all (Eventually.of_forall fun _ => by simp))

omit h fι in
lemma proj_pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (P × X 4 → E)} {s : ℋ ℝ} {c : ℋ (X 4)} (π : E →L[ℝ] F) (i)
    (hf : UCAt ⊤ f (p, x))
    (hp : T.JS p x c s (fun z => π (f z))) :
    T.JS p x c (s * c i) (fun z => π (pd i (fun y => f (z.1, y)) z.2)) := by
  refine (hp.rpd i).congr ?_
  evt [hf.fib 1] with hf
  filter_upwards [hf] with z hz
  exact (pd_clm i π hz.diff1).symm

private lemma direct_hessian (hx : T.Disk x) (i k) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ⁻¹ * T.R ^ 104)
      (fun z => (pd (tx i) (pd (tx k) ((a z.1).direct T.s (g z.1))) z.2).im) := by
  have he := h.direct_est hx
  refine (proj_pd Complex.imCLM (tx i) (he.rpd (tx k)).uc
    (proj_pd Complex.imCLM (tx k) he.uc (h.direct_im hx))).mono ?_
  simp only [hollowCap, ixt_tx]
  dominance only

omit fι in
lemma point_germ (hx : T.In x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), WaistGeom.Point (g z.1) T.s z.2) := by
  evt [h.geo.point _ hx, h.geo.emb _ hx 0 le_top, (h.geo.emb _ hx).fib 2,
    (h.geo.back _ hx).fib 2, (h.geo.metric.smooth _ hx).fib 1] with hp hc he hb hg
  have ht := (continuous_fst.tendsto _).prodMk_nhds hc.continuousAt
  filter_upwards [hp.eventually_nhds, he, ht.eventually hb, ht.eventually hg] with z p e b g
  exact ⟨(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually p, e, b, g⟩

private lemma ray_sym {f : ℋ (P → ℝ × ℝ → F)} (hf : T.RayJet p f) (hx : T.In x) :
    T.JS p x T.hollowCap T.R (fun z => f z.1 (axisKey z.2)) := by
  have hy := h.axis_in hx
  have hd := ((hf.drift _ hy).mono (show T.K.g.Dom _ T.R by dominance only [h.sep])).sym
    ((hf.val _ hy).trans (by dominance only [h.sep]))
  exact h.weaken (key_fit.wire (h.toZero hx.time hd))

private def recoil (s : Span) (g : Tube) (f : X 4 → ℂ) (x : X 4) : ℝ :=
  let H := g.ttLead s
  (H.D (axisKey x) 1).im * (f x).im -
    s.lam / 2 * (∑ i, ∑ j, H.M (axisKey x) i j * (pd (tx i) (pd (tx j) f) x).im) +
    (H.N (axisKey x)).bil (xx x) (xx x) / (2*s.lam) * (f x).im

private lemma recoil_eq (hf : T.Fermi p g) (hx : T.Disk x) :
    Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x),
      let f := (a z.1).direct T.s (g z.1)
      (pd 3 f (dropT z.2)).re = recoil T.s (g z.1) f (dropT z.2)) := by
  have hx' := h.inside (h.disk_drop hx)
  have hu := h.axisPt_in hx.label h.waistTime
  have he : Ev (((g p).ttLead T.s).a (axisKey (dropT x)) ≠ 0) := by
    dominance +defeq only [h.ready.lower _ (h.axis_in hx')]
  evt [h.direct_results.2.2 _ hx', (h.direct_est (h.disk_drop hx)).fib 2,
    hf.point _ hx.label, h.point_germ hu, h.geo.tt_real h.toValid hu,
    h.circular _ hu, (h.ray_sym h.ready.a hx').uc 0 le_top, he, h.lam_pos]
    with eq reg fer pt re cir ct nz lp
  have ct' : Continuous (fun z : P × X 4 => dropT z.2) := by
    exact (ixtCLM ℝ).continuous.comp
      (show Continuous (fun z : P × X 4 => (z.2 0, xx z.2, (0 : ℝ))) by unfold xx; fun_prop)
  have ht := (continuous_fst.prodMk ct').tendsto (p, x)
  have ku : Continuous (fun z : P × X 4 => (z.2 0, (0:ℝ))) := by fun_prop
  have kh := (continuous_fst.prodMk ku).tendsto (p, x)
  filter_upwards [ht.eventually eq, ht.eventually reg, kh.eventually fer.eventually_nhds,
    ((continuous_fst.prodMk (axisPt_continuous.comp ku)).tendsto (p, x)).eventually pt,
    kh.eventually re, kh.eventually cir, ht.eventually (ct.continuousAt.eventually_ne nz)]
    with z e s f w r c n
  dsimp only [Function.comp_apply] at w
  refine chief_time_re _ _ s (e 0) ?_ c (r.trans ?_) n lp.ne'
  · funext i j
    change pd (tx j) (fun y => (g z.1).A T.s y (tx i) 0) (axisPt (z.2 0, 0)) / _ = 0
    rw [w.drift f.self_of_nhds rfl, zero_div]
  · exact w.focus ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds
      tendsto_const_nhds)).eventually f)

private lemma recoil_est (hx : T.Disk x) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ ^ (0.7:ℝ))
      (fun z => recoil T.s (g z.1) ((a z.1).direct T.s (g z.1)) z.2) := by
  have hx' := h.inside hx
  have hz := h.weaken (h.xx_sym (ρ := T.diskRadius)
    (x := x) (by dominance +defeq only [hx.rad])
    (by unfold diskRadius; dominance only [h.sep]))
  have hi := h.direct_im hx
  dsimp only [recoil]
  apply Sym.add
  · apply Sym.sub
    · exact ((((h.ray_sym h.ready.D hx').eval (Sym.fixed 1)).clm Complex.imCLM).mul hi).mono
        (by dominance +defeq only [h.sep])
    · refine ((Sym.const Dom.refl).mul (Sym.sum _ ?_
        (s := T.R * (T.seedSize x * T.s.ℓ⁻¹ * T.R ^ 104)))).mono ?_
      · exact fun i _ => Sym.sum _ fun j _ =>
          (((h.ray_sym h.ready.M hx').apply i).apply j).mul (h.direct_hessian hx i j)
      · unfold Span.lam; dominance +defeq only [h.sep]
  · simp only [Mat.bil, div_eq_mul_inv]
    refine (((Sym.sum _ ?_ (s := T.R*T.diskRadius*T.diskRadius)).mul
      (Sym.const Dom.refl)).mul hi).mono ?_
    · exact fun i _ => Sym.sum _ fun j _ =>
        ((((h.ray_sym h.ready.N hx').apply i).apply j).mul (hz.apply i)).mul (hz.apply j)
    · unfold Span.lam diskRadius; dominance +defeq only [h.sep]

private lemma direct_re_time (hf : T.Fermi p g) (hx : T.Disk x) :
    T.JS p x T.hollowCap (T.seedSize x * T.s.ℓ ^ (0.7:ℝ))
      (fun z => (pd 3 ((a z.1).direct T.s (g z.1)) z.2).re) := by
  refine h.step (r := T.seedSize x * T.R ^ 102 * T.R) hx ?_ ?_
    (by dominance +defeq only [h.sep])
  · exact (drop_fit.wire (h.recoil_est (h.disk_drop hx))).congr (h.recoil_eq hf hx)
  · exact fun t ht => ((h.direct_est (disk_ixt hx.label hx.rad ht)).rpd 3).clm Complex.reCLM

end WC

/-! ## Twins -/

/-- Estimate at hollow costs, also for the first unscaled time derivative. -/
structure Twin (T : Test ι) (p : ℋ P) (x : ℋ (X 4)) (s : ℋ ℝ)
    (f : ℋ (P × X 4 → ℝ)) : Prop where
  size : T.JS p x T.hollowCap s f
  time : T.JS p x T.hollowCap s (fun z => pd 3 (fun y => f (z.1, y)) z.2)

namespace Twin
variable {s r : ℋ ℝ} {f g : ℋ (P × X 4 → ℝ)}
variable (hf : T.Twin p x s f)
include hf

lemma mono (hs : T.K.g.Dom s r) : T.Twin p x r f :=
  ⟨hf.size.mono hs, hf.time.mono hs⟩

lemma sub (hg : T.Twin p x s g) : T.Twin p x s (fun z => f z - g z) := by
  refine ⟨hf.size.sub hg.size, (hf.time.sub hg.time).congr ?_⟩
  evt [hf.size.fib 1, hg.size.fib 1] with f g
  filter_upwards [f, g] with z f g
  exact pd_sub _ f.diff1 g.diff1

lemma add (hg : T.Twin p x s g) : T.Twin p x s (fun z => f z + g z) := by
  refine ⟨hf.size.add hg.size, (hf.time.add hg.time).congr ?_⟩
  evt [hf.size.fib 1, hg.size.fib 1] with f g
  filter_upwards [f, g] with z f g
  exact pd_add _ f.diff1 g.diff1

lemma mul (hg : T.Twin p x r g) : T.Twin p x (s*r) (fun z => f z * g z) := by
  refine ⟨hf.size.mul hg.size, ((hf.time.mul hg.size).add (hf.size.mul hg.time)).congr ?_⟩
  evt [hf.size.fib 1, hg.size.fib 1] with f g
  filter_upwards [f, g] with z f g
  exact pd_mul _ f.diff1 g.diff1

lemma sq (h : T.JS p x T.hollowCap r f) : T.Twin p x (s*r) (fun z => f z * f z) := by
  refine ⟨hf.size.mul h, ((hf.time.mul h).add ((h.mul hf.time).mono (by dominance))).congr ?_⟩
  evt [hf.size.fib 1] with f
  filter_upwards [f] with z f
  exact pd_mul _ f.diff1 f.diff1

lemma congr (he : Ev (g =ᶠ[𝓝 (p, x)] f)) : T.Twin p x s g := by
  refine ⟨hf.size.congr he, hf.time.congr ?_⟩
  evt [he]
  filter_upwards [he.eventually_nhds] with z e
  exact pd_congr _ ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e)

lemma rpd (i) : T.Twin p x (s*T.hollowCap i) (fun z => pd i (fun y => f (z.1, y)) z.2) := by
  refine ⟨hf.size.rpd i, (hf.time.rpd i).congr ?_⟩
  evt [hf.size.fib 2] with f
  filter_upwards [f] with z f
  exact pd_comm _ _ f

omit hf in
lemma frozen (h : T.JS p x T.hollowCap s f)
    (hz : Ev (∀ᶠ z : P × X 4 in 𝓝 (p, x), pd 3 (fun y => f (z.1, y)) z.2 = 0)) :
    T.Twin p x s f :=
  ⟨h, Sym.zero.congr hz⟩

omit hf

lemma const (hc : T.K.g.Dom r s) : T.Twin p x s (fun _ => r) :=
  frozen (.const hc) (Ev.all (Eventually.of_forall fun _ => by simp))

lemma sum {α : Type} (S : Finset α) {f : ℋ (α → P × X 4 → ℝ)}
    (hf : ∀ i ∈ S, T.Twin p x s (f i)) :
    T.Twin p x s (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using (const (T := T) (x := x) (p := p) (s := s) Dom.zero)
  | insert i S h ih =>
    simp only [Finset.sum_insert h]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

include axP in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.UCAt.rpd {f : ℋ (P × E → F)} {x : ℋ E}
    (hf : UCAt ⊤ f (p, x)) (i : κ) :
    UCAt ⊤ (fun z => StableAttractors.pd i (fun y => f (z.1, y)) z.2) (p, x) := by
  refine (hf.pd (.inr i) le_top).congr ?_
  evt [hf.ev_one le_top] with h
  filter_upwards [h.ev_nat] with z hz
  exact (pd_inr i hz.diff1).symm

lemma maximum {b : ℋ ℝ} {y : ℋ (X 2)}
    (hr : Ev (0 < r)) (hy : Ev (‖y‖ ≤ r))
    (hf : ∀ z : ℋ (X 2), Ev (‖z‖ ≤ r) → UCAt ⊤ f (p, ixt u z t))
    (hb : ∀ z : ℋ (X 2), Ev (‖z‖ = r) → T.Twin p (ixt u z t) s f)
    (hl : ∀ z : ℋ (X 2), Ev (‖z‖ ≤ r) →
      T.Twin p (ixt u z t) b (fun q => lap (fun x => f (q.1, x)) q.2))
    (h : T.K.g.Dom (r^2*b) s) :
    T.Twin p (ixt u y t) s f := by
  refine ⟨Profile.maximum hr hy hf (fun _ hz => (hb _ hz).size)
     (fun _ hz => (hl _ hz).size) h, ?_⟩
  refine Profile.maximum hr hy (fun _ hz => (hf _ hz).rpd 3) (fun _ hz => (hb _ hz).time)
    (fun z hz => (hl z hz).time.congr ?_) h
  evt [(hf z hz).fib 3] with he
  filter_upwards [he] with w hw
  exact lap_pd 3 hw

end Twin

namespace WC
variable (h : T.WC p g a)
  {f : ℋ (P × X 4 → ℝ)} {s r : ℋ ℝ}
include h

lemma twin (hf : T.JS p x T.coreCap s f) :
    T.Twin p x (s * T.R) f :=
  ⟨(h.weaken hf).mono (by dominance +defeq only [h.sep]), h.weaken (hf.rpd 3)⟩

lemma step_twin [Fintype ι] (hx : T.Disk x)
    (h0 : T.Twin p (dropT x) s f)
    (hm : ∀ t : ℋ ℝ, Ev (|t| ≤ T.s.ℓ) → T.JS p (ixt (x 0) (xx x) t) T.coreCap r f)
    (hs : T.K.g.Dom (T.s.ℓ * r * T.R ^ 2) s) :
    T.Twin p x s f := by
  refine ⟨h.step hx (drop_fit.wire h0.size) hm
      (by dominance +defeq only [hs, h.sep]), ?_⟩
  exact h.step (r := r*T.R) hx (drop_fit.wire h0.time)
    (fun t ht => (hm t ht).rpd 3) (by dominance +defeq only [hs])

variable [fι : Fintype ι] (L : ℋ (P → Four ℂ))
include fι

private lemma direct_twin (hf : T.Fermi p g) (hx : T.Disk x) :
    T.Twin p x (T.seedSize x * T.s.ℓ ^ (0.7:ℝ))
      (fun z => ((a z.1).direct T.s (g z.1) z.2).re - T.datum a z.1 z.2) := by
  constructor
  · exact (((h.direct_diff hx).clm Complex.reCLM).mono
      (by dominance +defeq only [h.sep])).congr (Ev.all (Eventually.of_forall fun _ => by simp))
  · refine (h.direct_re_time hf hx).congr ?_
    evt [(h.direct_est hx).fib 1, (h.datum_est hx).fib 1] with e d
    filter_upwards [e, d] with z e d
    dsimp only at *
    have hz : pd 3 (T.datum a z.1) z.2 = 0 :=
      time_free _ _ fun t => by simp [datum, ixt_zero, xx_ixt]
    refine (pd_sub 3 (e.clm Complex.reCLM).diff1 d.diff1).trans ?_
    rw [hz, sub_zero]
    exact pd_clm 3 Complex.reCLM e.diff1

private lemma real_twin (hf : T.Fermi p g) (hx : T.Disk x) :
    T.Twin p x (T.seedSize x * T.s.ℓ ^ (0.7:ℝ))
      (fun z => (T.shot g a L z.1 z.2).re - T.datum a z.1 z.2) := by
  refine (((h.twin ((h.replay_est L hx).clm Complex.reCLM)).mono ?_).add
    (h.direct_twin hf hx)).congr (Ev.all (Eventually.of_forall fun _ => by simp))
  dominance +defeq only [h.sep]

-- Compare intensities: real difference times sum, plus imaginary square.

lemma intensity_twin (hf : T.Fermi p g) (hx : T.Disk x) :
    T.Twin p x (T.seedSize x ^ 2 * T.s.ℓ ^ (0.68:ℝ))
      (fun z => Complex.normSq (T.shot g a L z.1 z.2) - (T.datum a z.1 z.2)^2) := by
  have he := h.shot_est L hx
  have hr := (h.real_twin L hf hx).mul (h.twin ((he.clm Complex.reCLM).add (h.datum_est hx)))
  have hi := (h.twin (he.clm Complex.imCLM)).sq
    (((h.shot_diff L hx).clm Complex.imCLM).congr
      (Ev.all (Eventually.of_forall fun _ => by simp)))
  refine ((hr.mono ?_).add (hi.mono ?_)).congr ?_
  · dominance +defeq only [h.sep]
  · dominance +defeq only [h.sep]
  evt []
  exact Eventually.of_forall fun z => by
    simp only [Complex.normSq_apply, Complex.reCLM_apply, Complex.imCLM_apply]
    ring

end Ribbon.Test.WC
end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
