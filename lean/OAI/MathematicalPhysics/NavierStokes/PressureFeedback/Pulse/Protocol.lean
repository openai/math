module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Books
public import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.ISum
import OAI.Analysis.AsymptoticField.MatrixCD

/-!
# Protocol for the slow pulse planner

Towards Paper III §RO. We fill an *energy-constrained* stress in
three stages. Think in orthonormal coordinates attached to the moving
flag and its axis `d`. We fill:

1. the axis-axis entry, via `AxBlock`;
2. then the remaining axis-plane entries, via two copies of `MixBlock`
   (two flags with unit-separated slope parameters);
3. the plane block, later, using column synthesis (`PlaneBooks`).

Here are the input/output specifications for (1) and (2), including
verification that the stress still satisfies the energy constraint
after each stage. The full argument will be in `Proof`.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Pulse

open Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

section Energy

/-!
## Energy ledger

All receipts (any delivery by the listed atoms) conserve energy.
In the hyper-sum step we differentiate under a NI functional, which
uses only joint NI with the tags.
-/

variable [Scale]

variable {U : Set 𝓡} {t : 𝓡}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {E₀ : ℕ → Type} [Model E E₀] [ModelVectorSpace E E₀]

/-- Differentiate a hyper-sum using the FTC; assumes joint internality of the
derivatives, not smoothness jointly with the discrete parameter. -/
theorem deriv_sum (ho : IsOpen U)
    {f g : 𝓡 → 𝓡 → E} {a b}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (U ×ˢ irange a b))
    (hg : NearlyInternalOn (fun p => g p.1 p.2) (U ×ˢ irange a b))
    (hd : ∀ i ∈ irange a b, ∀ t ∈ U, HasDerivAt (fun u => f u i) (g t i) t)
    (ht : t ∈ U) : HasDerivAt (fun u => isum a b (f u)) (isum a b (g t)) t := by
  obtain ⟨A, hA, h⟩ := (isNIFunctional_isum a b).hasFDerivWithinAt
    (StarLocal.of_isOpen ho) (f := f) hf
    (D := fun x i => (ContinuousLinearMap.id 𝓡 𝓡).smulRight (g x i))
    (fun x hx i hi => (hd i hi x hx).hasDerivWithinAt)
    (fun v => (NearlyInternalOn.const v).smul hg) ht
  simpa [h 1] using (hA.hasFDerivAt (ho.mem_nhds ht)).hasDerivAt

end

/-- Negative twice the strain contraction. -/
def strain (A Z : AsymptoticMatrix3) := -2 * (Aᵀ * Z).trace

theorem strain_add (A X Y : AsymptoticMatrix3) : strain A (X + Y) = strain A X + strain A Y := by
  rw [strain, Matrix.mul_add, trace_add, mul_add]
  rfl

theorem strain_sub (A X Y : AsymptoticMatrix3) : strain A (X - Y) = strain A X - strain A Y := by
  rw [strain, mul_sub, trace_sub, mul_sub]
  rfl

theorem strain_smul (r : 𝓡) (A X : AsymptoticMatrix3) : strain A (r • X) = r * strain A X := by
  rw [strain, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_left_comm]; rfl

theorem ni_strain {I : Type} {I₀ : ℕ → Type} [Model I I₀] {D : Set I}
    {A X : I → AsymptoticMatrix3} (ha : NearlyInternalOn A D)
      (hx : NearlyInternalOn X D) : NearlyInternalOn (fun i => strain (A i) (X i)) D :=
  (NearlyInternalOn.const _).mul (ha.transpose.matMul hx).trace

/-- Energy law at one label (a receipt over a given journey). Expressed via a
plain trace derivative to allow hyper-sums with minimal regularity. -/
structure Energy (U : Set 𝓡) (A Z : Path) : Prop where
  symm : ∀ t ∈ U, (Z t).IsSymm
  trace : ∀ t ∈ U, HasDerivAt (fun u => (Z u).trace) (strain (A t) (Z t)) t

namespace Energy

variable {A X Y : Path}

theorem congr (hx : Energy U A X) (ho : IsOpen U) (e : EqOn Y X U) : Energy U A Y where
  symm _ ht := e ht ▸ hx.symm _ ht
  trace _ ht := by
    rw [e ht]
    refine (hx.trace _ ht).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds ht] with u hu
    rw [e hu]

theorem bill (hx : Energy U A X) {D : Set 𝓡} (hd : IsOpen D)
    (ht : t ∈ D) (hu : t ∈ U) : Stroke.bill D A X t = 0 := by
  rw [Stroke.bill, dirDerivWithin_of_mem_nhds (hd.mem_nhds ht),
    dirDerivWithin_of_hasDerivAt (hx.trace _ hu), strain]
  ring

theorem of_bill (ho : IsOpen U) (hr : RegularOn X U) (hs : ∀ t ∈ U, (X t).IsSymm)
    (hb : ∀ t ∈ U, Stroke.bill U A X t = 0) : Energy U A X where
  symm := hs
  trace t ht := by
    have h := hb t ht
    rw [Stroke.bill, dirDerivWithin_of_mem_nhds (ho.mem_nhds ht)] at h
    exact HasRegularDerivAlongAt.hasDerivAt
      ⟨hr.trace.regAt (ho.mem_nhds ht), by rw [strain]; linear_combination h⟩

theorem sub (hx : Energy U A X) (hy : Energy U A Y) :
    Energy U A (fun t => X t - Y t) where
  symm _ ht := (hx.symm _ ht).sub (hy.symm _ ht)
  trace _ ht := by
    simp only [trace_sub, strain_sub]
    exact (hx.trace _ ht).sub (hy.trace _ ht)

theorem smul (hx : Energy U A X) (r : 𝓡) : Energy U A (fun t => r • X t) where
  symm _ ht := (hx.symm _ ht).smul _
  trace _ ht := by
    simp only [trace_smul, smul_eq_mul, strain_smul]
    exact (hx.trace _ ht).const_mul r

theorem total (ho : IsOpen U) (ha : NearlyInternalOn A U)
    {f : 𝓡 → 𝓡 → AsymptoticMatrix3} {a b}
    (hf : NearlyInternalOn (fun p => f p.1 p.2) (U ×ˢ irange a b))
    (he : ∀ i ∈ irange a b, Energy U A (fun t => f t i)) :
    Energy U A (fun t => isum a b (f t)) := by
  have ht {t} (ht : t ∈ U) : NearlyInternalOn (f t) (irange a b) := hf.holdLeft ht
  constructor
  · intro t h
    exact (isum_map (ht h) NearlyInternalOn.id.transpose transpose_sub).symm.trans
      (isum_congr (fun i hi => (he i hi).symm t h))
  · intro t h
    rw [← isum_map (ht h) (ni_strain (.const (A t)) NearlyInternalOn.id) (strain_sub _)]
    have d := deriv_sum (f := fun t i => (f t i).trace)
      (g := fun t i => strain (A t) (f t i))
      ho hf.trace (ni_strain ha.liftLeft hf) (fun i hi => (he i hi).trace) h
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds h] with u hu
    exact (isum_map (ht hu) NearlyInternalOn.id.trace trace_sub).symm

end Energy

private def Legal (U : Set 𝓡) (P : Path → Path) : Prop :=
  ∀ F, Span U F → RegularOn (P F) U ∧ Energy U (Stroke.grad U F) (P F)

private theorem probe_legal (l R j c) : Legal U (probe l R j c) := by
  intro F hf
  let s := Stroke.flash F (l.wave R j c) R.kx
  have h : s.Good U := hf.flash _ _
  have n := h.N_reg.vecMulVec h.N_reg
  refine ⟨n, Energy.of_bill hf.openness n (fun _ _ => transpose_vecMulVec ..)
    (fun t ht => ?_)⟩
  exact h.bill_square ht (s.still_zero U)
    (((s.flat_zero U).tangent_n_iff h ht _).mpr (Stroke.flash_flash _ _ _ _)) ht

private theorem Legal.prepend (l R j w) {a} (ha : a ∈ U)
    {P} (hp : Legal U P) : Legal U (thenProbe l R a j w P) := by
  intro F hf
  let s := Stroke.flash F (l.wave R j 0) ((w / l.ν j) • R.kx)
  have h : s.Good U := hf.flash _ _
  obtain ⟨n, e⟩ := hp _ (child_span hf.openness h ha)
  have n' := h.pass_reg ha n
  exact ⟨n', Energy.of_bill hf.openness n' (fun t ht => s.via_symm _ _ (e.symm t ht))
    (fun _ ht => (h.bill_pass ha (Stroke.flash_flash _ _ _ _) n ht).trans
      (e.bill hf.openness ht ht))⟩

theorem Atom.energy (a : Atom) (l x R) {b} (hb : b ∈ U) {F} (h : Span U F) :
    Energy U (Stroke.grad U F) (a.response l x R b F) := by
  have step (i) {P} (hp : Legal U P) :=
    hp.prepend l R (a.key i) (a.rate i x) hb
  have n := step 0 (step 1 (step 2 (step 3
    (probe_legal l R a.probeKey a.tilt))))
  exact (n _ h).2

/-- A space-time stress satisfying the energy law. -/
def Sound (s : Scene) (Z : StressField) : Prop :=
  ∀ x ∈ s.run.Ω, Energy s.run.U (s.grad x) (fun t => Z (t, x))

variable {s : Scene}

theorem Sound.sub {X Y} (hx : Sound s X) (hy : Sound s Y) :
    Sound s (fun p => X p - Y p) :=
  fun _ he => (hx _ he).sub (hy _ he)

section
variable [p : Params] {l : Lattice}

theorem Scene.Good.energy (hs : s.Good) (a : Atom) {x} (hx : x ∈ s.run.Ω) :
    Energy s.run.U (s.grad x) (fun t => s.sound l a (t, x)) := by
  have e := a.energy l x (s.basis x) hs.run.launch (hs.span hx)
  refine ⟨e.symm, fun t ht => ?_⟩
  rw [show s.grad x t = Stroke.grad s.run.U (s.path x) t by
    rw [Stroke.grad, dirDerivWithin_of_mem_nhds (hs.run.openness.mem_nhds ht)]; rfl]
  exact e.trace _ ht

/-- Every exact receipt satisfies the energy law. -/
theorem Receipt.sound [Separated p] (hs : s.Good) (hl : l.Good) {c m W a Z}
    (h : Receipt s l c m W a Z) : Sound s Z := by
  intro x hx
  obtain ⟨v, hv, _, sale⟩ := h.sale
  let D := s.run.U ×ˢ a.book.tags
  have hm := (h.slow.valid.toAtomArray.sound hs hl).comp (S := D)
    (NearlyInternalOn.id.snd.prod (NearlyInternalOn.id.fst.prod (NearlyInternalOn.const x)))
      (fun _ hp => ⟨hp.2, hp.1, hx⟩)
  have e := Energy.total hs.run.openness (hs.regular hx).2.2.ni
    (f := fun t i => v i x • s.sound l (a.book.get i) (t, x))
    (a := 0) (b := a.book.size - 1) ((hv.ni.holdRight hx).liftRight.smul hm)
    (fun _ _ => (hs.energy _ hx).smul _)
  exact e.congr hs.run.openness (fun _ ht => (sale x hx _ ht).symm)

end

theorem strain_outer (A : AsymptoticMatrix3) (u v : AsymptoticVector3) :
    strain A (vecMulVec u v) = -2 * (u ⬝ᵥ (A *ᵥ v)) := by
  rw [strain, Stroke.trace_pair_outer]

/-- Unit-axis projector onto the plane, written in hat coordinates. -/
def screen (m : GramTriple) : AsymptoticMatrix3 := 1 - vecMulVec m.hat.d m.hat.d

/-- Axis-axis entry. -/
def axial (m : GramTriple) (Z : AsymptoticMatrix3) := m.hat.d ⬝ᵥ (Z *ᵥ m.hat.d)

section

variable {m : GramTriple} (h : m.Valid)

theorem screen_symm (m : GramTriple) : (screen m).IsSymm :=
  Matrix.isSymm_one.sub (transpose_vecMulVec ..)

include h

theorem screen_trace : (screen m).trace = 2 := by
  rw [screen, trace_sub, trace_one, trace_vecMulVec, h.hat_dd]
  norm_num

theorem screen_hat : screen m *ᵥ m.hat.d = 0 := by
  rw [screen, sub_mulVec, GramTriple.outer_mulVec, h.hat_dd, one_smul, one_mulVec, sub_self]

theorem screen_d : screen m *ᵥ m.d = 0 := by
  rw [h.hat_d, mulVec_smul, screen_hat h, smul_zero]

theorem screen_projector : Stroke.projector m.d = screen m := by
  rw [Stroke.projector, h.hat_d, smul_dotProduct, dotProduct_smul, h.hat_dd,
    smul_eq_mul, smul_eq_mul, mul_one, smul_vecMulVec, vecMulVec_smul,
    smul_smul m.D, inv_smul_smul₀ (mul_ne_zero h.D_pos.ne' h.D_pos.ne')]
  rfl

end

namespace Scene.Good

variable [Params] (h : s.Good)
variable {x : AsymptoticVector3} (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U)
include h hx ht

theorem trace : (s.grad x t).trace = 0 := by
  have d := dirDerivWithin_congr_open h.run.openness ht (f := fun t => (s.path x t).det)
    (g := fun _ => (1 : 𝓡)) (fun _ hu => h.det x hx _ hu) 1
  have c := h.cd_path hx ht
  rwa [dirDerivWithin_const, dirDerivWithin_det c.1.diff,
    c.eqn, trace_adj_mul_right, h.det _ hx _ ht, one_mul] at d

theorem strain_one : strain (s.grad x t) 1 = 0 := by
  rw [strain, mul_one, trace_transpose, h.trace hx ht, mul_zero]

theorem strain_screen :
    strain (s.grad x t) (screen (s.frame x t)) =
      2 * axial (s.frame x t) (s.grad x t) := by
  rw [screen, strain_sub, h.strain_one hx ht, strain_outer, axial]
  ring

end Scene.Good

end Energy

section Desk

/-!
## Slow desk

Spacetime invoice conventions for the slow prescription.
A session binds filing widths to one arbitrarily thin registration cap
and one set of spatial tests. The through price for stresses includes
a depth weight. We also prepare the time gates here.
-/

variable [Scale] [p : Params]

open Route
open scoped Rates

/-- Physical sheet used on this order. -/
def Scene.desk (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3) :=
  (s.run.booth δ W).sheet s.run

/-- Desk registration. -/
structure Session (s : Scene) (c : Charge) (δ : ℝ) (W : Set AsymptoticVector3) : Prop where
  wide : s.Wide δ
  tests : s.run.Tests W
  charge : c.Good s
  spin : MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => c.spin p.1)

/-- Filing plus through price. -/
structure Entry (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3) (Z : StressField) (A : ℝ) : Prop where
  file : MovingDomain.HasLineExtensionBound (s.desk δ W) Z
  through {x R t u} : x ∈ s.run.Ω → s.run.At R t → s.run.At R u →
    fee t u (fun v => Z (v, x)) ≤ A / R ^ 4

/-- Old-run axial value to be attained; nonnegative. -/
def Charge.baseline (c : Charge) (s : Scene) (p : 𝓡 × AsymptoticVector3) :=
  -(2 / 3) * c.a p.2 * c.work s p.2 p.1

/-- Relation to the baseline, analogous to a bond. -/
def Tracks (m : Option ℝ) (base now : 𝓡) : Prop :=
  match m with
  | none => now = base
  | some A => ‖now‖ ≤ A * cost 308 * ‖base‖

def level (s : Scene) (Z : StressField) (p : 𝓡 × AsymptoticVector3) :=
  axial (s.frame p.2 p.1) (Z p)

def column (s : Scene) (Z : StressField) (p : 𝓡 × AsymptoticVector3) :=
  Z p *ᵥ (s.frame p.2 p.1).hat.d

/-- Initial lift. -/
structure Ask (s : Scene) (c : Charge) (δ : ℝ) (W : Set AsymptoticVector3) (m : Option ℝ)
    (Z : StressField) : Prop where
  entry : Entry s δ W Z (cost 316.75)
  sound : Sound s Z
  quiet : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, t ≤ s.run.axial + s.run.gap → Z (t, x) = 0
  tracks : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, Tracks m (c.baseline s (t, x)) (level s Z (t, x))

/-- After the axial pulse. -/
structure AfterAx (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3) (Z : StressField) : Prop where
  entry : Entry s δ W Z (cost 317.75)
  sound : Sound s Z
  low : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖level s Z (t, x)‖ ≤ (cost 316.85)⁻¹

/-- After mixed corrections. -/
structure AfterMix (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3) (Z : StressField) : Prop where
  entry : Entry s δ W Z (cost 320.75)
  sound : Sound s Z
  low : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, ‖column s Z (t, x)‖ ≤ (cost 316.6)⁻¹

/-- Mode validity (parameter at least one on new orders). -/
def Ticket (m : Option ℝ) := ∀ A, m = some A → 1 ≤ A

variable {s : Scene} {δ : ℝ} {W : Set AsymptoticVector3} {c : Charge}

namespace Session

variable (h : Session s c δ W)
include h

theorem good : s.Good := h.wide.good
theorem run : s.run.Good := h.good.run

theorem ready : (s.run.booth δ W).Ready s.run := h.wide.booth h.tests
theorem soft : Soft (s.desk δ W) := h.ready.soft
theorem ok : (s.desk δ W).OK := h.soft.ok
theorem land : Soft (s.run.land W) := h.tests.land

section

variable [Separated p]

theorem sub {i} (hi : i ≤ 32) : (s.desk δ W).Sub (s.run.tier δ i) :=
  h.wide.sub h.tests hi

theorem broad : W ⊆ ball 404.5 :=
  (tests_ways h.tests.width (le_refl _)).trans (ways_top _)

theorem plot : Plot (s.desk δ W) (fun p => s.frame p.2 p.1) :=
  h.wide.plot.restrict (h.sub (by decide))

theorem grad : MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => s.grad p.2 p.1) :=
  h.wide.file_grad.restrict (h.sub (by decide))

end

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  {f : 𝓡 × AsymptoticVector3 → E}

omit h in
theorem static {f : AsymptoticVector3 → E}
    (hf : MovingDomain.HasLineExtensionBound (s.run.land W) f) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => f p.2) :=
  hf.comp ((s.run.booth δ W).here s.run)

theorem land_file [Separated p] {f : AsymptoticVector3 → E}
    (hf : MovingDomain.HasLineExtensionBound (s.run.land (ball 404.5)) f) :
    MovingDomain.HasLineExtensionBound (s.run.land W) f :=
  hf.restrict ⟨Subset.rfl, fun _ => h.broad⟩

theorem base [Separated p] {f : AsymptoticVector3 → E}
    (hf : MovingDomain.HasLineExtensionBound (s.run.land (ball 404.5)) f) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => f p.2) :=
  static (h.land_file hf)

variable [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]

theorem reg (hf : MovingDomain.HasLineExtensionBound (s.desk δ W) f) {x} (hx : x ∈ s.run.Ω) :
    RegularOn (fun t => f (t, x)) s.run.U :=
  (hf.comp ((s.run.booth δ W).lane hx)).reg h.ready.dial.ok

theorem primitive (hf : MovingDomain.HasLineExtensionBound (s.desk δ W) f) :
    MovingDomain.HasLineExtensionBound (s.desk δ W)
      (fun p => intervalIntegral s.run.launch p.1 (fun t => f (t, p.2))) :=
  h.ready.primitive h.run.launch hf

end

end Session

open Filter Topology

theorem Charge.Good.session [Separated p] (hc : c.Good s) (hs : s.Good)
    (hw : s.run.Tests W) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Session s c δ W := by
  filter_upwards [hs.wide, hc.spin.file] with δ h hf
  refine ⟨h, hw, hc, hf.restrict ?_⟩
  rw [← rung_zero]
  exact h.sub hw (by decide)

namespace Entry

variable {Z Y : StressField} {A B : ℝ} (h : Entry s δ W Z A)
include h

theorem mono (he : A ≤ B) : Entry s δ W Z B :=
  ⟨h.file, fun hx ht hu => (h.through hx ht hu).trans
    (div_le_div_of_nonneg_right he (by positivity))⟩

theorem add (hy : Entry s δ W Y A) : Entry s δ W (fun p => Z p + Y p) A :=
  ⟨(h.file.loan.add hy.file.loan).filed, fun hx ht hu =>
    (Rates.plus ..).trans (max_le (h.through hx ht hu) (hy.through hx ht hu))⟩

theorem sub (hy : Entry s δ W Y A) : Entry s δ W (fun p => Z p - Y p) A :=
  ⟨(h.file.loan.sub hy.file.loan).filed, fun hx ht hu =>
    (Rates.minus ..).trans (max_le (h.through hx ht hu) (hy.through hx ht hu))⟩

theorem value {x R t} (hx : x ∈ s.run.Ω) (ht : s.run.At R t) :
    ‖Z (t, x)‖ ≤ A / R ^ 4 :=
  fee_left (h.through hx ht ht)

end Entry

omit [Params] in
theorem step_lip (x y : 𝓡) : ‖cstep x - cstep y‖ ≤ ‖x - y‖ := by
  rw [← one_mul ‖x - y‖]
  exact time_lip regular_cstep isOpen_univ (subset_univ _) (fun v _ =>
    (cjet_cstep v).bound [1] (by simp))

/-- Through price of the time cutoff at a gate. -/
theorem Route.Good.cue_fee [Separated p] {r : Route} (h : r.Good) (a t u) :
    fee t u (cramp a r.gap) ≤ cost 307 := by
  have hv y : ‖cramp a r.gap y‖ ≤ cost 307 := (cjet_cstep _).norm.trans (by tfast)
  refine fee_le (hv _) (hv _) ((step_lip ..).trans ?_)
  rw [← sub_div, sub_sub_sub_cancel_right]
  trop [h.gap]

theorem Charge.Good.baseline (h : c.Good s)
    {x t} (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) : 0 ≤ c.baseline s (t, x) := by
  by_cases he : c.a x = 0
  · simp [Charge.baseline, he]
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h.nonneg _ hx)) (h.work x hx he _ ht)

variable [Separated p]

namespace Session

variable (h : Session s c δ W)
include h

theorem cue {a} (ha : a ∈ s.run.U) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => cramp a s.run.gap p.1) := by
  simp only [cramp, div_eq_mul_inv]
  have f := (((h.wide.stack.ready 0).clock.sub (LineExtensionBound.const _ a)).mul
    (LineExtensionBound.const _ s.run.gap⁻¹)).filed
  refine ((h.wide.stack.narrow 0).cut f (fun p hp => ?_)).restrict (h.sub (by decide))
  change _ ≤ cost 404
  trop [h.run.dist_le hp.1 ha, h.run.gap]

theorem file_power : MovingDomain.HasLineExtensionBound (s.desk δ W)
    (fun p => (s.frame p.2 p.1).D * dirDerivWithin univ 1 c.spin p.1) :=
  (h.plot.D.loan.mul (timeDot_hasLineExtensionBound h.ok h.spin).loan).filed

theorem file_baseline : MovingDomain.HasLineExtensionBound (s.desk δ W) (c.baseline s) :=
  (((LineExtensionBound.const _ _).mul (h.base h.charge.a.filed).loan).mul
    (h.primitive h.file_power).loan).filed

theorem file_screen : MovingDomain.HasLineExtensionBound (s.desk δ W)
    (fun p => screen (s.frame p.2 p.1)) :=
  ((LineExtensionBound.const _ _).sub
    (h.plot.hat_d.loan.vecMulVec h.plot.hat_d.loan)).filed

theorem file_strain {Z : StressField} (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (fun p => strain (s.grad p.2 p.1) (Z p)) :=
  ((LineExtensionBound.const _ _).mul (h.grad.loan.transpose.matMul hz.loan).trace).filed

theorem file_column {Z : StressField} (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (column s Z) :=
  (hz.loan.mulVec h.plot.hat_d.loan).filed

theorem file_level {Z : StressField} (hz : MovingDomain.HasLineExtensionBound (s.desk δ W) Z) :
    MovingDomain.HasLineExtensionBound (s.desk δ W) (level s Z) :=
  (h.plot.hat_d.loan.dot (h.file_column hz).loan).filed

end Session

end Desk

section Reduction


variable [Scale]

open Route
open scoped Rates

/-- Unit triangular change, adding `b` times y-column to x-column.
The same operation on material or spatial frames. -/
def leanBy (m : GramTriple) (b : 𝓡) : GramTriple := ((m.x + b • m.y, m.y), m.d)

section

variable (m : GramTriple) (b : 𝓡)

theorem leanBy_zero : leanBy m 0 = m := by simp [leanBy, GramTriple.x, GramTriple.y, GramTriple.d]

theorem leanBy_push (F) : (leanBy m b).push F = leanBy (m.push F) b := by
  simp only [leanBy, GramTriple.push, GramTriple.x,
    GramTriple.y, GramTriple.d, mulVec_add, mulVec_smul]

theorem leanBy_Ω : (leanBy m b).Ω = m.Ω := by
  change (m.x + _ • _) ⬝ᵥ (m.y ⨯₃ m.d) = _
  rw [add_dotProduct, smul_dotProduct, dot_self_cross, smul_zero, add_zero]
  rfl

theorem leanBy_valid (h : m.Valid) : (leanBy m b).Valid := by
  rw [GramTriple.Valid, leanBy_Ω]
  exact h

theorem leanBy_kx : (leanBy m b).kx = m.kx := by
  rw [GramTriple.kx, leanBy_Ω]; rfl

theorem leanBy_d : (leanBy m b).d = m.d := rfl
theorem leanBy_y : (leanBy m b).y = m.y := rfl
theorem leanBy_Y : (leanBy m b).Y = m.Y := rfl

end

/-- Scene on a changed flag. The two mixed clocks have different incident flags;
the depth estimates work just as well on a shifted flag. -/
def Scene.shift (s : Scene) (b : 𝓡) : Scene :=
  ⟨s.run, fun x => leanBy (s.basis x) b, s.F⟩

theorem shift_zero (s : Scene) : s.shift 0 = s := by simp [Scene.shift, leanBy_zero]

theorem shift_frame (s : Scene) (b x t) :
    (s.shift b).frame x t = leanBy (s.frame x t) b :=
  leanBy_push ..

variable {s : Scene} {δ : ℝ} {W : Set AsymptoticVector3}

section

variable [p : Params] {b : 𝓡}

theorem Scene.Good.shift (h : s.Good) (hb : ‖b‖ ≤ 1) : (s.shift b).Good := by
  refine ⟨h.run, ?_, fun x hx => (leanBy_Ω ..).trans (h.orientation x hx), h.filed,
    h.det, fun x hx t ht => ?_⟩
  · have v := h.basis
    exact (((v.fst.fst.add ((LineExtensionBound.const _ b).smul v.fst.snd)).prod
      v.fst.snd).prod v.snd).mono
      (by trop [hb, v.nonneg])
  · have v := h.sizes x hx t ht
    refine ⟨?_, ?_, ?_, v.grad⟩
    · rw [shift_frame]
      change ‖(s.frame x t).x + b • (s.frame x t).y‖ ≤ cost 307 * s.run.depth t ^ 2
      trop [hb, v.fst, v.snd, (h.run.depth _ ht).1]
    · rw [shift_frame, leanBy_y]; exact v.snd
    · rw [shift_frame, leanBy_d]; exact v.ax

theorem Scene.Wide.shift (h : s.Wide δ) (hb : ‖b‖ ≤ 1) : (s.shift b).Wide δ :=
  ⟨h.good.shift hb, h.stack, h.file⟩

end

/-- Step vector X/(qD), where X in this formula is the **unit**
column of the current flag. Equivalently r times `GramTriple.X`. -/
def flagVec (m : GramTriple) := m.shape.r • m.X

theorem leanBy_X (m b) : (leanBy m b).X = m.X + b • m.Y := by
  change m.proj (m.x + b • m.y) = _
  rw [m.proj_add, m.proj_smul]; rfl

theorem project_hat {m : GramTriple} (h : m.Valid) (v : AsymptoticVector3) :
    m.proj v = v - (m.hat.d ⬝ᵥ v) • m.hat.d := by
  rw [GramTriple.proj, GramTriple.axial, h.hat_d,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, h.hat_dd,
    smul_smul]
  congr 2
  simp only [smul_eq_mul]
  have := h.D_pos.ne'
  field_simp

theorem r_pos {m : GramTriple} (h : m.Valid) : 0 < m.shape.r :=
  div_pos h.shape_pos.1 h.D_pos

theorem Balance.ir {A R : ℝ} {d m n} (h : Balance A R d m n) :
    charge d m.shape.r⁻¹ n.shape.r⁻¹ ≤ A ^ 45 * R ^ 3 := by
  trop [h.r, h.left.r_low, h.right.r_low, h.ok]

abbrev Part := 𝓡 × AsymptoticVector3 → 𝓡

/-- Approximate the full axial column by a single-flag target. -/
def swell (s : Scene) (b : 𝓡) (V : Part) (p : 𝓡 × AsymptoticVector3) :=
  V p • flagVec ((s.shift b).frame p.2 p.1)

/-- Single-flag keys to use. -/
def Lattice.Flag (l : Lattice) (i : 𝓡) := i = 0 ∨ i = l.m

variable [p : Params]

/-- Scalar data needed for a single mixed step. -/
structure Drives (s : Scene) (δ : ℝ) (W : Set AsymptoticVector3) (V : Part) : Prop where
  file : MovingDomain.HasLineExtensionBound (s.desk δ W) V
  start : ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U, t ≤ s.run.mixed → V (t, x) = 0
  bound {x R t u} : x ∈ s.run.Ω → s.run.At R t → s.run.At R u →
    fee t u (fun v => V (v, x)) ≤ cost 318

theorem Lattice.Good.key {l : Lattice} (h : l.Good) {i} (hi : l.Flag i) : i ∈ l.keys := by
  rcases hi with rfl | rfl
  · exact h.zero
  · exact h.m

theorem Lattice.Good.unit_b [Separated p] {l : Lattice} (h : l.Good) :
    ‖l.b l.m‖ = 1 := by
  rw [Lattice.b, div_self h.pos.ne']
  trop [h.unit h.m]

namespace Parts

section
omit [Params]

/-- Scalar drive for the flag at b (other flag c), by expanding the residual
column in those two directions and tapering off early. -/
def part (s : Scene) (b c : 𝓡) (Z : StressField) : Part := fun p =>
  let m := s.frame p.2 p.1
  let v := column s Z p
  cramp s.run.mixed s.run.gap p.1 *
    (((s.shift b).frame p.2 p.1).shape.r⁻¹ *
      ((b - c)⁻¹ * ((m.ky ⬝ᵥ v) - c * (m.kx ⬝ᵥ v))))

private theorem scale {m : GramTriple} (h : m.Valid) (r x : 𝓡) :
    (r * (m.shape.r⁻¹ * x)) • flagVec m = r • x • m.X := by
  rw [flagVec, smul_smul, _root_.mul_assoc, mul_right_comm m.shape.r⁻¹,
    inv_mul_cancel₀ (r_pos h).ne', one_mul, smul_smul]

private theorem combo {m : GramTriple} (h : m.Valid)
    (r : 𝓡) (v : AsymptoticVector3) {b} (hb : b ≠ 0) :
    r • ((0 - b)⁻¹ * ((m.ky ⬝ᵥ v) - b * (m.kx ⬝ᵥ v))) • m.X +
    r • ((b - 0)⁻¹ * ((m.ky ⬝ᵥ v) - 0 * (m.kx ⬝ᵥ v))) • (leanBy m b).X =
    r • (v - (m.hat.d ⬝ᵥ v) • m.hat.d) := by
  rw [← smul_add, leanBy_X, ← project_hat h, h.proj_expansion]
  match_scalars <;> field_simp <;> ring

end

variable [Separated p] {c : Charge} {Z : StressField} {b : 𝓡}
variable (h : Session s c δ W) (hb : ‖b‖ = 1) (hz : AfterAx s δ W Z)
include h hb hz

omit hb in
theorem drives {u} (hb : ‖b‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hd : ‖b - u‖ = 1) :
    Drives s δ W (part s b u Z) := by
  constructor
  · have r := (h.cue (h.run.gate h.run.mixed)).loan
    have v := (h.file_column hz.entry.file).loan
    have pla := (h.wide.shift hb).plot.restrict (h.sub (by decide))
    have ky := (file_ky h.plot.frame).loan
    have kx := (file_kx h.plot.frame).loan
    exact (r.mul (pla.ir.loan.mul ((LineExtensionBound.const _ _).mul ((ky.dot v).sub
      ((LineExtensionBound.const _ _).mul (kx.dot v)))))).filed
  · intro x _ t _ he
    simp only [part, cramp.left h.run.gap_pos he, zero_mul]
  · intro x R t v hx ht hv
    have g := h.good.poise hx ht hv
    simp only [part, column]
    trop [hz.entry.through hx ht hv, g.hat_d, g.kx, g.ky, g.depth, hu, hd,
      h.run.cue_fee s.run.mixed t v, ((h.good.shift hb).poise hx ht hv).ir]

theorem err {x t} (hx : x ∈ s.run.Ω) (ht : t ∈ s.run.U) :
    ‖column s Z (t, x) -
      (swell s 0 (part s 0 b Z) (t, x) + swell s b (part s b 0 Z) (t, x))‖ ≤ (cost 316.7)⁻¹ := by
  have v := h.good.frame_valid hx ht
  simp only [swell, part, shift_zero]
  rw [scale v, scale ((h.good.shift hb.le).frame_valid hx ht), shift_frame,
    combo v _ _ (norm_pos_iff.mp (by trop [hb]))]
  have d := fee_left (h.good.poise hx (at_depth ht) (at_depth ht)).hat_d
  have low := hz.low x hx t ht
  simp only [level, axial, column] at low ⊢
  rcases le_total t (s.run.mixed + s.run.gap) with he | he
  · trop [d, low, hz.entry.value hx (at_depth ht),
      h.run.before h.run.mixed ht he, fee_left (h.run.cue_fee s.run.mixed t t)]
  · rw [cramp.right h.run.gap_pos he, one_smul, sub_sub_cancel]
    trop [d, low]

end Parts

/-- Guarantee needed from the axial planner (§RO.w). -/
def AxBlock (s : Scene) (l : Lattice) (c : Charge) (a : Album) : Prop :=
  ∀ {δ W m Z}, Session s c δ W → Ticket m → Ask s c δ W m Z →
    ∃ Y, Receipt s l c m W a Y ∧ Entry s δ W Y (cost 317.75) ∧
      ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
        ‖level s Y (t, x) - level s Z (t, x)‖ ≤ (cost 316.85)⁻¹

/-- Guarantee needed from the single-flag mixed planner (§RO.m). -/
def MixBlock (s : Scene) (l : Lattice) (c : Charge) (i : 𝓡) (a : Album) : Prop :=
  ∀ {δ W m V}, Session s c δ W → Ticket m → Drives s δ W V →
    ∃ Y, Receipt s l c m W a Y ∧ Entry s δ W Y (cost 320.75) ∧
      ∀ x ∈ s.run.Ω, ∀ t ∈ s.run.U,
        ‖column s Y (t, x) - swell s (l.b i) V (t, x)‖ ≤ (cost 316.6)⁻¹

variable [Separated p] {l : Lattice} {c : Charge} {a : Album}
  (h : Session s c δ W) (hl : l.Good)

include h hl

theorem AxBlock.play (ha : AxBlock s l c a) {m Z}
    (hm : Ticket m) (hz : Ask s c δ W m Z) :
    ∃ Y, Receipt s l c m W a Y ∧ AfterAx s δ W (fun p => Z p - Y p) := by
  obtain ⟨Y, r, e, f⟩ := ha h hm hz
  refine ⟨Y, r, (hz.entry.mono (by tfast)).sub e, hz.sound.sub (r.sound h.good hl), ?_⟩
  intro x hx t ht
  simp only [level, axial, sub_mulVec, dotProduct_sub]
  rw [norm_sub_rev]
  exact f x hx t ht

/-- Use both flags to fill the mixed column of the remainder. Combine receipts. -/
theorem MixBlock.play {b} (ha : MixBlock s l c 0 a) (hb : MixBlock s l c l.m b)
    {m Z} (hm : Ticket m) (hz : AfterAx s δ W Z) :
    ∃ Y, Receipt s l c m W (a.join b) Y ∧ AfterMix s δ W (fun p => Z p - Y p) := by
  have H := hl.unit_b
  have z : ‖(0 : 𝓡)‖ ≤ 1 := by simp
  obtain ⟨X, r, e, f⟩ := ha h hm (Parts.drives h hz z H.le (by simpa))
  obtain ⟨Y, r', e', f'⟩ := hb h hm (Parts.drives h hz H.le z (by simpa))
  simp only [l.b_zero] at f
  have rr := Receipt.add h.good hl r r'
  refine ⟨_, rr, (hz.entry.mono (by tfast)).sub (e.add e'),
    hz.sound.sub (rr.sound h.good hl), ?_⟩
  intro x hx t ht
  simp only [column, sub_mulVec, add_mulVec]
  change ‖column s Z _ - (column s X _ + column s Y _)‖ ≤ _
  have g := Parts.err h hl.unit_b hz hx ht
  rw [← sub_sub_sub_cancel_right (column s Z _) (column s X _ + _)
    (swell s 0 (Parts.part s 0 (l.b l.m) Z) (t, x) +
      swell s (l.b l.m) (Parts.part s (l.b l.m) 0 Z) (t, x)), add_sub_add_comm]
  trop [g, f x hx t ht, f' x hx t ht]

end Reduction

end PressureFeedback.Pulse

end

end OAI.MathematicalPhysics.NavierStokes
