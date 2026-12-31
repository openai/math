module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Gangway
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.AreaStatement
public import OAI.Analysis.Calculus.JetBounds.Integral
public import OAI.Analysis.Calculus.JetBounds.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.LineDeriv.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LayerGeneration.Area.Static

open Set Filter VortexLayer
open scoped ContDiff Topology FastVector

/-!
## Upload T envelopes along the binding

`core` places them in U, before plane-integral compensation. Though many turns
sit in U, the estimates are purely local. See `Core` for characteristics.
-/

section Bind

section

variable {f : R3 → ℂ}

/-! ### Sharp local estimate -/

/-- A recentered horizontal envelope slice. -/
def slip (f : R3 → ℂ) (x : R3) (u : R2) := f (x + put u 0)

lemma from_center {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {σ r A : ℝ} {g : E → ℂ} {x : E}
    (h : JetBoundAt n σ r (fun t => g (x + t)) 0 A) : JetBoundAt n σ r g x A := by
  rw [← neg_add_cancel x] at h
  simpa using h.shift

lemma pan {x : R3} : Tendsto (fun u : R2 => x + put u 0) (𝓝 0) (𝓝 x) := by
  simpa [insetXY_apply] using (insetXY.continuous.tendsto 0).const_add x

lemma slip_congr {x : R3} {g : R3 → ℂ} (e : f =ᶠ[𝓝 x] g) :
    slip f x =ᶠ[𝓝 0] slip g x :=
  pan.eventually e

lemma slip_iff {r A : ℝ} {n : ℕ} :
    (∀ x, JetBoundAt n 2 r (slip f x) 0 A) ↔
    ∀ z, JetBoundOn n 2 r (fun u => f (put u z)) univ A := by
  unfold slip
  constructor
  · intro h z u _
    refine from_center ?_
    simpa [← put_add] using h (put u z)
  · intro h x
    rw [← put_hor x]
    simp only [← put_add, add_zero]
    exact (h _ _ trivial).shift

/-- All-orders horizontal, fixed (but high) order mixed. -/
structure Crisp (n : ℕ) (r A B : ℝ) (f : R3 → ℂ) (x : R3) : Prop where
  smooth : ContDiffAt ℝ ∞ f x
  horiz (k : ℕ) : JetBoundAt k 2 r (slip f x) 0 A
  mixed : JetBoundAt n 1 1 f x B

namespace Crisp

variable {n : ℕ} {r A B : ℝ} {x : R3}

lemma zero (ha : 0 ≤ A) (hb : 0 ≤ B) : Crisp n r A B 0 x where
  smooth := contDiffAt_const
  horiz _ := JetBoundAt.zero.weaken ha
  mixed := JetBoundAt.zero.weaken hb

lemma neg (h : Crisp n r A B f x) : Crisp n r A B (-f) x where
  smooth := h.smooth.neg
  horiz k := (h.horiz k).neg
  mixed := h.mixed.neg

lemma congr (h : Crisp n r A B f x) {g} (e : g =ᶠ[𝓝 x] f) : Crisp n r A B g x where
  smooth := h.smooth.congr_of_eventuallyEq e
  horiz k := (h.horiz k).congr (slip_congr e)
  mixed := h.mixed.congr e

lemma shift {a : R3} (h : Crisp n r A B f (x + a)) :
    Crisp n r A B (fun y => f (y + a)) x where
  smooth := h.smooth.comp (f := fun y => y + a) x (by fun_prop)
  horiz k := (h.horiz k).congr (Eventually.of_forall fun u => congrArg f (add_right_comm ..))
  mixed := (JetBoundAt.shift (add_comm x a ▸ h.mixed)).congr
    (Eventually.of_forall fun y => congrArg f (add_comm ..))

end Crisp

/-! ### Abstract envelope push -/

open Classical in
/-- Push one envelope at a time through a multi-valued labeling. -/
def emit (door : R3 → R3 → Prop) : (R3 → ℂ) →ₗ[ℝ] (R3 → ℂ) where
  toFun f y := if h : ∃ x, door y x then f h.choose else 0
  map_add' f g := by ext y : 1; rw [Pi.add_apply]; split; rfl; simp
  map_smul' c f := by ext y : 1; rw [Pi.smul_apply]; split; rfl; simp

variable {door : R3 → R3 → Prop} {y : R3}

/-- Physical value at a point comes from a preimage. -/
lemma emit_support (h : emit door f y ≠ 0) :
    ∃ x, door y x ∧ f x ≠ 0 := by
  unfold emit at h
  simp only [LinearMap.coe_mk, AddHom.coe_mk] at h
  split at h
  next he => exact ⟨_, he.choose_spec, h⟩
  · contradiction

lemma emit_eq {c} (hx : ∃ x, door y x) (e : ∀ x, door y x → f x = c) :
    emit door f y = c := by
  simp only [emit, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left hx]
  exact e _ hx.choose_spec

lemma emit_star {g} (e : ∀ x, f x = star (g x)) :
    emit door f y = star (emit door g y) := by
  simp only [emit, LinearMap.coe_mk, AddHom.coe_mk]
  split
  · apply e
  · rw [star_zero]

open Classical in
lemma emit_per {a : R3} (hd : Function.Periodic door a) :
    Function.Periodic (emit door f) a := by
  intro z
  exact congrArg (fun d : R3 → Prop => if h : ∃ x, d x then f h.choose else 0) (hd z)

end

/-! ### Modulation -/

def phase (a X : ℝ) := Complex.exp (Complex.I * ↑(a * X))

lemma phase_wave {a X : ℝ} {x y : R3} (h : X + y 0 = x 0) :
    phase a X * wave a y = wave a x := by
  unfold wave phase
  rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, ← mul_add, h]

lemma phase_neg (a X : ℝ) : phase (-a) X = star (phase a X) := by
  simp [phase, ← Complex.exp_conj]

lemma phase_norm (a X : ℝ) : ‖phase a X‖ = 1 := by simp [phase, Complex.norm_exp]

lemma phase_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {r a : ℝ} {F : E → ℝ} {x : E}
    (hc : ContDiffAt ℝ k F x) (h : |a| * jetSeminorm k 2 r F x ≤ 1) :
    JetBoundAt k 2 r (fun y => phase a (F y)) x 3 := by
  refine (jetAt_phase (hc.const_smul a)).weaken (le_trans ?_ Real.exp_one_lt_three.le)
  rw [Real.exp_le_exp, jetSeminorm_const_smul a hc]
  exact h

/-! ### Binding the core -/

abbrev width (p : TierBudgets) := p.κ ^ (-0.98051 : ℝ)

def cap (p : TierBudgets) (Λ : Carriers) (a : ℝ) :=
  p.P / (p.Λ ^ (0.5 : ℝ)) ^ (Λ.probe a).natAbs

lemma cap_range (p : TierBudgets) (Λ : Carriers) (a : ℝ) :
    0 ≤ cap p Λ a ∧ cap p Λ a ≤ p.P := by
  unfold cap
  have h : 1 ≤ (p.Λ ^ (0.5 : ℝ)) ^ (Λ.probe a).natAbs := one_le_pow₀ (by payfund [])
  constructor <;> payfund [h]

abbrev Sharp (p : TierBudgets) (k : ℕ) (Λ : Carriers) (a : ℝ) :=
  Crisp (high k) (width p) (cap p Λ a) (p.tierBudget 221000)

def origin (d : Rigging) (y x : R3) := x ∈ d.T.dom ∧ d.U.Rel (d.bind x) y

/-- Push into U. Correct the phase for bind's horizontal translation. -/
def core (d : Rigging) : Target →ₗ[ℝ] Target where
  toFun f a := emit (origin d) (fun x => f a x * phase a (x 0 - d.bind x 0))
  map_add' f g := by
    funext a
    simp only [Pi.add_apply, ← map_add]
    congr 1
    exact funext fun x => add_mul ..
  map_smul' c f := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    exact funext fun x => smul_mul_assoc ..

/-- Contract: uncompensated program in U. -/
structure Core (d : Rigging) (k : ℕ) (Λ : Carriers) (f g : Target) : Prop where
  sharp (a : ℝ) : a ∈ Λ.base → ∀ x, Sharp d.p k Λ a (g a) x
  conj (a : ℝ) : a ∈ Λ.base → ∀ x, g (-a) x = star (g a x)
  per (a : ℝ) : a ∈ Λ.base → ZPer d.U.per (g a)
  support (a : ℝ) : a ∈ Λ.base → ∀ y, g a y ≠ 0 →
    ∃ x b, x ∈ d.n.T.room b ∧ (a ≠ 0 → b = false) ∧ d.U.Rel (d.bind x) y
  run (a : ℝ) : a ∈ Λ.base → ∀ x ∈ d.T.dom,
    g a (d.bind x) * wave a (d.bind x) = f a x * wave a x

namespace Bind

variable {d : Rigging} {k : ℕ} {Λ : Carriers} {f : Target}
variable {x y : R3} {a : ℝ}

lemma core_def (d : Rigging) (f : Target) (a : ℝ) :
    core d f a = emit (origin d) (fun x => f a x * phase a (x 0 - d.bind x 0)) := rfl

lemma per : ZPer d.U.per (core d f a) := by
  rw [ZPer, core_def]
  refine emit_per ?_
  intro y
  funext x
  have h : d.U.Rel y (y + d.U.per • ez) := ⟨1, by simp⟩
  exact propext (and_congr_right fun _ => ⟨(·.trans h.symm), (·.trans h)⟩)

lemma supp (hy : core d f a y ≠ 0) :
    ∃ x, origin d y x ∧ f a x ≠ 0 := by
  rw [core_def] at hy
  obtain ⟨x, hx, hn⟩ := emit_support hy
  exact ⟨x, hx, left_ne_zero_of_mul hn⟩

variable (h : d.OK)
include h

lemma inU (ho : origin d y x) : y ∈ d.U.dom :=
  (ho.2.mem_iff h.chartU.chart.dom_periodic).mp (h.bind_dom ho.1)

lemma key (hx : x ∈ d.T.dom) (hy : y ∈ d.U.dom) :
    d.U.Rel (d.bind x) y ↔ d.T.F release x = d.U.F release y :=
  h.chartU.chart.rel_iff (left_mem_Icc.mpr h.rs) (h.bind_dom hx) hy

lemma here (ho : origin d y x) : d.T.F release x = d.U.F release y :=
  (key h ho.1 (inU h ho)).mp ho.2

lemma warm (ho : origin d y x) : y ∈ tsupport d.n.U.hot := by
  apply (ho.2.mem_iff h.chartU.interior.periodic).mp
  apply subset_tsupport
  have hi := h.insertion.bind _ ho.1
  rw [Function.mem_support, hi]
  exact one_ne_zero

variable (hf : TargetOK d.p d.plan Λ k f) (ha : a ∈ Λ.base)
include hf ha

/-- An origin is unique up to T-periods by chart injectivity on the cylinder. -/
lemma eval (ho : origin d y x) :
    core d f a y = f a x * phase a (x 0 - y 0) := by
  rw [core_def]
  refine emit_eq ⟨x, ho⟩ (fun x' ho' => ?_)
  have hr : d.T.Rel x' x := (h.chartT.chart.rel_iff (left_mem_Icc.mpr h.rf) ho'.1 ho.1).mpr
    ((here h ho').trans (here h ho).symm)
  have e : x' 0 = x 0 := congrArg (fun p : R2 => p 0) hr.hor_eq
  have e' : d.bind x' 0 = y 0 := congrArg (fun p : R2 => p 0) ho'.2.hor_eq
  rw [hr.eq (f := f a) (hf.per a ha), e, e']

lemma lit (hx : f a x ≠ 0) : d.n.T.hot x = 1 :=
  (hf.support a ha x hx).elim (h.insertion.roomsT false x)
    (fun hh => h.insertion.roomsT true x hh.2)

/-- Extension by zero is locally zero off the image. For points outside
U this follows from U's mask; inside U use the T fire mask. -/
lemma cold (hy : ¬ ∃ x, origin d y x) :
    core d f a =ᶠ[𝓝 y] 0 := by
  by_cases hu : y ∈ d.U.dom
  swap
  · filter_upwards [h.chartU.interior.closed.isOpen_compl.eventually_mem
      (fun hy => hu (h.chartU.interior.subset hy))] with y' hy'
    by_contra hn
    obtain ⟨_, ho, _⟩ := supp hn
    exact hy' (warm h ho)
  let g := d.T.push d.L release d.n.T.hot
  have rt := left_mem_Icc.mpr h.rf
  have ru := left_mem_Icc.mpr h.rs
  have c : ContinuousAt (g ∘ d.U.F release) y :=
    (h.chartT.fire_jet rt 1).contDiff.continuous.continuousAt.comp
      (h.chartU.chart.diff ru hu).continuousAt
  have hlo : (g ∘ d.U.F release) y ≠ 1 := by
    intro he
    obtain ⟨x, hx⟩ := h.chartT.fire_label (zero_lt_one.trans_eq he.symm)
    have hb := h.chartU.fits.mem_box_F ru hu
    have eq := ((h.chartT.fits.labelAt_of_mem rt hb).mp hx).2
    exact hy ⟨x, hx.1, (key h hx.1 hu).mpr eq.symm⟩
  filter_upwards [c.eventually_ne hlo] with y' hy'
  by_contra hn
  obtain ⟨x, ho, hx⟩ := supp hn
  apply hy'
  have hv := lit h hf ha hx
  dsimp only [Function.comp_apply, g]
  rw [← here h ho, h.chartT.fire_F rt ho.1, hv]

/-! ### Local transfer

All-orders estimate on horizontal slices (`slice`), where the
binding acts by translation. For mixed derivatives (`transfer`)
we pay generously at any finite order using composition of jets;
the mixer costs vertical inverse width here but these costs stay
much less than any positive power of V.
-/

omit h hf ha in
lemma pan_leg {B : Flat} {Φ : R3 → R3} {v : ℝ}
    (m : Rigging.Maps B Φ v) (hx : B.dom ∈ 𝓝 x) :
    ∀ᶠ u : R2 in 𝓝 0, (x + put u 0) ∈ B.dom ∧
      Φ (x + put u 0) = Φ x + put u 0 := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp hx
  filter_upwards [pan (Metric.ball_mem_nhds x hr)] with u hu
  exact ⟨s hu, by rw [m.shift (convex_ball x r) s (Metric.mem_ball_self hr) hu
    (by simp), add_sub_cancel_left]⟩

lemma slice (ho : origin d y x) (n : ℕ) :
    JetBoundAt n 2 (width d.p) (slip (core d f a) y) 0 (cap d.p Λ a) := by
  have j := slip_iff.mpr (fun z => hf.horiz a ha z n) x
  refine ((j.mul (JetBoundAt.const (phase a (x 0 - y 0)))).weaken ?_).congr ?_
  · rw [phase_norm, mul_one]
    exact le_rfl
  · filter_upwards [pan_leg h.insertion.maps (h.chartT.chart.dom_open.mem_nhds ho.1)]
      with u ⟨hx, he⟩
    have hz : origin d (y + put u 0) (x + put u 0) := ⟨hx, he.symm ▸ ho.2.add _⟩
    simp only [slip, eval h hf ha hz]
    simp

omit hf ha

/-- Correction for local inversion, horizontal. -/
def slant (d : Rigging) (x v : R3) := put
  (hor (d.bind x) + hor v - hor (d.bind (x + v))) 0

omit h in
lemma slant_zero : slant d x 0 = 0 := by simp [slant]

abbrev radius (p : TierBudgets) := (p.tierBudget 220600)⁻¹

lemma slant_jet (n : ℕ) :
    JetBoundAt n 2 (radius d.p) (slant d x) 0 d.p.P⁻¹ := by
  let s := (d.p.tierBudget 220500)⁻¹
  let g := hor ∘ d.bind
  have j : JetBoundAt n 2 s (slant d x) 0 (d.p.tierBudget 220510) := by
    have hn : ‖g x‖ ≤ d.p.tierBudget 220500 := (h.insertion.coarse n x).norm_le
    have kj : JetBoundAt n 2 s (fun v => g (x + v)) 0 (d.p.tierBudget 220500) :=
      (h.insertion.coarse ..).shift
    have inner := ((JetBoundAt.const (g x)).add (JetBoundAt.id.map hor)).sub kj
    refine (inner.map insetXY).weaken ?_
    rw [norm_zero, max_eq_right (by payfund [])]
    payfund [hn, norm_insetXY, norm_hor_le_one]
  refine (j.tighten (by payfund []) (by payfund [])).weaken ?_
  rw [slant_zero, norm_zero, zero_add]
  payfund []

lemma inverse (ho : origin d y x) :
    ∀ᶠ v in 𝓝 (0 : R3), origin d (y + v) (x + (v + slant d x v)) := by
  obtain ⟨r, hr, s⟩ := Metric.mem_nhds_iff.mp (h.chartT.chart.dom_open.mem_nhds ho.1)
  have ha : Tendsto (fun v => x + v) (𝓝 0) (𝓝 x) := (map_add_left_nhds_zero x).le
  have hb : Tendsto (fun v => x + (v + slant d x v)) (𝓝 0) (𝓝 x) := by
    apply ha.comp (f := fun v => v + slant d x v)
    simpa only [slant_zero, zero_add] using!
      (tendsto_id (x := 𝓝 0)).add (slant_jet h (x := x) 1).smooth.continuousAt.tendsto
  have b : ∀ᶠ z in 𝓝 x, z ∈ Metric.ball x r := Metric.ball_mem_nhds x hr
  filter_upwards [ha.eventually b, hb.eventually b] with v hx hx'
  refine ⟨s hx', ?_⟩
  rw [h.insertion.maps.shift (convex_ball x r) s hx hx' (by simp [slant]),
    ← add_assoc, add_sub_cancel_left]
  have e : d.bind (x + v) + slant d x v = d.bind x + v := by
    apply coord_ext
    · rw [map_add, map_add, slant, hor_put, add_sub_cancel]
    · simp [slant, h.insertion.maps.third]
  rw [e]
  exact ho.2.add _

include hf ha

/-- Estimate in a neighborhood of a binding. Use explicit local inversion:
to cover displacement v of the endpoint, try the same displacement on the
source and measure the horizontal discrepancy. Subtracting that gives the
exact inverse (bind acts locally by a shear). -/
lemma transfer (hc : Palette d.p Λ) (ho : origin d y x)
    {n : ℕ} {C : ℝ} (j : JetBoundAt n 2 1 (f a) x C) :
    JetBoundAt n 2 (radius d.p) (core d f a) y (C * 3) := by
  have s := slant_jet h (x := x) n
  have step : JetBoundAt n 2 (radius d.p) (fun v => v + slant d x v) 0 1 :=
    (JetBoundAt.id.add s).weaken (by rw [norm_zero, max_eq_right (by payfund [])]; payfund [])
  have pull : JetBoundAt n 2 (radius d.p) (fun v => f a (x + (v + slant d x v))) 0 C := by
    apply JetBoundAt.comp (g := fun z => f a (x + z)) _ step
    exact JetBoundAt.shift (by simpa [slant_zero])
  let P : R3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have phase_ok : JetBoundAt n 2 (radius d.p)
      (fun v => phase a (P (slant d x v) - (y 0 - x 0))) 0 3 := by
    have t := s.map P
    apply phase_jet (t.smooth.sub contDiffAt_const)
    rw [jetSeminorm_sub_const t.smooth]
    apply (mul_le_mul_of_nonneg_left t.hle (abs_nonneg _)).trans
    have : ‖P‖ ≤ 1 := norm_euc_proj_le 0
    payfund [this, hc.freq a ha]
  refine from_center ((pull.mul phase_ok).congr ?_)
  filter_upwards [inverse h ho] with v hv
  rw [eval h hf ha hv]
  have e : (x + (v + slant d x v)) 0 - (y + v) 0 = P (slant d x v) - (y 0 - x 0) := by
    simp [P]; abel
  rw [e]

structure Priced (k : ℕ) (p : TierBudgets) : Prop where
  degree : high k ≤ p.tierBudget 0
  power : p.tierBudget 220610 ^ high k ≤ p.tierBudget 220611

omit h hf ha in
lemma price (k : ℕ) : ∀ᶠ p in funded, Priced k p := by
  filter_upwards [pennies (high k), steep (high k)] with p hd hu
  exact ⟨hd, by rw [← Real.rpow_natCast]; exact hu _ _ (by decide)⟩

lemma sharp (hc : Palette d.p Λ) (hp : Priced k d.p) :
    Sharp d.p k Λ a (core d f a) y := by
  by_cases h1 : ∃ x, origin d y x
  swap
  · exact (Crisp.zero (cap_range ..).1 (by payfund [])).congr (cold h hf ha h1)
  obtain ⟨x, ho⟩ := h1
  refine ⟨contDiffAt_infty.mpr (fun n => ?_), slice h hf ha ho, ?_⟩
  · exact (transfer h hf ha hc ho ⟨((hf.smooth a ha).of_le (nat_le_infty n)).contDiffAt,
      le_rfl⟩).smooth
  · have j := transfer h hf ha hc ho ((hf.mixed a ha x trivial).mono le_rfl (by norm_num) le_rfl)
    have jp : 1 ≤ d.p.tierBudget 220610 := by payfund []
    exact (((j.lower 1).scale jp).shrink (by payfund [hp.degree])).weaken (by payfund [hp.power])

omit ha in
lemma packet (hc : Palette d.p Λ) (hp : Priced k d.p) :
    Core d k Λ f (core d f) where
  sharp _ ha _ := sharp h hf ha hc hp
  per _ _ := per
  conj a ha y := by
    rw [core_def, core_def]
    exact emit_star fun x => by rw [hf.conj a ha, phase_neg, star_mul']
  support a ha y hy := by
    obtain ⟨x, ho, hx⟩ := supp hy
    rcases hf.support a ha x hx with hA | ⟨hz, hB⟩
    · exact ⟨x, false, hA, fun _ => rfl, ho.2⟩
    · exact ⟨x, true, hB, fun hn => (hn hz).elim, ho.2⟩
  run a ha x hx := by
    have ho : origin d (d.bind x) x := ⟨hx, .refl ..⟩
    rw [eval h hf ha ho, mul_assoc, phase_wave (x := x) (sub_add_cancel ..)]

end Bind

/-! ### Horizontal primitive -/

section

/-! Applies in a room with displacement δ (looking back from wing).
`slider` is the primitive of "f minus its translation". To stay
linear even without regularity we use an arbitrary extension of
the integral from continuous functions. -/

theorem integral_extension (a b : ℝ) :
    ∃ L : (ℝ → ℂ) →ₗ[ℝ] ℂ, ∀ f, Continuous f → L f = ∫ t in a..b, f t := by
  let S : Submodule ℝ (ℝ → ℂ) := {
    carrier := {f | Continuous f}
    zero_mem' := continuous_const
    add_mem' := Continuous.add
    smul_mem' := fun c _ hf => Continuous.const_smul hf c
  }
  let I : S →ₗ[ℝ] ℂ := {
    toFun f := ∫ t in a..b, f.val t
    map_add' f g := intervalIntegral.integral_add
      (Continuous.intervalIntegrable f.property ..)
      (Continuous.intervalIntegrable g.property ..)
    map_smul' c f := intervalIntegral.integral_smul c f.val
  }
  obtain ⟨L, hL⟩ := I.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun hL ⟨f, hf⟩⟩

def slider (δ : ℝ) : (R3 → ℂ) →ₗ[ℝ] R3 → ℂ where
  toFun f x := (integral_extension δ 0).choose (fun t => f (x + t • unitVec 0))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c f := funext fun x => map_smul (integral_extension δ 0).choose c
    (fun t => f (x + t • unitVec 0))

variable {δ : ℝ} {f : R3 → ℂ}

lemma slider_apply (hf : Continuous f) (x : R3) :
    slider δ f x = ∫ t in δ..0, f (x + t • unitVec 0) :=
  (integral_extension δ 0).choose_spec (fun t => f (x + t • unitVec 0)) (by fun_prop)

lemma slider_per {c : R3} (hf : Continuous f) (hp : Function.Periodic f c) :
    Function.Periodic (slider δ f) c := by
  intro x
  rw [slider_apply hf, slider_apply hf]
  exact intervalIntegral.integral_congr fun t _ => by rw [add_right_comm, hp]

lemma slider_real (hf : Continuous f) (hr : ∀ x, f x = star (f x)) (x : R3) :
    slider δ f x = star (slider δ f x) := by
  rw [slider_apply hf]
  simp only [intervalIntegral, Complex.star_def, map_sub, ← integral_conj]
  simp_rw [← Complex.star_def, ← hr]

lemma slider_deriv (hf : Continuous f) (x : R3) :
    HasDerivAt (fun s : ℝ => slider δ f (x + s • unitVec 0))
      (f x - f (x + δ • unitVec 0)) 0 := by
  let g (t : ℝ) := f (x + t • unitVec 0)
  have hg : Continuous g := by unfold g; fun_prop
  have e (s : ℝ) : slider δ f (x + s • unitVec 0) =
      (∫ t in 0..s + 0, g t) - ∫ t in 0..s + δ, g t := by
    rw [slider_apply hf, intervalIntegral.integral_interval_sub_left
      (hg.intervalIntegrable ..) (hg.intervalIntegrable ..),
      ← intervalIntegral.integral_comp_add_left]
    simp_rw [g, add_smul, add_assoc]
  have h a := HasDerivAt.comp_add_const 0 a (hg.integral_hasStrictDerivAt 0 _).hasDerivAt
  simp_rw [e]
  apply ((h 0).sub (h δ)).congr_deriv
  simp [g]

lemma slider_support (hf : Continuous f) {x} (hx : slider δ f x ≠ 0) :
    ∃ t ∈ uIcc δ 0, f (x + t • unitVec 0) ≠ 0 := by
  contrapose! hx
  rw [slider_apply hf, intervalIntegral.integral_congr (g := fun _ => 0) hx]
  simp

lemma slider_jet {n : ℕ} {r A} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, JetBoundAt n 2 r (slip f x) 0 A) (x : R3) :
    JetBoundAt n 2 r (slip (slider δ f) x) 0 (|δ| * A) := by
  have e (u : R2) :
      slip (slider δ f) x u = ∫ t in δ..0, slip f (x + t • unitVec 0) u := by
    rw [slip, slider_apply hf.continuous]
    exact intervalIntegral.integral_congr fun _ _ => by rw [slip, add_right_comm]
  rw [funext e, ← abs_neg δ, ← zero_sub]
  refine jetAt_interval (fun t _ => ?_) (fun t _ => h _)
  change ContDiffAt ℝ n (fun p : ℝ × R2 => f (x + p.1 • unitVec 0 + insetXY p.2)) _
  exact ((hf.of_le (nat_le_infty n)).comp (by fun_prop)).contDiffAt

end

end Bind

/-!
## Compensating the low profile

The core will be centered (on carrier zero only) by subtracting
a copy translated to wing. We also produce a short primitive
for the compensated profile.

`Pantry` is all that's needed for placement at release.
-/

section Pantry

open VortexWinding
variable {d : Rigging}

abbrev room (d : Rigging) := d.n.U.room

/-- Nominate a room; outside both rooms the choice won't matter. -/
def Own (d : Rigging) (b : Bool) (x : R3) : Prop :=
  ∀ c, x ∈ room d c → b = c

open Classical in
def side (d : Rigging) (x : R3) : Bool :=
  decide (x ∈ room d true)

/-- Prepared envelopes in U. On carrier zero, the stock envelope
represents a primitive rather than the desired horizontal curl. -/
structure Pantry (d : Rigging) (k : ℕ) (Λ : Carriers) (f up stock : Target) : Prop where
  lift : Lifted d k Λ f up
  high (a) : a ≠ 0 → stock a = up a
  low (x) : HasDerivAt (fun t : ℝ => stock 0 (x + t • unitVec 0)) (up 0 x) 0
  budget (a) : a ∈ Λ.base → ∀ z n, JetBoundOn n 2 (width d.p)
    (fun u => stock a (put u z)) univ (d.p.tierBudget 221000)
  per (a) : a ∈ Λ.base → ZPer d.U.per (stock a)
  conj (a) : a ∈ Λ.base → ∀ x, stock (-a) x = star (stock a x)
  support (a) : a ∈ Λ.base → ∀ {b x}, Own d b x → up a x ≠ 0 ∨ stock a x ≠ 0 →
    x ∈ room d b ∧ (a ≠ 0 → b = false)

/-! ### Room calculus

Both rooms use the same primitive construction with opposite
orientations. To switch formulas locally we use `Own`: if the
choice of room is ambiguous then both formulas give zero.
-/

variable {b : Bool} {x y : R3}

lemma room_iff :
    x ∈ room d b ↔ |d.n.U.w⁻¹ * x 0 - Twin.location b 0| ≤ 1 ∧
      |d.n.U.w⁻¹ * x 1 - Twin.location b 1| ≤ 1 := Iff.rfl

lemma room_closed : IsClosed (room d b) := by
  rw [show room d b =
      {x | |d.n.U.w⁻¹ * x 0 - Twin.location b 0| ≤ 1} ∩
      {x | |d.n.U.w⁻¹ * x 1 - Twin.location b 1| ≤ 1} from rfl]
  exact (isClosed_le (by fun_prop) continuous_const).inter
    (isClosed_le (by fun_prop) continuous_const)

lemma room_convex : Convex ℝ (room d b) := by
  let L (i : Fin 3) : R3 →L[ℝ] ℝ := d.n.U.w⁻¹ • EuclideanSpace.proj i
  have c i := (convex_closedBall (Twin.location b i) 1).linear_preimage (L i).toLinearMap
  exact (c 0).inter (c 1)

lemma room_dom (h : d.OK) : room d b ⊆ d.U.dom :=
  fun _ hx => h.chartU.hot _ (by rw [h.insertion.roomsU b _ hx]; norm_num)

lemma room_vert (e : hor x = hor y) : x ∈ room d b ↔ y ∈ room d b := by
  have e₀ : x 0 = y 0 := congrArg (fun u : R2 => u 0) e
  have e₁ : x 1 = y 1 := congrArg (fun u : R2 => u 1) e
  rw [room_iff, room_iff, e₀, e₁]

lemma own_side (d : Rigging) (x : R3) : Own d (side d x) x := by
  classical
  intro c hx
  unfold side
  cases c
  · exact decide_eq_false fun ht => by
      have := d.n.U.room_gap hx ht
      rw [dist_self, mul_zero] at this
      norm_num at this
  · exact decide_eq_true hx

lemma Own.vert (hx : Own d b x) (e : hor y = hor x) : Own d b y :=
  fun c hy => hx c ((room_vert e).mp hy)

lemma Own.loc (hx : Own d b x) : ∀ᶠ y in 𝓝 x, Own d b y := by
  unfold Own; rw [eventually_all]
  intro c
  by_cases h : b = c
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [room_closed.isOpen_compl.eventually_mem
      (fun hy => h (hx c hy))] with y hy hy' using (hy hy').elim

lemma Own.settle {E : Type*} [Zero E] (hx : Own d b x) (g : Bool → E)
    (s : ∀ c, Own d c x → g c ≠ 0 → x ∈ room d c) :
    g (side d x) = g b := by
  have h := own_side d x
  by_cases hz : g (side d x) = 0
  · rw [hz]
    exact Eq.symm (by_contradiction fun hn => hn ((h _ (s _ hx hn)) ▸ hz))
  · rw [← hx _ (s _ h hz)]

lemma width_U (h : d.OK) : 0 < d.n.U.w ∧ d.n.U.w ≤ d.p.tierBudget 220100 := by
  unfold Flat.w
  constructor <;> payfund [h.chartU.size.1, h.chartU.size.2, h.U_r]

/-! ### Low compensation -/

namespace Pantry

/-- Look back from the wing translation. -/
def δ (d : Rigging) (b : Bool) := -(d.n.U.w * Rigging.stepOut b 0)

/-- A horizontal displacement, used in either room. -/
def kick (d : Rigging) (b : Bool) : R3 := δ d b • unitVec 0

def compensate (d : Rigging) (b : Bool) : (R3 → ℂ) →ₗ[ℝ] (R3 → ℂ) where
  toFun u x := u x - u (x + kick d b)
  map_add' _ _ := funext fun _ => add_sub_add_comm ..
  map_smul' c f := funext fun x => (smul_sub c (f x) (f _)).symm

def alter (d : Rigging) (L : Bool → (R3 → ℂ) →ₗ[ℝ] (R3 → ℂ)) :
    Target →ₗ[ℝ] Target where
  toFun f a x := if a = 0 then L (side d x) (f a) x else f a x
  map_add' f g := by funext a x; by_cases ha : a = 0 <;> simp [ha]
  map_smul' c f := by funext a x; by_cases ha : a = 0 <;> simp [ha]

def adjust (d : Rigging) := alter d (compensate d)
def store (d : Rigging) := alter d (fun b => slider (δ d b))

variable {k : ℕ} {Λ : Carriers} {f g : Target} {a : ℝ}
variable (h : d.OK) (hg : Core d k Λ f g)
include h

lemma kick_size : |δ d b| = d.n.U.w * 0.65 := by
  rw [δ, abs_neg, abs_mul, abs_of_pos (width_U h).1]
  cases b <;> norm_num [Rigging.stepOut]

/-- Core support is in a reduced box. -/
def Tiny (d : Rigging) (b : Bool) (x : R3) :=
  |d.n.U.w⁻¹ * x 0 - Twin.location b 0| ≤ 0.313 ∧
  |d.n.U.w⁻¹ * x 1 - Twin.location b 1| ≤ 0.313

omit h in
private lemma tiny_translate_iff (t : ℝ) : Tiny d b (x + t • unitVec 0) ↔
    |d.n.U.w⁻¹ * x 0 - Twin.location b 0 + d.n.U.w⁻¹ * t| ≤ 0.313 ∧
    |d.n.U.w⁻¹ * x 1 - Twin.location b 1| ≤ 0.313 := by
  simp [Tiny, unitVec_apply, mul_add, add_sub_right_comm]

include hg

lemma tiny (ha : a ∈ Λ.base) (hx : g a x ≠ 0) :
    ∃ b, Tiny d b x ∧ (a ≠ 0 → b = false) := by
  obtain ⟨y, b, hy, hb, _, rfl⟩ := hg.support a ha x hx
  have ht : Tiny d b (d.bind y) := h.insertion.room b y hy
  exact ⟨b, by simpa [Tiny, ez, unitVec_apply] using ht, hb⟩

/-- Even the displacement segment from a room's core box stays
in that room, either direction. -/
lemma during (ha : a ∈ Λ.base) (hx : Own d b x) {t}
    (ht : t ∈ uIcc (δ d b) 0) (hn : g a (x + t • unitVec 0) ≠ 0) :
    x ∈ room d b ∧ (a ≠ 0 → b = false) ∧ Tiny d b (x + t • unitVec 0) := by
  obtain ⟨c, hc, hb⟩ := tiny h hg ha hn
  have hh : |d.n.U.w⁻¹ * t| ≤ 0.65 := by
    rw [abs_mul, abs_inv, abs_of_pos (width_U h).1, inv_mul_le_iff₀ (width_U h).1,
      ← kick_size (b := b) h]
    simpa using abs_sub_right_of_mem_uIcc ht
  have hm : x ∈ room d c := by
    rw [tiny_translate_iff] at hc
    rw [room_iff]
    refine ⟨?_, hc.2.trans (by norm_num)⟩
    rw [← add_sub_cancel_right (_ - _) (d.n.U.w⁻¹ * t)]
    exact (abs_sub ..).trans ((add_le_add hc.1 hh).trans (by norm_num))
  have he := hx c hm
  subst c
  exact ⟨hm, hb, hc⟩

lemma wing (ha : a ∈ Λ.base) (hx : Own d b x)
    (hn : g a (x + kick d b) ≠ 0) : d.wingBase.hot x = 1 := by
  have ht := (during h hg ha hx left_mem_uIcc hn).2.2
  have e : d.n.U.w⁻¹ * δ d b = - Rigging.stepOut b 0 := by
    rw [δ, mul_neg, inv_mul_cancel_left₀ (width_U h).1.ne']
  rw [tiny_translate_iff, e] at ht
  apply h.insertion.wing_room b
  constructor
  · change |d.n.U.w⁻¹ * x 0 - (Twin.location b 0 + Rigging.stepOut b 0)| ≤ _
    rw [← sub_sub]
    exact ht.1
  · change |d.n.U.w⁻¹ * x 1 - (Twin.location b 1 + 0)| ≤ _
    rw [add_zero]
    exact ht.2

lemma core_support (ha : a ∈ Λ.base) (hx : Own d b x)
    (hn : g a x ≠ 0) : x ∈ room d b ∧ (a ≠ 0 → b = false) :=
  have s := during h hg ha hx right_mem_uIcc (by simpa)
  ⟨s.1, s.2.1⟩

lemma comp_support (ha : a ∈ Λ.base) (hx : Own d b x)
    (hn : compensate d b (g a) x ≠ 0) : x ∈ room d b := by
  by_cases he : g a x = 0
  · exact (during h hg ha hx left_mem_uIcc (fun h0 => hn
      (sub_eq_zero.mpr (he.trans h0.symm)))).1
  · exact (core_support h hg ha hx he).1

omit h in
lemma smooth (ha : a ∈ Λ.base) : ContDiff ℝ ∞ (g a) :=
  contDiff_iff_contDiffAt.mpr fun x => (hg.sharp a ha x).smooth

lemma slide_support (ha : a ∈ Λ.base) (hx : Own d b x)
    (hn : slider (δ d b) (g a) x ≠ 0) : x ∈ room d b := by
  obtain ⟨t, ht, hm⟩ := slider_support (smooth hg ha).continuous hn
  exact (during h hg ha hx ht hm).1

variable (ha : a ∈ Λ.base)
include ha

omit h hg ha in
lemma alter_high {L} (e : a ≠ 0) : alter d L g a = g a :=
  funext fun _ => ite_eq_right e

lemma adjusted (e : a = 0) (hx : Own d b x) :
    adjust d g a x = g a x - g a (x + kick d b) :=
  (ite_eq_left e).trans (hx.settle (fun b => compensate d b (g a) x)
    (fun _ => comp_support h hg ha))

lemma stored (e : a = 0) (hx : Own d b x) :
    store d g a x = slider (δ d b) (g a) x :=
  (ite_eq_left e).trans (hx.settle (fun b => slider (δ d b) (g a) x)
    (fun _ => slide_support h hg ha))

lemma quiet (hx : d.wingBase.hot x ≠ 1) : adjust d g a x = g a x := by
  by_cases e : a = 0
  · rw [adjusted h hg ha e (own_side d x)]
    apply sub_eq_self.mpr
    by_contra hn
    exact hx (wing h hg ha (own_side d x) hn)
  · rw [adjust, alter_high e]

lemma cold (hx : x ∉ d.wing.dom) : adjust d g a =ᶠ[𝓝 x] g a := by
  have nc : x ∉ tsupport d.wingBase.hot :=
    fun he => hx (h.chartWing.interior.subset he)
  filter_upwards [h.chartWing.interior.closed.isOpen_compl.eventually_mem nc] with y hy
  apply quiet h hg ha
  intro hot
  have hz := image_eq_zero_of_notMem_tsupport hy
  rw [hot] at hz
  exact one_ne_zero hz

/-- Keep horizontal price sharp: locally the envelope is unchanged,
or else only the wing term. -/
lemma snap : Sharp d.p k Λ a (adjust d g a) x := by
  by_cases e : a = 0
  swap
  · rw [adjust, alter_high e]
    exact hg.sharp a ha x
  by_cases hw : x ∈ d.wing.dom
  swap
  · exact (hg.sharp a ha x).congr (cold h hg ha hw)
  let b := side d x
  have own : Own d b x := own_side d x
  refine (hg.sharp a ha (x + kick d b)).shift.neg.congr ?_
  filter_upwards [h.chartWing.chart.dom_open.eventually_mem hw, own.loc] with y hy hb
  have hz : g a y = 0 := by
    by_contra hn
    obtain ⟨z, c, hz, _, hr⟩ := hg.support a ha y hn
    have hd := h.chartT.hot _ (by rw [h.insertion.roomsT c _ hz]; norm_num)
    have hrr : d.wing.Rel (d.bind z) y := hr
    exact h.safe.wing _ hd ((hrr.mem_iff h.chartWing.chart.dom_periodic).mpr hy)
  rw [adjusted h hg ha e hb, hz, zero_sub]
  rfl

omit h hg ha in
lemma alter_per {L} {v : R3} (hvert : hor v = 0) (hp : Function.Periodic (g a) v)
    (hl : ∀ b, Function.Periodic (L b (g a)) v) :
    Function.Periodic (alter d L g a) v := by
  intro x
  have same : side d (x + v) = side d x := by
    simp [side, room_vert (show hor (x + v) = hor x by rw [map_add, hvert, add_zero])]
  simp only [alter, LinearMap.coe_mk, AddHom.coe_mk, same, hl _ x, hp x]

lemma pantry_cost (z : ℝ) (n : ℕ) :
    JetBoundOn n 2 (width d.p) (fun u => store d g a (put u z)) univ (d.p.tierBudget 221000) := by
  refine slip_iff.mp (fun x => ?_) z
  have j y := (hg.sharp a ha y).horiz n
  by_cases e : a = 0
  · let b := side d x
    have sl : store d g a =ᶠ[𝓝 x] slider (δ d b) (g a) :=
      (own_side d x).loc.mono fun _ => stored h hg ha e
    refine ((slider_jet (smooth hg ha) j x).congr (slip_congr sl)).weaken ?_
    rw [kick_size h]
    payfund [width_U h, cap_range d.p Λ a]
  · rw [store, alter_high e]
    exact (j x).weaken (by payfund [cap_range d.p Λ a])

omit ha

/-! ### Reading off horizontal derivatives -/

section

omit h hg

lemma axis_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : R3 → E} (hf : Differentiable ℝ F) (x : R3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => F (x + t • unitVec i)) (partialDeriv i F x) 0 :=
  (hf x).hasFDerivAt.hasLineDerivAt _

lemma focus {P : R3 → Prop} (e : ∀ᶠ u in 𝓝 0, P (put u 0)) {i : Fin 3} (hi : i ≠ 2) :
    ∀ᶠ t : ℝ in 𝓝 0, P (t • unitVec i) := by
  have s : Tendsto (fun t : ℝ => hor (t • unitVec i)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => hor (t • unitVec i)) by fun_prop).tendsto 0
  filter_upwards [s.eventually e] with t ht
  have e : (t • (unitVec i : R3)) 2 = 0 := by simp [unitVec_apply, Ne.symm hi]
  rwa [← put_hor (t • unitVec i), e]

lemma letter_slice {F G : R3 → ℝ} (hf : Differentiable ℝ F) (hg' : Differentiable ℝ G)
    {c : ℝ} (e : ∀ᶠ u in 𝓝 0, F (x + put u 0) = c * G (y + put u 0)) :
    letter F x = c • letter G y := by
  have key i (hi : i ≠ 2) : partialDeriv i F x = c * partialDeriv i G y :=
    (axis_deriv hf x i).unique (((axis_deriv hg' y i).const_mul c).congr_of_eventuallyEq
      (focus (P := fun v => F (x + v) = c * G (y + v)) e hi))
  have val : F x = c * G y := by simpa using e.self_of_nhds
  ext i
  fin_cases i <;> simp [letter, key, val]

end

/-! ### The upload contract -/

lemma bind (hx : x ∈ d.T.dom) :
    profile Λ (adjust d g) (d.bind x) = profile Λ f x := by
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(cold h hg ha (h.safe.wing x hx)).self_of_nhds, hg.run a ha x hx]

lemma lifted (hf : TargetOK d.p d.plan Λ k f) :
    Lifted d k Λ f (adjust d g) := by
  have sm a ha := contDiff_iff_contDiffAt.mpr
    (fun x => (snap h hg (a := a) ha (x := x)).smooth)
  exact {
    smooth := sm
    letters := {
      horiz _ ha z n := slip_iff.mp (fun _ => (snap h hg ha).horiz n) z
      mixed _ ha _ _ := (snap h hg ha).mixed
    }
    per a ha := alter_per (by simp) (hg.per a ha) (fun b x => by
      dsimp [compensate]
      rw [add_right_comm x _ (kick d b), hg.per a ha x, hg.per a ha])
    support a ha x hn := by
      by_cases hw : d.wingBase.hot x = 1
      · exact .inr hw
      · rw [quiet h hg ha hw] at hn
        obtain ⟨y, b, hy, _, hr⟩ := hg.support a ha x hn
        exact .inl ⟨y, h.insertion.roomsT _ _ hy, hr⟩
    agrees x hx := by
      rw [← one_smul ℝ (letter (profile Λ f) x)]
      apply letter_slice ((smooth_profile sm).differentiable (by simp))
        ((smooth_profile hf.smooth).differentiable (by simp))
      filter_upwards [Bind.pan_leg h.insertion.maps (h.chartT.chart.dom_open.mem_nhds hx)]
        with u ⟨hu, e⟩
      rw [← e, bind h hg hu, one_mul]
  }

lemma ready (hΛ : Palette d.p Λ) (hf : TargetOK d.p d.plan Λ k f) :
    Pantry d k Λ f (adjust d g) (store d g) where
  lift := lifted h hg hf
  high a e := by rw [adjust, store, alter_high e, alter_high e]
  low x := by
    have own := own_side d x
    have ha := hΛ.zero_mem
    rw [adjusted h hg ha rfl own]
    apply (slider_deriv (smooth hg ha).continuous x).congr_of_eventuallyEq
    apply focus (P := fun v => store d g 0 (x + v) = slider (δ d (side d x)) (g 0) (x + v))
      _ (by decide)
    exact pan.eventually (own.loc.mono fun _ => stored h hg ha rfl)
  budget _ ha := pantry_cost h hg ha
  per a ha := alter_per (by simp) (hg.per a ha) (fun _ =>
    slider_per (smooth hg ha).continuous (hg.per a ha))
  conj a ha x := by
    by_cases e : a = 0
    · subst a
      rw [neg_zero, stored h hg ha rfl (own_side d x)]
      exact slider_real (smooth hg ha).continuous (by simpa using hg.conj 0 ha) _
    · rw [store, alter_high e, alter_high (neg_ne_zero.mpr e)]
      exact hg.conj a ha x
  support a ha _ _ own hn := by
    by_cases e : a = 0
    · refine ⟨?_, fun h => (h e).elim⟩
      rw [adjusted h hg ha e own, stored h hg ha e own] at hn
      exact hn.elim (comp_support h hg ha own) (slide_support h hg ha own)
    · rw [adjust, store, alter_high e, alter_high e, or_self] at hn
      exact core_support h hg ha own hn

end Pantry

def upload (d : Rigging) := (Pantry.adjust d).comp (core d)
def stock (d : Rigging) := (Pantry.store d).comp (core d)

lemma pantry {k : ℕ} {Λ : Carriers} {f : Target}
    (h : d.OK) (hp : Bind.Priced k d.p) (hΛ : Palette d.p Λ)
    (hf : TargetOK d.p d.plan Λ k f) :
    Pantry d k Λ f (upload d f) (stock d f) :=
  Pantry.ready h (Bind.packet h hf hΛ hp) hΛ hf

end Pantry

end VorticityPreparation.LayerGeneration.Area.Static

end

end OAI.MathematicalPhysics.NavierStokes
