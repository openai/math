module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Patch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# The lens operator and ellipticity

Putting the wave into FBI form, bounding coefficients and the input.
Freezing excludes the elliptic region; in particular we cannot be in
the non-null carrier case any more.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens

set_option autoImplicit false
open scoped Accelerate FastAdditive EstAuto
open Filter Topology

open FBI
open scoped Matrix Matrix.Norms.Elementwise

open scoped Dominance Est EvRW Price TensRing VDom
variable {α ι : Type} [Fintype ι] [DecidableEq ι] (L : Lens α ι)

local notation "d" => L.m.d
local notation "q" => L.target.q
local notation "x₀" => L.target.x

@[expose] public section
open scoped PD

/-! ## The operator -/

def Low : Prop := Ev (q = L.c.lf)

open Classical in
/-- Full frequency exponent and scale. -/
def e : ℝ := if L.Low then L.a else 1

abbrev s : ℋ ℝ := L.K.val ^ L.e
abbrev ρ : ℋ ℝ := L.r * L.s⁻¹

attribute [price_unfold] s ρ

open Classical in
/-- Extra cost if a high charge is not null. Ultimately this
will be zero. -/
def extra : ℝ := if L.Eikonal q then 0 else L.e - L.a

def θ : ℋ (X 4 → X 4) := fun y => L.s⁻¹ • L.c.grad q y

/-- Full frequency divided by s. -/
def ζ : ℋ (Phase → X 4) := fun z => L.θ z.1 + L.ρ • z.2

def cut : ℋ (X 4 → ℝ) := fog L.anchors (L.K.val ^ (-0.002 : ℝ))

/-- Demodulated and scaled wave operator near anchors. -/
def R : ℋ (Op 4 ι) := Patch.op L.P L.θ L.ρ L.s L.cut

def ℓ : ℋ (X 4 → Mat 4) := Patch.ell L.P

variable {x : ℋ (X 4)} {z : ℋ Phase}

theorem high (h : ¬ L.Low) : L.e = 1 ∧ L.a ≤ 0.92 := by
  have hm : L.m = .fine := by
    cases hm : L.m
    · exact (h (L.w.low hm)).elim
    · rfl
  have : L.cap L.m = 0.92 := by rw [hm]; rfl
  exact ⟨by simp [e, h], by price [L.numbers]⟩

theorem full_cost : L.a ≤ L.e ∧ L.e ≤ L.M ∧ 0 ≤ L.extra ∧ L.extra ≤ L.e - L.a := by
  have : L.a ≤ L.e ∧ L.e ≤ L.M := by
    by_cases h : L.Low
    · rw [show L.e = L.a by simp [e, h]]
      price [L.numbers]
    · price [L.high h, L.numbers]
  unfold extra
  split <;> price

theorem s_pos : Ev (0 < L.s) := by dominance
theorem ρ_pos : Ev (0 < L.ρ) := by dominance

theorem theta_low (h : L.Low) : Ev (L.θ = 0) := by
  evt [h, L.w.carrier.grad_lf] with h e
  funext y
  simp [θ, h, e]

variable {L}

theorem Inner.cut (hx : L.Inner x) : Ev (L.cut =ᶠ[𝓝 x] 1) := by
  obtain ⟨y, hy, h⟩ := hx
  exact fog_one hy h (by price)

namespace Safe
variable (hx : L.Safe x)
include hx

theorem theta : L.K.Sym 1e-10 0 L.θ x := by
  by_cases h : L.Low
  · evrw [L.theta_low h]; exact .zero ..
  · unfold θ
    est [L.w.grad_sym hx.dom hx.allowed, L.high h, L.w.tiny]

theorem theta_lo (h : ¬ L.Low) : L.K.Lo 0 (L.θ x) := by
  have ha := L.w.carrier.grad_lo hx.dom hx.allowed (Ev.not_iff.mpr h)
  unfold θ
  dominance only [ha, L.high h]

theorem wave : L.K.Sym 1e-10 1e-10 L.P x :=
  View.Band.bare_sym («d» := L.domain) L.w.wave (by price) x hx.dom

theorem metric : L.K.Sym 1e-10 0 L.g x :=
  View.Band.bare_sym («d» := L.domain) L.w.metric (by price) x hx.dom

theorem ell : L.K.Sym 1e-10 1e-10 L.ℓ x := by
  unfold ℓ Patch.ell Wave.WP.ell Wave.WP.d Wave.WP.c Wave.Coeff.p
  est [hx.wave]

theorem lower (j) : L.K.Sym 1e-10 1e-10 (fun y => (L.P y).low j) x := by
  unfold Wave.Coeff.low
  est [hx.wave]

theorem drift (j) : L.K.Sym 1e-10 2e-10 (Patch.B L.P j) x := by
  have h : L.K.Sym 1e-10 1e-10 (Patch.ell L.P) x := hx.ell
  unfold Patch.B
  have : L.K.Sym 1e-10 1e-10 (fun y => (L.P y).b j) x := hx.lower _
  est

end Safe

variable (L)

theorem temporal (x : ℋ (X 4)) : Ev (Temporal (L.g x)) :=
  Ev.forall_iff.mp L.w.temporal x

theorem principal (x : ℋ (X 4)) :
    Ev ((L.P x).p = Wave.wpOf (L.g x)) :=
  L.w.principal.mono fun h => congrFun h x

theorem symmetric (x : ℋ (X 4)) : Ev ((L.ℓ x).Symm) := by
  evt [L.principal x, L.temporal x] with hp ht
  unfold ℓ Patch.ell
  rw [hp]
  exact ht.wpOf_good.ell_symm

def g00 : ℋ (X 4 → ℝ) := fun y => (L.g y).inv 0 0

theorem negative (x : ℋ (X 4)) : Ev (L.g00 x < 0) :=
  (L.temporal x).mono fun h => h.inv_zero_neg

theorem size (x : ℋ (X 4)) : L.K.Bd 0 (temporalSize (L.g x)) := by
  obtain ⟨C, h⟩ := L.w.size
  dominance only [Gauge.Dom.of_temporalSize_le (P := L.K.g) (Ev.forall_iff.mp h x)]

theorem g00_bound (x : ℋ (X 4)) : L.K.Bd 0 (L.g00 x) := by
  have le : Ev (‖(L.g x).inv‖ ≤ temporalSize (L.g x)) := by
    evt []
    unfold temporalSize Mat.lapse
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)
  unfold g00
  vdom [le, L.size x]

theorem conformal (x : ℋ (X 4)) :
    Ev ((L.g x).inv = L.g00 x • L.ℓ x) := by
  evt [L.principal x, L.temporal x] with hp ht
  unfold ℓ Patch.ell g00
  rw [hp, ht.ell_wpOf, smul_inv_smul₀ ht.inv_zero_neg.ne]

theorem theta_bil (x : ℋ (X 4)) :
    Ev ((L.g x).inv.bil (L.c.grad q x) (L.c.grad q x) =
      L.g00 x * L.s^2 * (L.ℓ x).bil (L.θ x) (L.θ x)) := by
  evt [L.conformal x, L.s_pos] with h hs
  rw [h, ← smul_inv_smul₀ hs.ne' (L.c.grad q x)]
  simp only [Mat.smul_bil, Mat.bil_smul_left, Mat.bil_smul_right, θ, smul_eq_mul]
  ring

theorem eik_low (hl : L.Low) : L.Eikonal q := by
  intro x _ _
  evt [L.theta_low hl, L.theta_bil x] with h hb
  simp [hb, h]

variable {L}

theorem Safe.eik (hx : L.Safe x) (h : L.Eikonal q) :
    Ev ((L.ℓ x).bil (L.θ x) (L.θ x) = 0) := by
  evt [h x hx.dom hx.allowed, L.theta_bil x, L.s_pos, L.negative x] with h hb hs hg
  rw [hb] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg.ne (by positivity))

/-! ## Coefficient bounds and operator equality -/

private theorem Safe.leading (hx : L.Safe x) (i j) :
    L.K.Sym 1e-10 (L.extra + 1e-10)
      (fun y => Patch.leading L.ρ (L.ℓ y) (L.θ y) i j) x := by
  have := L.full_cost
  cases i <;> cases j <;> dsimp only [Patch.leading]
  · by_cases h : L.Eikonal q
    · have e : Ev (∀ y ∈ Metric.closedBall x (L.K.val ^ (-0.002 : ℝ)),
          (L.ℓ y).bil (L.θ y) (L.θ y) = 0) :=
        Ev.forall_imp.mpr fun y hy => (hx.near (by vdom [hy])).eik h
      refine .congr (.zero ..) ?_
      evt [e]
      filter_upwards [Metric.closedBall_mem_nhds x (Real.rpow_pos_of_pos L.K.pos _)] with y hy
      rw [e y hy, mul_zero]
    · have ec : L.extra = L.e-L.a := by simp [extra, h]
      est [hx.ell, hx.theta]
  all_goals est [hx.ell, hx.theta]

private theorem Safe.drift_scaled (hx : L.Safe x) (i) :
    L.K.Sym 1e-10 2e-10 (fun y => Patch.drift L.ρ L.P (L.θ y) y i) x := by
  cases i <;> dsimp only [Patch.drift] <;> est [hx.drift, hx.theta, L.full_cost]

variable (L)

/-- Strong bounds on Inner, global weaker bounds. -/
structure Tuning (w : ℝ) (x : ℋ (X 4)) : Prop where
  a (i j : Option (Fin 4)) :
    L.K.Sym w (L.extra + 1e-10) (L.R.a i j) x
  b (i : Option (Fin 4)) :
    L.K.Sym w 2e-10 (L.R.b i) x
  c : L.K.Sym w (-0.01) L.R.c x

private theorem tuning (hx : L.Safe x) {w : ℝ} (hw : 1e-10 ≤ w)
    (hc : L.K.Sym w 0 L.cut x) : L.Tuning w x := by
  constructor
  · intro i j
    change L.K.Sym _ _
      (fun y => L.cut y * Patch.leading L.ρ (L.ℓ y) (L.θ y) i j) _
    est [hx.leading i j]
  · intro i
    dsimp only [R, Patch.op]
    est [hx.drift_scaled i]
  · dsimp only [R, Patch.op]
    have : L.K.Sym 1e-10 1e-10 (Patch.potential L.P) x := hx.lower _
    est [L.full_cost, L.numbers]

theorem global (x : ℋ (X 4)) : L.Tuning 0.002 x := by
  have : Ev (L.cut =ᶠ[𝓝 x] 0) ∨ L.Safe x := fog_cases
  rcases this with h | h
  · refine ⟨fun i j => ?_, fun i => ?_, ?_⟩
    all_goals
      refine .congr (.zero ..) ?_
      evt [h]
      dsimp only [R, Patch.op]
      filter_upwards [h] with y hy
      simp only [hy, Pi.zero_apply, zero_mul, zero_smul]
  · exact L.tuning h (by price) fog_ok

theorem R_symmetric : Ev (∀ i j, L.R.a i j = L.R.a j i) := by
  have h : Ev (∀ x, (L.ℓ x).Symm) := Ev.forall_iff.mpr L.symmetric
  evt [h]
  intro i j
  funext x
  exact Patch.op_symm (h x) i j

variable {L}

theorem Inner.tuning (hx : L.Inner x) : L.Tuning 1e-10 x :=
  L.tuning hx.safe le_rfl (.congr (show L.K.Sym 1e-10 0 (fun _ => 1) x by est) hx.cut)

theorem Inner.symbol (hx : L.Inner z.1) :
    Ev (L.R.symbol z = -L.ρ⁻¹ * (L.ℓ z.1).bil (L.ζ z) (L.ζ z)) := by
  evt [hx.cut, L.ρ_pos] with e h
  exact Patch.op_symbol e.self_of_nhds h.ne'

theorem Safe.phase (hx : L.Safe x) : Ev (CAt 2 (L.c.phase q) x) :=
  L.w.carrier.phase q L.w.allowed.mem x hx.dom 2 le_top

def output (L : Lens α ι) : ℋ (X 4 → ι → ℂ) := L.R.apply L.r L.v

theorem Inner.output (hx : L.Inner x) :
    Ev (L.output x = L.s⁻¹ • L.input q x) := by
  have hu : Ev (CAt 2 L.u x) := (L.w.u_sym hx.safe.dom).uc 2 le_top
  have ha : Ev (∀ i j, DifferentiableAt ℝ (L.R.a i j) x) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => sym_diff (hx.tuning.a i j)
  evt [hu, ha, hx.safe.germ, hx.cut, hx.safe.phase, hx.safe.ell.uc 1 le_top, L.r_pos, L.s_pos]
    with hu ha hv hc hp he hr hs
  refine Patch.conjugate (m := fun y => Carrier.cis (-L.c.phase q y)) hc hr.ne' hs.ne'
    rfl hu he ?_ hv ?_ ha
  · unfold Carrier.cis; est
  · filter_upwards [hp.ev_nat] with y hy j
    unfold Carrier.cis
    pdiff
    simp only [θ, Carrier.grad, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_neg]
    tens_ring [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne')]

end

/-! ## Ellipticity

At the lens center, take test supremum. At this observation,
D is equivalent to multiplication by the observed frequency,
and the slow coefficients to their values, with a power saving.
-/

namespace Freeze

abbrev Fn (ι : Type) := X 4 → ι → ℂ

/-- Upper bound at the center. Track field regularity too. -/
structure Bound (p : ℝ) (v : ℋ (Fn ι)) : Prop where
  ok : L.K.FieldOK v
  hit {a : ℝ} (_ : L.K.HitLo (L.res L.m) v x₀ L.target.ξ a) : a ≤ p

variable {L} {v w : ℋ (Fn ι)} {p t : ℝ}

namespace Bound
open scoped VPrice

theorem mono (h : Bound L p v) (hp : p ≤ t) : Bound L t v :=
  ⟨h.ok, fun hh => (h.hit hh).trans hp⟩

theorem tame (h : Bound L p v) :
    L.K.HitTame (L.res L.m) v x₀ :=
  fun _ _ => h.ok _

theorem add (hv : Bound L p v) (hw : Bound L p w) :
    Bound L p (fun x => v x + w x) := by
  refine ⟨fun x => (hv.ok x).add (hw.ok x), fun hh => ?_⟩
  exact (hh.of_add (u := v) (v := w) (L.res_ok _) hv.tame).elim hv.hit hw.hit

theorem null (L : Lens α ι) (p : ℝ) : Bound L p (fun _ => 0) := by
  refine ⟨fun _ => jet_sym («d» := 0) (b := 0) (.zero ..), fun hh => ?_⟩
  obtain ⟨x, -, h⟩ := hh.val (L.res_ok _)
  dominance

theorem sum {σ : Type} [Fintype σ] {v : ℋ (σ → Fn ι)}
    (hv : ∀ i, Bound L p (v i)) : Bound L p (fun x => ∑ i, v i x) := by
  simpa only [Finset.sum_fn] using seq_sum_induction (s := Finset.univ) (f := v) (Bound L p)
    add (null ..) (fun i _ => hv i)

theorem eq (hv : Bound L p v) (e : ∀ [Cur] (x : X 4), w x = v x) : Bound L p w :=
  (show @w = @v from by funext i x; exact e x) ▸ hv

theorem mul {a : ℋ (X 4 → ℂ)} {t' : ℝ} (hv : Bound L p v)
    (hglobal : ∀ x : ℋ (X 4), L.K.Sym L.m.width t' a x)
    (hloc : ∀ x : ℋ (X 4), L.K.XNear (L.res L.m) x₀ x → L.K.Sym L.m.width t a x) :
    Bound L (p+t) (fun x => a x • v x) := by
  refine ⟨fun x => (jet_sym (hglobal x)).csmul (hv.ok x), fun hh => ?_⟩
  price [hv.hit (hh.of_smul (L.res_ok _) hloc)]

theorem smul (hv : Bound L p v) {c : ℋ ℂ} (hc : L.K.Bd t c) :
    Bound L (p+t) (fun x => c • v x) :=
  mul (a := fun _ => c) (t' := t) hv (fun _ => .const hc.dom) (fun _ _ => .const hc.dom)

theorem rsmul (hv : Bound L p v) {c : ℋ ℝ} (hc : L.K.Bd t c) :
    Bound L (p+t) (fun x => c • v x) := by
  simpa only [Complex.coe_smul] using hv.smul (c := Complex.ofReal c) (by dominance)

theorem factor {a : ℋ (X 4 → ℝ)} {t' : ℝ} (hv : Bound L p v)
    (ha : ∀ x : ℋ (X 4), L.K.Sym L.m.width t' a x)
    (hloc : ∀ x : ℋ (X 4), L.K.XNear (L.res L.m) x₀ x → L.K.Sym L.m.width t a x) :
    Bound L (p+t) (fun x => a x • v x) := by
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.coe_smul] using
    hv.mul (fun x => (ha x).clm Complex.ofRealCLM)
      (fun x hx => (hloc x hx).clm Complex.ofRealCLM)

theorem coeff {a : ℋ (X 4 → ℝ)} (hv : Bound L p v)
    (ha : ∀ x : ℋ (X 4), L.K.Sym L.m.width t a x) :
    Bound L (p+t) (fun x => a x • v x) :=
  hv.factor ha (fun x _ => ha x)

theorem post (M : (ι → ℂ) →L[ℂ] (ι → ℂ)) (hv : Bound L p v) : Bound L p (M ∘ v) :=
  ⟨fun x => (hv.ok x).clm (M.restrictScalars ℝ),
    fun hh => hv.hit (hh.of_fixedMap (L.res_ok _) hv.tame)⟩

open ContinuousLinearMap in
theorem mat {a : ℋ (X 4 → Matrix ι ι ℝ)} (hv : Bound L p v)
    (ha : ∀ x : ℋ (X 4), L.K.Sym L.m.width t a x) :
    Bound L (p+t) (fun x => act (a x) (v x)) := by
  have hs := sum fun i => sum fun j =>
    (hv.post ((single ℂ _ i).comp (proj j))).coeff
      fun x => ((ha x).apply i).apply j
  refine hs.eq fun x => ?_
  funext k
  simp [Finset.sum_apply, Pi.single_apply, act]

theorem d_residual (hv : Bound L p v) (i : Fin 4) :
    Bound L (p+L.m.width) (fun y => pd i v y - (Complex.I * L.target.ξ i) • v y) := by
  refine ⟨fun x => ?_, fun hh => ?_⟩
  · have hm : L.K.Bd L.a (L.target.ξ i) := by vdom [L.mag]
    exact ((hv.ok x).pd i).sub ((hv.smul (t := L.a) (by dominance)).ok x)
  · price [hv.hit (hh.of_pd_sub (i := i) (L.res_ok _) hv.tame (L.K.pow_mag _).1)]

theorem D_res (hv : Bound L p v) (i : Option (Fin 4)) :
    Bound L (p - d - 0.015) (fun y => D L.r i v y - freq i L.o.2 • v y) := by
  cases i with
  | none => simp only [D, freq, one_smul, sub_self]; exact null ..
  | some j =>
    have hc : L.K.Bd (-L.a) (-Complex.I * (L.r:ℂ)⁻¹) := by dominance
    refine (((hv.d_residual j).smul hc).mono (by price [L.numbers])).eq ?_
    intro _ x
    funext k
    simp only [D, freq, o, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_inv]
    tens_ring [Complex.I_mul_I]

theorem freq_bd (L : Lens α ι) (i) : L.K.Bd 0 (freq i L.o.2) := by
  cases i
  · dsimp [freq]; dominance
  · dsimp [freq]; vdom [L.center_mag]

theorem apply_D (hv : Bound L p v) (i : Option (Fin 4)) :
    Bound L p (D L.r i v) := by
  simpa only [sub_add_cancel] using
    ((hv.D_res i).mono (show _ ≤ p by price [L.numbers])).add
      ((hv.rsmul (freq_bd L i)).mono (by price))

theorem factor_a (hv : Bound L p v) (i j) :
    Bound L (p + (L.extra + 1e-10)) (fun y => L.R.a i j y • v y) :=
  hv.coeff fun x => ((L.global x).a i j).kcost (by price [L.numbers])

theorem change_a (hv : Bound L p v) (i j) :
    Bound L (p + (L.extra - d - 0.006))
      (fun y => (L.R.a i j y - L.R.a i j x₀) • v y) := by
  have := L.numbers
  have h (x : ℋ (X 4)) :
      L.K.Sym 0.002 (L.extra + 1e-10) (fun y => L.R.a i j y - L.R.a i j x₀) x := by
    est [(L.global x).a i j, ((L.global x₀).a i j).kval.dom]
  refine hv.factor (t' := L.extra + 1e-10) (fun x => by est [h x]) (fun x hx => ?_)
  have Δ := (Frame.res_near hx).wander_lip (fun z _ => ((L.global z).a i j).drift)
  exact ((h x).drift.kpay (by price) (by price)).ksym (Δ.mono (by price))

/-- Telescope `Dᵢ aᵢⱼ Dⱼ` minus frozen value. -/
theorem slot (hv : Bound L p v) (i j) :
    Bound L (p + (L.extra - d - 0.006))
      (fun y => D L.r i (fun x => L.R.a i j x • D L.r j v x) y -
        (L.R.a i j x₀ * freq i L.o.2 * freq j L.o.2) • v y) := by
  have h₁ := ((hv.apply_D j).factor_a i j).D_res i
  have h₂ := ((hv.D_res j).factor_a i j).rsmul (freq_bd L i)
  have h₃ := ((hv.change_a i j).rsmul (freq_bd L j)).rsmul (freq_bd L i)
  refine (((h₁.mono ?_).add (h₂.mono ?_)).add (h₃.mono ?_)).eq ?_
  · price
  · price
  · price
  · intro k y
    vprice (depth := 0)

theorem lower (hv : Bound L p v) :
    Bound L (p+2e-10) (fun y =>
      Complex.I • (∑ i, act (L.R.b i y) (D L.r i v y)) +
      act (L.R.c y) (v y)) := by
  have := L.numbers
  refine add ?_ (hv.mat (fun x => by est [(L.global x).c]))
  refine (smul (p := p+2e-10) (t := 0) ?_ (by dominance)).mono (by price)
  exact sum (v := fun i y => act (L.R.b i y) (D L.r i v y))
    fun i => (hv.apply_D i).mat fun x => by est [(L.global x).b i]

theorem residual (hv : Bound L p L.v) :
    Bound L (p + (L.extra - d - 0.006) + L.a)
      (fun y => L.output y - (L.r * L.R.symbol L.o) • L.v y) := by
  have hs := sum fun i => sum fun j => hv.slot i j
  refine ((hs.rsmul (L.K.pow_mag L.a).1).add
    (hv.lower.mono (by price [L.numbers, L.full_cost]))).eq ?_
  intro k y
  simp only [output, Op.apply, Op.symbol, o, Finset.sum_sub_distrib, Finset.sum_smul,
    mul_smul, smul_sub]
  abel

end Bound

variable (L)

theorem strongest :
    ∃ p, L.b ≤ p ∧ L.K.HitLo (L.res L.m) L.v x₀ L.target.ξ p ∧ Bound L p L.v := by
  obtain ⟨p, hl, hu⟩ := L.center_hit.hit.top (L.res_ok _) fun x _ => L.v_field x
  exact ⟨p, L.center_hit.le hu, hl, L.v_field, fun hh => hh.le hu⟩

theorem output_field : L.K.FieldOK L.output := by
  obtain ⟨p, -, -, hv⟩ := strongest L
  have ha := Bound.sum fun i => Bound.sum fun j =>
    ((hv.apply_D j).factor_a i j).apply_D i
  unfold output Op.apply
  simp only [add_assoc]
  exact ((ha.rsmul (L.K.pow_mag _).1).add
    (hv.lower.mono (by price [L.numbers, L.full_cost]))).ok

theorem tiny {z : ℋ Phase} {a : ℝ} (he : L.Earlier z)
    (h : L.K.HitLo (L.res L.m) L.output (L.node z).x (L.node z).ξ a) :
    a ≤ L.b - 5000*L.M := by
  obtain ⟨i, hi⟩ := (Scale.hitLo_pi_iff (L.res_ok _) (fun y _ => output_field L y)).mp h
  have hh : L.K.HitLo (L.res L.m) (fun y => ((L.s⁻¹:ℝ):ℂ) • L.input q y i)
      z.1 (L.node z).ξ a := by
    refine hi.change fun y hy => ?_
    simp only [Complex.coe_smul]
    have hx := he.inner.near ((Frame.res_near hy).mono (by price [L.numbers]))
    exact hx.output.mono fun h => congrFun h i
  have hc : L.K.Bd 0 (Complex.ofReal L.s⁻¹) := by dominance [L.numbers, L.full_cost]
  simpa only [sub_zero] using L.w.input_tiny he.site he.before
    (hh.of_smul (p := 0) (L.res_ok _) (fun _ _ => .const hc.dom))

/-- Smallness of the symbol at the center, with extra cost if non-null. -/
theorem elliptic : L.K.Bd (L.extra - d - 0.005) (L.R.symbol L.o) := by
  by_contra hn
  let c : ℋ ℝ := L.r * L.R.symbol L.o
  let t := L.extra - d - 0.005 + L.a
  have hc : L.K.Lo t (Complex.ofReal c) := by dominance +zeta
  obtain ⟨p, hp, hit, hv⟩ := strongest L
  let rr : ℋ (Fn ι) := fun x => L.output x - c • L.v x
  have hh : L.K.HitLo (L.res L.m) (fun x => L.output x - rr x) x₀ L.target.ξ (p+t) := by
    simpa only [Complex.coe_smul, rr, sub_sub_cancel] using hit.cmul_lo hc
  rcases hh.of_sub (u := L.output) (v := rr) (L.res_ok _)
    (fun x _ => output_field L x) with h | h
  · rw [← L.center_node] at h
    price +zeta [tiny L L.earlier_center h, L.numbers, L.full_cost]
  · price +zeta [hv.residual.hit h]

end Freeze

/-- Non-null case excluded. -/
public theorem eikonal : L.Eikonal q := by
  by_contra hn
  have high := L.high (fun h => hn (L.eik_low h))
  have hs := (L.inner_anchor L.anchor_center).safe
  have h := ((L.w.dichotomy q).resolve_left hn) x₀ hs.dom hs.allowed
  have lo : L.K.Lo 0 ((L.ℓ x₀).bil (L.θ x₀) (L.θ x₀)) := by
    evrw [L.theta_bil x₀] at h
    dominance only [h, L.g00_bound x₀, high.1]
  have sm : L.K.Bd (-0.01) ((L.ℓ x₀).bil (L.ζ L.o) (L.ζ L.o)) := by
    have hp := Freeze.elliptic L
    evrw [L.zone_center.inner.symbol] at hp
    change L.K.Bd (-0.01) ((L.ℓ L.o.1).bil _ _)
    dominance only [hp, L.full_cost, L.numbers]
  have dx : L.K.Bd (-0.08) (L.ρ • L.o.2) := by dominance [L.center_mag]
  have ht := hs.theta.kval
  have hm := hs.ell.kval
  change L.K.Bd _ ((L.ℓ x₀).bil (L.θ x₀ + _) (L.θ x₀ + _)) at sm
  simp only [Mat.bil_add_left, Mat.bil_add_right] at sm
  dominance only [sm, hm.bil dx dx, hm.bil dx ht, hm.bil ht dx, lo]

public theorem extra_zero : L.extra = 0 := by simp [extra, L.eikonal]

/-- Smallness of the symbol at the center. -/
public theorem center_elliptic : L.K.Bd (-d-0.005) (L.R.symbol L.o) := by
  simpa only [L.extra_zero, zero_sub] using Freeze.elliptic L

/-- Windowed force bound to feed the energy estimate. -/
public theorem Earlier.output_bound {L : Lens α ι} {z : ℋ Phase} (h : L.Earlier z) :
    L.K.Bd (L.b-1000*L.M) (window L.r L.output z) := by
  by_contra hn
  have hl : L.K.Lo (L.b-1000*L.M) (window L.r L.output z) := by dominance
  have hs : L.K.SuppMod L.output := L.v_supp.mono (.all (fun [Cur] => output_supp ..))
  obtain ⟨y, e, hit⟩ := L.sample (Freeze.output_field L) hs hl
  price [Freeze.tiny L (h.near (e.mono (by price))) hit, L.numbers]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Lens
