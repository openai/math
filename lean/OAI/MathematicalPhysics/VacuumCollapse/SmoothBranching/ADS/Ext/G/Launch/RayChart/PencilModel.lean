module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilShield
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart.PencilCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Estimating and interpreting the Hamiltonian

Two-jet estimates for the Hamiltonian using comparison with the
stationary perturbation. Part of launching the pencil in the reflecting
proof (ADS ggeo, gend).

* `model`: comparison with the stationary perturbation. We get two-jet
  estimates from compact (!) AF-close hypotheses. Here we use the algebraic
  root over Schwarzschild, with tangential correction, and cancellation
  to second order in that correction. (Cf. `Shield`.)
* `Gentle`: Hamiltonian estimates. Near-region comparison with the
  model and far-region comparison with an angle-independent function.
  From these we obtain the desired Lipschitz and rotation estimates on
  the characteristic vector field.
* `Bow`: data defining the Hamiltonian at one radius and pulse label.
  We start with the normal (`dt` minus reference graph gradient). To apply
  the Hamiltonian we use `sight` (normalize the first state component)
  for the angle, the second state component for the scaled momentum, and
  the third for the scaled time correction. We calculate a corrected
  normal `needle`, null at corrected time along this angle. Differentiating
  the null equation with respect to momentum gives a formula for angular
  velocity in terms of the null vector dual to this corrected normal.
* `makeBow`: brings in the actual metric and reference graph. We package
  the hypotheses to justify the calculations and estimates above.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc AxK Wave Screen Screen.Pulse
open Echo.Rays (Dir)
open scoped Matrix FastAdd

variable [Request] [Design] [Block]

/-- Tangential projection. -/
def tangent (n v : KV 3) := v - (v ⬝ᵥ n) • n

def sight (p : State) : KS2 := KSph.toSph p.1

/-- Tangential correction in angular covector. -/
def impulse (χ : K) (p : State) :=
  (-charge * stereo χ) • tangent (sight p).val p.2.1

/-- State domain, with room for perturbing any component. -/
structure Onboard (p : State) : Prop where
  price : Price 0 p
  wide : ExactPrice 0 p.1

def aboard : Set State := {p | Onboard p}

variable {p : State} {σ : Dir} {χ : K}

lemma Onboard.stay (h : Onboard p) : disc 0 p ⊆ aboard := by
  intro y hy
  rw [mem_disc] at hy
  exact ⟨by zprice [hy,h.price], add_sub_cancel p.1 y.1 ▸ h.wide.add hy.fst⟩

lemma tangent_dot {n : KV 3} (hn : n ⬝ᵥ n = 1) (v) :
    tangent n v ⬝ᵥ n = 0 := by
  rw [tangent,sub_dotProduct,smul_dotProduct,hn,smul_eq_mul,mul_one,sub_self]

lemma impulse_dot : impulse χ p ⬝ᵥ (sight p).val = 0 := by
  rw [impulse,smul_dotProduct,tangent_dot (sight p).prop,smul_zero]

lemma impulse_price (h : Onboard p) (hx : Clear χ) : Price 4000 (impulse χ p) := by
  rw [impulse,tangent]; zprice [sphere_price (sight p),h.price.2.1,hx.stereo_exact]

lemma dot_arc {d : ℕ} {x y : K → KV d} (hx : Arc x) (hy : Arc y) :
    Arc (fun t => x t ⬝ᵥ y t) :=
  hx.bilinear hy (dotProductBilin K K)

lemma stick_arc {f} (χ : K) (hf : Arc f) : Arc (fun t => stick χ (f t)) :=
  (Arc.const _).smul ((Arc.const _).ktx hf)

lemma trial_arc (σ χ) {n A v} (hn : Arc n) (ha : Arc A) (hv : Arc v) :
    Arc (fun t => trial σ χ (n t) (A t) (v t)) :=
  (ha.sub ((Arc.const _).smul (stick_arc _ hn))).add
    ((Arc.const _).smul ((Arc.const _).ktx hv))

lemma sight_arc [KGeom] {p : K → State} (hs : Arc p) (h : ∀ t ∈ delta, Onboard (p t)) :
    Arc (fun t => sight (p t)) :=
  hs.fst.toSph (fun t ht => (h t ht).wide)

lemma impulse_arc [KGeom] {p : K → State} (χ) (hs : Arc p) (h : ∀ t ∈ delta, Onboard (p t)) :
    Arc (fun t => impulse χ (p t)) := by
  have n : Arc (fun t => (sight (p t)).val) := sight_arc hs h
  have b := hs.snd.fst
  exact (Arc.const _).smul (b.sub ((dot_arc b n).smul n))

lemma square_arc {x} (hx : Arc x) : Arc (fun t => KerrK.square (x t)) :=
  fun i j => (hx.apply i).mul (hx.apply j)

lemma shield_arc (χ) {f} (hf : Arc f) : Arc (fun t => shield χ (f t)) :=
  (Arc.const _).add ((Arc.const _).smul (square_arc ((Arc.const _).ktx hf)))

lemma root_arc [ArcTheory] [ElemTheory] {n G u} {r}
    (hn : Arc n) (hg : Arc G) (hu : Arc u)
    (t : ∀ i ∈ delta, Trim r σ χ (n i) (G i) (u i)) :
    Arc (fun i => root σ χ (n i) (G i) (u i)) := by
  have t₀ := t 0 zero_mem_delta
  have inv := hg.matrix_invZ (fun i hi => (t i hi).det.price) t₀.det.low
  have ξ := stick_arc χ hn
  have E := dot_arc hu (inv.mulVecZ hu)
  have R := dot_arc hu (inv.mulVecZ ξ)
  have D : Arc (fun i => discr (stick χ (n i)) (G i) (u i)) :=
    (R.pow 2).sub ((dot_arc ξ (inv.mulVecZ ξ)).mul E)
  have V := D.sqrt (t₀.discr_one.unit t₀.pos .one).low
    (fun i hi => (t i hi).discr_one.left.sub t₀.discr_one.left)
  have den_arc := R.sub ((Arc.const σ.val).mul V)
  have fix_arc := E.div den_arc (fun i hi => (t i hi).den_exact.price) t₀.den_exact.low
  unfold root
  simp only [div_eq_mul_inv]
  exact (Arc.const _).add (fix_arc.mul (Arc.const _))

/-- Unit for measuring the metric perturbation in the near region. -/
def coin (χ : K) := charge^2 * cost χ

lemma coin_ne (hx : Clear χ) : coin χ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (mon_pos _).ne') hx.cost_pos.ne'

def proxy (σ : Dir) (χ : K) (n : KV 3) (v : KV 3) (m : KMat 4 4) :=
  root σ χ n (shield χ n + m) (trial σ χ n (blank σ χ n) v)

/-- Introduce the scaled perturbation as a separate argument. -/
def focus (σ : Dir) (χ : K) (w : State × KMat 4 4) :=
  proxy σ χ (sight w.1).val (impulse χ w.1) (coin χ • w.2) - delay σ χ

lemma focus_price (hx : Clear χ) {w : State × KMat 4 4}
    (hs : Onboard w.1) (he : Price 0 w.2) : Price 8000 (focus σ χ w) := by
  obtain ⟨_,hc⟩ := exists_exact hx.cost_pos.ne'
  refine model_root hx (sight w.1).prop (impulse_price hs hx) impulse_dot hc.low ?_
  rw [add_sub_cancel_left,coin]; zprice [he,hc]

lemma focus_cost [KGeom] [ArcTheory] [ElemTheory]
    (hx : Clear χ) {w : State × KMat 4 4}
    (hs : Onboard w.1) (he : Price 0 w.2) :
    Cost 0 8000 (focus σ χ) w := by
  have a y (hy : y ∈ disc 0 w) : Onboard y.1 :=
    hs.stay (mem_disc.mpr (mem_disc.mp hy).fst)
  have b y (hy : y ∈ disc 0 w) : Price 0 y.2 :=
    (sub_add_cancel y.2 w.2) ▸ (mem_disc.mp hy).snd.price.add he
  refine Cost.of_disc ?_ (fun y hy => focus_price hx (a y hy) (b y hy))
  intro f hf hm
  have n : Arc (fun t => (sight (f t).1).val) := sight_arc hf.fst (fun _ ht => a _ (hm ht))
  have v := impulse_arc χ hf.fst (fun _ ht => a _ (hm ht))
  refine Arc.sub (root_arc (r := 4000) n ((shield_arc _ n).add ((Arc.const _).smul hf.snd))
    (trial_arc _ _ n ((Arc.const _).sub ((Arc.const _).smul (stick_arc _ n))) v) ?_)
    (Arc.const _)
  intro t ht
  refine trim_model hx (sight _).prop ?_ (impulse_price (a _ (hm ht)) hx)
  rw [add_sub_cancel_left,coin]; zprice [b _ (hm ht),hx.cost_price]

lemma srad_eq (x : KV 4) : srad x = krad (ksp x) := (krad_def _).symm

lemma schwarz_hol [ArcTheory] [KGeom] {x : KV 4} {a}
    (hr : ExactPrice (-a) (srad x)) (hx : 3 ≤ srad x) :
    Hol (schwarz 1) (disc (-a) x) := by
  intro f hf hm
  have d i (hi : i ∈ delta) : High (-a) (srad (f i) - srad x) := by
    obtain ⟨b,hb,w⟩ := mem_disc.mp (hm hi)
    rw [srad_eq,srad_eq]
    refine ⟨b,hb,Price.krad_sub ?_⟩; exact w.ksp
  have e i (hi : i ∈ delta) : ExactPrice (-a) (srad (f i)) := by zprice [d i hi, hr]
  have v : Arc (fun i => (srad (f i))⁻¹) :=
    ((by
      simp only [srad_eq] at *
      exact hf.ksp.krad (fun i hi => exactPrice_krad_iff.mp (e i hi))) :
        Arc (fun i => srad (f i))).inv (fun i hi => (e i hi).price) (e _ zero_mem_delta).low
  have w := (Arc.const (2*1 : K)).mul v
  have n : Arc (fun i => sdir (f i)) := v.smul hf.ksp
  unfold schwarz schwarzFar
  refine ((Arc.const _).add (w.smul (Arc.const _))).add
    ((w.div ((Arc.const _).sub w) (p := 0) ?_ ?_).smul (square_arc ((Arc.const _).ktx n)))
  · intro i hi; zprice +sign [hr,hx,e i hi]
  · have k : srad x / 10 > -(srad (f 0) - srad x) := by zprice +sign [hr,hx,d 0 zero_mem_delta]
    have j : (1:K)/5 < 1 - 2 * 1 * (srad (f 0))⁻¹ := by
      rw [← div_eq_mul_inv, lt_sub_comm, div_lt_iff₀ (by karith [k,hx])]
      karith [k,hx]
    zprice +sign [j]

/-- The pilot hypotheses used to estimate the proxy root. -/
structure Fitted (π : Pilot) (Q : KMat 3 3) : Prop where
  shape : π.Shape
  close : ClosePilot π
  frame : Ortho Q

def blockChip (π : Pilot) (Q : KMat 3 3) (x : KV 4) :=
  (coreMap Q)ᵀ * (π.g - schwarz 1) x * coreMap Q

namespace Fitted
variable [KGeom] [ArcTheory] {π : Pilot} {Q : KMat 3 3} (k : Fitted π Q)
include k

lemma residual_hol {x : KV 4} {a}
    (hr : ExactPrice (-a) (srad x)) (hx : 3 ≤ srad x) :
    Hol (π.g - schwarz 1) (disc (π.width-a) x) := by
  refine ((k.shape.reg.hol _ (.inl hx)).mono ?_).sub ((schwarz_hol hr hx).mono ?_)
  · intro y hy
    show High _ _
    zprice [mem_disc.mp hy,hr]
  · intro y hy
    rw [mem_disc]; zprice [k.shape.width,mem_disc.mp hy]

lemma block_hol {x : KV 4} {a} (hr : ExactPrice (-a) (srad x)) (hx : 3 ≤ srad x) :
    Hol (blockChip π Q) (disc (π.width-a) x) :=
  fun _ hf hm => ((Arc.const _).mul (k.residual_hol hr hx hf hm)).mul (Arc.const _)

lemma block_cost {x : KV 4} {a} (hr : ExactPrice (-a) (srad x)) (hx : 3 ≤ srad x) :
    Cost (-a) ((s 260 : ℝ)+a) (blockChip π Q) x := by
  have b : Cost (-a) ((s 260 : ℝ)+a) (π.g - schwarz 1) x := by
    refine Cost.of_scaled ⟨_,k.residual_hol hr hx⟩ (fun n hn v hv => ?_)
    rw [mul_neg,sub_neg_eq_add,add_assoc,← one_add_mul]
    exact k.close _ (.inl hx) _ hr n hn _ hv
  refine Cost.comp (g := fun M => (coreMap Q)ᵀ * M * coreMap Q) ?_ b
  refine Cost.of_disc (fun _ hf _ => ((Arc.const _).mul hf).mul (Arc.const _)) ?_
  intro M hM
  zprice [b.value,mem_disc.mp hM,price_coreMap k.frame]

lemma chip_fixed_cost (hx : χ ∈ lane π.width) (hs : Onboard p) :
    Cost 0 0 (fun t => (coin χ)⁻¹ • chip π.g Q χ (sight t).val) p := by
  have h := clear_lane k.shape.width hx
  obtain ⟨a,e⟩ : ∃ a : ℝ, ExactPrice (-a) (bodyR χ) := by
    obtain ⟨a,e⟩ := exists_exact h.body_pos.ne'
    exact ⟨-a, by rwa [neg_neg]⟩
  have c : Cost 0 (-a) (fun t => core Q χ (sight t).val) p := by
    refine Cost.of_disc ?_ ?_
    · intro f hf hm
      exact (Arc.const _).ktx ((Arc.const _).smul ((Arc.const _).mulVecZ
        (sight_arc hf (fun _ ht => hs.stay (hm ht)))))
    · intro y _
      exact Price.zero.ktx (by zprice [e,sphere_price (sight y),k.frame.price])
  have r := core_rad h k.frame (sight p).prop
  have d := (k.block_cost (by rwa [r]) (by rw [r]; exact (lane_three k.shape.width hx).le)).comp c
  refine Cost.comp (g := fun M => (coin χ)⁻¹ • M) ?_ d
  refine Cost.of_disc (fun _ hf _ => (Arc.const _).smul hf) ?_
  intro M hM
  rw [coin,h.cost_eq]
  change M ∈ disc _ (blockChip π Q (core Q χ (sight p).val)) at hM
  zprice [d.value,mem_disc.mp hM,e,h.stereo_exact]

end Fitted

/-- Hamiltonian built using the pilot only. Used only as a proxy. -/
def model (π : Pilot) (Q : KMat 3 3) (σ : Dir) (χ : K) (p : State) :=
  proxy σ χ (sight p).val (impulse χ p) (chip π.g Q χ (sight p).val)

lemma Fitted.model_cost [KGeom] [ArcTheory] [ElemTheory]
    {π : Pilot} {Q} (k : Fitted π Q) (hx : χ ∈ lane π.width) (hs : Onboard p) :
    Cost 0 8000 (fun t => model π Q σ χ t - delay σ χ) p := by
  have h := clear_lane k.shape.width hx
  have d : Cost 0 0 (fun s => s) p :=
    Cost.of_disc .id (fun _ hm => (hs.stay hm).price)
  have b := k.chip_fixed_cost hx hs
  have e := (focus_cost (σ := σ) (w := (p,_)) h hs b.value).comp
    (f := fun y => (y,(coin χ)⁻¹ • chip π.g Q χ (sight y).val)) (d.pair b)
  unfold focus at e
  simp only [smul_inv_smul₀ (coin_ne h)] at e
  exact e

lemma dir_price_sub {x y : KV 3} {a b : ℝ} (hx : ExactPrice a x) (h : Price (a+b) (y-x)) :
    Price b ((KSph.toSph y).val - (KSph.toSph x).val) := by
  have e : Price (a+b) (krad x • ((KSph.toSph y).val - (KSph.toSph x).val)) := by
    rw [smul_sub,KSph.krad_smul_toSph]
    refine Price.sub_trans ?_ h
    have g : krad x • (KSph.toSph y).val - y =
        (krad x - krad y) • (KSph.toSph y).val := by rw [sub_smul,KSph.krad_smul_toSph]
    rw [g]; zprice [sphere_price (KSph.toSph y),h.krad_sub]
  rw [← inv_smul_smul₀ (exactPrice_krad_iff.mpr hx).ne_zero ((KSph.toSph y).val - _)]
  zprice [exactPrice_krad_iff.mpr hx,e]

lemma dir_high_sub {x y : KV 3} {a b : ℝ} (hx : ExactPrice a x) (h : High (a+b) (y-x)) :
    High b ((KSph.toSph y).val - (KSph.toSph x).val) := by
  obtain ⟨c,hc,w⟩ := h
  exact ⟨c-a,(lt_sub_iff_add_lt'.mpr hc),dir_price_sub hx (by rwa [add_sub_cancel])⟩

lemma sight_sub (hs : Onboard p) {b : ℝ} {q} (h : q ∈ disc b p) :
    High b ((sight q).val - (sight p).val) :=
  dir_high_sub hs.wide ((zero_add b).symm ▸ (mem_disc.mp h).fst)

lemma Fitted.model_hol [KGeom] [ArcTheory] [ElemTheory]
    {π : Pilot} {Q} (k : Fitted π Q) (hx : χ ∈ lane π.width) (hs : Onboard p) :
    Hol (model π Q σ χ) (disc π.width p) := by
  intro f hf hm
  have h := clear_lane k.shape.width hx
  have h' i (hi : i ∈ delta) : Onboard (f i) :=
    hs.stay (mem_disc.mpr ((mem_disc.mp (hm hi)).mono k.shape.width))
  have n : Arc (fun i => (sight (f i)).val) := sight_arc hf h'
  have chip_arc : Arc (fun i => chip π.g Q χ (sight (f i)).val) := by
    obtain ⟨a,e⟩ := exists_exact h.body_pos.ne'
    have r := core_rad h k.frame (sight p).prop
    apply k.block_hol (a := -a) (by rwa [r,neg_neg]) (by rw [r]; exact (lane_three k.shape.width hx).le)
    · exact (Arc.const _).ktx ((Arc.const _).smul ((Arc.const _).mulVecZ n))
    · intro i hi
      simp only [mem_disc,core]
      rw [← ktx_sub,sub_self,← smul_sub,← Matrix.mulVec_sub]
      exact High.zero.ktx (by zprice [sight_sub hs (hm hi),e,k.frame.price])
  refine root_arc (r := 4000) n ((shield_arc _ n).add chip_arc) (trial_arc _ _ n
    ((Arc.const _).sub ((Arc.const _).smul (stick_arc _ n))) (impulse_arc _ hf h')) ?_
  intro i hi
  refine trim_model h (sight _).prop ?_ (impulse_price (h' _ hi) h)
  rw [add_sub_cancel_left]
  exact (chip_price k.close k.shape.width hx k.frame (sight _).prop).mono (by price [])

/-! ## Rotation properties -/

lemma enlarge_inj : Function.Injective enlarge := by
  intro M N e
  ext i j
  have a := congrArg (fun m => m i.succ j.succ) e
  simpa [enlarge] using a

lemma enlarge_turntable (z : K) : enlarge (turntable z) = rotM z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Rotation about the pilot axis. -/
def yawMap (Q : KMat 3 3) (z : K) := Q * turntable z * Qᵀ

lemma turntable_ortho [AxK.Theory] (z : K) : Ortho (turntable z) := by
  apply enlarge_inj
  rw [enlarge_mul,← transpose_enlarge,enlarge_turntable,transpose_rotM,← rotM_add,
    neg_add_cancel,rotM_zero,enlarge_one]

lemma Ortho.yaw_ortho [AxK.Theory] {Q} (h : Ortho Q) (z : K) : Ortho (yawMap Q z) :=
  (h.mul (turntable_ortho z)).mul h.trans

lemma Ortho.yaw_left {Q} (h : Ortho Q) (z : K) :
    Qᵀ * yawMap Q z = turntable z * Qᵀ := by
  rw [yawMap,mul_assoc,← mul_assoc,h.tm,one_mul]

lemma Ortho.yaw_core {Q} (h : Ortho Q) (z : K) :
    coreMap Q * enlarge (yawMap Q z) = rotM z * coreMap Q := by
  rw [coreMap,← enlarge_turntable,← enlarge_mul,← enlarge_mul,Matrix.smul_mul,
    Matrix.mul_smul,h.yaw_left]

lemma Ortho.spin_iff {O} (h : Ortho O) {G H : KMat 4 4} :
    G = spin O H ↔ (enlarge O)ᵀ * G * enlarge O = H :=
  ⟨fun e => by
      rw [e,spin,← mul_assoc,← mul_assoc,h.larger.tm,one_mul,mul_assoc,h.larger.tm,mul_one],
   fun e => by
      rw [← e,spin,← mul_assoc,← mul_assoc,h.larger.mt,one_mul,mul_assoc,h.larger.mt,mul_one]⟩

lemma Ortho.tripod_frame {O} (h : Ortho O) (a b c n) :
    tripod a b c (O *ᵥ n) = spin O (tripod a b c n) := by
  rw [h.spin_iff]
  simpa only [one_smul,one_pow,one_mul] using tripod_pull a b c n 1 h

lemma spin_sub (O) (G H : KMat 4 4) :
    spin O (G-H) = spin O G - spin O H := by simp [spin,mul_sub,sub_mul]

lemma Fitted.chip_yaw [AxK.Theory] {π : Pilot} {Q} (k : Fitted π Q)
    (hx : χ ∈ lane π.width) {n} (hn : n ⬝ᵥ n = 1) (z) :
    chip π.g Q χ (yawMap Q z *ᵥ n) = spin (yawMap Q z) (chip π.g Q χ n) := by
  have o := turntable_ortho z
  have y := k.frame.yaw_ortho z
  have h := clear_lane k.shape.width hx
  have g : π.g (core Q χ (yawMap Q z *ᵥ n)) = spin (turntable z) (π.g (core Q χ n)) := by
    rw [spin,enlarge_turntable, ← (k.shape.toric _
      (core_ext k.shape.width hx k.frame hn _)).axial,← rotM_mulVec,← enlarge_turntable,
      core,core,enlarge_ktx, Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      k.frame.yaw_left]
  have s : schwarz 1 (core Q χ (yawMap Q z *ᵥ n)) =
      spin (turntable z) (schwarz 1 (core Q χ n)) := by
    rw [core_schwarz h k.frame ((y.dot n n).trans hn),core_schwarz h k.frame hn,
      Matrix.mulVec_mulVec,k.frame.yaw_left,← Matrix.mulVec_mulVec,o.tripod_frame]
  rw [y.spin_iff,chip,chip,Pi.sub_apply,Pi.sub_apply,g,s,← spin_sub]
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul,k.frame.yaw_core, mul_assoc,
    mul_assoc,k.frame.yaw_core,← enlarge_turntable]
  rw [Matrix.transpose_mul,mul_assoc,← mul_assoc (enlarge _)ᵀ,
    ← mul_assoc _ (enlarge _),o.spin_iff.mp rfl,mul_assoc]

lemma blank_frame (O n) : blank σ χ (O *ᵥ n) = enlarge O *ᵥ blank σ χ n := by
  rw [blank,blank,Matrix.mulVec_sub,Matrix.mulVec_smul,stick_frame,
    dt_eq,enlarge_ktx,Matrix.mulVec_zero]

lemma spin_add (O) (G H : KMat 4 4) :
    spin O (G+H) = spin O G + spin O H := by simp [spin,mul_add,add_mul]

lemma Ortho.sight_frame {O} (o : Ortho O) (hs : Onboard p)
    {q : State} (e : q.1 = O *ᵥ p.1) : (sight q).val = O *ᵥ (sight p).val := by
  have r : krad p.1 = krad q.1 := by rw [e,krad_def,krad_def,o.dot]
  apply smul_right_injective _ (KSph.krad_ne hs.wide.ne_zero)
  dsimp only
  rw [sight,sight,← Matrix.mulVec_smul,KSph.krad_smul_toSph,r,KSph.krad_smul_toSph]
  exact e

lemma Ortho.impulse_frame {O} (o : Ortho O) (hs : Onboard p)
    {q : State} (e : q.1 = O *ᵥ p.1) (f : q.2.1 = O *ᵥ p.2.1) :
    impulse χ q = O *ᵥ impulse χ p := by
  rw [impulse,impulse,tangent,tangent,o.sight_frame hs e,f,o.dot,
    Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_smul]

lemma Fitted.model_yaw [AxK.Theory] {π : Pilot} {Q} (k : Fitted π Q)
    (hx : χ ∈ lane π.width) (hs : Onboard p) (z) {q : State}
    (e : q.1 = yawMap Q z *ᵥ p.1) (f : q.2.1 = yawMap Q z *ᵥ p.2.1) :
    model π Q σ χ q = model π Q σ χ p := by
  have o := k.frame.yaw_ortho z
  rw [model,model,proxy,proxy,o.sight_frame hs e, o.impulse_frame hs e f,
    k.chip_yaw hx (sight p).prop,o.shield_frame,← spin_add,blank_frame,
    trial_frame,o.root_frame]

lemma tiny_slope [ArcTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (v : A) (r a p q : ℝ) :
    ∃ d : K, High a (d • v) ∧
      ∀ {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
        {f : A → B} {x}, Hol f (disc r x) → (∀ y ∈ disc r x, Price p (f y)) →
        Price q (d⁻¹ • (f (x+d • v) - f x) - difZ f x v) := by
  obtain ⟨b,hb⟩ := exists_price v
  obtain ⟨u,hu⟩ := exists_gt (max (max r a - b) (q-p+2*(r-b)))
  refine ⟨mon u, by zprice [hu,hb], ?_⟩
  intro B _ _ _ _ _ f x hf hp
  have hh : Price (u+b) ((x+mon u • v) - x) := by rw [add_sub_cancel_left]; zprice [hb]
  have hd := hf.price_sub_difZ_disc hp (mem_disc.mpr (hh.high (by price [hu]))) hh
  rw [add_sub_cancel_left,(show HolAt f x from ⟨_,hf⟩).difZ_dir_smul] at hd
  rw [← inv_smul_smul₀ (mon_pos u).ne' (difZ f x v), ← smul_sub]
  zprice [hd,hu]

/-! ## The estimated Hamiltonian -/

/-- Approximate independence of state; used on the far region. -/
def Muted (F : State → K) : Prop :=
  ∃ b, ∀ p, Onboard p → Pair (s 425) (F p) b

/-- Estimates for the Hamiltonian at one Radius, stamp and pulse label. -/
structure Gentle (π : Pilot) (Q : KMat 3 3) (σ : Dir) (χ : K) (F : State → K) : Prop where
  fitted : Fitted π Q
  width : π.width ≤ s 403
  lane : χ ∈ Pulse.lane π.width
  lifts : LiftsOn F aboard
  hol (p : State) (hp : Onboard p) : Hol F (disc (s 403) p)
  compared (hx : χ ∈ near π.width) (p : State) (hp : Onboard p) :
    Price (s 490) (F p - model π Q σ χ p)
  alternative : χ ∈ near π.width ∨ Muted F

lemma Onboard.stay_small (hp : Onboard p) : disc (s 403) p ⊆ aboard :=
  (disc_anti (by price [])).trans hp.stay

lemma mem_disc_slide {r y : State} {a : ℝ} (hy : y ∈ disc a p) :
    y+(r-p) ∈ disc a r := by
  rw [mem_disc,← add_sub_assoc,sub_right_comm,add_sub_cancel_right]
  exact hy

lemma Ortho.act_price {R} (o : Ortho R) {a : ℝ} (h : Price a p) : Price a (act R p) :=
  ⟨(zero_add a) ▸ o.price.mulVec h.1, (zero_add a) ▸ o.price.mulVec h.2.1, h.2.2⟩

lemma Ortho.act_disc {R} (o : Ortho R) {a : ℝ} {r : State} (h : r ∈ disc a p) :
    act R r ∈ disc a (act R p) := by
  rw [mem_disc,← map_sub]
  obtain ⟨b,hb,e⟩ := h
  exact ⟨b,hb,o.act_price e⟩

lemma Ortho.act_turn {R} (o : Ortho R) : act R (act Rᵀ p) = p := by
  show (R *ᵥ Rᵀ *ᵥ p.1,R *ᵥ Rᵀ *ᵥ p.2.1,p.2.2) = p
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,o.mt,Matrix.one_mulVec,Matrix.one_mulVec]

namespace Gentle

variable [KGeom] [ArcTheory] [ElemTheory]
variable {π : Pilot} {Q : KMat 3 3} {F G : State → K} (h : Gentle π Q σ χ F)
include h

lemma price (hp : Onboard p) : Price 0 (F p) := by
  rcases h.alternative with x | ⟨_,b⟩
  · zprice [h.compared x _ hp,(h.fitted.model_cost (σ := σ) h.lane hp).value,
      (clear_lane h.fitted.shape.width h.lane).delay_price σ]
  · exact (b _ hp).left

lemma calm : Calm aboard F where
  lifts := h.lifts
  lifts_dir v := by
    refine LiftsOn.limit fun q => ?_
    obtain ⟨d,hd,e⟩ := tiny_slope v (s 403) 0 0 q
    have m : Set.MapsTo (fun p => p+d • v) aboard aboard := fun p hp =>
      (Onboard.stay hp) (mem_disc.mpr (by simpa using hd))
    exact ⟨_, (LiftsOn.const d⁻¹).smul
      ((h.lifts.comp (.add .id (.const _)) m).sub h.lifts),
      fun p hp => e (h.hol p hp) fun _ hu => h.price (Onboard.stay_small hp hu)⟩
  local_reg p hp := by
    rcases h.alternative with x | ⟨b,e⟩
    · have d := Cost.of_small_disc (by price []) ((h.hol p hp).sub
        ((h.fitted.model_hol (σ := σ) h.lane hp).mono (disc_anti h.width)))
        fun _ hy => h.compared x _ (Onboard.stay_small hp hy)
      refine ⟨delay σ χ, ?_⟩
      simpa only [sub_add_sub_cancel] using (d.mono (by price [])).add
        (h.fitted.model_cost (σ := σ) h.lane hp)
    · exact ⟨b,(Cost.of_small_disc (by price []) ((h.hol p hp).sub (.const _))
        (fun _ hy => (e _ (Onboard.stay_small hp hy)).diff)).mono (by price [])⟩

lemma wind_price (hp : Onboard p) :
    Price 4000 (wind F p).1 ∧ Price 4000 (wind F p).2.1 ∧ Price 0 (wind F p).2.2 := by
  obtain ⟨x,y,z⟩ := wind_est (a := 4000) hp.price.2.1
    (fun v hv => (h.calm.grad hp v hv).mono (by price []))
  exact ⟨x,y,by zprice [z,h.price hp]⟩

lemma lip [IntegrationTheory] {q : State} {a : ℝ} (hp : Onboard p) (hq : Onboard q)
    (hw : High 0 (p.1-q.1)) (e : Price a (p-q)) :
    Price (a+4000) (wind F p - wind F q) := by
  refine h.calm.lip ?_ hp.price.2.1 hq.price.2.1 e
  intro t ht
  have pt : Price 0 t := by zprice +sign [ht.1,ht.2]
  constructor
  · unfold walk
    zprice [pt,hp.price,hq.price]
  · change ExactPrice _ (q.1 + t • (p.1-q.1))
    zprice [hq.wide,pt,hw]

lemma wind_muted (hm : Muted F) (hp : Onboard p) :
    Price (s 410) (wind F p).1 ∧ Price (s 410) (wind F p).2.1 := by
  obtain ⟨b,e⟩ := hm
  have d := Cost.of_small_disc (by price []) ((h.hol p hp).sub (.const _))
    fun _ hy => (e _ (Onboard.stay_small hp hy)).diff
  obtain ⟨x,y,_⟩ := wind_est (F := F) (a := s 410) hp.price.2.1 (fun v hv => by
    have c := d.first hv
    rw [(h.calm.regular hp).difZ_sub (.const _),difZ_const,sub_zero] at c
    exact c.mono (by price []))
  exact ⟨x,y⟩

/-- Compare winds at two states with the same momenta. -/
lemma compare {r : State} (hp : Onboard p) (er : r.2.1 = p.2.1)
    (g : Hol G (disc (s 403) r))
    (e : ∀ y ∈ disc (s 403) p, Price (s 490) (F y - G (y+(r-p)))) :
    Price (s 405) (wind F p - wind G r) := by
  have j := g.comp (U := disc (s 403) p) (.add .id (.const (r-p))) fun _ hy => mem_disc_slide hy
  have d := Cost.of_small_disc (by price []) ((h.hol p hp).sub j) e
  have est (v) (hv : Price 0 v) : Price (s 405 + 8000) (difZ F p v - difZ G r v) := by
    have c := d.first hv
    have w : HasDifZ (fun y => y+(r-p)) p v v := by
      simpa using (HasDifZ.id (x := p) (v := v)).add (.const (r-p))
    have k : HolAt G (p+(r-p)) := by rw [add_sub_cancel]; exact ⟨_,g⟩
    rw [(((h.calm.regular hp).hasDifZ _).sub (w.comp k)).difZ, add_sub_cancel] at c
    exact c.mono (by price [])
  refine ((wind_compare hp.price.2.1 (er ▸ hp.price.2.1) (by rw [er,sub_self]; exact .zero)
    (h.calm.grad hp) est).2.2 ?_).mono (by price [])
  simpa only [add_sub_cancel] using d.value.mono (by price [])

lemma yaw [IntegrationTheory] [AxK.Theory] (g : Gentle π Q σ χ G) (z : K)
    {q : State} (hp : Onboard p) (hq : Onboard q)
    (e : Price (s 405) (q.1 - yawMap Q z *ᵥ p.1))
    (b : Price (s 405) (q.2.1 - yawMap Q z *ᵥ p.2.1)) :
    Price (s 405) ((wind G q).1 - yawMap Q z *ᵥ (wind F p).1) ∧
    Price (s 405) ((wind G q).2.1 - yawMap Q z *ᵥ (wind F p).2.1) := by
  let R := yawMap Q z
  have o := h.fitted.frame.yaw_ortho z
  by_cases hx : χ ∈ near π.width
  · let r : State := (p.1,p.2.1,q.2.2)
    have d : Price (s 405) (q - act R r) := by
      exact ⟨e,b,show Price _ (q.2.2-q.2.2) by rw [sub_self]; exact .zero⟩
    have hr : Onboard (act R r) := hq.stay (d.sub_symm.high (by price []))
    have c := h.compare (G := fun y => G (act R y)) (r := r) hp rfl
      ((g.hol _ hr).comp (.linear .id _) fun _ => o.act_disc) fun y hy => by
        have hy' := hp.stay_small hy
        have hy'' := hr.stay_small (o.act_disc (mem_disc_slide hy))
        refine (h.compared hx y hy').sub_trans ?_
        have j : model π Q σ χ (act R (y+(r-p))) = model π Q σ χ y := by
          refine h.fitted.model_yaw h.lane hy' z ?_ ?_
          · show R *ᵥ (y.1+(p.1-p.1)) = _
            rw [sub_self,add_zero]
          · show R *ᵥ (y.2.1+(p.2.1-p.2.1)) = _
            rw [sub_self,add_zero]
        exact j ▸ (g.compared hx _ hy'').sub_symm
    rw [wind_frame o.tm (g.calm.regular hr)] at c
    have k := o.act_price c
    rw [map_sub,o.act_turn] at k
    have v := ((g.lip hq hr (d.1.high (by price [])) d).mono (by price [])).sub_trans k.sub_symm
    exact ⟨v.1,v.2.1⟩
  · obtain ⟨h1,h2⟩ := h.wind_muted (h.alternative.resolve_left hx) hp
    obtain ⟨g1,g2⟩ := g.wind_muted (g.alternative.resolve_left hx) hq
    exact ⟨by zprice [g1,o.price,h1],by zprice [g2,o.price,h2]⟩

end Gentle

/-! ## Null root as Hamiltonian -/

def ktxLin {n : ℕ} : K × KV n →ₗ[K] KV (n+1) where
  toFun x := ktx x.1 x.2
  map_add' _ _ := ktx_add ..
  map_smul' _ _ := ktx_smul ..

lemma ktx_lifts {A R : Type} [Reps A R] {U : Set A} {n : ℕ}
    {t : A → K} {x : A → KV n} (ht : LiftsOn t U) (hx : LiftsOn x U) :
    LiftsOn (fun i => ktx (t i) (x i)) U :=
  (ht.pair hx).linear ktxLin

lemma dot_lifts {A R : Type} [Reps A R] {U : Set A} {n : ℕ}
    {x y : A → KV n} (hx : LiftsOn x U) (hy : LiftsOn y U) :
    LiftsOn (fun i => x i ⬝ᵥ y i) U :=
  .sum (fun i _ => (hx.apply i).mul (hy.apply i))

lemma ktx_has {A : Type} [Add A] [SMul K A] {a v : A} {n : ℕ}
    {t : A → K} {x : A → KV n} {dt dx}
    (ht : HasDifZ t a v dt) (hx : HasDifZ x a v dx) :
    HasDifZ (fun i => ktx (t i) (x i)) a v (ktx dt dx) :=
  (ht.pair hx).linear ktxLin

lemma dot_has {A : Type} [Add A] [SMul K A] {a v : A} {n : ℕ}
    {x y : A → KV n} {dx dy}
    (hx : HasDifZ x a v dx) (hy : HasDifZ y a v dy) :
    HasDifZ (fun i => x i ⬝ᵥ y i) a v (dx ⬝ᵥ y a + x a ⬝ᵥ dy) :=
  hx.bilinear hy (dotProductBilin K K)

lemma lateral_dot {n : ℕ} (x : KV n) (y : KV (n+1)) :
    ktx 0 x ⬝ᵥ y = x ⬝ᵥ ksp y := by
  have e : ktx (y 0) (ksp y) = y := by simp
  conv_lhs => rw [← e]
  rw [ktx_dotProduct,zero_mul,zero_add]

/-- Data for defining the Hamiltonian at one radial coordinate and label. -/
structure Bow where
  sign : Dir
  angle : K
  normal : KS2 → KV 4
  metric : KS2 → K → KMat 4 4

namespace Bow
variable (B : Bow)
def cov (p : State) := B.normal (sight p)
def g (p : State) := B.metric (sight p) p.2.2
def wick (p : State) := stick B.angle (sight p).val
def input (p : State) :=
  trial B.sign B.angle (sight p).val (B.cov p) (impulse B.angle p)
/-- Hamiltonian. -/
def ham (p : State) :=
  root B.sign B.angle (sight p).val (B.g p) (B.input p)
/-- Corrected null covector. -/
def needle (p : State) :=
  post B.sign (B.wick p) (B.g p) (B.input p)
/-- Dual vector. -/
def sharp (p : State) := (B.g p)⁻¹ *ᵥ B.needle p
/-- Radial component (in χ coordinate). -/
def drift (p : State) := B.wick p ⬝ᵥ B.sharp p

lemma drift_eq :
    B.drift p = stereo B.angle * ((sight p).val ⬝ᵥ ksp (B.sharp p)) := by
  rw [drift,wick,stick,smul_dotProduct,lateral_dot,smul_eq_mul]

structure Tuned : Prop where
  clear : Clear B.angle
  trim (p : State) (hp : Onboard p) :
    Trim 4000 B.sign B.angle (sight p).val (B.g p) (B.input p)
  symm (p : State) (hp : Onboard p) : (B.g p).IsSymm
  time (p : State) : B.cov p 0 = 1

namespace Tuned
variable {B : Bow} (h : B.Tuned)
include h

lemma needle_pair (hp : Onboard p) :
    Pair 4000 (B.needle p) (blade B.sign B.angle (sight p).val) :=
  (h.trim _ hp).post_pair

lemma needle_eq :
    B.needle p =
      B.cov p + cost B.angle • (ktx 0 (impulse B.angle p) - B.ham p • B.wick p) :=
  trial_post h.clear

lemma null (hp : Onboard p) : B.needle p ⬝ᵥ B.sharp p = 0 :=
  (h.trim _ hp).null (h.symm _ hp)

lemma sharp_price (hp : Onboard p) : Price 0 (B.sharp p) :=
  ((h.trim _ hp).inv.mulVec (h.needle_pair hp)).left

lemma drift_pair (hp : Onboard p) : Pair 4000 (B.drift p) (-B.sign.val) := by
  rw [← h.clear.blade_radial (sight p).prop,bil_swap _ _ Clear.shield_symm]
  exact (h.trim _ hp).inv.bil_pair (.same (h.clear.stick_price (sight p).prop)) (h.needle_pair hp)

lemma drift_exact (hp : Onboard p) : ExactPrice 0 (B.drift p) :=
  (h.drift_pair hp).unit (by norm_num) B.sign.exactPrice_val.neg

lemma ham_lifts [KGeom] (ha : LiftsOn B.cov aboard)
    (hg : LiftsOn (fun p => (B.g p)⁻¹) aboard) : LiftsOn B.ham aboard := by
  have n : LiftsOn (fun p => (sight p).val) aboard :=
    (tightZ_ksph_val _).lifts.comp
      (liftsOn_toSph.comp LiftsOn.id.fst (fun _ hp => (Onboard.wide hp).ne_zero)) (by simp)
  have b : LiftsOn (fun p => p.2.1) aboard := LiftsOn.id.snd.fst
  have ξ : LiftsOn B.wick aboard :=
    (LiftsOn.const _).smul (ktx_lifts (.const _) n)
  have v : LiftsOn (impulse B.angle) aboard :=
    (LiftsOn.const _).smul (b.sub ((dot_lifts b n).smul n))
  have u : LiftsOn B.input aboard :=
    (ha.sub ((LiftsOn.const _).smul ξ)).add ((LiftsOn.const _).smul (ktx_lifts (.const _) v))
  have E := dot_lifts u (hg.mulVec u)
  have R := dot_lifts u (hg.mulVec ξ)
  have D := (R.pow 2).sub ((dot_lifts ξ (hg.mulVec ξ)).mul E)
  have d := R.sub ((LiftsOn.const B.sign.val).mul D.sqrt)
  exact (LiftsOn.const _).add ((E.div d (fun _ hp => (h.trim _ hp).den_exact.ne_zero)).div
    (.const _) (fun _ _ => h.clear.cost_pos.ne'))

lemma ham_hol [KGeom] [ArcTheory] [ElemTheory] (hp : Onboard p)
    (ha : Hol B.cov (disc (s 403) p)) (hg : Hol B.g (disc (s 403) p)) :
    Hol B.ham (disc (s 403) p) := by
  intro f hf hm
  have e i (hi : i ∈ delta) := hp.stay_small (hm hi)
  have n : Arc (fun i => (sight (f i)).val) := sight_arc hf e
  exact root_arc n (hg hf hm) (trial_arc _ _ n (ha hf hm) (impulse_arc _ hf e))
    (fun _ hi => h.trim _ (e _ hi))

variable [ArcTheory]

lemma ray_pairing (hp : Onboard p) (hr : HolAt B.ham p) (v : KV 3) :
    (((-charge * stereo B.angle) • tangent (sight p).val v) ⬝ᵥ ksp (B.sharp p)) =
      difZ B.ham p (0,v,0) * B.drift p := by
  let n := (sight p).val
  let P (b : KV 3) : State := (p.1,b,p.2.2)
  let z := (-charge * stereo B.angle) • tangent n v
  let d := ktx 0 z - difZ B.ham p (0,v,0) • B.wick p
  have l := HasDifZ.id (x := p.2.1) (v := v)
  have dh := ((HasDifZ.const _).pair (l.pair (.const _))).comp (f := P) hr
  have i : HasDifZ (fun b => impulse B.angle (P b)) p.2.1 v z := by
    simpa only [dotProduct_zero,add_zero,smul_zero] using! (l.sub ((dot_has l (.const n)).smul (.const n))).const_smul
      (-charge * stereo B.angle)
  have j : HasDifZ (fun b => B.needle (P b)) p.2.1 v (cost B.angle • d) := by
    simp only [h.needle_eq]
    refine ((HasDifZ.const (B.cov p)).add
      (((ktx_has (.const _) i).sub (dh.smul (.const (B.wick p)))).const_smul _)).congr_value ?_
    rw [smul_zero,add_zero,zero_add]
  have k : HasDifZ (fun b => B.sharp (P b)) p.2.1 v ((B.g p)⁻¹ *ᵥ (cost B.angle • d)) :=
    j.linear (Matrix.mulVecLin (B.g p)⁻¹)
  have e := ((dot_has j k).congr (g := fun _ => 0) (by
    filter_upwards [disc_mem_nhdsZ 0] with b hb
    exact h.null (p := P b) ⟨⟨hp.price.1,
      show Price 0 b by zprice [mem_disc.mp hb,hp.price.2.1],hp.price.2.2⟩,hp.wide⟩)).difZ
  rw [difZ_const] at e
  change 0 = bil (B.g p) (cost B.angle • d) (B.needle p) +
    bil (B.g p) (B.needle p) (cost B.angle • d) at e
  rw [bil_swap (B.needle p) _ (h.symm _ hp),← two_mul,bil_smul_left] at e
  have w : d ⬝ᵥ B.sharp p = 0 := (mul_eq_zero.mp
    ((mul_eq_zero.mp e.symm).resolve_left two_ne_zero)).resolve_left h.clear.cost_pos.ne'
  unfold d at w
  rw [sub_dotProduct,smul_dotProduct,lateral_dot] at w
  exact sub_eq_zero.mp w

lemma ray_direction (hp : Onboard p) (hr : HolAt B.ham p) :
    B.drift p • (wind B.ham p).1 =
      stereo B.angle • tangent (sight p).val (ksp (B.sharp p)) := by
  have e (v : KV 3) :
      B.drift p • (wind B.ham p).1 ⬝ᵥ v =
      stereo B.angle • tangent (sight p).val (ksp (B.sharp p)) ⬝ᵥ v := by
    rw [smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,wind_x hr,mul_comm,
      mul_assoc,← h.ray_pairing hp hr,smul_dotProduct,smul_eq_mul,← mul_assoc,
      ← mul_assoc,neg_mul_neg,inv_mul_cancel₀ (mon_pos _).ne',one_mul]
    unfold tangent
    rw [sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_comm _ v,
      dotProduct_comm _ v,dotProduct_comm (sight p).val,smul_eq_mul,smul_eq_mul,mul_comm (_ ⬝ᵥ _)]
  funext i
  simpa only [dotProduct_single,mul_one] using e (Pi.single i 1)

lemma wind_tangent (hp : Onboard p) (hr : HolAt B.ham p) :
    (wind B.ham p).1 ⬝ᵥ p.1 = 0 := by
  apply (mul_eq_zero.mp (show B.drift p • ((wind B.ham p).1 ⬝ᵥ p.1) = 0 from ?_)).resolve_left
    (h.drift_exact hp).ne_zero
  rw [← smul_dotProduct,h.ray_direction hp hr,smul_dotProduct,
    ← KSph.krad_smul_toSph p.1,dotProduct_smul,← sight,tangent_dot (sight p).prop,smul_zero,smul_zero]

omit [ArcTheory] in
lemma needle_dot {v : KV 4} {a dn}
    (hs : ksp v = (rho B.angle / 2) • (a • (sight p).val + dn))
    (ht : (sight p).val ⬝ᵥ dn = 0) :
    B.needle p ⬝ᵥ v = B.cov p ⬝ᵥ v -
      massUnit * (B.ham p * a + charge * (p.2.1 ⬝ᵥ dn)) := by
  rw [h.needle_eq,add_dotProduct,smul_dotProduct,sub_dotProduct,smul_dotProduct,
    wick,stick,smul_dotProduct,lateral_dot,lateral_dot,hs,dotProduct_smul,dotProduct_smul,
    dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,
    impulse_dot,(sight p).prop,ht,impulse,tangent,smul_dotProduct,sub_dotProduct,
    smul_dotProduct,ht]
  conv_rhs =>
    rw [← div_mul_cancel₀ massUnit h.clear.sin_pos.ne', ← cost, sin_eq h.clear.sector]
  unfold stereo
  simp only [smul_eq_mul]
  ring

omit [ArcTheory] in
lemma needle_time : B.needle p 0 = 1 := by
  simp [h.needle_eq,h.time,wick,stick]

lemma route (hp : Onboard p) (hr : HolAt B.ham p) {v : KV 4}
    (hs : ksp v = (rho B.angle / 2) • ((sight p).val + (wind B.ham p).1))
    (ha : B.needle p ⬝ᵥ v = 0) :
    B.drift p • v = K.sin B.angle • B.sharp p := by
  have s : ksp (B.drift p • v) = ksp (K.sin B.angle • B.sharp p) := by
    rw [ksp_smul,ksp_smul,hs,smul_comm,smul_add,h.ray_direction hp hr,tangent,
      smul_sub,smul_smul,dotProduct_comm,← drift_eq,add_sub_cancel,smul_smul,
      sin_eq h.clear.sector,stereo]
    congr 1; ring
  have d : B.needle p ⬝ᵥ (B.drift p • v) = B.needle p ⬝ᵥ (K.sin B.angle • B.sharp p) := by
    rw [dotProduct_smul,dotProduct_smul,ha,h.null hp,smul_zero,smul_zero]
  refine ktx_ext ?_ s
  have e (x : KV 4) : B.needle p ⬝ᵥ x = x 0 + (ksp (B.needle p) ⬝ᵥ ksp x) := by
    rw [dotProduct,Fin.sum_univ_succ,h.needle_time,one_mul]; rfl
  rw [e,e,s,add_left_inj] at d
  exact d

end Tuned
end Bow

/-- Ratio of the mass unit to the pitch. -/
def bridge : K := massUnit / pitch

lemma bridge_price : Price (s 470) bridge := by
  rw [bridge,massUnit,pitch]; zprice []

lemma bridge_eq : pitch * bridge = massUnit :=
  mul_div_cancel₀ _ (mon_pos _).ne'

lemma page_price {q v : K} (hq : Price 0 q) (hv : Price 0 v) :
    Price 0 (q + bridge * v) := by zprice [hq,hv,bridge_price]

variable [Loom]

/-- Data for a ray through the leg, at fixed radius and pulse label. -/
def makeBow (S : Stage) (g : Lab.LabTen) (σ : Dir) (q : K) (θ : Phase) (χ : K) : Bow where
  sign := σ
  angle := χ
  normal := normal S.G σ θ χ
  metric n v := S.pull g σ pitch (q + bridge * v) θ χ n

namespace Armed

variable {S : Stage} {g₀ g : Lab.LabTen} {π : Pilot} (h : Armed S g₀ g π)
    {q : K} {θ : Phase}
local notation "B" => makeBow S g σ q θ χ
include h

lemma tuned (hx : χ ∈ lane S.w)
    (hs : ∀ p, Onboard p → ((B).g p).IsSymm) :
    (B).Tuned where
  clear := h.clear hx
  trim _ hp := h.leg_trim hx _ _ _ _ (impulse_price hp (h.clear hx))
  symm := hs
  time _ := neg_neg _

lemma muted (hx : χ ∈ far S.P) (hq : Price 0 q) (t : (B).Tuned) :
    Muted (B).ham :=
  ⟨_,fun p hp => h.far_root hx _ (page_price hq hp.price.2.2) _ _
    ((impulse_price hp t.clear).mono (by price [])) impulse_dot (t.symm p hp)⟩

lemma gentle
    (hw : π.width = S.w) (hu : π.width ≤ s 403) (shape : π.Shape)
    (hx : χ ∈ lane S.w) (hq : Price 0 q) (t : (B).Tuned)
    (hl : LiftsOn (B).ham aboard)
    (hh : ∀ p, Onboard p → Hol (B).ham (disc (s 403) p)) :
    Gentle π S.Q σ χ (B).ham where
  fitted := ⟨shape,h.pilot_close,h.frame⟩
  width := hu
  lane := by rwa [hw]
  lifts := hl
  hol := hh
  compared xn p hp := h.near_root (by rwa [← hw]) _ _ _ _ (impulse_price hp t.clear)
  alternative := by
    rw [hw]
    exact (far_or_near S.P hx).symm.imp_right fun xf => h.muted xf hq t

end Armed

section
omit [Loom]

lemma wind_congr {F G : State → K} (e : Filter.EventuallyEq (nhdsZ p) F G) :
    wind F p = wind G p := by
  have hp : F p = G p := show p ∈ {x | F x = G x} from mem_of_mem_nhdsZ e
  simp only [wind,hp,difZ_congr e]

/-- Antipodal symmetry of a bow. -/
structure Bow.Mirror (B : Bow) : Prop where
  angle (n) : B.normal (-n) = enlarge (-1) *ᵥ B.normal n
  metric (n v) (hv : Price 0 v) : B.metric (-n) v = spin (-1) (B.metric n v)

lemma act_minus : act (-1) p = (-p.1,-p.2.1,p.2.2) := by
  show ((-1 : KMat 3 3) *ᵥ p.1, (-1 : KMat 3 3) *ᵥ p.2.1,p.2.2) = _
  simp [Matrix.neg_mulVec]

lemma Onboard.minus (hp : Onboard p) : Onboard (act (-1) p) := by
  rw [act_minus]
  exact ⟨⟨hp.price.1.neg,hp.price.2.1.neg,hp.price.2.2⟩,hp.wide.neg⟩

lemma minus_ortho : Ortho (-1 : KMat 3 3) := by simp [Ortho]

lemma Bow.Mirror.ham_flip {B : Bow} (m : B.Mirror) (hp : Onboard p) :
    B.ham (act (-1) p) = B.ham p := by
  have e := minus_ortho.sight_frame hp (q := act (-1) p) rfl
  have i : sight (act (-1) p) = -sight p := by
    apply Subtype.ext; rw [e,Matrix.neg_mulVec,Matrix.one_mulVec]; rfl
  rw [ham,input,cov,g,e,i,m.angle,show (act (-1) p).2.2 = p.2.2 from rfl,
    m.metric _ _ hp.price.2.2,minus_ortho.impulse_frame hp (q := act (-1) p) rfl rfl,
    trial_frame,minus_ortho.root_frame]
  rfl

lemma Bow.Mirror.wind_flip [ArcTheory] {B : Bow} (m : B.Mirror) (hp : Onboard p)
    (hg : HolAt B.ham (act (-1) p)) :
    wind B.ham (act (-1) p) = act (-1) (wind B.ham p) := by
  have e : wind (fun y => B.ham (act (-1) y)) p = wind B.ham p := by
    apply wind_congr
    filter_upwards [disc_mem_nhdsZ 0] with y hy
    exact m.ham_flip (hp.stay hy)
  rw [← e,wind_frame minus_ortho.tm hg,minus_ortho.act_turn]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.RayChart
