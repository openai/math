module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Evolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Detuning as an operator

Algebraic identities (unconditional, including reality), and interface
`DampAPI` for spatial and spacetime estimates on the torus.

* `d.load`: Fourier detuning as a map on Cauchy data;
  `d.rhs` is this with a negative pulse factor.
* `d.paint`: physical detuning as a map on a pair of fields;
  `d.op` uses actual time derivative. Includes **positive** pulse factor.
* Our estimates apply also to complexified fields. Pass
  `d.real` for `d.step`, `d.paint`, or `d.cplx` for `d.stepC`, `d.paintC`.
* Constants independent of high-pass cutoff parameter, which may be zero.

See `DampDesign` for geometric placement criteria.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ground Micro Set
open scoped ContDiff ComplexConjugate
open scoped FastInstances

namespace Damp

/-! ## Signs and Fourier representation -/

variable {I : Type} (d : Damp) (k : ℝ)

/-- Spatial part of detuning. -/
def load : FOp 3 (Bool × I) I :=
  lift (d.displacement k) ∘ₗ bpr false + lift (d.velocity k) ∘ₗ bpr true

lemma rhs_eq (t : ℝ) :
    d.rhs (I := I) k t = (-d.pulse t) • d.load k := by
  rw [rhs, kickU, kickV, load, smul_add]; rfl

lemma load_apply (z : FSeq 3 (Bool × I)) :
    d.load k z =
      lift (d.displacement k) (bpr false z) + lift (d.velocity k) (bpr true z) := rfl

lemma load_pr (z : FSeq 3 (Bool × I)) (i : I) :
    pr i (d.load k z) =
      d.velocity k (d.transport (pr (false, i) z) + pr (true, i) z) := by
  rw [map_add, load_apply, displacement]; rfl

lemma vsynth_load (u v : V 3 → I → ℂ) :
    vsynth (d.load k (joinWave (vanalyze u) (vanalyze v))) = d.stepC k (u, v) := by
  rw [load_apply, bpr_false_joinWave, bpr_true_joinWave, stepC]; rfl

lemma vsynth_rhs (t : ℝ) (u v : V 3 → I → ℂ) :
    vsynth (d.rhs k t (joinWave (vanalyze u) (vanalyze v))) =
      (-d.pulse t) • d.stepC k (u, v) := by
  rw [rhs_eq, LinearMap.smul_apply, LinearMap.map_smul_of_tower, vsynth_load]

@[simp] lemma load_off : d.load (I := I) 0 = 0 := by simp [load]

attribute [irreducible] load

lemma Good.entry_rhs {d : Damp} {P : ℝ} (hd : d.Good P) (k : ℝ) {T} :
    EntryContinuousOn T (d.rhs (I := I) k) := by
  intro j i
  simp only [mat, rhs_eq, LinearMap.smul_apply, Pi.smul_apply]
  exact (hd.cp.continuous.neg.smul continuous_const).continuousOn

/-! ## Scalar representation and reality -/

local notation "Lat" => Λ 3

private lemma flip_mulOp (f : V 3 → ℝ) (z : Arr Lat) :
    flipConj (mulOp (fun x => f x) z) = mulOp (fun x => f x) (flipConj z) := by
  rw [flipConj_mulOp]
  have h : star (fun x => (f x : ℂ)) = _ := funext fun _ => Complex.conj_ofReal _
  rw [h]

lemma flip_transport (z : Arr Lat) :
    flipConj (d.transport z) = d.transport (flipConj z) := by
  simp only [transport, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    flip_mulOp, flipConj_diffOp]

lemma flip_velocity (z : Arr Lat) :
    flipConj (d.velocity k z) = d.velocity k (flipConj z) := by
  have eHP : flipConj (fun l => (hp k (freq l) : ℂ)) = fun l => (hp k (freq l) : ℂ) :=
    funext fun _ => by simp [flipConj_apply, hp, brk_neg]
  have e0 (y : Arr Lat) : flipConj (projOp {0} y) = projOp {0} (flipConj y) := by
    classical
    funext l; by_cases h : l = 0 <;> simp [flipConj_apply, projOp_apply, h]
  rw [velocity]
  simp only [m, high, s, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Complex.coe_smul, flip_mulOp, flipConj_diagOp, eHP, e0, map_sub, map_smul]

lemma flip_load (z : FSeq 3 (Bool × I)) :
    vflipConj (d.load k z) = d.load k (vflipConj z) := by
  funext ⟨l, i⟩
  change flipConj (pr i (d.load k z)) l = pr i (d.load k (vflipConj z)) l
  rw [load_pr, load_pr, flip_velocity, map_add, flip_transport]; rfl

lemma flip_rhs (t : ℝ) (z : FSeq 3 (Bool × I)) :
    vflipConj (d.rhs k t z) = d.rhs k t (vflipConj z) := by
  rw [rhs_eq, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, flip_load]

abbrev SpEl (E : Type) := V 3 → E
abbrev Pair (E : Type) := SpEl E × SpEl E

/-- Complex scalar step. -/
def singleC : Pair ℂ →ₗ[ℂ] SpEl ℂ :=
  synth ∘ₗ d.velocity k ∘ₗ (d.transport ∘ₗ analyze).coprod analyze

/-- Real scalar step. -/
def single : Pair ℝ →ₗ[ℝ] SpEl ℝ :=
  let c := Complex.ofRealLI.toLinearMap.compLeft (V 3)
  (Complex.reLm.compLeft (V 3)) ∘ₗ
    (d.singleC k).restrictScalars ℝ ∘ₗ c.prodMap c

lemma singleC_eq (u v : SpEl ℂ) :
    d.singleC k (u, v) =
      synth (d.velocity k (d.transport (analyze u) + analyze v)) := rfl

lemma single_ofReal (u v : SpEl ℝ) :
    (fun x => (d.single k (u, v) x : ℂ)) =
      d.singleC k (fun x => u x, fun x => v x) := by
  let f := d.singleC k (fun x => u x, fun x => v x)
  have hf : star f = f := by
    unfold f
    rw [singleC_eq, ← synth_flipConj, flip_velocity, map_add, flip_transport,
      flipConj_analyze_real, flipConj_analyze_real]
  exact funext fun x => Complex.conj_eq_iff_re.mp (congrFun hf x)

lemma stepC_eval (u v : SpEl (I → ℂ)) (x) (i) :
    d.stepC k (u, v) x i = d.singleC k (fun y => u y i, fun y => v y i) x := by
  rw [singleC_eq, map_add, stepC, displacement]; rfl

lemma step_eval (u v : SpEl (I → ℝ)) (x) (i) :
    d.step k (u, v) x i = d.single k (fun y => u y i, fun y => v y i) x := by
  rw [step]
  exact congrArg Complex.re (d.stepC_eval k (fun x i => u x i) (fun x i => v x i) x i)

lemma stepC_real (u v : SpEl (I → ℝ)) :
    (fun x i => (d.step k (u, v) x i : ℂ)) =
      d.stepC k (fun x i => u x i, fun x i => v x i) := by
  funext x i
  rw [step_eval, stepC_eval]
  exact congrFun (d.single_ofReal k _ _) _

attribute [irreducible] singleC single

/-! ## Physical step -/

/-- A spatial step on E at cutoff. -/
abbrev SpOp (E : Type) [AddCommGroup E] [Module ℝ E] :=
  ℝ → Pair E →ₗ[ℝ] SpEl E

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A step acts as `single` on fields of rank one; this lets us present
the same estimates for real and complex vector fields. -/
def Sound (S : SpOp E) : Prop :=
  ∀ k (u v : SpEl ℝ) (a : E),
    S k (fun x => u x • a, fun x => v x • a) =
      fun x => d.single k (u, v) x • a

lemma real : d.Sound (d.step (I := I)) := by
  intro k u v a
  funext x i
  rw [step_eval]
  have h := congrFun (map_smul (d.single k) (a i) (u, v)) x
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm _ (a i)]
  exact h

lemma cplx : d.Sound (fun k => (d.stepC (I := I) k).restrictScalars ℝ) := by
  intro k u v a
  funext x i
  rw [LinearMap.restrictScalars_apply, stepC_eval]
  have h := map_smul (d.singleC k) (a i) ((fun x => (u x : ℂ)), fun x => (v x : ℂ))
  rw [← d.single_ofReal k u v] at h
  simp only [Pi.smul_apply, Complex.real_smul, mul_comm _ (a i)]
  exact congrFun h x

lemma scalar : d.Sound d.single := by
  intro k u v a
  simp only [smul_eq_mul, mul_comm _ a]
  exact map_smul (d.single k) a (u, v)

/-- Include pulse. -/
def run (S : SpOp E) : (Ground E × Ground E) →ₗ[ℝ] Ground E :=
  LinearMap.pi fun t =>
    d.pulse t • (S k ∘ₗ (LinearMap.proj t).prodMap (LinearMap.proj t))

abbrev paint := d.run k (d.step (I := I))
abbrev paintC := d.run k (fun k => (d.stepC (I := I) k).restrictScalars ℝ)

lemma run_apply (S : SpOp E) (u v : Ground E) (t) :
    d.run k S (u, v) t = d.pulse t • S k (u t, v t) := rfl

lemma paint_apply (u v : Ground (I → ℝ)) (t) :
    d.paint k (u, v) t = d.pulse t • d.step k (u t, v t) := rfl

lemma paintC_apply (u v : Ground (I → ℂ)) (t) :
    d.paintC k (u, v) t = d.pulse t • d.stepC k (u t, v t) := rfl

lemma op_eq (u : Ground (I → ℝ)) :
    d.op k u = d.paint k (u, u.dt) := rfl

lemma opC_eq (u : Ground (I → ℂ)) :
    d.opC k u = d.paintC k (u, u.dt) := rfl

attribute [irreducible] run

variable {d} {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E]
variable {S : SpOp E} {T : SpOp F}

private lemma ext_rank_one (A B : Pair E →ₗ[ℝ] F)
    (h : ∀ (u v : SpEl ℝ) (a : E), A (fun x => u x • a, fun x => v x • a) =
      B (fun x => u x • a, fun x => v x • a)) : A = B := by
  let b := Module.finBasis ℝ E
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have e : ∑ i, ((fun x => b.repr (u x) i • b i), (fun x => b.repr (v x) i • b i)) = (u, v) := by
    ext x <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, b.sum_repr]
  rw [← e, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _ _

lemma Sound.map (hs : d.Sound S) (ht : d.Sound T) (L : E →ₗ[ℝ] F)
    (k) (u v : SpEl E) (x) :
    L (S k (u, v) x) = T k (L ∘ u, L ∘ v) x := by
  let M := L.compLeft (V 3)
  have e : M ∘ₗ S k = T k ∘ₗ M.prodMap M := by
    apply ext_rank_one
    intro u v a
    have h (w : SpEl ℝ) : M (fun x => w x • a) = fun x => w x • L a :=
      funext fun _ => map_smul L _ _
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.prodMap_apply, hs k u v a]
    simp only [h]
    exact (ht k u v (L a)).symm
  exact congrFun (DFunLike.congr_fun e _) _

end Damp

namespace Damp

/-! ## Estimates -/

/-- Estimates in Fourier space. -/
structure FEst (d : Damp) (I : Type) : Prop where
  gain (s : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ k,
      Bd (waveWt s) (vsob (s-1-p)) (d.load (I := I) k) (C * |k⁻¹| ^ p)
  sub (s : ℝ) :
    ∃ C > 0, ∀ k l,
      Bd (waveWt s) (vsob (s-2)) (d.load (I := I) k - d.load l) (C * |k⁻¹-l⁻¹|)
  rhs (s : ℝ) :
    ∃ C > 0, ∀ k t, Bd (waveWt s) (vsob (s-1)) (d.rhs (I := I) k t) C
  kills (k) {O} {z : FSeq 3 (Bool × I)} (hz : Vanish O z)
    (hO : tsupport d.pad ⊆ O) : d.load k z = 0
  vanish (k) {O} {s : ℝ} {z : FSeq 3 (Bool × I)} (hz : Fits (waveWt s) z)
    (hO : EqOn d.pad 0 O) : Vanish O (d.load k z)
  local_rhs {k O} (t) {z : FSeq 3 (Bool × I)} (hz : Vanish O z)
    (hO : k ≠ 0 → tsupport d.pad ⊆ O ∨ Disjoint (tsupport d.pad) O) :
    Vanish O (d.rhs k t z)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Estimates in physical space. -/
structure Est (d : Damp) (S : SpOp E) : Prop where
  gain {q p : ℝ} (hq : 4 ≤ q) (hp : 0 ≤ p) :
    ∃ C > 0, ∀ k {u v r},
      TorBall (sob (q+p+1)) u r → TorBall (sob (q+p)) v r →
      TorBall (sob q) (S k (u, v)) (C * |k⁻¹| ^ p * r)
  sub {q : ℝ} (hq : 4 ≤ q) :
    ∃ C > 0, ∀ k l {u v r},
      TorBall (sob (q+2)) u r → TorBall (sob (q+1)) v r →
      TorBall (sob q) (S k (u, v) - S l (u, v)) (C * |k⁻¹-l⁻¹| * r)
  kills (k) {u v} (hu : TPer u) (hv : TPer v) (cu : ContDiff ℝ 1 u) (cv : Continuous v)
    {a b : E} (ea : EqOn u (fun _ => a) (Function.support d.pad))
    (eb : EqOn v (fun _ => b) (Function.support d.pad)) : S k (u, v) = 0
  supp (k) {u v r r'} (hu : TorBall (sob 5) u r) (hv : TorBall (sob 4) v r')
    {x} (hx : d.pad x = 0) : S k (u, v) x = 0
  local_decay (n : ℕ) (hn : 10 ≤ n) :
    ∃ C > 0, ∀ (k) (_ : 1 ≤ k) {u v} (_ : TPer u) (_ : TPer v)
      (_ : ContDiff ℝ 1 u) (_ : Continuous v) {ε : ℝ} (_ : 0 ≤ ε),
      (∀ x ∈ tsupport d.pad, ContDiffAt ℝ n u x ∧ jnorm n u x ≤ ε) →
      (∀ x ∈ tsupport d.pad, ContDiffAt ℝ n v x ∧ jnorm n v x ≤ ε) →
      ∀ x, ‖S k (u, v) x‖ ≤ C * k ^ (6-(n:ℝ)) * ε
  ws_gain {q p : ℝ} (hq : 4 ≤ q) (hp : 0 ≤ p) (j : ℕ) :
    ∃ C > 0, ∀ k {T u v r},
      WS (q+p+1) j T u r → WS (q+p) j T v r →
      WS q j T (d.run k S (u, v)) (C * |k⁻¹| ^ p * r)
  ws_sub {q : ℝ} (hq : 4 ≤ q) (j : ℕ) :
    ∃ C > 0, ∀ k l {T u v r},
      WS (q+2) j T u r → WS (q+1) j T v r →
      WS q j T (d.run k S (u, v) - d.run l S (u, v)) (C * |k⁻¹-l⁻¹| * r)
  continuous (k) {T} {u v : Ground E} (cu : ContinuousOn u T) (cv : ContinuousOn v T)
    {r r'} (hu : ∀ t ∈ T, TorBall (sob 5) (u t) r)
    (hv : ∀ t ∈ T, TorBall (sob 4) (v t) r') :
    ContinuousOn (d.run k S (u, v)) T ∧
    ContinuousOn (d.run k S (u, v)).uncurry {z | z 0 ∈ T}

end Damp

/-- Operator estimates for detuning. -/
class DampAPI : Prop where
  fest {d : Damp} {P} (hd : d.Good P) (hp : 0 < P) (I : Type) [Fintype I] :
    d.FEst I
  est {d : Damp} {P} (hd : d.Good P) (hp : 0 < P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Damp.SpOp E} (hs : d.Sound S) : d.Est S

namespace Damp

namespace Good
export DampAPI (fest est)
end Good

variable {d : Damp} {I : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : SpOp E}

lemma FEst.bound (h : d.FEst I) (s : ℝ) :
    ∃ C > 0, ∀ k, Bd (waveWt s) (vsob (s-1)) (d.load (I := I) k) C := by
  simpa only [Real.rpow_zero, sub_zero, mul_one] using h.gain s (p := 0) le_rfl

lemma Est.bound (h : d.Est S) {q : ℝ} (hq : 4 ≤ q) :
    ∃ C > 0, ∀ k {u v r},
      TorBall (sob (q+1)) u r → TorBall (sob q) v r →
      TorBall (sob q) (S k (u, v)) (C * r) := by
  simpa only [Real.rpow_zero, add_zero, mul_one] using h.gain hq (p := 0) le_rfl

lemma Est.ws (h : d.Est S) {q : ℝ} (hq : 4 ≤ q) (j : ℕ) :
    ∃ C > 0, ∀ k {T u v r},
      WS (q+1) j T u r → WS q j T v r →
      WS q j T (d.run k S (u, v)) (C * r) := by
  simpa only [Real.rpow_zero, add_zero, mul_one] using h.ws_gain hq (p := 0) le_rfl j

lemma Est.congr (h : d.Est S) (k) {u v u' v'}
    (hu : TPer u) (hv : TPer v) (cu : ContDiff ℝ 1 u) (cv : Continuous v)
    (hu' : TPer u') (hv' : TPer v') (cu' : ContDiff ℝ 1 u') (cv' : Continuous v')
    (eu : EqOn u u' (Function.support d.pad))
    (ev : EqOn v v' (Function.support d.pad)) :
    S k (u, v) = S k (u', v') := by
  rw [← sub_eq_zero, ← map_sub]
  exact h.kills _ (fun x y => congrArg₂ (· - · : E → E → E) (hu x y) (hu' x y))
    (fun x y => congrArg₂ (· - · : E → E → E) (hv x y) (hv' x y))
    (cu.sub cu') (cv.sub cv')
    (a := 0) (b := 0) (fun _ hx => sub_eq_zero.mpr (eu hx)) (fun _ hx => sub_eq_zero.mpr (ev hx))

/-! ## Cubes

Across a single parameter direction (in fact whenever the cutoff takes
at most two values), allow varying cutoff with controlled reciprocal.
This costs one spatial derivative in total. The simple reason is one
can interpolate the operator *affinely* in the reciprocal.
-/

open Ultra Gauge
local notation "UBox" => Ultra.Box

section
open scoped RealArith

variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable {p : Gauge X} {q : Gauge Y}

private lemma smul_box (hp : p.Valid) {B : UBox} {t : Cu ℝ} {x : Cu X} {m r : ℝ}
    (ht : ofNorm.box B t m) (hx : p.box B x r) :
    p.box B (t • x) ((2^B.dim * m) * (2^B.dim * r)) := by
  obtain ⟨y, e, hy⟩ := hp.exists_box_space hx
  apply hp.box_of_N_space (y := t • y) (fun _ hs => congrArg (t • ·) (e hs))
  exact (B.N_smul_le t y).trans (mul_le_mul (N_of_box ht) (N_of_box hy)
    (B.N_nonneg _) ((B.N_nonneg t).trans (N_of_box ht)))

private lemma two_box (hp : p.Valid) (hq : q.Valid) (F : ℝ → X →ₗ[ℝ] Y)
    {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    (hc' : ∀ a x r, p x r → q (F a x) (c * |a⁻¹| * r))
    (hl' : ∀ a b x r, p x r → q (F a x - F b x) (l * |a⁻¹-b⁻¹| * r))
    {B : UBox} {k : Cu ℝ} {x : Cu X} {m r : ℝ}
    (hw : ∃ a b : ℝ, B.At (k = a ∨ k = b))
    (hk : ofNorm.box B k⁻¹ m) (hx : p.box B x r) :
    q.box B (F k x) ((c+2*l) * (2^B.dim)^2 * m * r) := by
  let a := vertex ∅ k
  obtain ⟨b, hb⟩ : ∃ b : ℝ, B.At (k = a ∨ k = b) := by
    obtain ⟨y, z, h⟩ := hw
    rcases show a = y ∨ a = z from h.vertex (Finset.empty_subset _) with rfl | rfl
    · exact ⟨z, h⟩
    · exact ⟨y, fun _ hs => (h hs).symm⟩
  have ha : |a⁻¹| ≤ m := box_vertex hk (Finset.empty_subset _)
  have hm : 0 ≤ m := (abs_nonneg _).trans ha
  have hr : 0 ≤ r := (hp.box _).nonneg hx
  have hF : q.box B (F a x) (c * m * r) := by
    apply box_map hx
    intro z hz
    exact hq.mono (hc' a z _ hz) (by gcongr)
  let δ := b⁻¹-a⁻¹
  let L := δ⁻¹ • (F b - F a)
  have hL : q.box B (L x) (l*r) := by
    apply box_map hx
    intro z hz
    apply hq.mono (hq.smul δ⁻¹ (hl' b a z _ hz))
    rw [abs_inv]
    calc
      _ = (|δ|⁻¹*|δ|) * (l*r) := by dsimp [δ]; ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hl hr) inv_mul_le_one
  have hm' : ofNorm.box B (k⁻¹-a⁻¹) (m+m) :=
    (ofNorm_valid.box _).sub hk (ofNorm_valid.box_const (x := a⁻¹) (r := m) ha _)
  apply (hq.box _).mono (box_congr ((hq.box _).add hF (smul_box hq hm' hL)) ?_)
  · have h2 : (1 : ℝ) ≤ (2^B.dim)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
    rarith [h2 * hc * hm * hr]
  · intro i hi
    change F a x + (k⁻¹-a⁻¹) • L x = F k x
    by_cases e : k = a
    · rw [e, sub_self, zero_smul, add_zero]
    have e' : k = b := (hb hi).resolve_left e
    have hd : b⁻¹-a⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne (e' ▸ e))
    rw [e', show L = _ from rfl, LinearMap.smul_apply, LinearMap.sub_apply, smul_smul,
      mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

end

lemma Est.ws_two (h : d.Est S) {q : ℝ} (hq : 4 ≤ q) (j : ℕ) :
    ∃ C > 0, ∀ {B : UBox} {k : Cu ℝ} {T} {u v : Cu (Ground E)} {m r : ℝ},
      (∃ a b : ℝ, B.At (k = a ∨ k = b)) →
      ofNorm.box B k⁻¹ m →
      (WS (q+2) j T).box B u r → (WS (q+1) j T).box B v r →
      (WS q j T).box B (d.run k S (u, v)) (C * (2^B.dim)^2 * m * r) := by
  obtain ⟨c, hc, hc'⟩ := h.ws_gain hq zero_le_one j
  simp only [Real.rpow_one, add_assoc q, one_add_one_eq_two] at hc'
  obtain ⟨l, hl, hl'⟩ := h.ws_sub hq j
  refine ⟨c+2*l, by positivity, fun hw hk hu hv =>
    two_box (WS_valid.prod WS_valid) WS_valid (fun k => d.run k S)
      hc.le hl.le (fun a _ _ h => hc' a h.1 h.2) (fun a b _ _ h => hl' a b h.1 h.2)
      hw hk (box_prod_iff.mpr ⟨hu, hv⟩)⟩

variable {q : ℝ} {j : ℕ} {R : Hy ℝ → Hy ℝ → Prop} {β : Budget} [GRel R β]
variable {T : Hy (Set ℝ)} {B : Hy UBox} {r : Hy ℝ}

private lemma evWS : EvValid (WS (E := E) q j T) := Ev.of_forall WS_valid

lemma Est.g_ws_two (h : d.Est S) (hq : 4 ≤ q) {N : ℕ} (hn : Ev (B.dim ≤ N))
    {k : HC ℝ} {u v : HC (Ground E)}
    (hw : Ev (∃ a b : ℝ, B.At (k = a ∨ k = b)))
    (hk : k⁻¹ ≲g[β, ofNorm.box B] 1)
    (hu : GBound R ((WS (q+2) j T).box B) u r)
    (hv : GBound R ((WS (q+1) j T).box B) v r) :
    GBound R ((WS q j T).box B) (d.run k S (u, v)) r := by
  obtain ⟨c, hc, h⟩ := h.ws_two hq j
  obtain ⟨m, mk, bm⟩ := hk
  obtain ⟨s, uv, bs⟩ : GBound R (((WS (q+2) j T).prod (WS (q+1) j T)).box B) (u, v) r :=
    (evWS.box_prod_iff evWS).mpr ⟨hu, hv⟩
  refine ⟨c * (2^B.dim)^2 * m * s,
    ((hw.and mk).and uv).mono (fun ⟨⟨w, m⟩, z⟩ =>
      h w m (box_prod_iff.mp z).1 (box_prod_iff.mp z).2), ?_⟩
  have ch : c * (2^B.dim)^2 ≲[β] 1 := by
    apply β.of_at (β.const (c * (2^N)^2))
    filter_upwards [hn] with i hi
    simp only [abs_of_pos (by positivity : 0 < c * (2^B.dim)^2), abs_one, mul_one]
    gcongr
    norm_num
  simpa only [one_mul] using GRel.mul_right (ch.mul bm) bs

include β

lemma Est.g_ws_gain (h : d.Est S) (hq : 4 ≤ q) {p : ℝ} (hp : 0 ≤ p)
    (k : Hy ℝ) {u v : HC (Ground E)}
    (hu : GBound R ((WS (q+p+1) j T).box B) u r)
    (hv : GBound R ((WS (q+p) j T).box B) v r) :
    GBound R ((WS q j T).box B) (d.run k S (u, v)) (|k⁻¹| ^ p * r) := by
  have hz : GBound R (((WS (q+p+1) j T).prod (WS (q+p) j T)).box B) (u, v) r :=
    (evWS.box_prod_iff evWS).mpr ⟨hu, hv⟩
  refine hz.box_map evWS (d.run k S) ?_
  rintro z ⟨s, hz, bs⟩
  obtain ⟨c, _, h⟩ := h.ws_gain hq hp j
  exact ⟨c * |k⁻¹| ^ p * s, hz.mono (fun hz => h k hz.1 hz.2),
    GRel.mul_right (β.of_bound (.const_mul c .rfl)) bs⟩

lemma Est.g_ws (h : d.Est S) (hq : 4 ≤ q)
    (k : Hy ℝ) {u v : HC (Ground E)}
    (hu : GBound R ((WS (q+1) j T).box B) u r)
    (hv : GBound R ((WS q j T).box B) v r) :
    GBound R ((WS q j T).box B) (d.run k S (u, v)) r := by
  simpa only [Real.rpow_zero, one_mul] using h.g_ws_gain hq (p := 0) le_rfl k
    (by simpa only [add_zero] using hu) (by simpa only [add_zero] using hv)

lemma Est.g_ws_sub (h : d.Est S) (hq : 4 ≤ q)
    (k l : Hy ℝ) {u v : HC (Ground E)}
    (hu : GBound R ((WS (q+2) j T).box B) u r)
    (hv : GBound R ((WS (q+1) j T).box B) v r) :
    GBound R ((WS q j T).box B) (d.run k S (u, v) - d.run l S (u, v)) (|k⁻¹-l⁻¹| * r) := by
  have hz : GBound R (((WS (q+2) j T).prod (WS (q+1) j T)).box B) (u, v) r :=
    (evWS.box_prod_iff evWS).mpr ⟨hu, hv⟩
  refine hz.box_map evWS (d.run k S - d.run l S) ?_
  rintro z ⟨s, hz, bs⟩
  obtain ⟨c, _, h⟩ := h.ws_sub hq j
  exact ⟨c * |k⁻¹-l⁻¹| * s, hz.mono (fun hz => h k l hz.1 hz.2),
    GRel.mul_right (β.of_bound (.const_mul c .rfl)) bs⟩

end Damp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He
