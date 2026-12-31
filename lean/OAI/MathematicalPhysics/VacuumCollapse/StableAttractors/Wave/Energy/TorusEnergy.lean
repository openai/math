module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.MultBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Base -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Stress -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionGenerator -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyBridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCauchyField -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchyPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobIntTorusEmb -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Base torus energy

Energy at Y¹, compatible with regularization; used in linear existence
and estimates (V A5.2). We use the stress tensor with the same multiplier
as for the local estimates, applied on classical slices and commuting a
Fourier multiplier through the energy pairing.

The argument for the derivative estimate:
* Move the regularization from the second slot of the pairing to the first,
  up to a commutator (controlled at level one).
* Apply the spatial stress identity on the regularized pair. This is now a
  classical spatial field thanks to a few extra derivatives on the slice in
  question, so the second-order spatial derivatives cancel as usual.
* Control all remaining terms (lower order terms, coefficient variations
  and source) using level-one norms.

Constants are organized using a single budget `r`, a fixed multiple of the
coefficient budget for `Low`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy

set_option autoImplicit false

open Set Filter
open scoped Topology

open Torus

@[expose] public section

/-- Base-level energy package. The derivative estimate works also with a real Fourier
multiplier regularization, J G J in place of G. -/
structure TorusBudget (ι : Type) [Fintype ι] where
  q : (X 3 → WP) → State ι → ℝ
  C : ℝ
  one : 1 ≤ C
  compare : ∀ {a : LinearEq ι} {I M t x},
    a.Low I M → t ∈ I → (Y ι).Has 1 x →
    q (slice a.wp t) x ≤ C * M^5 * (Y ι).norm 1 x ^ 2 ∧
    (Y ι).norm 1 x ^ 2 ≤ C * M^5 * q (slice a.wp t) x
  deriv : ∀ {a : LinearEq ι} {I M t} {u : ℝ → State ι} {v m R},
    a.Low I M → t ∈ I →
    (∀ s ∈ I, (Y ι).Has 1 (u s)) → (Y ι).Has 1 v →
    HasDerivWithinAt (fun s => (Y ι).pack 1 (u s)) ((Y ι).pack 1 v) I t →
    MultBd 0 m R → (∀ k, (m k).im = 0) →
    let J : State ι → State ι := State.map (m * ·)
    (Y ι).Has 4 (J (u t)) →
    ∃ d, HasDerivWithinAt (fun s => q (slice a.wp s) (u s)) d I t ∧
      |d| ≤ C * M^5 * (1+R)^2 * (Y ι).norm 1 (u t) *
        ((Y ι).norm 1 (u t) + (Y ι).norm 1 (v - J (a.gen .raw t (J (u t)))))

end

-- begin internal

section

open scoped Accelerate FastAdditive

/-!
## Torus jet pairing
-/

namespace Base
open Stress

variable {ι : Type} [Fintype ι]

/-- Pairing induced by a quadratic form on jets. -/
def B (k : X 3 → Form) (u v : State ι) : ℝ :=
  ∑ i, ∑ a, ∑ b, w (fun x => k x a b) (u.jet a i) (v.jet b i)

abbrev Cont (k : X 3 → Form) := ∀ a b, Continuous fun x => k x a b

def count (ι : Type) [Fintype ι] : ℝ := Fintype.card ι * (5 * (5 : ℝ))

variable {k : X 3 → Form} {u v z : State ι} {A r s : ℝ}

theorem count_nonneg : 0 ≤ count ι := by unfold count; positivity

theorem jet_bd (hu : (Y ι).Bd 1 u r) (a : Key) (i : ι) :
    S.Bd 0 (u.jet a i) r := by
  simpa only [sub_self] using hu.jet a i

theorem jet_has (hu : (Y ι).Has 1 u) (a : Key) (i : ι) :
    S.Has 0 (u.jet a i) := (jet_bd hu.bd a i).has

theorem total {f : ι → Key → Key → ℝ} (h : ∀ i a b, |f i a b| ≤ A) :
    |∑ i, ∑ a, ∑ b, f i a b| ≤ count ι * A := by
  have h' := sum_bound fun i => sum_bound fun a => sum_bound (h i a)
  rw [show Fintype.card Key = 5 from by decide] at h'
  simpa only [count, Nat.cast_ofNat, mul_assoc] using h'

theorem B_bound (hk : Cont k) (hb : ∀ x a b, |k x a b| ≤ A)
    (hu : (Y ι).Bd 1 u r) (hv : (Y ι).Bd 1 v s) :
    |B k u v| ≤ count ι * (r * (A * s)) :=
  total fun i a b => bound_w (hk a b) (fun x => hb x a b) (jet_bd hu a i) (jet_bd hv b i)

theorem B_sub (hk : Cont k) (hu : (Y ι).Has 1 u) (hv : (Y ι).Has 1 v) (hz : (Y ι).Has 1 z) :
    B k u (v - z) = B k u v - B k u z := by
  have e (b : Key) (i : ι) : (v-z).jet b i = v.jet b i - z.jet b i :=
    (Y.op_jet 1 b i).sub hv hz
  simp only [B, ← Finset.sum_sub_distrib, e]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => w_sub (hk a b) (jet_has hu a i) (jet_has hv b i) (jet_has hz b i)

theorem B_symm (hk : Cont k) (hs : ∀ x a b, k x a b = k x b a)
    (hu : (Y ι).Has 1 u) (hv : (Y ι).Has 1 v) :
    B k u v = B k v u := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [w_symm (hk a b) (jet_has hu a i) (jet_has hv b i), funext fun x => hs x a b]

/-! ### Multiplier -/

abbrev reg (m : D 3) := State.map (ι := ι) (m * ·)

theorem op_reg {m : D 3} {R} (hm : MultBd 0 m R) :
    (Y ι).Op 1 (Y ι) 1 (reg m) R :=
  Y.op_map (hm.op (by norm_num)) (hm.op (by norm_num))

omit [Fintype ι] in
theorem jet_reg (m : D 3) (u : State ι) (a : Key) (i : ι) :
    (reg m u).jet a i = m * u.jet a i := by
  cases a with
  | none => rfl
  | some μ =>
    cases μ using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [State.jet, Fin.cases_succ, reg, State.map, Function.comp_apply]
      funext z
      simp only [dp, Pi.mul_apply]
      ring

theorem B_comm (ι : Type) [Fintype ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ {k m R A r s} {u v : State ι}, MultBd 0 m R →
      (∀ z, (m z).im = 0) → Cont k → (∀ a b, S.Bd 5 (fcr fun x => k x a b) A) →
      (Y ι).Bd 1 u r → (Y ι).Has 1 v → (Y ι).Bd 0 v s →
      |B k u (reg m v) - B k (reg m u) v| ≤ count ι * (r * (C * R * A * s)) := by
  obtain ⟨C, hC, h⟩ := w_comm
  refine ⟨C, hC, ?_⟩
  intro k m R A r s u v hm hr hk hA hu hv hv'
  simp only [B, jet_reg, ← Finset.sum_sub_distrib]
  refine total fun i a b => h hm hr (hk a b) (hA a b) (jet_bd hu a i) (jet_has hv b i) ?_
  simpa only [zero_sub] using hv'.jet b i

/-! ### Differentiation -/

def kdt (k : X 4 → Form) (t : ℝ) (x : X 3) : Form :=
  fun a b => slice (pd 0 fun y => k y a b) t x

theorem B_deriv {I : Set ℝ} {t} {k : X 4 → Form} {u : ℝ → State ι}
    (ht : t ∈ I)
    (hk : ∀ a b, ∀ s ∈ I, ∀ x, CAt 1 (fun y => k y a b) (X.cons s x))
    (hu : ∀ s ∈ I, (Y ι).Has 1 (u s)) (hv : (Y ι).Has 1 v)
    (hd : HasDerivWithinAt (fun s => (Y ι).pack 1 (u s)) ((Y ι).pack 1 v) I t) :
    HasDerivWithinAt (fun s => B (slice k s) (u s) (u s))
      (B (kdt k t) (u t) (u t) + B (slice k t) (u t) v + B (slice k t) v (u t)) I t := by
  have var (a : Key) (i : ι) : Varies I t (fun s => (u s).jet a i) (v.jet a i) := by
    have op := Y.op_jet 1 a i
    rw [sub_self] at op
    refine ⟨_, _, (op.clm.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd,
      fun s hs => congrArg (fun z : State ι => z.jet a i) (hu s hs).pack_val,
      congrArg (fun z : State ι => z.jet a i) hv.pack_val⟩
  simp only [B, ← Finset.sum_add_distrib]
  exact HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun a _ =>
    HasDerivWithinAt.fun_sum fun b _ => w_deriv ht (hk a b) (var a i) (var b i)

/-! ### Physical representation -/

abbrev JVal (ι : Type) := Key → ι → ℂ

/-- A physical representative of the full jet. -/
def Image (u : State ι) (f : X 3 → JVal ι) : Prop :=
  ∀ a i, Rep (fun x => f x a i) (u.jet a i)

theorem image_exists (hu : (Y ι).Has 1 u) : ∃ f, Image u f :=
  ⟨fun x a i => reprD (u.jet a i) x, fun a i => Rep.self (jet_has hu a i)⟩

def part : ι × Bool → (ι → ℂ) →L[ℝ] ℝ
  | (i, true) => Complex.reCLM.comp (ContinuousLinearMap.proj i)
  | (i, false) => Complex.imCLM.comp (ContinuousLinearMap.proj i)

theorem norm_part (i : ι × Bool) : ‖part i‖ ≤ 1 := by
  refine (part i).opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul]
  rcases i with ⟨i, _ | _⟩
  · exact (Complex.abs_im_le_norm _).trans (norm_le_pi_norm z i)
  · exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm z i)

def cross (k : Form) (y z : JVal ι) : ℝ :=
  ∑ i, form k (proj (part i) y) (proj (part i) z)

variable {f g : X 3 → JVal ι}

/-- Physical-space formula: `cross` integrated over the torus. -/
theorem mean_B (hk : Cont k) (hf : Image u f) (hg : Image v g) :
    Mean (fun x => cross (k x) (f x) (g x)) (B k u v) := by
  refine (Mean.sum fun i => Mean.sum fun a => Mean.sum fun b =>
    mean_w (hk a b) (hf a i) (hg b i)).congr fun x => ?_
  simp only [cross, Fintype.sum_prod_type, Fintype.sum_bool, form, ← Finset.sum_add_distrib]
  rfl

def mass (y : JVal ι) : ℝ := ∑ i, ∑ a, ‖y a i‖ ^ 2

variable (y : JVal ι)

theorem mass_part :
    mass y = ∑ i, ∑ a, proj (part i) y a ^ 2 := by
  simp only [mass, Complex.sq_norm, Complex.normSq_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  simp only [sq]
  rfl

theorem mass_nonneg : 0 ≤ mass y := by unfold mass; positivity

theorem norm_sq_mass : ‖y‖ ^ 2 ≤ mass y := by
  rw [← Real.le_sqrt (norm_nonneg _) (mass_nonneg y)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun a =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) (mass_nonneg y)).mpr ?_
  exact (Finset.single_le_sum (f := fun a => ‖y a i‖ ^ 2) (by intros; positivity)
    (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun i => ∑ a, ‖y a i‖ ^ 2)
    (by intros; positivity) (Finset.mem_univ i))

/-- Norm squared is integrated `mass`, by Plancherel. -/
theorem mean_mass (hu : (Y ι).Has 1 u) (hf : Image u f) :
    Mean (fun x => mass (f x)) ((Y ι).norm 1 u ^ 2) := by
  rw [Y.norm_sq_jet hu]
  exact Mean.sum fun i => Mean.sum fun a => (hf a i).norm_sq

/-! ### Coercivity -/

theorem cross_coercive {p : WP} {m : ℝ} (hg : p.Good) (hm : 1 ≤ m) (hp : ‖p‖ ≤ m)
    (hq : ∀ ξ, ‖ξ‖ ^ 2 ≤ m * p.quad ξ) :
    mass y ≤ 100 * m ^ 3 * cross (K p 0) y y := by
  rw [mass_part, cross, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let z := proj (part i) y
  have h (a : Key) : z a ^ 2 ≤ 20 * m ^ 3 * J p z 0 :=
    (sq_le_sq.mpr (by simpa using norm_le_pi_norm z a)).trans (coercive z hg hm hp hq)
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ => h a).trans ?_
  rw [Finset.sum_const, Finset.card_univ, show Fintype.card Key = 5 from by decide, nsmul_eq_mul]
  change _ ≤ 100 * m ^ 3 * J p z 0
  exact le_of_eq (by push_cast; ring)

theorem B_coercive {p : X 3 → WP} {m : ℝ}
    (hk : Cont (fun x => K (p x) 0)) (hg : ∀ x, (p x).Good) (hm : 1 ≤ m)
    (hp : ∀ x, ‖p x‖ ≤ m) (hq : ∀ x ξ, ‖ξ‖ ^ 2 ≤ m * (p x).quad ξ)
    (hu : (Y ι).Has 1 u) :
    (Y ι).norm 1 u ^ 2 ≤ 100 * m ^ 3 * B (fun x => K (p x) 0) u u := by
  obtain ⟨f, hf⟩ := image_exists hu
  exact (mean_mass hu hf).le ((mean_B hk hf hf).mul _) fun x =>
    cross_coercive _ (hg x) hm (hp x) (hq x)

end Base

/-! ## Energy accounting
Putting together the estimates for the base energy.
-/

namespace Base
open scoped Price
open Stress

variable {ι : Type} [Fintype ι]

/-- Base energy: pair via the quadratic form giving component zero of the stress current. -/
def q (p : X 3 → WP) (u : State ι) : ℝ :=
  B (fun x => K (p x) 0) u u

def wtK (a : LinearEq ι) (x : X 4) := K (a.wp x) 0

abbrev G (a : LinearEq ι) := a.gen .raw

/-! ### Budget facts -/

def commute (ι : Type) [Fintype ι] := (B_comm ι).choose

/-- Fix the time t and collect *all* coefficient bounds into a single budget r. -/
structure Cap (a : LinearEq ι) (I : Set ℝ) (M t r : ℝ) : Prop where
  low : a.Low I M
  mem : t ∈ I
  le : M ≤ r
  count_le : count ι ≤ r
  comm_le : commute ι ≤ r
  sup : ∀ x, ‖slice a t x‖ ≤ r
  grad : ∀ i x, ‖pd i (slice a.wp t) x‖ ≤ r
  khigh : ∀ b c, S.Bd 5 (fcr fun x => slice (wtK a) t x b c) (r^2)
  gen : (Y ι).Op 1 (Y ι) 0 (G a t) r

theorem bd_ell {f : X 3 → WP} {m} (hm : 1 ≤ m) (hf : Bd 5 f m) (α β : Fin 4) :
    Bd 5 (fun x => (f x).ell α β) m := by
  cases α using Fin.cases <;> cases β using Fin.cases
  · exact (bd_const 5 (1 : ℝ)).mono (by simpa using hm)
  · simp only [ell₀]; exact (hf.snd.apply _).neg
  · simp only [ell₁]; exact (hf.snd.apply _).neg
  · simp only [ell₂]; exact ((hf.fst.apply _).apply _).neg

theorem bd_product :
    ∃ C : ℝ, 0 < C ∧ ∀ {f g : X 3 → ℝ} {a b}, Bd 5 f a → Bd 5 g b →
      Bd 5 (fun x => f x * g x) (C * a * b) := by
  obtain ⟨C, hC, h⟩ := bd_mulD 3 5 5 5 le_rfl le_rfl (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f g a b hf hg
  refine HScale.Bd.torus_real ?_ (hf.has.per.mul hg.has.per) (hf.has.cont.mul hg.has.cont)
  simp only [fcr, Complex.ofReal_mul]
  rw [fc_mul (f := fun x => (f x : ℂ)) (g := fun x => (g x : ℂ))
    (memLp_μ (Complex.continuous_ofReal.comp hf.has.cont) _)
    (memLp_μ (Complex.continuous_ofReal.comp hg.has.cont) _)]
  exact h hf.fcr hg.fcr

theorem bd_K :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X 3 → WP} {m}, 1 ≤ m → Bd 5 f m →
      ∀ a b, Bd 5 (fun x => K (f x) 0 a b) (C * m^2) := by
  obtain ⟨C, hC, h⟩ := bd_product
  refine ⟨1 + 3*C, by positivity, ?_⟩
  intro f m hm hf a b
  have e := bd_ell hm hf
  cases a <;> cases b
  · exact (e 0 0).mono (by price only [hm, hC])
  · exact (bd_zero 5).mono (by positivity)
  · exact (bd_zero 5).mono (by positivity)
  · rename_i α β
    exact (((h (e α 0) (e 0 β)).add (h (e β 0) (e 0 α))).sub
      (h (e 0 0) (e α β))).mono (by price only [hm, hC])

theorem cap_exists (ι : Type) [Fintype ι] :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ {a : LinearEq ι} {I M t}, a.Low I M → t ∈ I → Cap a I M t (d*M) := by
  obtain ⟨F, hF, hK⟩ := bd_K
  obtain ⟨n, N, hN, hg⟩ := LinearEq.op_gen ι 1 5 (by norm_num)
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop F, eventually_ge_atTop (2*N),
    eventually_ge_atTop (count ι), eventually_ge_atTop (commute ι),
    eventually_ge_atTop (embedCost 3 0 5), eventually_ge_atTop (embedCost 3 0 (5-1))]
    with d h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h₁, ?_⟩
  intro a I M t ha ht
  have hM := ha.one
  have h0 := ha.bd t ht
  have h1 : Bd 5 (slice a.wp t) M := h0.fst
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hd : d ≤ d*M := by price only [h₁, hM]
  refine ⟨ha, ht, by price only [h₁, hm], h₄.trans hd, h₅.trans hd, ?_, ?_, ?_, ?_⟩
  · exact fun x => (h0.eval (by norm_num) x).trans (mul_le_mul_of_nonneg_right h₆ hm)
  · exact fun i x => ((h1.pd (by norm_num) i).eval (by norm_num) x).trans
      (mul_le_mul_of_nonneg_right h₇ hm)
  · exact fun b c => (hK hM h1 b c).fcr.mono (by price only [h₁, h₂])
  · have op := hg .raw (fun _ => by norm_num) h0
    rw [sub_self, Mode.cost, one_pow, mul_one] at op
    exact op.mono (by price only [h₃, hN, hM])

namespace Cap

variable {a : LinearEq ι} {I : Set ℝ} {M t r : ℝ}
variable (h : Cap a I M t r)
include h

theorem one : 1 ≤ r := h.low.one.trans h.le

theorem card : (Fintype.card ι : ℝ) ≤ r := (by unfold count; price only : _ ≤ count ι).trans h.count_le

theorem good (x : X 3) : (slice a.wp t x).Good := h.low.good _ h.mem

theorem quad (x : X 3) (ξ : X 3) :
    ‖ξ‖ ^ 2 ≤ r * (slice a.wp t x).quad ξ := by
  have e : ‖ξ‖ ^ 2 ≤ M * (slice a.wp t x).quad ξ := h.low.quad _ h.mem _
  price only [e, h.le, h.low.one]

theorem supP (x : X 3) : ‖slice a.wp t x‖ ≤ r :=
  (norm_fst_le (slice a t x)).trans (h.sup x)

theorem c1 (x : X 3) : CAt 1 (slice a.wp t) x :=
  cAt_slice (h.low.c1 _ h.mem)

theorem wtC (b c : Key) (s) (hs : s ∈ I) (x : X 3) :
    CAt 1 (fun y => wtK a y b c) (X.cons s x) :=
  cAt_K (h.low.c1 _ hs) 0 b c

theorem cont : Cont (slice (wtK a) t) :=
  fun b c => continuous_slice (h.wtC b c _ h.mem)

variable {u v : State ι} {X₀ Y₀ : ℝ}

theorem bound (hu : (Y ι).Bd 1 u X₀) (hv : (Y ι).Bd 1 v Y₀) :
    |B (slice (wtK a) t) u v| ≤ 3 * r^5 * X₀ * Y₀ := by
  refine (B_bound h.cont (A := 3 * r ^ 2)
    (fun x b c => abs_K h.one (h.supP x) _ b c) hu hv).trans ?_
  price +logs only [hu.nonneg, hv.nonneg, h.count_le, h.one]

theorem compare (hu : (Y ι).Has 1 u) :
    q (slice a.wp t) u ≤ 10000 * r^5 * (Y ι).norm 1 u ^ 2 ∧
    (Y ι).norm 1 u ^ 2 ≤ 10000 * r^5 * q (slice a.wp t) u := by
  change B (slice (wtK a) t) u u ≤ _ ∧ _ ≤ _ * B (slice (wtK a) t) u u
  have e : _ ≤ _ * B (slice (wtK a) t) u u :=
    B_coercive h.cont h.good h.one h.supP h.quad hu
  price only [h.one, e, h.bound hu.bd hu.bd]

theorem bound_dt (hu : (Y ι).Bd 1 u X₀) :
    |B (kdt (wtK a) t) u u| ≤ 6 * r^5 * X₀^2 := by
  have hc : Cont (kdt (wtK a) t) :=
    fun b c => continuous_slice_dt (h.wtC b c _ h.mem)
  have he (x : X 3) (b c : Key) : |kdt (wtK a) t x b c| ≤ 6 * r ^ 2 :=
    abs_pd_K (h.low.c1 (X.cons t x) h.mem) h.one (h.supP x)
      ((h.low.dt _ h.mem).trans h.le) 0 b c
  refine (B_bound hc he hu hu).trans ?_
  price +logs only [hu.nonneg, h.count_le, h.one]

variable {m : D 3} {R : ℝ}

theorem comm (hm : MultBd 0 m R) (hr : ∀ z, (m z).im = 0)
    (hu : (Y ι).Bd 1 u X₀)
    (hv : (Y ι).Has 1 (G a t (reg m u))) :
    |B (slice (wtK a) t) u (reg m (G a t (reg m u))) -
      B (slice (wtK a) t) (reg m u) (G a t (reg m u))| ≤ r^5 * R^2 * X₀^2 := by
  refine ((B_comm ι).choose_spec.2 hm hr h.cont h.khigh hu hv
    (h.gen.bd ((op_reg hm).bd hu))).trans ?_
  change count ι * (X₀ * (commute ι * R * r^2 * _)) ≤ _
  price +logs only [h.one, h.count_le, h.comm_le, count_nonneg (ι := ι),
    hm.nonneg, hu.nonneg]

/-! ### The classical spatial estimate -/

variable {d : YData (ι → ℂ)}

omit h in
theorem reg1 (hd : YHas 4 d) (x) : CAt 2 d.1 x :=
  (hd.1.contDiff (k := 2) (by norm_num)).contDiffAt

omit h in
theorem reg2 (hd : YHas 4 d) (x) : CAt 1 d.2 x :=
  (hd.2.contDiff (k := 1) (by norm_num)).contDiffAt

omit h in
theorem image_jet (hc : ∀ x, CAt 1 d.1 x) (hp : Per d.1) (hc' : Continuous d.2) :
    Image d.state d.jet := by
  intro b i
  refine ⟨memLp_μ ?_ _, (YData.state_jet (contDiff_iff_contDiffAt.mpr hc) hp b i).symm⟩
  refine (continuous_apply i).comp (f := fun x => d.jet x b) ?_
  cases b with
  | none => exact continuous_iff_continuousAt.mpr fun x => (hc x).continuousAt
  | some α =>
    exact Fin.cases hc' (fun i => continuous_iff_continuousAt.mpr fun x =>
      ((hc x).pd (l := 0) i (by decide)).continuousAt) α

omit h in
theorem image_d (hd : YHas 4 d) : Image d.state d.jet :=
  image_jet (fun x => (reg1 hd x).lower (by decide)) hd.1.per hd.2.cont

/-- Identify the jet after applying G with its physical-space formula. -/
theorem image_gen (hd : YHas 4 d) : Image (G a t d.state) (a.spatial t d).jet := by
  have hb := (h.low.bd t h.mem).has
  rw [G, LinearEq.gen_state hb.cont hb.per hd]
  refine image_jet (reg2 hd) hd.2.per ?_
  have hc := (YPath.const hd).spatial_coeff le_rfl h.low.cont
  have ht : Continuous (X.cons (d := 3) t) :=
    X.continuous_cons.comp (continuous_const.prodMk continuous_id)
  have hsv := hc.comp_continuous ht (fun _ => h.mem)
  simp only [Function.comp_def, X.tail_cons] at hsv
  exact hsv

theorem lower_bd (x : X 3) (y : JVal ι) :
    ‖(slice a t x).lower y‖ ≤ 5 * r ^ 2 * ‖y‖ := by
  have ha := (norm_snd_le (slice a t x)).trans (h.sup x)
  exact (lower_bound (a := slice a t x) ha y).trans (by price only [h.card, h.one])

/-- Error of actual vs principal evolution: purely lower-order. -/
theorem kick_bd (x : X 3) :
    ‖(a.spatial t d).jet x - kick (slice a.wp t x) d x‖ ≤
      5 * r ^ 2 * ‖d.jet x‖ := by
  have nn := (norm_nonneg _).trans (h.lower_bd x (d.jet x))
  refine (pi_norm_le_iff_of_nonneg nn).mpr fun k => ?_
  cases k with
  | none =>
    change ‖d.2 x - d.2 x‖ ≤ _
    simpa only [sub_self, norm_zero] using nn
  | some α =>
    cases α using Fin.cases with
    | zero =>
      change ‖(slice a t x).p.spatial d x + (slice a t x).lower (d.jet x) -
        (slice a t x).p.spatial d x‖ ≤ _
      rw [add_sub_cancel_left]
      exact h.lower_bd x _
    | succ i =>
      simp only [Pi.sub_apply, YData.jet, kick, Fin.cases_succ, LinearEq.spatial,
        sub_self, norm_zero]
      exact nn

def current (a : LinearEq ι) (t : ℝ) (d : YData (ι → ℂ)) (i : ι × Bool)
    (j : Fin 3) (x : X 3) : ℝ :=
  J (slice a.wp t x) (proj (part i) (d.jet x)) j.succ

def spatialDiv (a : LinearEq ι) (t : ℝ) (d : YData (ι → ℂ)) (i : ι × Bool) (x : X 3) : ℝ :=
  ∑ j, pd j (current a t d i j) x

theorem mean_pd (hd : YHas 4 d) (i : ι × Bool) (j : Fin 3) :
    Mean (pd j (current a t d i j)) 0 := by
  have hp : Per (slice a.wp t) := (h.low.bd t h.mem).fst.has.per
  have hp' : Per (current a t d i j) := by
    intro x k
    unfold current
    rw [hp x k, (hd.jet (by decide)).per x k]
  have hc (x) : CAt 1 (current a t d i j) x :=
    contDiffAt_pi.mp (cAt_J (h.c1 x)
      (cAt_proj _ (cAt_spatial_jet (reg1 hd x) (reg2 hd x)))) _
  exact ⟨integrable_μ (continuous_iff_continuousAt.mpr fun x =>
    ((hc x).pd (l := 0) j (by decide)).continuousAt),
    Per.integral_pd hp' (contDiff_iff_contDiffAt.mpr hc) j⟩

/-- Stress estimate with lower-order terms, on one real component. -/
theorem spatial_i (hd : YHas 4 d) (x : X 3) (i : ι × Bool) :
    |spatialDiv a t d i x + 2 * form (slice (wtK a) t x)
      (proj (part i) (d.jet x)) (proj (part i) ((a.spatial t d).jet x))| ≤
      1250 * r ^ 4 * mass (d.jet x) := by
  let y := proj (part i) (d.jet x)
  let z := proj (part i) ((a.spatial t d).jet x)
  let u := proj (part i) (kick (slice a.wp t x) d x)
  let k := slice (wtK a) t x
  have hsym : |spatialDiv a t d i x + 2 * form k y u| ≤ 500 * r ^ 2 * ‖y‖ ^ 2 :=
    spatial (part i) (reg1 hd x) (reg2 hd x) (h.c1 x) (h.good x)
      h.one (h.supP x) (fun j => h.grad j x)
  have hk (b c) : |k b c| ≤ 3 * r ^ 2 := abs_K h.one (h.supP x) _ b c
  have hy : ‖y‖ ≤ ‖d.jet x‖ := proj_bound _ (norm_part i) _
  have hz : ‖z - u‖ ≤ 5 * r ^ 2 * ‖d.jet x‖ := by
    unfold z u
    rw [← proj_sub]
    exact (proj_bound _ (norm_part i) _).trans (h.kick_bd x)
  have he : |form k y z - form k y u| ≤ 375 * r ^ 4 * ‖d.jet x‖ ^ 2 := by
    rw [← form_sub]
    refine (form_bound y (z-u) hk).trans ?_
    price +logs only [hy, hz]
  change |_ + 2 * form k y z| ≤ _
  have he' : 500 * r ^ 2 * ‖y‖ ^ 2 ≤ 500 * r ^ 4 * ‖d.jet x‖ ^ 2 := by
    price +logs only [h.one, hy]
  refine le_trans (b := 1250 * r ^ 4 * ‖d.jet x‖ ^ 2) ?_
    (mul_le_mul_of_nonneg_left (norm_sq_mass _) (by positivity))
  price -nonlinear only [he, hsym, he']

theorem spatial_sum (hd : YHas 4 d) (x : X 3) :
    |(∑ i, spatialDiv a t d i x) + 2 * cross (slice (wtK a) t x) (d.jet x) ((a.spatial t d).jet x)| ≤
      2500 * r ^ 5 * mass (d.jet x) := by
  rw [cross, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (sum_bound (h.spatial_i hd x)).trans ?_
  rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul]
  price +logs only [h.card, h.one, mass_nonneg (d.jet x)]

theorem mean_div (hd : YHas 4 d) :
    Mean (fun x => ∑ i, spatialDiv a t d i x) 0 := by
  have h' := Mean.sum fun i => Mean.sum fun j => h.mean_pd hd i j
  simp only [Finset.sum_const_zero] at h'
  exact h'

/-- Frozen-time estimate by integration by parts, on sufficiently regular states. -/
theorem frozen (hu4 : (Y ι).Has 4 u) (hu : (Y ι).Bd 1 u X₀) :
    |B (slice (wtK a) t) u (G a t u)| ≤ 1250 * r ^ 5 * X₀ ^ 2 := by
  have hu' : (Y ι).Has ((4 : ℕ) : ℝ) u := by exact_mod_cast hu4
  have hd := State.has_fields hu' (by decide)
  have e := State.state_fields hu' (by decide)
  have hf := image_d hd
  have hg := h.image_gen hd
  rw [e] at hf hg
  have hb := mean_B h.cont hf hg
  have hle := ((h.mean_div hd).add (hb.mul 2)).abs_le
    ((mean_mass hu.has hf).mul (2500 * r ^ 5)) (h.spatial_sum hd)
  have hn : (Y ι).norm 1 u ^ 2 ≤ X₀ ^ 2 :=
    pow_le_pow_left₀ ((Y ι).norm_nonneg ..) hu.norm_le _
  price only [hle, hn, h.one]

/-! ### Derivative bound -/

theorem gen1 (hu : (Y ι).Has 4 u) : (Y ι).Has 1 (G a t u) := by
  obtain ⟨_, _, _, hg⟩ := LinearEq.op_gen ι 2 5 (by norm_num)
  have op := hg .raw (fun _ => by norm_num) (h.low.bd _ h.mem)
  rw [show (2 : ℝ)-1 = 1 by norm_num] at op
  exact op.has (hu.lower (by norm_num))

/-- Main term in the regularized derivative: commute reg across B and use `frozen`. -/
theorem principal (hu : (Y ι).Bd 1 u X₀)
    (hm : MultBd 0 m R) (hr : ∀ z, (m z).im = 0)
    (hj : (Y ι).Has 4 (reg m u)) :
    |B (slice (wtK a) t) u (reg m (G a t (reg m u)))| ≤
      1251 * r ^ 5 * R ^ 2 * X₀ ^ 2 := by
  have he := h.comm hm hr hu (h.gen1 hj)
  have hf := h.frozen hj ((op_reg hm).bd hu)
  price -nonlinear only [he, hf]

omit h in
theorem pay {dot mixed prin : ℝ}
    (hx : 0 ≤ X₀) (hy : 0 ≤ Y₀) (hm : 0 ≤ R) (hr : 0 ≤ r)
    (hd : |dot| ≤ 6 * r^5 * X₀^2)
    (hp : |prin| ≤ 1251 * r^5 * R^2 * X₀^2)
    (hs : |mixed - prin| ≤ 3 * r^5 * X₀ * Y₀) :
    |dot + mixed + mixed| ≤ 10000 * r^5 * (1+R)^2 * X₀ * (X₀ + Y₀) := by
  refine le_trans (b := r^5 * X₀ * (6 * X₀ + 2502 * R^2 * X₀ + 6 * Y₀)) ?_ ?_
  · price -nonlinear only [hd, hp, hs]
  · have h : 6 * X₀ + 2502 * R^2 * X₀ + 6 * Y₀ ≤ 10000 * (1+R)^2 * (X₀ + Y₀) := by
      price only [hx, hy, hm]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    ac_rfl

theorem deriv {u : ℝ → State ι}
    (hu : ∀ s ∈ I, (Y ι).Has 1 (u s)) (hv : (Y ι).Has 1 v)
    (hd : HasDerivWithinAt (fun s => (Y ι).pack 1 (u s)) ((Y ι).pack 1 v) I t)
    (hm : MultBd 0 m R) (hr : ∀ z, (m z).im = 0)
    (hj : (Y ι).Has 4 (reg m (u t))) :
    ∃ d, HasDerivWithinAt (fun s => q (slice a.wp s) (u s)) d I t ∧
      |d| ≤ 10000 * r ^ 5 * (1+R)^2 * (Y ι).norm 1 (u t) *
        ((Y ι).norm 1 (u t) + (Y ι).norm 1 (v - reg m (G a t (reg m (u t))))) := by
  have hd' := B_deriv h.mem (k := wtK a) h.wtC hu hv hd
  refine ⟨_, hd', ?_⟩
  rw [B_symm h.cont (fun x => K_symm (h.good x) 0) hv (hu t h.mem)]
  have hz := (op_reg hm).has (h.gen1 hj)
  have hx := hu t h.mem
  have hs := h.bound hx.bd (hv.sub hz).bd
  rw [B_sub h.cont hx hv hz] at hs
  exact pay hx.bd.nonneg (hv.sub hz).bd.nonneg hm.nonneg (zero_le_one.trans h.one)
    (h.bound_dt hx.bd) (h.principal hx.bd hm hr hj) hs

end Base.Cap

end

-- end internal

/-- Base energy package; see `q` in `Base` above for the energy used here. -/
public def torusBudget (ι : Type) [Fintype ι] : TorusBudget ι := /-impl-/ by
  let d := (Base.cap_exists ι).choose
  have hd : 1 ≤ d := (Base.cap_exists ι).choose_spec.1
  have cap {a : LinearEq ι} {I M t} (ha : a.Low I M) (ht : t ∈ I) :
      Base.Cap a I M t (d*M) := (Base.cap_exists ι).choose_spec.2 ha ht
  have factor (M : ℝ) : 10000 * d^5 * M^5 = 10000 * (d*M)^5 := by ring
  refine ⟨Base.q, 10000 * d^5, one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ hd), ?_, ?_⟩
  · intro a I M t x ha ht hx
    rw [factor]
    exact (cap ha ht).compare hx
  · intro a I M t u v m R ha ht hu hv hd' hm hr J hj
    rw [factor]
    exact (cap ha ht).deriv hu hv hd' hm hr hj

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy
