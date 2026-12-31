module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Frame
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Fiberwise calculus, modulo flat errors

For scri calculations. Work on an external coordinate domain
(arena), stable under infinitesimal perturbations. Work with
fields in the Robinson field (moderate modulo flat), a function
ring on points of this arena.

A derivative makes sense when realized with moderate two-jets
(and we simply extend linearly to avoid hypotheses on additive
commutation formulas). This gives convenient exact equalities in
the Gauss/tractor algebra, with explicit realization predicates
for returning the results to actual quantities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Attributes VacuumCollapse.Extensions.Matrix
section
namespace Exit.Fiberwise

open Set Filter Ultra ZoomCalc
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

section Basics

abbrev OpenPoint := Hy (V 4)

class Arena where
  ok : OpenPoint → Prop
  opened : ∀ {c c' : OpenPoint}, ok c → ‖c' - c‖ ≺ 1 → ok c'

structure Spot [Arena] where
  p : OpenPoint
  ok : Arena.ok p

variable [Zoom] [Arena]

/-- Field values (pointwise residues). -/
abbrev R := Spot → K

abbrev Raw := Hy (V 4 → ℝ)

def Allows (n : ℕ) (f : Raw) := ∀ c : Spot, JetAt wide n 1 f c.p

structure Realizes (n : ℕ) (f : Raw) (x : R) : Prop where
  allows : Allows n f
  reads (c : Spot) : Reads (x c) (f c.p)

def Live (n : ℕ) (x : R) := ∃ f, Realizes n f x

variable {n m : ℕ} {x y : R} {f g : Raw}

/-- Value of a raw field. Used on moderates. -/
def ink (f : Raw) : R := fun c => K.of (f c.p)

def castK : K →+* R := Pi.constRingHom _ _
def castR : ℝ →+* R := castK.comp K.real

theorem Allows.moderate (h : Allows n f) (c : Spot) : Moderate (f c.p) :=
  Budget.Bound.trans (.of_abs_le (.of_forall (by simp))) (h c).val

theorem Allows.ink (h : Allows n f) : Realizes n f (ink f) :=
  ⟨h, fun c => (h.moderate c).reads⟩

theorem Allows.mono (h : Allows n f) (e : m ≤ n) : Allows m f :=
  fun c => (h c).of_le (.of_forall e)

protected theorem Allows.pd (h : Allows (n+1) f) (i : Fin 4) : Allows n (pd i f) :=
  fun c => (h c).pd i

namespace Realizes

theorem live (h : Realizes n f x) : Live n x := ⟨_, h⟩

theorem mono (h : Realizes n f x) (e : m ≤ n) : Realizes m f x :=
  ⟨h.allows.mono e, h.reads⟩

theorem congr (h : Realizes n f x) (e : ∀ c : Spot, Ev (g =ᶠ[𝓝 c.p] f)) : Realizes n g x :=
  ⟨fun c => (h.allows c).congr (e c),
    fun c => (h.reads c).congr ((e c).mono fun a => a.eq_of_nhds.symm)⟩

theorem ink_eq (h : Realizes n f x) : ink f = x :=
  funext fun c => (h.reads c).of_eq

theorem eq (h : Realizes n f x) (g' : Realizes m g y)
    (e : ∀ c : Spot, Ev (f c.p = g c.p)) : x = y :=
  funext fun c => (h.reads c).eq (g'.reads c) (e c)

theorem flat_iff (h : Realizes n f x) : (∀ c : Spot, Flat (f c.p)) ↔ x = 0 := by
  rw [funext_iff]
  exact forall_congr' fun c => (h.reads c).flat_iff

theorem const {a : K} {a' : Hy ℝ} (h : Reads a a') :
    Realizes n (fun _ => a') (castK a) :=
  ⟨fun _ => .const h.moderate.bound.abs, fun _ => h⟩

theorem real (a : ℝ) : Realizes n (fun _ => a) (castR a) := const (.real a)

theorem zero : Realizes n (fun _ => 0) 0 := const .zeroK

theorem one : Realizes n (fun _ => 1) 1 := const .oneK

theorem two : Realizes n (fun _ => 2) 2 := by
  simpa only [map_ofNat] using real (n := n) 2

theorem half : Realizes n (fun _ => 2⁻¹) (2⁻¹) :=
  const (Reads.inv (a := (2 : K)) (by simpa only [map_ofNat] using Reads.real 2) (by norm_num))

theorem add (h : Realizes n f x) (e : Realizes n g y) :
    Realizes n (fun p => f p + g p) (x + y) :=
  ⟨fun c => (h.allows c).add (e.allows c), fun c => (h.reads c).add (e.reads c)⟩

theorem neg (h : Realizes n f x) : Realizes n (fun p => -f p) (-x) :=
  ⟨fun c => (h.allows c).neg, fun c => (h.reads c).neg⟩

theorem sub (h : Realizes n f x) (e : Realizes n g y) :
    Realizes n (fun p => f p - g p) (x - y) :=
  ⟨fun c => (h.allows c).sub (e.allows c), fun c => (h.reads c).sub (e.reads c)⟩

theorem mul (h : Realizes n f x) (e : Realizes n g y) :
    Realizes n (fun p => f p * g p) (x * y) :=
  ⟨fun c => by simpa only [mul_one] using (h.allows c).mul (e.allows c) (.const _),
    fun c => (h.reads c).mul (e.reads c)⟩

theorem pow (h : Realizes n f x) (a : ℕ) :
    Realizes n (fun p => f p ^ a) (x ^ a) := by
  induction a with
  | zero => simpa only [pow_zero] using one
  | succ _ ih => simpa only [pow_succ] using ih.mul h

theorem smul {a : K} {a' : Hy ℝ} (ha : Reads a a') (h : Realizes n f x) :
    Realizes n (fun p => a' * f p) (a • x) :=
  (const ha).mul h

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Raw} {x : ι → R}
    (h : ∀ i, Realizes n (f i) (x i)) :
    Realizes n (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s e ih => simpa only [Finset.sum_insert e] using (h i).add ih

end Realizes

namespace Live

theorem mono (h : Live n x) (e : m ≤ n) : Live m x :=
  (h.choose_spec.mono e).live

theorem const (a : K) : Live n (castK a) :=
  (Realizes.const (.rep a)).live

theorem real (a : ℝ) : Live n (castR a) := const _

theorem zero : Live n 0 := Realizes.zero.live
theorem one : Live n 1 := Realizes.one.live
theorem two : Live n 2 := Realizes.two.live
theorem half : Live n (2⁻¹) := Realizes.half.live

theorem add (h : Live n x) (e : Live n y) : Live n (x + y) :=
  (h.choose_spec.add e.choose_spec).live

theorem sub (h : Live n x) (e : Live n y) : Live n (x - y) :=
  (h.choose_spec.sub e.choose_spec).live

theorem mul (h : Live n x) (e : Live n y) : Live n (x * y) :=
  (h.choose_spec.mul e.choose_spec).live

theorem neg (h : Live n x) : Live n (-x) :=
  h.choose_spec.neg.live

theorem pow (h : Live n x) (a : ℕ) : Live n (x ^ a) :=
  (h.choose_spec.pow a).live

theorem smul (a : K) (h : Live n x) : Live n (a • x) :=
  (const a).mul h

theorem sum {ι : Type*} {s : Finset ι} {x : ι → R}
    (h : ∀ i, Live n (x i)) : Live n (∑ i ∈ s, x i) :=
  (Realizes.sum fun i => (h i).choose_spec).live

end Live

/-! ### Monadic interpolation

A flat realization with two moderate jets has flat partial derivatives.
On the positive coordinate segment of length `eps` (infinitesimal
but a unit at `wide` budget), bound second derivatives uniformly by
a moderate `C`. For shorter steps of any high power, MVT twice
gives the derivative bound.
-/

omit [Zoom] [Arena] in
theorem ev_mvt {a b : Hy ℝ} (hab : Ev (a < b)) (f g : Hy (ℝ → ℝ))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc a b) → Ev (HasDerivAt f (g t) t)) :
    ∃ c : Hy ℝ, Ev (c ∈ Ioo a b ∧ g c * (b - a) = f b - f a) := by
  have hd : Ev (∀ t ∈ Icc a b, HasDerivAt f (g t) t) :=
    ev_forall.mpr fun t => ev_imp.mpr (h t)
  apply (ev_exists (P := fun c => c ∈ Ioo a b ∧ g c * (b - a) = f b - f a)).mp
  filter_upwards [hab, hd] with i hab hd
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he⟩

omit [Arena] in
theorem flat_deriv_zero (f g g' : Hy (ℝ → ℝ))
    (df : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 (stepR 1)) → Ev (HasDerivAt f (g t) t))
    (dg : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 (stepR 1)) → Ev (HasDerivAt g (g' t) t))
    (hf : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 (stepR 1)) → Flat (f t))
    (hg : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 (stepR 1)) → Moderate (g' t)) :
    Flat (g 0) := by
  obtain ⟨C, hc, _, ub⟩ := wide.uniform (· ∈ Icc 0 (stepR 1)) g' (fun _ => 1) hg
  obtain ⟨r, hr⟩ := moderate_iff.mp <| (Moderate.const 2).mul (wide.bound_one.mpr hc)
  rw [flat_iff]
  intro p
  obtain ⟨q, hq1, hq⟩ : ∃ q : ℝ, 1 < q ∧ p < r + q := by
    obtain ⟨q, h⟩ := exists_gt (max 1 (p-r))
    exact ⟨q, (le_max_left ..).trans_lt h, sub_lt_iff_lt_add'.mp ((le_max_right ..).trans_lt h)⟩
  have h1 := stepR_lt hq1
  obtain ⟨t, ht⟩ := ev_mvt (.of_forall (stepR_pos q)) f g fun u hu =>
    df u (by
      filter_upwards [hu, h1] with i a b
      exact ⟨a.1, a.2.trans b.le⟩)
  obtain ⟨s, hs⟩ := ev_mvt (ht.mono fun a => a.1.1) g g' fun u hu =>
    dg u (by
      filter_upwards [hu, ht, h1] with i a b c
      exact ⟨a.1, a.2.trans (b.1.2.trans c).le⟩)
  have slope : Flat (g t) := by
    apply (((hf (stepR q) (h1.mono fun a => ⟨(stepR_pos _).le, a.le⟩)).sub
      (hf 0 (.of_forall ⟨le_rfl, (stepR_pos _).le⟩))).mul_left (moderate_stepR (-q))).congr
    filter_upwards [ht] with i a
    rw [← a.2, sub_zero, mul_left_comm, ← stepR_add, neg_add_cancel, stepR_zero, mul_one]
  filter_upwards [hr, h1, ht, hs, ub, stepR_lt hq, (slope.mul_left (.const 2)).lt p] with
    i hr h1 ht hs ub hp small
  specialize ub s ⟨hs.1.1.le, ((hs.1.2.trans ht.1.2).trans h1).le⟩
  rw [abs_one, mul_one] at ub
  have e : 2 * |g t - g 0| < stepR p := by
    apply lt_of_le_of_lt _ hp
    rw [stepR_add, ← hs.2, sub_zero, abs_mul, abs_of_pos ht.1.1, ← mul_assoc]
    apply mul_le_mul _ ht.1.2.le ht.1.1.le (stepR_pos _).le
    exact (mul_le_mul_of_nonneg_left ub (by norm_num)).trans ((le_abs_self _).trans hr)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at small
  conv_lhs => rw [← sub_sub_cancel (g t) (g 0)]
  refine (abs_sub ..).trans_lt ?_
  linarith only [e, small]

theorem Allows.diff (h : Allows n f) (c : Spot) (e : 1 ≤ n := by omega) :
    Ev (DifferentiableAt ℝ f c.p) :=
  (h c).cd.mono fun a => a.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))

theorem Allows.flat_pd (h : Allows 2 f) (hf : ∀ c : Spot, Flat (f c.p))
    (i : Fin 4) (c : Spot) : Flat (pd i f c.p) := by
  let v : V 4 := Pi.single i 1
  let γ : Hy (ℝ → V 4) := fun t => c.p + t • v
  have ok (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 (stepR 1))) : Arena.ok (γ t) := by
    refine Arena.opened c.ok (Bound.trans_strict ?_ Zoom.tiny)
    refine .of_le (.of_forall (norm_nonneg _)) ?_
    filter_upwards [ht] with _ ht
    simpa [γ, v, Pi.norm_single, norm_smul, abs_of_nonneg ht.1, stepR_eq] using ht.2
  have pass (m : ℕ) (g : Raw) (hg : Allows m g) (hm : 1 ≤ m)
      (t : Hy ℝ) (ht : Ev (t ∈ Icc 0 (stepR 1))) :
      Ev (HasDerivAt (g ∘ γ) (pd i g (γ t)) t) := by
    refine (hg.diff ⟨_, ok t ht⟩ hm).mono ?_
    intro _ hg
    have hd : HasDerivAt γ v t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add c.p)
    exact hg.hasFDerivAt.comp_hasDerivAt t hd
  simpa only [γ, zero_smul, add_zero, Function.comp_apply] using
    flat_deriv_zero (f ∘ γ) (pd i f ∘ γ) (pd i (pd i f) ∘ γ)
      (pass _ _ h (by decide)) (pass _ _ (h.pd i) le_rfl)
      (fun t ht => hf ⟨_, ok t ht⟩) (fun t ht => ((h.pd i).pd i).moderate ⟨_, ok t ht⟩)

/-! ### Derivatives -/

theorem pd_respects {f g : Raw} {x : R} (hf : Realizes 2 f x)
    (hg : Realizes 2 g x) (i : Fin 4) :
    ink (pd i f) = ink (pd i g) := by
  have flat := (hf.sub hg).flat_iff.mpr (sub_self x)
  funext c
  rw [← ((hf.allows.pd i).ink.reads c).flat_sub_iff ((hg.allows.pd i).ink.reads c)]
  apply ((hf.sub hg).allows.flat_pd flat i c).congr
  filter_upwards [hf.allows.diff c, hg.allows.diff c] with _ a b
  exact pd_sub a b

def live₂ : Submodule K R where
  carrier := {x | Live 2 x}
  add_mem' := Live.add
  zero_mem' := Live.zero
  smul_mem' a _ := Live.smul a

theorem mem_live₂ (x : live₂) : Live 2 x.1 := x.2

def seedDiff (i : Fin 4) (x : live₂) : R := ink (pd i (mem_live₂ x).choose)

theorem seedDiff_realizes {x : live₂} (h : Realizes 2 f x.1) (i : Fin 4) :
    Realizes 1 (pd i f) (seedDiff i x) := by
  rw [seedDiff, pd_respects (mem_live₂ x).choose_spec h]
  exact (h.allows.pd i).ink

def seedDiffLinear (i : Fin 4) : live₂ →ₗ[K] R where
  toFun := seedDiff i
  map_add' x y := by
    obtain ⟨f,hf⟩ := mem_live₂ x
    obtain ⟨g,hg⟩ := mem_live₂ y
    apply (seedDiff_realizes (x := x+y) (hf.add hg) i).eq
      ((seedDiff_realizes hf i).add (seedDiff_realizes hg i))
    intro c
    filter_upwards [hf.allows.diff c, hg.allows.diff c] with _ a b
    exact pd_add a b
  map_smul' a x := by
    obtain ⟨f,hf⟩ := mem_live₂ x
    obtain ⟨a', ha⟩ := exists_reads a
    exact (seedDiff_realizes (x := a • x) (hf.smul ha) i).eq
      ((seedDiff_realizes hf i).smul ha) (fun _ => .of_forall (pd_const_mul _))

def d (i : Fin 4) : R →ₗ[K] R := (seedDiffLinear i).exists_extend.choose

protected theorem Realizes.d (h : Realizes (n+1) f x)
    (i : Fin 4) (hn : 1 ≤ n := by omega) :
    Realizes n (pd i f) (d i x) := by
  have h' := h.mono (show 2 ≤ n+1 by omega)
  let a : live₂ := ⟨x, h'.live⟩
  have he : d i x = seedDiff i a :=
    LinearMap.congr_fun (seedDiffLinear i).exists_extend.choose_spec a
  rw [he]
  exact ⟨h.allows.pd i, (seedDiff_realizes (x := a) h' i).reads⟩

protected theorem Live.d (h : Live (n+1) x) (i : Fin 4) (hn : 1 ≤ n := by omega) :
    Live n (d i x) :=
  (h.choose_spec.d i hn).live

variable (i j : Fin 4)

theorem d_mul (hx : Live 2 x) (hy : Live 2 y) :
    d i (x * y) = d i x * y + x * d i y := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  apply ((hf.mul hg).d i).eq (((hf.d i).mul (hg.mono (by decide))).add
    ((hf.mono (by decide : 1 ≤ 2)).mul (hg.d i)))
  intro c
  filter_upwards [hf.allows.diff c, hg.allows.diff c] with _ a b
  exact pd_mul a b

theorem d_comm (hx : Live 3 x) : d i (d j x) = d j (d i x) := by
  obtain ⟨f,hf⟩ := hx
  apply ((hf.d j).d i).eq ((hf.d i).d j)
  intro c
  filter_upwards [(hf.allows c).cd] with _ a
  exact pd_comm (a.of_le (by norm_num)) i j

@[simp] theorem d_castK (a : K) : d i (castK a) = 0 := by
  obtain ⟨a', ha⟩ := exists_reads a
  exact ((Realizes.const ha (n := 2)).d i).eq (Realizes.zero (n := 0))
    (fun _ => .of_forall (pd_const _))

@[simp] theorem d_castR (a : ℝ) : d i (castR a) = 0 := d_castK i _

@[simp] theorem d_one : d i 1 = 0 := d_castK i _
@[simp] theorem d_two : d i 2 = 0 := d_castK i _
@[simp] theorem d_half : d i (2⁻¹) = 0 := d_castK i (2⁻¹)

theorem two_cancel (h : 2 * x = 2 * y) : x = y := by
  funext c
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (congrFun h c)

theorem two_half : (2 : R) * 2⁻¹ = 1 := by
  funext c
  change (2 : K) * 2⁻¹ = 1
  ring

theorem d_sq (hx : Live 2 x) : d i (x^2) = 2 * x * d i x := by
  rw [sq, d_mul _ hx hx]
  ring

theorem live_cancel {s : R} (hs : Live 2 s) (hs' : d i s = 1) (hz : Live 2 x)
    (h : s * x = 0) : x = 0 := by
  have h' := d_mul i hs hz
  rw [h, map_zero, hs', one_mul] at h'
  suffices x^2 = 0 by
    funext c
    exact sq_eq_zero_iff.mp (congrFun this c)
  linear_combination -x * h' - d i x * h

end Basics

/-! ### Tractor algebra over real algebras -/

section Pair
variable {S : Type*} [CommRing S] [Algebra ℝ S]

abbrev Tr (S : Type*) := Fin 6 → S

def τ : Matrix (Fin 6) (Fin 6) S := Cartan.tau.map (algebraMap ℝ S)
def ip (v w : Tr S) : S := v ⬝ᵥ τ *ᵥ w
def χ : Tr S := (algebraMap ℝ S) ∘ Cartan.X

variable (u v w : Tr S) (a : S) {ι : Type*}

theorem transpose_τ : (τ (S := S))ᵀ = τ := by
  rw [τ, ← Matrix.transpose_map, Cartan.transpose_tau]

theorem τ_τ : τ (S := S) * τ = 1 := by
  rw [τ, ← Matrix.map_mul, Cartan.tau_mul_tau, Matrix.map_one] <;> simp

theorem ip_comm : ip v w = ip w v := by
  unfold ip
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← transpose_τ, Matrix.vecMul_transpose,
    transpose_τ]

theorem ip_τ : ip v (τ *ᵥ w) = v ⬝ᵥ w := by
  rw [ip, Matrix.mulVec_mulVec, τ_τ, Matrix.one_mulVec]

@[simp] theorem ip_add_left : ip (u + v) w = ip u w + ip v w := add_dotProduct ..
@[simp] theorem ip_sub_left : ip (u - v) w = ip u w - ip v w := sub_dotProduct ..
@[simp] theorem ip_zero_left : ip 0 v = 0 := zero_dotProduct ..
@[simp] theorem ip_neg_left : ip (-v) w = -ip v w := neg_dotProduct ..
@[simp] theorem ip_smul_left : ip (a • v) w = a * ip v w := smul_dotProduct ..

@[simp] theorem ip_sum_left (s : Finset ι) (x : ι → Tr S) :
    ip (∑ i ∈ s, x i) v = ∑ i ∈ s, ip (x i) v :=
  sum_dotProduct ..

@[simp] theorem ip_add_right : ip u (v + w) = ip u v + ip u w := by
  simp only [ip_comm u, ip_add_left]

@[simp] theorem ip_sub_right : ip u (v - w) = ip u v - ip u w := by
  simp only [ip_comm u, ip_sub_left]

@[simp] theorem ip_zero_right : ip v 0 = 0 := by rw [ip_comm, ip_zero_left]

@[simp] theorem ip_neg_right : ip v (-w) = -ip v w := by
  simp only [ip_comm v, ip_neg_left]

@[simp] theorem ip_smul_right : ip v (a • w) = a * ip v w := by
  simp only [ip_comm v, ip_smul_left]

@[simp] theorem ip_sum_right (s : Finset ι) (x : ι → Tr S) :
    ip v (∑ i ∈ s, x i) = ∑ i ∈ s, ip v (x i) := by
  simp only [ip_comm v, ip_sum_left]

theorem χ_eq : χ (S := S) = Pi.single 1 1 := by
  ext i
  simp only [χ, Function.comp_apply, Cartan.X, Pi.single_apply]
  split <;> simp

theorem ip_χ : ip χ v = v 0 := by
  rw [ip, χ_eq, single_dotProduct, one_mul]
  have row : τ (S := S) 1 = Pi.single 0 1 := by
    ext i
    change algebraMap ℝ S (Cartan.Y₀ i) = _
    simp only [Cartan.Y₀, Pi.single_apply]
    split <;> simp
  change τ 1 ⬝ᵥ v = _
  rw [row, single_dotProduct, one_mul]

end Pair

variable [Zoom] [Arena]

abbrev Vec (n : ℕ) := Fin n → R
abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) R

variable {k l : ℕ}

section Specialize

variable (c : Spot)

def snap : Vec k →+ (Fin k → K) where
  toFun v i := v i c
  map_zero' := rfl
  map_add' := by intros; rfl

def snapM (A : Rect k l) : Matrix (Fin k) (Fin l) K := A.map (· c)

@[simp] theorem snap_smul (x : R) (v : Vec k) :
    snap c (x • v) = x c • snap c v := rfl

@[simp] theorem snap_dot (v w : Vec k) :
    (v ⬝ᵥ w) c = snap c v ⬝ᵥ snap c w := by
  rw [dotProduct, Finset.sum_apply]; rfl

@[simp] theorem snap_mv (A : Rect k l) (v : Vec l) :
    snap c (A *ᵥ v) = snapM c A *ᵥ snap c v :=
  funext fun i => snap_dot c (A i) v

@[simp] theorem snap_χ : snap c χ = χ := rfl
@[simp] theorem snapM_τ : snapM c τ = τ := rfl

@[simp] theorem snap_ip (v w : Vec 6) :
    ip v w c = ip (snap c v) (snap c w) := by
  simp only [ip, snap_dot, snap_mv, snapM_τ]

theorem snap_ext {v w : Vec k} (h : ∀ c, snap c v = snap c w) : v = w :=
  funext fun i => funext fun c => congrFun (h c) i

end Specialize

/-! ### Vector lifting -/

abbrev RawV (k : ℕ) := Hy (V 4 → V k)
abbrev RawM (k l : ℕ) := Hy (V 4 → Mat k l)

def inkV (w : RawV k) : Vec k := fun i => ink (fun p => w p i)
def inkM (M : RawM k l) : Rect k l := Matrix.of fun i j => ink (fun p => M p i j)

def RW (n : ℕ) (w : RawV k) (x : Vec k) : Prop := ∀ j, Realizes n (fun p => w p j) (x j)
def RM (n : ℕ) (M : RawM k l) (A : Rect k l) : Prop :=
  ∀ i j, Realizes n (fun p => M p i j) (A i j)

def dv (i : Fin 4) : Vec k →+ Vec k where
  toFun x j := d i (x j)
  map_zero' := funext fun _ => map_zero (d i)
  map_add' x y := funext fun j => map_add (d i) (x j) (y j)

variable {n m : ℕ} {v w : RawV k} {x y : Vec k} {M : RawM k l} {A : Rect k l}

namespace RW

theorem mono (h : RW n v x) (e : m ≤ n) : RW m v x := fun j => (h j).mono e

theorem jet (h : RW n v x) (c : Spot) : JetAt wide n 1 v c.p :=
  .pi (fun j => (h j).allows c)

theorem ink_of (h : ∀ c : Spot, JetAt wide n 1 v c.p) : RW n v (inkV v) :=
  fun j => Allows.ink (fun c => (h c).apply j)

theorem reads (h : RW n v x) (c : Spot) : Reads (snap c x) (v c.p) :=
  fun j => (h j).reads c

theorem of_prior (h : ∀ c : Spot, JetAt wide n 1 v c.p)
    (hr : ∀ c, Reads (snap c x) (v c.p)) : RW n v x :=
  fun j => ⟨fun c => (h c).apply j, fun c => (hr c).apply j⟩

theorem eq (h : RW n v x) (g : RW m w y)
    (e : ∀ c : Spot, Ev (v c.p = w c.p)) : x = y :=
  snap_ext fun c => (h.reads c).eq (g.reads c) (e c)

theorem zero : RW n (fun _ => 0) (0 : Vec k) := fun _ => Realizes.zero

theorem add (h : RW n v x) (g : RW n w y) : RW n (fun p => v p + w p) (x + y) :=
  fun j => (h j).add (g j)

theorem sub (h : RW n v x) (g : RW n w y) : RW n (fun p => v p - w p) (x - y) :=
  fun j => (h j).sub (g j)

theorem neg (h : RW n v x) : RW n (fun p => -v p) (-x) := fun j => (h j).neg

theorem smul {f : Raw} {a : R} (e : Realizes n f a) (h : RW n v x) :
    RW n (fun p => f p • v p) (a • x) :=
  fun j => e.mul (h j)

protected theorem χ : RW n (fun _ => Cartan.X) χ :=
  fun _ => Realizes.real _

theorem sum {ι : Type*} {s : Finset ι} {v : ι → RawV k} {x : ι → Vec k}
    (h : ∀ j, RW n (v j) (x j)) :
    RW n (fun p => ∑ j ∈ s, v j p) (∑ j ∈ s, x j) := by
  intro i
  simp only [Finset.sum_apply]
  exact Realizes.sum fun j => h j i

theorem dot (h : RW n v x) (g : RW n w y) :
    Realizes n (fun p => v p ⬝ᵥ w p) (x ⬝ᵥ y) :=
  Realizes.sum fun j => (h j).mul (g j)

protected theorem dv (h : RW (n+1) v x) (i : Fin 4) (hn : 1 ≤ n := by omega) :
    RW n (pd i v) (dv i x) := by
  refine of_prior (fun c => (h.jet c).pd i) ?_
  intro c j
  refine (((h j).d i hn).reads c).congr ?_
  filter_upwards [(h.jet c).cd] with _ a
  exact pd_apply (a.differentiableAt (by norm_num)) _

end RW

namespace RM

theorem mono (h : RM n M A) (e : m ≤ n) : RM m M A := fun i j => (h i j).mono e

theorem reads (h : RM n M A) (c : Spot) : Reads (snapM c A) (M c.p) :=
  fun i j => (h i j).reads c

protected theorem τ : RM n (fun _ => Cartan.tau) τ :=
  fun _ _ => Realizes.real _

theorem mv {w : RawV l} {y : Vec l} (h : RM n M A) (g : RW n w y) :
    RW n (fun p => M p *ᵥ w p) (A *ᵥ y) :=
  fun i => RW.dot (h i) g

theorem ink_of (h : ∀ c : Spot, JetAt wide n 1 M c.p) : RM n M (inkM M) := by
  change ∀ c : Spot, JetAt wide n 1 (fun p i j => M p i j) c.p at h
  exact fun i j => Allows.ink (fun c => ((h c).apply i).apply j)

end RM

protected theorem RW.ip {v w : RawV 6} {x y : Vec 6} (h : RW n v x) (g : RW n w y) :
    Realizes n (fun p => Cartan.pair (v p) (w p)) (ip x y) :=
  h.dot (RM.τ.mv g)

def LV (n : ℕ) (x : Vec k) : Prop := ∃ v, RW n v x

theorem RW.live (h : RW n v x) : LV n x := ⟨_, h⟩

namespace LV

theorem entry (h : LV n x) (i : Fin k) : Live n (x i) := (h.choose_spec i).live

theorem mono (h : LV n x) (e : m ≤ n) : LV m x := (h.choose_spec.mono e).live

theorem add (h : LV n x) (g : LV n y) : LV n (x + y) :=
  (h.choose_spec.add g.choose_spec).live

theorem sub (h : LV n x) (g : LV n y) : LV n (x - y) :=
  (h.choose_spec.sub g.choose_spec).live

theorem neg (h : LV n x) : LV n (-x) := h.choose_spec.neg.live

theorem zero : LV n (0 : Vec k) := RW.zero.live

theorem smul {a : R} (ha : Live n a) (h : LV n x) : LV n (a • x) :=
  (h.choose_spec.smul ha.choose_spec).live

protected theorem χ : LV n χ := RW.χ.live

theorem sum {ι : Type*} {s : Finset ι} {x : ι → Vec k} (h : ∀ i, LV n (x i)) :
    LV n (∑ i ∈ s, x i) :=
  (RW.sum fun i => (h i).choose_spec).live

protected theorem ip {x y : Vec 6} (h : LV n x) (g : LV n y) : Live n (ip x y) :=
  (h.choose_spec.ip g.choose_spec).live

theorem cancel {s : R} {i : Fin 4} (hs : Live 2 s) (hs' : d i s = 1)
    (h : LV 2 x) (he : s • x = 0) : x = 0 :=
  funext fun j => live_cancel i hs hs' (h.entry j) (congrFun he j)

end LV

@[simp] theorem dv_χ (i : Fin 4) : dv i χ = 0 :=
  funext fun _ => d_castR i _

theorem dv_smul (i : Fin 4) {a : R} (ha : Live 2 a) (hx : LV 2 x) :
    dv i (a • x) = d i a • x + a • dv i x :=
  funext fun j => d_mul i ha (hx.entry j)

/-! ### Connection -/

omit [Zoom] [Arena] in
theorem jet_matrix_mul {b : Budget} {M N : RawM k k} {p : OpenPoint}
    (h : JetAt b n 1 M p) (e : JetAt b n 1 N p) :
    JetAt b n 1 (fun c => M c * N c) p := by
  change JetAt b n 1 (fun c i j => M c i j) p at h
  change JetAt b n 1 (fun c i j => N c i j) p at e
  change JetAt b n 1 (fun c i j => ∑ r, M c i r * N c r j) p
  refine .pi fun i => .pi fun j => ?_
  refine JetAt.sum (f := fun r c => M c i r * N c r j) fun r _ => ?_
  simpa only [mul_one] using ((h.apply i).apply r).mul ((e.apply r).apply j) (.const _)

omit [Zoom] [Arena] in
theorem jet_F {b : Budget} {A : Hy Cartan.Conn} {p : OpenPoint}
    (h : JetAt b (n+1) 1 A p) (i j : Fin 4) :
    JetAt b n 1 (fun c => Cartan.F A c i j) p :=
  let h' := h.of_le (.of_forall (Nat.le_succ n))
  ((((h.pd i).apply j).sub ((h.pd j).apply i)).add
    (jet_matrix_mul (h'.apply i) (h'.apply j))).sub (jet_matrix_mul (h'.apply j) (h'.apply i))

/-- For modeling covariant differentiation. -/
class Link where
  conn : Hy Cartan.Conn
  jet (c : Spot) : JetAt wide 10 1 conn c.p
  skew (i : Fin 4) (c : Spot) : Ev (Cartan.skew (conn c.p i))

section Connection
variable [Link]

def Aform (i : Fin 4) := inkM (fun c => Link.conn c i)
def Ωform (i j : Fin 4) := inkM (fun c => Cartan.F Link.conn c i j)

def D (i : Fin 4) : Vec 6 →+ Vec 6 where
  toFun x := dv i x + Aform i *ᵥ x
  map_zero' := by rw [map_zero, Matrix.mulVec_zero, add_zero]
  map_add' := by
    intro x y
    rw [map_add, Matrix.mulVec_add, add_add_add_comm]

variable {x y : Vec 6} {v w : RawV 6}

theorem form_RM (i : Fin 4) : RM 10 (fun c => Link.conn c i) (Aform i) :=
  RM.ink_of fun c => (Link.jet c).apply i

theorem curvature_RM (i j : Fin 4) :
    RM 9 (fun c => Cartan.F Link.conn c i j) (Ωform i j) :=
  RM.ink_of fun c => jet_F (Link.jet c) i j

theorem D_def (i : Fin 4) (x : Vec 6) : D i x = dv i x + Aform i *ᵥ x := rfl

protected theorem RW.D (h : RW (n+1) v x)
    (i : Fin 4) (lo : 1 ≤ n := by omega) (hi : n ≤ 10 := by omega) :
    RW n (fun c => Cartan.D Link.conn v c i) (D i x) :=
  (h.dv i lo).add (((form_RM i).mono hi).mv (h.mono (Nat.le_succ _)))

protected theorem LV.D (h : LV (n+1) x)
    (i : Fin 4) (lo : 1 ≤ n := by omega) (hi : n ≤ 10 := by omega) :
    LV n (D i x) := (h.choose_spec.D i lo hi).live

theorem LV.curvature (h : LV n x) (i j : Fin 4) (hi : n ≤ 9 := by omega) :
    LV n (Ωform i j *ᵥ x) :=
  (((curvature_RM i j).mono hi).mv h.choose_spec).live

theorem D_smul (i : Fin 4) {a : R} (ha : Live 2 a) (hx : LV 2 x) :
    D i (a • x) = d i a • x + a • D i x := by
  rw [D_def, D_def, dv_smul _ ha hx, Matrix.mulVec_smul, add_assoc, ← smul_add]

theorem D_comm (i j : Fin 4) (hx : LV 3 x) :
    D i (D j x) - D j (D i x) = Ωform i j *ᵥ x := by
  obtain ⟨v,h⟩ := hx
  refine (((h.D j).D i).sub ((h.D i).D j)).eq
    (((curvature_RM i j).mono (by decide)).mv h) ?_
  intro c
  filter_upwards [(Link.jet c).cd, (h.jet c).cd] with _ ha hv
  exact Cartan.D_comm (ha.differentiableAt (by norm_num)) (hv.of_le (by norm_num)) i j

theorem d_ip (i : Fin 4) (hx : LV 2 x) (hy : LV 2 y) :
    d i (ip x y) = ip (D i x) y + ip x (D i y) := by
  obtain ⟨v,h⟩ := hx
  obtain ⟨w,g⟩ := hy
  refine ((h.ip g).d i).eq (((h.D i).ip (g.mono (by decide))).add
    ((h.mono (by decide : 1 ≤ 2)).ip (g.D i))) ?_
  intro c
  filter_upwards [Link.skew i c, (h.jet c).cd, (g.jet c).cd] with _ ha hv hw
  exact Cartan.pd_pair_D ha (hv.differentiableAt (by norm_num))
    (hw.differentiableAt (by norm_num))

end Connection

end Exit.Fiberwise
end

section
namespace ZoomCalc

open Ultra Exit.Fiberwise

variable [Zoom] {k : ℕ}

theorem Reads.fiber_dot {x y : Fin k → K} {u v : Hy (V k)}
    (h : Reads x u) (e : Reads y v) :
    Reads (x ⬝ᵥ y) (u ⬝ᵥ v) := by
  exact Reads.sum (fun i _ => (h.apply i).mul (e.apply i))

theorem Reads.fiber_χ : Reads (χ (S := K)) Cartan.X := fun _ => .real _

theorem Reads.fiber_τ : Reads (τ (S := K)) Cartan.tau := fun _ _ => .real _

theorem Reads.fiber_ip {x y : Fin 6 → K} {u v : Hy (V 6)}
    (h : Reads x u) (e : Reads y v) :
    Reads (ip x y) (Cartan.pair u v) :=
  h.fiber_dot (Reads.fiber_τ.mulVec e)

end ZoomCalc
end

section
namespace Exit.Fiberwise

open scoped Matrix
sb_fix_matrix

/-! ### Frame separation

Pure algebra. Two null pairs and a redundant screen (nearly
a normalized frame). The second pair's would-be transverse vector
N need not have its correct norm or pairing with L yet.
-/

variable {S : Type*} [CommRing S] [Algebra ℝ S]

theorem ip_dual_ext (a b : Fin 6 → Tr S) (hd : ∀ i j, ip (a i) (b j) = if i = j then 1 else 0)
    {v w : Tr S} (h : ∀ i, ip v (a i) = ip w (a i)) : v = w := by
  let A := Matrix.of a
  let B := (Matrix.of b)ᵀ
  have hr : A * τ * B = 1 := by
    ext i j
    change ((a i) ᵥ* τ) ⬝ᵥ b j = _
    rw [← Matrix.dotProduct_mulVec, ← ip, hd, Matrix.one_apply]
  have hl : B * (A * τ) = 1 := mul_eq_one_comm.mp hr
  have hw : A *ᵥ (τ *ᵥ v) = A *ᵥ (τ *ᵥ w) := by
    funext i
    change ip (a i) v = ip (a i) w
    rw [ip_comm, h, ip_comm]
  simpa only [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec] using congrArg B.mulVec hw

structure Separates (θ : Fin 3 → S) (I V L N : Tr S) (e : Fin 3 → Tr S) : Prop where
  ii : ip I I = 0
  iv : ip I V = 0
  il : ip I L = 1
  iN : ip I N = 0
  vv : ip V V = 0
  vl : ip V L = 0
  vn : ip V N = 1
  ll : ip L L = 0
  ei (i) : ip (e i) I = 0
  ev (i) : ip (e i) V = 0
  el (i) : ip (e i) L = 0
  en (i) : ip (e i) N = 0
  ee (i j) : ip (e i) (e j) = (if i = j then 1 else 0) - θ i * θ j

variable {θ : Fin 3 → S} {I V L N : Tr S} {e : Fin 3 → Tr S}

theorem Separates.sep (h : Separates θ I V L N e) {x y : Tr S}
    (hi : ip x I = ip y I) (hv : ip x V = ip y V)
    (hl : ip x L = ip y L) (hn : ip x N = ip y N)
    (he : ∀ i, ip x (e i) = ip y (e i)) : x = y := by
  let n := N - ip L N • I
  let a : Fin 6 → Tr S :=
    Fin.cons I (Fin.cons V (Fin.cons L (fun i => θ i • n + e i)))
  let b : Fin 6 → Tr S :=
    Fin.cons L (Fin.cons (n - ip n n • V) (Fin.cons I (fun i => θ i • V + e i)))
  refine ip_dual_ext a b ?_ ?_
  case refine_2 =>
    refine Fin.cases hi (Fin.cases hv (Fin.cases hl ?_))
    intro i
    simp only [a, Fin.cons_succ, n, ip_add_right, ip_smul_right, ip_sub_right, hn, hi, he]
  have nI : ip I n = 0 := by simp [n, h.iN, h.ii]
  have nV : ip V n = 1 := by simp [n, h.vn, ip_comm V I, h.iv]
  have nL : ip L n = 0 := by simp [n, ip_comm L I, h.il]
  have ne (i) : ip (e i) n = 0 := by simp [n, h.en, h.ei]
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => ?_))) <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)))
  all_goals
    simp only [a, b, Fin.cons_zero, Fin.cons_succ, Fin.succ_inj, Fin.succ_ne_zero,
      (fun {_} i => (Fin.succ_ne_zero i).symm)]
    simp [h.ii, h.iv, h.il, nI, h.vv, h.vl, nV, h.ll, nL,
      ip_comm V I, ip_comm L I, ip_comm L V, ip_comm n V, ip_comm n I, ip_comm n L,
      (fun i => ip_comm I (e i)), (fun i => ip_comm V (e i)),
      (fun i => ip_comm L (e i)), (fun i => ip_comm n (e i)), h.ei, h.ev, h.el, ne, h.ee]
  all_goals ring

open ZoomCalc

theorem Separates.specialize [Zoom] [Arena]
    {θ : Fin 3 → R} {I V L N : Vec 6} {e : Fin 3 → Vec 6}
    (h : Separates θ I V L N e) (c : Spot) :
    Separates (fun i => θ i c) (snap c I) (snap c V) (snap c L) (snap c N)
      (fun i => snap c (e i)) where
  ii := by rw [← snap_ip, h.ii]; rfl
  iv := by rw [← snap_ip, h.iv]; rfl
  il := by rw [← snap_ip, h.il]; rfl
  iN := by rw [← snap_ip, h.iN]; rfl
  vv := by rw [← snap_ip, h.vv]; rfl
  vl := by rw [← snap_ip, h.vl]; rfl
  vn := by rw [← snap_ip, h.vn]; rfl
  ll := by rw [← snap_ip, h.ll]; rfl
  ei i := by rw [← snap_ip, h.ei]; rfl
  ev i := by rw [← snap_ip, h.ev]; rfl
  el i := by rw [← snap_ip, h.el]; rfl
  en i := by rw [← snap_ip, h.en]; rfl
  ee i j := by rw [← snap_ip, h.ee]; split <;> rfl

end Exit.Fiberwise
end

namespace Exit.Fiberwise

/-- For recursively proving `Live` and `LV` in fiberwise calculations. -/
scoped register_simp_attr fiber_live

end Exit.Fiberwise

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
