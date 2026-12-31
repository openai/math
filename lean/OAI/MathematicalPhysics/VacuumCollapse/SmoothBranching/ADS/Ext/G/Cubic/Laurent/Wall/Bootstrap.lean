module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.Gear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Bootstrapping ingredients for the cubic wall argument

Inputs to a Laurent-order bootstrap for the Yang--Mills waves.

* Analytic Cauchy uniqueness for a constant-coefficient operator, and
  split uniqueness using independence of exponential polynomials
  (`Cauchy.split`).
* The algebra of a singular boost (`Pole`).
* The limit wave operator as a Cauchy problem (`problem`).
* Simultaneous boost and dilation of the background. The parameters
  and nominal jet extend regularly across the singularity. At boost
  parameter zero they indeed give the degenerate input
  which upon linearizing produces that limit operator
  (`Site.bounds`, `Site.degenerate`).

Only background data here; the more delicate discussion of individual
packet fields follows in other files.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open ZoomCalc
open scoped Matrix FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped FastAdd

variable [Zoom]

/-! ## Cauchy uniqueness on a plane -/

open Letter
open Set hiding pair_comm

section

variable {E : Type} [AddCommGroup E] [Module K E]

local notation "e" i:arg => (Pi.single i 1 : KV 4)

/-- Constant-coefficient operator with invertible normal symbol. -/
structure Cauchy (E : Type) [AddCommGroup E] [Module K E] where
  L : Bundle E →ₗ[K] E
  ν : KV 4 →ₗ[K] K
  n : KV 4
  unit : ν n = 1
  symbol (w : E) : L (0, 0, fun i j => (ν (e i) * ν (e j)) • w) = 0 → w = 0

namespace Cauchy

variable [Prices E] [Arcs E] [Cart E] [ArcTheory]

variable {c : Cauchy E} {f : KV 4 → E} {S : Set (KV 4)} {x : KV 4}

theorem rough (hf : HolAt f x) (v : KV 4) :
    HasDifZ (fun y => bundle y f) x v (bundle x (fun y => difZ f y v)) := by
  unfold bundle
  refine (hf.hasDifZ v).pair (.pair ?_ ?_)
  · refine hasDifZ_pi_iff.mpr fun i => ?_
    rw [hf.difZ_comm (e i) v]
    exact (hf.holAt_difZ_const _).hasDifZ v
  · refine hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun j => ?_
    let g y := difZ f y (e j)
    have hg : HolAt g x := hf.holAt_difZ_const _
    have he : (fun y => difZ (fun z => difZ f z v) y (e j)) =ᶠ[nhdsZ x]
        fun y => difZ g y v :=
      hf.eventually.mono fun _ h => h.difZ_comm _ _
    rw [difZ_congr he, hg.difZ_comm]
    exact (hg.holAt_difZ_const _).hasDifZ _

private theorem normal (hf : HolAt f x)
    (hv : ∀ x ∈ S, c.ν x = 0 → f x = 0)
    (hx : NearZ x S) (hx₀ : c.ν x = 0) (v : KV 4) :
    difZ f x v = c.ν v • difZ f x c.n := by
  rw [← sub_eq_zero, ← hf.difZ_dir_smul, ← hf.difZ_dir_sub, ← difZ_line]
  refine Eq.trans ?_ (difZ_const 0 (0:K) 1)
  apply difZ_congr
  filter_upwards [(limZ_line x (v - c.ν v • c.n)).tendsto (mem_nhdsZ.mpr hx)]
  exact fun t ht => hv _ ht (by simp [hx₀, c.unit])

structure Null (c : Cauchy E) (S : Set (KV 4)) (f : KV 4 → E) : Prop where
  hol : Hol f S
  eqn : ∀ x ∈ S, c.L (bundle x f) = 0
  value : ∀ x ∈ S, c.ν x = 0 → f x = 0
  dif : ∀ x ∈ S, c.ν x = 0 → difZ f x c.n = 0

theorem Null.step (h : c.Null S f) (w : WideZ S) (v : KV 4) :
    c.Null S (fun y => difZ f y v) := by
  have van (v) : ∀ x ∈ S, c.ν x = 0 → difZ f x v = 0 := by
    intro x hx hx₀
    have H := w.near hx
    rw [normal (h.hol.atZ H) h.value H hx₀, h.dif x hx hx₀, smul_zero]
  refine ⟨h.hol.hol_difZ_const w _, ?_, van v, ?_⟩
  · intro x hx
    have H := w.near hx
    have he : (fun y => c.L (bundle y f)) =ᶠ[nhdsZ x] fun _ => 0 :=
      Filter.eventually_of_mem (mem_nhdsZ.mpr H) fun y hy => h.eqn y hy
    rw [← ((rough (h.hol.atZ H) v).linear c.L).difZ, difZ_congr he, difZ_const]
  · intro x hx hx₀
    have H := w.near hx
    have hf := h.hol.atZ H
    let z := difZ (fun y => difZ f y c.n) x c.n
    have N v := normal (hf.holAt_difZ_const v) (van v) H hx₀
    have b : bundle x f = (0, 0, fun i j => (c.ν (e i) * c.ν (e j)) • z) := by
      refine Prod.ext (h.value _ hx hx₀)
        (Prod.ext (funext fun _ => van _ _ hx hx₀) (funext fun i => funext fun j => ?_))
      simp only [bundle]
      rw [N, hf.difZ_comm, N c.n (e j), mul_smul]
    have Z : z = 0 := c.symbol z (b ▸ h.eqn x hx)
    unfold z at Z
    rw [hf.difZ_comm, N, Z, smul_zero]

theorem Null.zero {r} (h : c.Null (disc r 0) f) : EqOn f 0 (disc r 0) := by
  change EqOn f (fun _ => 0) _
  refine h.hol.eqOn_disc_of_iterZ (.const _) ?_
  intro k
  induction k generalizing f with
  | zero =>
    intro v
    simpa using h.value 0 (NearZ.disc r 0).mem (map_zero _)
  | succ k ih =>
    intro v
    rw [iterZ_succ', iterZ_succ']
    simp_rw [difZ_const]
    exact ih (h.step (.disc ..) _) _

end Cauchy

/-! ## Independence in the normal direction

After zoom, the hard waves in different legs have different normal
frequencies, hence remain separable. We use independence of generalized
eigenspaces of normal differentiation, represented here by shift on the
sequence of normal derivatives. -/

def shift [Module KC E] : Module.End KC (ℕ → E) where
  toFun a i := a (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Prices E]

def series (n x : KV 4) (f : KV 4 → E) (j : ℕ) : E :=
  iterZ j f x fun _ => n

-- Structure to cut off expensive unfolding in defeq.

structure Spectral {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) (μ : R) (v : M) : Prop where
  mem : v ∈ A.maxGenEigenspace μ

/-- Belonging to the generalized eigenspace of the normal derivative. -/
def Tone [Module KC E] (S : Set (KV 4)) (n : KV 4) (μ : KC) (f : KV 4 → E) : Prop :=
  ∀ x ∈ S, Spectral shift μ (series n x f)

variable [Arcs E] [Cart E] [ArcTheory] {f g : KV 4 → E} {S : Set (KV 4)}
  {n : KV 4} {μ : KC}

omit [ArcTheory] in
private theorem series_zero (hn : WideZ S) (hf : EqOn f 0 S) {x} (hx : x ∈ S) :
    series n x f = 0 := by
  have h := iterZ_congr (f := f) (x := x) (g := fun _ => 0)
    (Filter.eventually_of_mem (mem_nhdsZ.mpr (hn.near hx)) fun _ hy => hf hy)
  funext j
  rw [series, h]
  induction j with
  | zero => rw [iterZ_zero]; rfl
  | succ j ih => rw [iterZ_succ']; simp_rw [difZ_const]; exact ih

variable [Module KC E]

theorem Tone.sub (hn : WideZ S) (hf : Hol f S) (hg : Hol g S)
    (t : Tone S n μ f) (u : Tone S n μ g) :
    Tone S n μ (f - g) := by
  intro x hx
  have : series n x (f - g) = series n x f - series n x g :=
    funext fun _ => (hf.atZ (hn.near hx)).iterZ_sub (hg.atZ (hn.near hx)) _ _
  rw [this]
  exact ⟨Submodule.sub_mem _ (t x hx).mem (u x hx).mem⟩

omit [ArcTheory] in
theorem Tone.congr (hn : WideZ S) (t : Tone S n μ f) (h : EqOn f g S) : Tone S n μ g := by
  intro x hx
  have he : f =ᶠ[nhdsZ x] g :=
    Filter.eventually_of_mem (mem_nhdsZ.mpr (hn.near hx)) fun _ hy => h hy
  have : series n x f = series n x g := funext fun _ => iterZ_congr he _ _
  rw [← this]
  exact t x hx

omit [ArcTheory] in
theorem Tone.zero (hn : WideZ S) (hf : EqOn f 0 S) : Tone S n μ f := by
  intro x hx
  rw [series_zero hn hf hx]
  exact ⟨zero_mem _⟩

theorem Tone.exponential [IsScalarTower K KC E] [SMulCommClass K KC E]
    (hn : WideZ S) {w : KV 4 → KC} (hw : Hol w S)
    (freq : ∀ x ∈ S, difZ w x n = μ * w x)
    (hf : Hol f S) (N : ℕ) (nil : ∀ x ∈ S, iterZ N f x (fun _ => n) = 0) :
    Tone S n μ (fun y => w y • f y) := by
  intro x hx
  constructor
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨N, ?_⟩
  let A : Module.End KC (ℕ → E) := shift - μ • (1 : Module.End KC (ℕ → E))
  change (A^N) _ = 0
  induction N generalizing f with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    apply series_zero hn _ hx
    simp only [iterZ_zero] at nil
    exact fun y hy => by rw [nil _ hy, smul_zero]; rfl
  | succ N ih =>
    let F y := w y • f y
    let F' y := w y • difZ f y n
    have e' : A (series n x F) = series n x F' := by
      let L : E →ₗ[K] E := μ • LinearMap.id
      have he : (fun y => difZ F y n - L (F y)) =ᶠ[nhdsZ x] F' := by
        refine Filter.eventually_of_mem (mem_nhdsZ.mpr (hn.near hx)) fun y hy => ?_
        have h := hn.near hy
        change difZ _ y n - μ • (w y • f y) = _
        unfold F F'
        rw [(hw.atZ h).difZ_smul' (hf.atZ h), freq y hy, mul_smul,
          add_comm, add_sub_cancel_right]
      funext j
      change series n x F (j+1) - L (series n x F j) = series n x F' j
      have hF : HolAt F x := (hw.atZ (hn.near hx)).smul' (hf.atZ (hn.near hx))
      unfold series
      rw [← iterZ_congr he, iterZ_succ',
        (hF.holAt_difZ_const n).iterZ_sub (hF.linear L), hF.iterZ_linear]
    change (A^(N+1)) (series n x F) = _
    rw [pow_succ, Module.End.mul_apply, e']
    exact ih (hf.hol_difZ_const hn _) fun y hy => by simpa only [iterZ_succ'] using nil y hy

variable {ι : Type} [Fintype ι] {F : ι → KV 4 → E}

omit [Zoom] [ArcTheory] in
private theorem joint {R M : Type} [Field R] [AddCommGroup M] [Module R M]
    (A : Module.End R M) {alive : Set ι} {freq : ι → R} {v : ι → M}
    (gap : InjOn freq alive) (dead : ∀ i ∉ alive, v i = 0)
    (tone : ∀ i, Spectral A (freq i) (v i))
    (tot : ∑ i, v i = 0) (i) :
    v i = 0 := by
  classical
  by_cases hi : i ∈ alive
  swap; · exact dead i hi
  apply Submodule.disjoint_def.mp (A.independent_maxGenEigenspace (freq i)) _ (tone i).mem
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at tot
  rw [eq_neg_of_add_eq_zero_left tot]
  apply Submodule.neg_mem
  refine Submodule.sum_mem _ (fun j hj => ?_)
  by_cases h : j ∈ alive
  · have g : freq j ≠ freq i := fun eq => (Finset.mem_erase.mp hj).1 (gap h hi eq)
    exact Submodule.mem_iSup_of_mem (freq j) (Submodule.mem_iSup_of_mem g (tone j).mem)
  · rw [dead j h]
    exact zero_mem _

theorem Tone.independent {alive : Set ι} {freq : ι → KC}
    (hn : WideZ S) (hf : ∀ i, Hol (F i) S)
    (gap : InjOn freq alive)
    (dead : ∀ i ∉ alive, EqOn (F i) 0 S)
    (tone : ∀ i, Tone S n (freq i) (F i))
    (sum : EqOn (fun x => ∑ i, F i x) 0 S) (i : ι) :
    EqOn (F i) 0 S := by
  intro x hx
  let v j := series n x (F j)
  have tot : ∑ j, v j = 0 := by
    rw [← series_zero (n := n) hn sum hx]
    funext k
    rw [Finset.sum_apply]
    exact (HolAt.iterZ_sum (fun j _ => (hf j).atZ (hn.near hx)) _ _).symm
  have z : v i = 0 :=
    joint (v := v) shift gap (fun j h => series_zero hn (dead j h) hx)
      (fun j => tone j x hx) tot i
  simpa [v, series] using congrFun z 0

omit [Module KC E] [Fintype ι] in
theorem bundle_sum {x : KV 4} (hf : ∀ i, HolAt (F i) x) (s : Finset ι) :
    bundle x (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, bundle x (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact bundle_zero x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ← ih]
    exact bundle_add (hf i) (HolAt.sum fun i _ => hf i)

/-- Split uniqueness: the equations hold separately but traces only
vanish after summing over the legs. -/
theorem Cauchy.split {alive : Set ι} {freq : ι → KC}
    (c : Cauchy E) (r : ℝ)
    (hf : ∀ i, Hol (F i) (disc r 0))
    (eqn : ∀ i x, x ∈ disc r 0 → c.L (bundle x (F i)) = 0)
    (gap : InjOn freq alive)
    (dead : ∀ i ∉ alive, EqOn (F i) 0 (disc r 0))
    (tone : ∀ i, Tone (disc r 0) c.n (freq i) (F i))
    (value : ∀ x ∈ disc r 0, c.ν x = 0 → ∑ i, F i x = 0)
    (dif : ∀ x ∈ disc r 0, c.ν x = 0 → ∑ i, difZ (F i) x c.n = 0) (i) :
    EqOn (F i) 0 (disc r 0) := by
  have w := WideZ.disc r (0 : KV 4)
  refine Tone.independent w hf gap dead tone (Null.zero (c := c) ?_) i
  refine ⟨Hol.sum fun i _ => hf i, ?_, value, ?_⟩
  · intro x hx
    rw [bundle_sum (fun i => (hf i).atZ (w.near hx)), map_sum]
    exact Finset.sum_eq_zero fun i _ => eqn i x hx
  · intro x hx hx₀
    rw [HolAt.difZ_sum (fun i _ => (hf i).atZ (w.near hx)), dif _ hx hx₀]
end

/-! ## The singular boost

A pair of null vectors, called here `X` and `H`, with pairing one.
Consider the internal change of frame multiplying `X` by `b`, `H`
by `1/b` and fixing the orthogonal complement. The entries are Laurent
polynomials, and so is the adjoint action. The latter has pole order
at most one when restricted to the Lie algebra.
-/

structure Pole where
  X : KV 5
  H : KV 5
  XX : Drum.pair X X = 0
  XH : Drum.pair X H = 1
  HH : Drum.pair H H = 0
  xp : Price 0 X
  hp : Price 0 H

namespace Pole

open Drum (pair pair_comm form)
open Letter.Gear

/-! ### Elementary algebra -/

theorem pair_add (x y z) : pair (x + y) z = pair x z + pair y z :=
  add_dotProduct ..

theorem pair_sub (x y z) : pair (x - y) z = pair x z - pair y z :=
  sub_dotProduct ..

theorem pair_smul (t : K) (x y) : pair (t • x) y = t * pair x y :=
  smul_dotProduct ..

theorem pair_smul' (t : K) (x y) : pair x (t • y) = t * pair x y := by
  rw [pair_comm, pair_smul, pair_comm]

def rank (x y : KV 5) : Sq 5 K := Matrix.vecMulVec x y * form

theorem rank_mulVec (x y z) : rank x y *ᵥ z = pair z y • x := by
  rw [pair_comm, pair, rank, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec]
  funext i
  exact mul_comm ..

theorem wedge_mul (x y z) :
    Drum.wedge x y *ᵥ z = pair z y • x - pair z x • y := by
  rw [Drum.wedge, sub_mul, Matrix.sub_mulVec]
  rw [← rank_mulVec, ← rank_mulVec]; rfl

theorem skew_zero (m : Sq 5 K) (h : Drum.sk m = m) (x) :
    pair (m *ᵥ x) x = 0 := by
  have hm : mᵀ * form = -(form * m) := by
    have e := congrArg (form * ·) ((Drum.sk_eq_self_iff m).mp h)
    simpa only [← mul_assoc, Drum.form_mul_form, one_mul, mul_neg] using e
  have : pair (m *ᵥ x) x = - pair (m *ᵥ x) x := by
    calc pair (m *ᵥ x) x = x ⬝ᵥ (mᵀ * form) *ᵥ x := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x mᵀ,
            Matrix.vecMul_transpose]; rfl
      _ = -pair x (m *ᵥ x) := by
          rw [hm, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec]; rfl
      _ = _ := by rw [pair_comm]
  linarith only [this]

variable (p : Pole)

def P := rank p.X p.H
def Q := rank p.H p.X
def core (b : K) := (1 - p.P - p.Q) + b • p.P
def dual (b : K) := (1 - p.P - p.Q) + b • p.Q
def mat (b : K) := p.core b + b⁻¹ • p.Q
def move (b : K) : Move where
  b := b
  s := Matrix.toLin' (p.mat b)
  ad := {
    toFun x := p.mat b * x * p.mat b⁻¹
    map_add' _ _ := by rw [mul_add, add_mul]
    map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  }

theorem move_s (b v) : (p.move b).s v = p.mat b *ᵥ v := rfl

theorem HX : pair p.H p.X = 1 := by rw [pair_comm, p.XH]

theorem dual_mat (b) : p.mat b⁻¹ = p.dual b + b⁻¹ • p.P := by
  rw [mat, core, dual, inv_inv, add_right_comm]

theorem act (b v) :
    p.mat b *ᵥ v = v + ((b-1)*pair v p.H) • p.X + ((b⁻¹-1)*pair v p.X) • p.H := by
  simp only [mat, core, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, P, Q, rank_mulVec, mul_smul, sub_smul, one_smul]
  abel

theorem act_X (b) : p.mat b *ᵥ p.X = b • p.X := by
  simp only [act, p.XX, p.XH, mul_one, mul_zero, zero_smul, add_zero,
    sub_smul, one_smul, add_sub_cancel]

theorem act_H (b) : p.mat b *ᵥ p.H = b⁻¹ • p.H := by
  simp only [act, p.HX, p.HH, mul_one, mul_zero, zero_smul, add_zero,
    sub_smul, one_smul, add_sub_cancel]

theorem adjoint (b v w) : pair (p.mat b *ᵥ v) w = pair v (p.mat b⁻¹ *ᵥ w) := by
  rw [pair_comm v]
  simp only [act, pair_add, pair_smul, inv_inv]
  rw [pair_comm p.X, pair_comm p.H, pair_comm p.X, pair_comm p.H, pair_comm v w]
  ring

variable {b : K}

theorem inverse (hb : b ≠ 0) (v) : p.mat b⁻¹ *ᵥ p.mat b *ᵥ v = v := by
  rw [p.act b, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, p.act_X, p.act_H, act, inv_inv, smul_smul, smul_smul]
  have f t : (b-1)*t*b⁻¹ = -((b⁻¹-1)*t) := by field_simp; ring
  have g t : (b⁻¹-1)*t*b = -((b-1)*t) := by field_simp; ring
  rw [f, g, neg_smul, neg_smul]
  abel

theorem surj (hb : b ≠ 0) : Function.Surjective (p.move b).s :=
  fun v => ⟨_, by simpa only [move_s, inv_inv] using p.inverse (inv_ne_zero hb) v⟩

theorem good (hb : b ≠ 0) : (p.move b).Good := by
  have eval (x y) : (p.move b).ad x *ᵥ (p.move b).s y = (p.move b).s (x *ᵥ y) := by
    rw [move_s, move_s]
    change (p.mat b * x * p.mat b⁻¹) *ᵥ _ = _
    rw [← Matrix.mulVec_mulVec, p.inverse hb, Matrix.mulVec_mulVec]
  refine ⟨hb, fun x y => ?_, fun x y => ?_, eval⟩
  · rw [move_s, move_s, adjoint, p.inverse hb]
  · apply Matrix.toLin'.injective
    refine LinearMap.ext ?_
    rintro v
    obtain ⟨w, rfl⟩ := p.surj hb v
    simp only [Matrix.toLin'_apply, Drum.comm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, eval]
    rw [map_sub]

theorem wedge (hb : b ≠ 0) (v w) :
    (p.move b).ad (Drum.wedge v w) = Drum.wedge ((p.move b).s v) ((p.move b).s w) := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := p.surj hb x
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, (p.good hb).eval]
  simp only [wedge_mul, map_sub, map_smul, (p.good hb).pair]

theorem obstruction (m : Sq 5 K) (h : Drum.sk m = m) :
    p.Q * m * p.P = 0 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, P, Q, rank_mulVec,
    Matrix.mulVec_smul, skew_zero m h, smul_zero, zero_smul, Matrix.zero_mulVec]

def left (b : K) := b • p.core b + p.Q
def right (b : K) := b • p.dual b + p.P

theorem left_eq (hb : b ≠ 0) : p.left b = b • p.mat b := by
  rw [left, mat, smul_add, smul_inv_smul₀ hb]

theorem right_eq (hb : b ≠ 0) : p.right b = b • p.mat b⁻¹ := by
  rw [right, dual_mat, smul_add, smul_inv_smul₀ hb]

/-- Regular extension of the weight-two action. -/
def two (b : K) (m : Sq 5 K) := p.left b * m * p.right b

/-- Regular extension of the weight-one action on skew matrices. -/
def one (b : K) (m : Sq 5 K) :=
  p.left b * m * p.dual b + p.core b * m * p.P

theorem two_eq (hb : b ≠ 0) (m) : p.two b m = (p.move b).mat 2 m := by
  rw [two, left_eq p hb, right_eq p hb, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq]; rfl

theorem one_eq (hb : b ≠ 0) (m) (h : Drum.sk m = m) :
    p.one b m = (p.move b).mat 1 m := by
  apply smul_right_injective _ hb
  rw [Move.mat_apply, pow_one]
  change b • p.one b m = b • b • _
  rw [smul_smul, ← sq]
  change _ = (p.move b).mat 2 m
  rw [← two_eq p hb, two, right, mul_add, Matrix.mul_smul, one, smul_add]
  congr 1
  rw [left, add_mul, add_mul, obstruction p m h, add_zero, Matrix.smul_mul, Matrix.smul_mul]

theorem price_rank {x y : KV 5} (hx : Price 0 x) (hy : Price 0 y) : Price 0 (rank x y) := by
  have f : Price 0 (Matrix.vecMulVec x y) :=
    fun i j => ((hx i).mul (hy j)).mono (by rarith)
  exact (f.mul price_form).mono (by rarith)

theorem price_P : Price 0 p.P := price_rank p.xp p.hp
theorem price_Q : Price 0 p.Q := price_rank p.hp p.xp

section
variable {A A₀ : Type} [Reps A A₀] {D : Pad A} {t : A → K}
    {f : A → Sq 5 K} {r : ℝ} (h : Fringe D 0 t)
include h

theorem fringe_core : Fringe D 0 (fun a => p.core (t a)) :=
  .add (.const ((Price.one.sub p.price_P).sub p.price_Q))
    ((h.smul (.const p.price_P)).mono (by rarith))

theorem fringe_dual : Fringe D 0 (fun a => p.dual (t a)) :=
  .add (.const ((Price.one.sub p.price_P).sub p.price_Q))
    ((h.smul (.const p.price_Q)).mono (by rarith))

theorem fringe_left : Fringe D 0 (fun a => p.left (t a)) :=
  ((h.smul (p.fringe_core h)).mono (by rarith)).add (.const p.price_Q)

theorem fringe_right : Fringe D 0 (fun a => p.right (t a)) :=
  ((h.smul (p.fringe_dual h)).mono (by rarith)).add (.const p.price_P)

theorem fringe_two (hf : Fringe D r f) :
    Fringe D r (fun a => p.two (t a) (f a)) :=
  (((p.fringe_left h).mul hf).mul (p.fringe_right h)).mono (by rarith)

theorem fringe_one (hf : Fringe D r f) :
    Fringe D r (fun a => p.one (t a) (f a)) :=
  ((((p.fringe_left h).mul hf).mul (p.fringe_dual h)).add
    (((p.fringe_core h).mul hf).mul (.const p.price_P))).mono (by rarith)
end

/-! ### The vector action on curves

To avoid the pole, the vector at `b=0` must be orthogonal to `X`.
For the weight-minus-one action, assume in addition that this vector
equals X itself, and that the derivative is orthogonal as well.
-/

def cast (f : K → KV 5) (b : K) := p.core b *ᵥ f b + p.Q *ᵥ shiftZ f b

def lift (f : K → KV 5) (b : K) := p.X + p.cast (shiftZ f) b

theorem cast_eq (hb : b ≠ 0) {f : K → KV 5} (h : pair (f 0) p.X = 0) :
    p.cast f b = (p.move b).s (f b) := by
  have h₀ : p.Q *ᵥ f 0 = 0 := by rw [Q, rank_mulVec, h, zero_smul]
  rw [cast, move_s, mat, Matrix.add_mulVec, Matrix.smul_mulVec]
  congr 1
  rw [eq_inv_smul_iff₀ hb, ← Matrix.mulVec_smul, smul_shiftZ, Matrix.mulVec_sub, h₀, sub_zero]

theorem lift_eq (hb : b ≠ 0) {f : K → KV 5} (hx : f 0 = p.X)
    (h : pair (shiftZ f 0) p.X = 0) :
    p.lift f b = b⁻¹ • (p.move b).s (f b) := by
  rw [lift, p.cast_eq hb h, eq_inv_smul_iff₀ hb, smul_add, ← map_smul, smul_shiftZ, map_sub,
    hx, p.move_s _ p.X, p.act_X, add_sub_cancel]

def line (f : KV 4 → KV 5) (x ξ : KV 4) (b : K) := f (x + b • ξ)

section
variable {A A₀ : Type} [Reps A A₀] {D : Pad A} {t : A → K}

structure Track (D : Pad A) (g : A → K → KV 5) : Prop where
  fringe : ∀ b ∈ delta, Fringe D 0 (fun a => g a b)
  arc : ∀ a ∈ D.s, Arc (g a)

open Drums (FrameTheory)

theorem track_line [FrameTheory] {x} (hx : x ∈ Around) {f} (hf : Velvet f)
    {ξ : A → KV 4} (h : Fringe D 0 ξ) :
    Track D (fun a => line f x (ξ a)) := by
  have m : MapsTo (x + ·) (disc 0 (0 : KV 4)) (disc 0 x) := by
    intro δ hδ
    simpa [disc] using hδ
  have m' : MapsTo (x + ·) (disc 0 (0 : KV 4)) Around :=
    m.mono_right (FrameTheory.velvet.disc_subset hx)
  have l : Fringe (.whole (disc 0 (0 : KV 4))) 0 (fun δ => f (x + δ)) :=
    .whole (hf.lift.comp ((LiftsOn.const x).add .id) m') (fun _ h => hf.price (m' h))
      ((hf.hol hx).comp ((Hol.const _).add .id) m)
  have d (b) (hb : b ∈ delta) (a) (ha : a ∈ D.s) :
      b • ξ a ∈ disc 0 (0 : KV 4) := by
    simpa [disc] using High.smul_price hb (h.price ha)
  constructor
  · exact fun b hb => l.comp (((Fringe.const (High.price hb)).smul h).map (d b hb))
  · exact fun a ha => (hf.hol hx).arc (.add (.const _) (.smul .id (.const _)))
      (fun b hb => m (d b hb a ha))

variable [ArcTheory] {g : A → K → KV 5}

theorem Track.step (h : Track D g) : Track D (fun a => shiftZ (g a)) :=
  ⟨fun _ hb => Fringe.shift h.fringe h.arc hb, fun a ha => (h.arc a ha).shift⟩

theorem fringe_cast (h : Track D g) (ht : D.Map (.whole delta) t) :
    Fringe D 0 (fun a => p.cast (g a) (t a)) := by
  have i : Fringe (.whole delta) 0 (fun x => x) :=
    .whole .id (fun _ hb => High.price hb) .id
  have e := h.step
  exact (((p.fringe_core (i.comp ht)).mulVec (Fringe.eval_delta h.fringe h.arc ht)).add
    ((Fringe.const p.price_Q).mulVec (Fringe.eval_delta e.fringe e.arc ht))).mono (by rarith)

theorem fringe_lift (h : Track D g) (ht : D.Map (.whole delta) t) :
    Fringe D 0 (fun a => p.lift (g a) (t a)) :=
  .add (.const p.xp) (p.fringe_cast h.step ht)

end

end Pole

/-! ## The pole at a wall point -/

section

open Drum (pair pair_comm X)
open Drums (FrameTheory)

private def pairing : KV 5 →ₗ[K] KV 5 →ₗ[K] K where
  toFun v := {
    toFun := pair v
    map_add' _ _ := by rw [pair_comm, Pole.pair_add]; congr 1 <;> exact pair_comm ..
    map_smul' _ _ := Pole.pair_smul' .. }
  map_add' _ _ := LinearMap.ext fun _ => Pole.pair_add ..
  map_smul' _ _ := LinearMap.ext fun _ => Pole.pair_smul ..

def E₀ : KV 5 := Pi.single 0 1

theorem E₀_pair (v : KV 5) : pair E₀ v = -(v 0) := by
  simp [E₀, pair, Drum.form, Matrix.mulVec_diagonal]

theorem E₀_X (x) : pair E₀ (X x) = -1 := E₀_pair _

theorem E₀_price : Price 0 E₀ := by
  intro i
  by_cases h : i = 0
  · rw [h, E₀, Pi.single_eq_same]; exact .one
  · rw [E₀, Pi.single_eq_of_ne h]; exact .zero

variable {x : KV 4}

theorem wall_omega (hx : z x = 0) : omega x = 0 := by
  rw [omega, ← sub_eq_zero.mp hx, K.cos_pi_div_two]

variable [FrameTheory]

open AxK
theorem pair_X (hx : x ∈ Around) :
    pair (X x) (X x) = -(omega x * omega x) := by
  let v := K.sin (srad x) • sdir x
  have : pair (X x) (X x) = -1 + v ⬝ᵥ v := by
    simp [pair, Drum.form, dotProduct, Fin.sum_univ_succ, Matrix.mulVec_diagonal, X, ktx, v]
  rw [this, smul_dotProduct, dotProduct_smul, Silk.sdir_unit hx, smul_eq_mul, smul_eq_mul,
    mul_one, omega]
  linarith only [K.sin_sq_add_cos_sq (srad x)]

theorem pair_null (hx : z x = 0) : pair (X x) (X x) = 0 := by
  rw [pair_X (Silk.around_of_wall hx), wall_omega hx]; ring

/-- Pair with `X` the null vector `X/2 − e₀`. -/
def pole (hx : z x = 0) : Pole where
  X := X x
  H := (2 : K)⁻¹ • X x - E₀
  XX := pair_null hx
  XH := by rw [pair_comm, Pole.pair_sub, Pole.pair_smul, pair_null hx, E₀_X]; ring
  HH := by
    rw [Pole.pair_sub, Pole.pair_smul, pair_comm (X x), Pole.pair_sub, Pole.pair_smul,
      pair_null hx, E₀_X, pair_comm E₀, Pole.pair_sub, Pole.pair_smul,
      pair_comm (X x), E₀_X, E₀_pair, E₀, Pi.single_eq_same]
    norm_num
  xp := FrameTheory.velvet.X.price (Silk.around_of_wall hx)
  hp := by
    have h2 : Price 0 (2 : K)⁻¹ := by simpa [← one_add_one_eq_two] using Price.real 2⁻¹
    exact ((h2.smul (FrameTheory.velvet.X.price (Silk.around_of_wall hx))).mono
      (by rarith)).sub E₀_price

theorem transverse [ArcTheory] (hx : z x = 0) (v) :
    pair (difZ X x v) (X x) = 0 := by
  have a := Silk.around_of_wall hx
  have q := FrameTheory.velvet
  have hd := ((q.X.hol a).atZ (.disc ..)).hasDifZ v
  have hr := ((q.scale.hol a).atZ (.disc ..)).hasDifZ v
  have f := hd.bilinear hd pairing
  have he := (f.congr (g := fun y => -(omega y * omega y))
    (Filter.eventually_of_mem
      (mem_nhdsZ.mpr (show NearZ x Around from ⟨_, q.disc_subset a⟩))
      fun _ hy => pair_X hy)).difZ.symm.trans ((hr.mul hr).neg).difZ
  change pair _ _ + pair _ _ = _ at he
  rw [pair_comm (X x), wall_omega hx] at he
  linarith only [he]

end

private theorem drift (d : Drum K) :
    Drum.sk d.drift = d.drift := by
  rw [Drum.sk_eq_self_iff]
  ext i j
  rw [Drum.form, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.neg_apply]
  have turn (i j) : d.turn j i = -d.turn i j := by
    change d.spin * rotGen j i = -(d.spin * rotGen i j)
    rw [← mul_neg]
    congr 1
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (neg_zero (G := K)).symm | exact (neg_neg (1 : K)).symm
  let split : ∀ i : Fin 5, i = 0 ∨ i = Fin.succ 0 ∨ ∃ j : Fin 3, i = j.succ.succ :=
    Fin.cases (.inl rfl) (Fin.cases (.inr (.inl rfl)) fun _ => .inr (.inr ⟨_,rfl⟩))
  rcases split i with rfl|rfl|⟨i,rfl⟩ <;> rcases split j with rfl|rfl|⟨j,rfl⟩ <;>
    simp [Drum.drift, ktx]
  exact turn ..

theorem primer_sk (d : Drum K) (i) :
    Drum.sk (d.primer i) = d.primer i := by
  rw [Drum.primer, ← Drum.skLinear_apply, map_smul, Drum.skLinear_apply, drift]

theorem transverse_coframe [ArcTheory] [Drums.FrameTheory] (d : Drum K)
    {x} (hx : z x = 0) (i) :
    Drum.pair (d.coframe x 0 i) (Drum.X x) = 0 := by
  rw [Drum.coframe, Pi.zero_apply, add_zero, Pole.pair_add, transverse hx, zero_add]
  exact Pole.skew_zero _ (primer_sk d i) _

/-! ## The Cauchy problem of the boosted limit -/

section

open Letter.Gear AxK
open Tint (re im)

def op (N : Paint K) (g : Sq 4 K) : Bundle (Paint KC) →ₗ[K] Paint KC where
  toFun := tint (Gear.op N g)
  map_add' _ _ := by apply Tint.ext <;> simp [tint]
  map_smul' _ _ := by apply Tint.ext <;> simp [tint, Tint.re_smul, Tint.im_smul]

/-- Plane normal covector, agreeing with `dz`. -/
def normal (x : KV 4) : KV 4 →ₗ[K] K where
  toFun v := (-dr x) ⬝ᵥ v
  map_add' _ _ := dotProduct_add ..
  map_smul' _ _ := dotProduct_smul ..

local notation "n" x:arg => (-dr x)
local notation "e" i:arg => (Pi.single i 1 : KV 4)

variable {d : Drum K} {x : KV 4} (h : d.EmptyFrame x)

theorem unit (h : d.EmptyFrame x) : normal x (n x) = 1 := by
  change (-dr x) ⬝ᵥ _ = _
  rw [neg_dotProduct, dotProduct_neg, neg_neg, h.dr_dr]

/- The normal symbol -/

include h

theorem inv_dr : (d.blank x)⁻¹ *ᵥ (n x) = n x := by
  nth_rw 1 [← h.blank_dr]
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det), Matrix.one_mulVec]

theorem conormal :
    ∑ i, ∑ j, (d.blank x)⁻¹ i j * (normal x (e i) * normal x (e j)) = 1 := by
  have f (i) : normal x (e i) = (n x) i :=
    (dotProduct_single (n x) 1 i).trans (mul_one _)
  calc
    _ = (n x) ⬝ᵥ (d.blank x)⁻¹ *ᵥ n x := by
      simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..
    _ = 1 := by rw [inv_dr h]; exact unit h

theorem real_symbol (N : Paint K) (w : Paint K) :
    Gear.op N (d.blank x)
      (0, 0, fun i j => (normal x (e i) * normal x (e j)) • w) = w := by
  rw [op_pure _ _ _ rfl rfl]
  simp only [smul_smul, ← Finset.sum_smul, conormal h, one_smul]

theorem symbol (N : Paint K) (w : Paint KC) :
    op N (d.blank x)
      (0, 0, fun i j => (normal x (e i) * normal x (e j)) • w) = w := by
  change Tint.pack _ _ = _
  apply Tint.ext
  · rw [Tint.re_pack]
    refine Eq.trans ?_ (real_symbol h N _)
    congr 1
    exact Prod.ext Tint.re_zero (Prod.ext Tint.re_zero
      (funext fun i => funext fun j => Tint.re_smul (normal x (e i) * normal x (e j)) w))
  · rw [Tint.im_pack]
    refine Eq.trans ?_ (real_symbol h N _)
    congr 1
    exact Prod.ext Tint.im_zero (Prod.ext Tint.im_zero
      (funext fun i => funext fun j => Tint.im_smul (normal x (e i) * normal x (e j)) w))

def problem (h : d.EmptyFrame x) (N : Paint K) : Cauchy (Paint KC) where
  L := op N (d.blank x)
  ν := normal x
  «n» := -dr x
  unit := unit h
  symbol w := by rw [symbol h]; exact id

end

/-! ## Regularity of the boosted background

Fix a wall point `x`. Evaluate at `x + b • ξ`, and boost with parameter
`b`. We extend both parameters and nominal jet across `b=0`. Most
importantly we get the degenerate data there, so that linearization
simplifies to a constant-coefficient operator in `ξ`.
-/

open Letter.Gear
open Drums (FrameTheory)

/-- A wall point in a day. -/
structure Site (d : Day) where
  x : KV 4
  wall : z x = 0
  sound : d.Sound
  framed : d.seed.drum.Framed

namespace Site

def pad : Pad (K × KV 4) :=
  .prod (.whole (disc (1/100) 0)) (.whole (disc 0 0))

variable {d : Day} (s : Site d)

section

def atPt (b : K) (ξ : KV 4) := s.x + b • ξ

def rawPar (b : K) (ξ : KV 4) :=
  params d.seed.drum d.seed.ink (s.atPt b ξ)

def rawJet (b : K) (ξ : KV 4) := bundle (s.atPt b ξ) d.y

theorem around : s.x ∈ Around := Silk.around_of_wall s.wall

theorem base_zero : d.y s.x = 0 := (s.sound.cauchy _ s.wall).1

variable [FrameTheory]

def pair := pole s.wall

def boost (b : K) := s.pair.move b

def X := fun b ξ => s.pair.lift (Pole.line Drum.X s.x ξ) b

def co (i : Fin 4) (b : K) (ξ : KV 4) :=
  s.pair.cast (Pole.line (fun x => d.seed.drum.coframe x 0 i) s.x ξ) b

def dX (i : Fin 4) (b : K) (ξ : KV 4) :=
  s.pair.cast (Pole.line (fun x => difZ Drum.X x (Pi.single i 1)) s.x ξ) b

def primer (b : K) : Paint K :=
  fun i => s.pair.one b (d.seed.drum.primer i)

def par (b : K) (ξ : KV 4) : Params :=
  let p := s.rawPar b ξ
  let u := p.val
  (s.primer b,
   ((s.X b ξ, fun i => s.co i b ξ), u.dw, b • u.gam, s.pair.two b u.tar),
   fun a =>
      let w := p.d a
      ((s.dX a b ξ, fun i => s.pair.left b *ᵥ w.cof i), b • w.dw,
        b ^ 2 • w.gam, b • s.pair.two b w.tar))

def jet (b : K) (ξ : KV 4) : J :=
  let j := s.rawJet b ξ
  (fun i => s.pair.one b (j.1 i),
   fun a i => b • s.pair.one b (j.2.1 a i),
   fun a c i => b • s.pair.two b (j.2.2 a c i))

theorem jet_zero (ξ) : s.jet 0 ξ = 0 := by
  have h : (s.rawJet 0 ξ).1 = 0 := by
    change d.y (_ + _) = _
    rw [zero_smul, add_zero, s.base_zero]
  simp [jet, h, Pole.one, funext_iff]

variable [ArcTheory]

theorem X_eq {b} (hb : b ≠ 0) (ξ) :
    s.X b ξ = b⁻¹ • (s.boost b).s (Drum.X (s.atPt b ξ)) := by
  unfold X
  apply s.pair.lift_eq hb
  · rw [Pole.line, zero_smul, add_zero]; rfl
  · rw [shiftZ, slopeZ_zero]
    unfold Pole.line; rw [difZ_line]
    exact transverse s.wall _

theorem co_eq {b} (hb : b ≠ 0) (ξ i) :
    s.co i b ξ = (s.boost b).s (d.seed.drum.coframe (s.atPt b ξ) 0 i) := by
  unfold co
  apply s.pair.cast_eq hb
  rw [Pole.line, zero_smul, add_zero]
  exact transverse_coframe _ s.wall _

theorem dX_eq {b} (hb : b ≠ 0) (ξ i) :
    s.dX i b ξ = (s.boost b).s (difZ Drum.X (s.atPt b ξ) (Pi.single i 1)) := by
  unfold dX
  apply s.pair.cast_eq hb
  rw [Pole.line, zero_smul, add_zero]
  exact transverse s.wall _

theorem par_eq {b} (hb : b ≠ 0) (ξ) :
    s.par b ξ = (s.boost b).par (s.rawPar b ξ) := by
  have h3 (m) : b • (s.boost b).mat 2 m = (s.boost b).mat 3 m := by
    rw [Move.mat_apply, Move.mat_apply, pow_succ' _ 2, mul_smul]
    rfl
  unfold par Move.par
  refine Prod.ext (funext fun i => s.pair.one_eq hb _ (primer_sk _ _)) ?_
  simp only [s.X_eq hb, s.co_eq hb, s.dX_eq hb, s.pair.two_eq hb,
    s.pair.left_eq hb, Matrix.smul_mulVec]
  rw [boost] at h3
  simp only [h3]
  rfl

theorem jet_eq {b} (hb : b ≠ 0) (ξ) :
    s.jet b ξ = (s.boost b).jet (s.rawJet b ξ) := by
  have h (k m) : b • (s.pair.move b).mat k m = (s.boost b).mat (k+1) m := by
    rw [Move.mat_apply, Move.mat_apply, pow_succ', mul_smul]; rfl
  have hy x := (s.sound.stored.hol x).atZ (.disc ..)
  have dsk x v : Drum.skew (difZ d.y x v) = difZ d.y x v := by
    change Drum.skewLinear _ = _
    rw [← (hy x).difZ_linear]
    simp only [Drum.skewLinear_apply, s.sound.skew]
  refine Prod.ext (funext fun i => s.pair.one_eq hb _ (congrFun (s.sound.skew _) i)) ?_
  refine Prod.ext (funext fun a => funext fun i => ?_)
    (funext fun a => funext fun c => funext fun i => ?_)
  · simp only [jet]
    rw [s.pair.one_eq hb]
    · exact h 1 _
    · exact congrFun (dsk (s.atPt b ξ) (Pi.single a 1)) i
  · simp only [jet]
    rw [s.pair.two_eq hb]; exact h 2 _

end

def mesh := Mesh.disc (1/100) (disc (1/100) s.x)

theorem cozy : s.mesh.Cozy := Mesh.cozy_disc fun _ h => (disc_eq h).subset

theorem at_mem : MapsTo (fun (b,ξ) => s.atPt b ξ) pad.s s.mesh.s := by
  rintro ⟨b,ξ⟩ ⟨hb,hξ⟩
  have hb' : High (1/100) b := by simpa [disc] using (show b ∈ disc (1/100) 0 from hb)
  have hξ' : High 0 ξ := by simpa [disc] using (show ξ ∈ disc 0 0 from hξ)
  change High (1/100) (s.x + b • ξ - s.x)
  simpa using hb'.smul_price hξ'.price

theorem fringe_b : Fringe pad 0 Prod.fst := by
  have h : Fringe (.whole (disc (1/100) (0 : K))) 0 (fun b => b) :=
    .whole .id (fun b hb => ((show High (1/100) b by simpa [disc] using hb).price.mono
      (by rarith))) .id
  exact h.comp .left

theorem fringe_dir : Fringe pad 0 Prod.snd := by
  have h : Fringe (.whole (disc 0 (0 : KV 4))) 0 (fun x => x) :=
    .whole .id (fun ξ h => (show High 0 ξ by simpa [disc] using h).price) .id
  exact h.comp .right

theorem map_b : pad.Map (.whole delta) Prod.fst := by
  refine fringe_b.map (fun x hx => ?_)
  have h : x.1 ∈ disc (1/100) 0 := hx.1
  exact (show High (1/100) x.1 by simpa [disc] using h).mono (by rarith)

theorem map_at : pad.Map s.mesh.pad (fun w => s.atPt w.1 w.2) := by
  obtain ⟨p,hp⟩ := exists_price s.x
  refine ((Fringe.const (hp.mono (min_le_left p (0+0)))).add
    ((fringe_b.smul fringe_dir).mono (min_le_right ..))).map_mesh s.at_mem ?_
  intro g hg t ht
  have h : s.atPt (g 0).1 (g 0).2 ∈ disc (1/100) s.x := s.at_mem (hg.maps zero_mem_delta)
  exact (disc_eq h).symm.subset (s.at_mem (hg.maps ht))

variable [FrameTheory]

theorem sub : s.mesh ≤ ribbon :=
  ⟨(disc_anti (by rarith)).trans (FrameTheory.velvet.disc_subset s.around),
    fun _ _ => disc_anti (by rarith)⟩

theorem regular : d.seed.drum.RegularAt s.x :=
  s.framed.velvet.regularAt s.around

theorem low : Low 0 (d.seed.drum.blank s.x).det := by
  have f := (of_velvet s.framed.velvet.blank_inv).det.price s.around
  rw [mul_zero] at f
  intro h
  have hf := h.mul_price f
  rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr s.regular.frame.det), Matrix.det_one, add_zero] at hf
  exact ExactPrice.one.low hf

variable [Drums.Theory]

theorem value :
    Gear.fabric (params d.seed.drum d.seed.ink s.x) (bundle s.x d.y) = d.seed.drum.blank s.x := by
  rw [← Gear.fabric_eq, Drum.fabric, s.base_zero]
  exact Drums.Theory.fabric_zero s.regular

variable [ArcTheory]

theorem raw : Bounds s.mesh.pad (params d.seed.drum d.seed.ink) (fun x => bundle x d.y) := by
  have P := (fringe_params s.sound.good s.framed).restrict (Mesh.pad_mono s.sub)
  have S := s.sound.stored
  have Y : Fringe s.mesh.pad 0 d.y :=
    .mesh (S.lift.mono (subset_univ _)) (fun x _ => S.price x)
      (fun x _ => (S.hol x).mono (disc_anti (by rarith)))
  refine ⟨P, ?_, (fun x _ => S.price x), ?_⟩
  · have f i := Y.diff s.cozy (Gear.price_dir i)
    have c : s.mesh.cost = 1/100 := rfl
    exact .pair (Y.mono (by rarith)) (.pair (.pi fun i => (f i).mono (by rw [c]; rarith))
      (.pi fun i => .pi fun j => ((f j).diff s.cozy (Gear.price_dir i)).mono (by rw [c]; rarith)))
  · intro x hx
    have h := (fringe_fabric (j := fun x => bundle x d.y) P Y).det
    rw [mul_zero] at h
    have h₀ : s.x ∈ s.mesh.s := mem_disc_self
    have e := (h.hol s.cozy h₀).high_sub_disc (r := 1/100)
      (fun _ hz => h.price hz) hx mem_disc_self (q := 1/100) hx
    rw [s.value, zero_add, sub_self] at e
    exact fun bad => s.low (by simpa using bad.sub e)

theorem raw_pad : Bounds pad (fun w => s.rawPar w.1 w.2) (fun w => s.rawJet w.1 w.2) :=
  ⟨s.raw.par.comp s.map_at, s.raw.jet.comp s.map_at,
   fun _ h => s.raw.value _ (s.at_mem h), fun _ h => s.raw.det _ (s.at_mem h)⟩

theorem fringe_par : Fringe pad 0 (fun w => s.par w.1 w.2) := by
  have h := s.raw_pad
  have v := s.framed.velvet
  have b := fringe_b
  have b2 : Fringe pad 0 (fun w => w.1 ^ 2) := by
    simp_rw [sq]
    exact (b.mul b).mono (by rarith)
  have x := s.pair.fringe_lift (Pole.track_line s.around v.X fringe_dir) map_b
  have c i := s.pair.fringe_cast (Pole.track_line s.around (v.coframe.apply i) fringe_dir) map_b
  refine .pair (.pi fun i => s.pair.fringe_one b (h.pri i)) (.pair ?_ (.pi fun i => ?_))
  · have f := h.base.snd
    exact .pair (.pair x (.pi c)) (.pair f.fst
      (.pair ((b.smul f.snd.fst).mono (by rarith)) (s.pair.fringe_two b f.snd.snd)))
  · have dx := s.pair.fringe_cast
      (Pole.track_line s.around (v.X.dif (Gear.velvet_dir i)) fringe_dir) map_b
    have w := h.dif i
    exact .pair
      (.pair dx (.pi fun j =>
        ((s.pair.fringe_left b).mulVec (w.fst.snd.apply j)).mono (by rarith)))
      (.pair ((b.smul w.snd.fst).mono (by rarith)) (.pair
        ((b2.smul w.snd.snd.fst).mono (by rarith))
        ((b.smul (s.pair.fringe_two b w.snd.snd.snd)).mono (by rarith))))

theorem fringe_value : Fringe pad 0 (fun w => (s.jet w.1 w.2).1) :=
  .pi fun i => s.pair.fringe_one fringe_b (s.raw_pad.val i)

theorem fringe_jet : Fringe pad (-1) (fun w => s.jet w.1 w.2) := by
  have b := fringe_b
  have h := s.raw_pad
  refine .pair (s.fringe_value.mono (by rarith)) (.pair (.pi fun a => .pi fun i =>
    (b.smul (s.pair.fringe_one b (h.dval a i))).mono (by rarith)) (.pi fun a =>
    .pi fun c => .pi fun i => ?_))
  exact (b.smul (s.pair.fringe_two b (((h.jet.snd.snd.apply a).apply c).apply i))).mono
    (by rarith)

-- Extend identities across b = 0 (apply to b times the identity and differentiate).

omit [FrameTheory] [Drums.Theory] in
private theorem extend {E E₀ : Type} [AddCommGroup E] [Module K E] [Prices E]
    [Arcs E] [Cart E] [Reps E E₀] {f g : K × KV 4 → E} {p q : ℝ}
    (hf : Fringe pad p f) (hg : Fringe pad q g)
    (h : ∀ b, b ≠ 0 → ∀ ξ, f (b,ξ) = g (b,ξ))
    {b ξ} (hξ : ξ ∈ disc 0 0) :
    f (b,ξ) = g (b,ξ) := by
  by_cases hb : b = 0
  swap; · exact h b hb ξ
  subst b
  have d {f : K × KV 4 → E} {p} (hf : Fringe pad p f) :
      f (0,ξ) = difZ (fun t => t • f (t,ξ)) 0 1 := by
    have hol : HolAt (fun t => f (t,ξ)) 0 :=
      ⟨1/100, fun _ ha hm => hf.arc (.pair ⟨ha,hm⟩ (.const hξ))⟩
    rw [(HasDifZ.id.smul (hol.hasDifZ 1)).difZ, zero_smul, one_smul, add_zero]
  have : (fun t => t • f (t,ξ)) = (fun t => t • g (t,ξ)) := by
    funext t
    by_cases ht : t = 0
    · simp [ht]
    · rw [h t ht]
  rw [d hf, d hg, this]

theorem fabric_eq {b ξ} (hξ : ξ ∈ disc 0 0) :
    Gear.fabric (s.par b ξ) (s.jet b ξ) =
      Gear.fabric (s.rawPar b ξ) (s.rawJet b ξ) := by
  apply extend (fringe_fabric s.fringe_par s.fringe_value)
    (fringe_fabric s.raw_pad.par s.raw_pad.fst) _ hξ
  intro b hb ξ
  simp only [s.par_eq hb, s.jet_eq hb]
  exact (s.pair.good hb).fabric_par ..

theorem bounds : Bounds pad (fun w => s.par w.1 w.2) (fun w => s.jet w.1 w.2) where
  par := s.fringe_par
  jet := s.fringe_jet
  value _ h := s.fringe_value.price h
  det w h := by rw [s.fabric_eq h.2]; exact s.raw_pad.det w h

omit [FrameTheory] [Drums.Theory] [ArcTheory] in
private theorem pointwise {A A₀ : Type} [Reps A A₀] {P : Pad A} {p : A → Params} {j : A → J}
    (g : Bounds P p j) {x} (h : x ∈ P.s) : Gear.Regular (p x) (j x) :=
  ⟨g.par.price h, g.jet.price h, g.value _ h, g.det _ h⟩

theorem good {b ξ} (h : (b,ξ) ∈ pad.s) : Gear.Regular (s.par b ξ) (s.jet b ξ) :=
  pointwise (x := (b,ξ)) s.bounds h

theorem raw_good {b ξ} (h : (b,ξ) ∈ pad.s) : Gear.Regular (s.rawPar b ξ) (s.rawJet b ξ) :=
  pointwise (x := (b,ξ)) s.raw_pad h

theorem gamma_eq {b ξ} (hξ : ξ ∈ disc 0 0) (i j k) :
    Gear.gamma (s.par b ξ) (s.jet b ξ) i j k =
      b * Gear.gamma (s.rawPar b ξ) (s.rawJet b ξ) i j k := by
  apply extend (fringe_christ s.bounds.inv s.bounds.dg i j k)
    (fringe_b.mul (fringe_christ s.raw_pad.inv s.raw_pad.dg i j k)) _ hξ
  intro b hb ξ
  simp only [s.par_eq hb, s.jet_eq hb]
  exact (s.pair.good hb).gamma_par ..

theorem degenerate {ξ} (hξ : ξ ∈ disc 0 0) :
    Degenerate (s.par 0 ξ) (s.primer 0) (d.seed.drum.blank s.x) where
  regular := by rw [← s.jet_zero ξ]; exact s.good ⟨mem_disc_self,hξ⟩
  primer := rfl
  gam := zero_smul _ _
  dgam a := by simp [par, Params.d, Gear.Base.gam]
  metric := by
    rw [← s.jet_zero ξ, s.fabric_eq hξ]
    unfold rawPar rawJet atPt
    rw [zero_smul, add_zero, s.value]
  christ := by
    rw [← s.jet_zero ξ]
    funext i j k
    rw [s.gamma_eq hξ, zero_mul]
    rfl
  tar := by
    have e : (s.rawPar 0 ξ).val.tar = 0 := by
      change z (s.atPt 0 ξ)^3 • _ = _
      simp [atPt, s.wall]
    change s.pair.two 0 _ = _
    rw [e, Pole.two, mul_zero, zero_mul]

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.Wall
