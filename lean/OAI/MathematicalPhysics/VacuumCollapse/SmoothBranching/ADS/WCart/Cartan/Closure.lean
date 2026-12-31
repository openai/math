module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan.Gauss
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Frame derivatives and chiral closure

Right-frame calculus. Change from ambient bivectors to frame bivectors
and chiral projections. Hook symmetry of the chiral source when Bianchi
holds; matching normal flux. Exterior derivative in frame, including
the horizontality criterion (`Ready.proper_ext`).

Under Bianchi compatibility on H:
compute the exterior derivative of the Weyl flux plus Ricci flux,
and its chiral projections. The latter are precisely the
`dirac`-minus-`source` expressions up to an injective transform.
And `source` satisfies its compatibility condition by exterior
derivative squaring to zero.

Assembly provider for `FluxTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped TensorLinear

section

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5 eta η4)
open WCart.Frame

variable {F E : Type} [Field F] [Field E] [Algebra F E]

local notation "φ" => algebraMap F E

lemma conn_t : conn (E := E) 0 = 0 := rfl

lemma conn_t1 (a b) : conn (E := E) a 0 b = 0 := by
  cases a using Fin.cases <;> cases b using Fin.cases <;> rfl

lemma conn_t2 (a b) : conn (E := E) a b 0 = 0 := by
  cases a using Fin.cases <;> cases b using Fin.cases <;> rfl

lemma conn_sp (i j k : Fin 3) : conn i.succ j.succ k.succ = -eps E i k j := rfl

section
variable [CharZero E]

lemma conn_skew (a b c) : conn (E := E) a b c = -conn a c b := by
  cases a using Fin.cases
  · simp [conn_t]
  cases b using Fin.cases
  · simp [conn_t1, conn_t2]
  cases c using Fin.cases
  · simp [conn_t1, conn_t2]
  rw [conn_sp, conn_sp, eps_skew]

lemma conn_alt (a b c) : conn (E := E) a b c = -conn c b a := by
  cases a using Fin.cases
  · simp [conn_t, conn_t2]
  cases b using Fin.cases
  · simp [conn_t1]
  cases c using Fin.cases
  · simp [conn_t2, conn_t]
  rw [conn_sp, conn_sp, eps_rot, eps_skew]

lemma conn_eta (a) : (conn (E := E) a)ᵀ * η4 + η4 * conn a = 0 := by
  ext i j
  simp only [Hyp.η4, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply,
    Matrix.zero_apply]
  cases i using Fin.cases
  · simp [conn_t1, conn_t2]
  cases j using Fin.cases
  · simp [conn_t1, conn_t2]
  rw [conn_skew]; simp [Collar.put]

omit [CharZero E] in
lemma cm_gamma (u : V4 F) :
    cm E (Hyp.gamma u) = ∑ a, cv E u a • conn a := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [sum4, conn_t, Matrix.zero_apply, mul_zero, zero_add]
  cases i using Fin.cases <;> cases j using Fin.cases
  · simp only [conn_t1, mul_zero, Finset.sum_const_zero]
    exact map_zero φ
  · simp only [conn_t1, mul_zero, Finset.sum_const_zero]
    exact map_zero φ
  · simp only [conn_t2, mul_zero, Finset.sum_const_zero]
    exact map_zero φ
  rename_i i j
  change φ (-Hyp.crossMat (tail u) i j) = _
  rw [map_neg]
  change -cm E (Hyp.crossMat _) i j = _
  rw [cm_cross]
  simp only [ax, of_apply, conn_sp, cv, Collar.tail, Function.comp_apply]
  simp_rw [eps_rot E i, mul_neg]
  rw [Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => mul_comm ..)
end

section Derivative

variable [Spots F E]
variable {x : V4 F} {f g : V4 F → E}

lemma fd_eq (f : V4 F → E) (x) (a) :
    fd f x a = ∑ i, fr E x i a * D i f x := by
  simp [fd, fr, cm, Algebra.smul_def]

variable {α β γ : Type}

def fdV (v : V4 F → α → E) (x : V4 F) (a : Fin 4) : α → E :=
  fun i => fd (fun y => v y i) x a

variable [Streets F] [Spots F F] [Laws F E]

lemma fd_congr (h : nice f x) (e : f =ᶠ[hood x] g) (a) : fd f x a = fd g x a := by
  simp only [fd, D_congr h e]

lemma fd_const (x : V4 F) (c : E) (a) : fd (fun _ => c) x a = 0 := by
  simp [fd, D_const]

lemma fd_add (hf : nice f x) (hg : nice g x) (a) :
    fd (fun y => f y + g y) x a = fd f x a + fd g x a := by
  simp only [fd, D_add hf hg, smul_add, Finset.sum_add_distrib]

lemma fd_sub (hf : nice f x) (hg : nice g x) (a) :
    fd (fun y => f y - g y) x a = fd f x a - fd g x a := by
  simp only [fd, D_sub hf hg, smul_sub, Finset.sum_sub_distrib]

lemma fd_neg (hf : nice f x) (a) : fd (fun y => -f y) x a = -fd f x a := by
  simp [fd, D_neg hf]

lemma fd_mul (hf : nice f x) (hg : nice g x) (a) :
    fd (fun y => f y * g y) x a = fd f x a * g x + f x * fd g x a := by
  simp only [fd_eq, D_mul hf hg, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_assoc, mul_left_comm (f x)]

lemma fd_cmul (c : E) (hf : nice f x) (a) :
    fd (fun y => c * f y) x a = c * fd f x a := by
  rw [fd_mul (nice_const _) hf, fd_const, zero_mul, zero_add]

lemma fd_sum [Fintype α] {f : V4 F → α → E} (hf : niceV f x) (a) :
    fd (fun y => ∑ i, f y i) x a = ∑ i, fd (fun y => f y i) x a := by
  simp only [fd, D_sum hf, Finset.smul_sum]
  rw [Finset.sum_comm]

variable {A B : V4 F → Matrix α β E}

lemma fdM_congr (h : niceM A x) (e : A =ᶠ[hood x] B) (a) : fdM A x a = fdM B x a := by
  ext i j
  exact fd_congr (h i j) (e.mono fun y l => by dsimp only; rw [l]) _

lemma fdM_add (h : niceM A x) (g : niceM B x) (a) :
    fdM (fun y => A y + B y) x a = fdM A x a + fdM B x a := by
  ext i j
  exact fd_add (h i j) (g i j) _

lemma fdM_sub (h : niceM A x) (g : niceM B x) (a) :
    fdM (fun y => A y - B y) x a = fdM A x a - fdM B x a := by
  ext i j
  exact fd_sub (h i j) (g i j) _

lemma fdM_neg (h : niceM A x) (a) :
    fdM (fun y => -A y) x a = -fdM A x a := by
  ext i j
  exact fd_neg (h i j) _

lemma fdM_smul (hf : nice f x) (h : niceM A x) (a) :
    fdM (fun y => f y • A y) x a = fd f x a • A x + f x • fdM A x a := by
  ext i j
  exact fd_mul hf (h i j) _

omit [Streets F] [Spots F F] [Laws F E] in
lemma fdM_t (A : V4 F → Matrix α β E) (x) (a) :
    fdM (fun y => (A y)ᵀ) x a = (fdM A x a)ᵀ := rfl

lemma fd_dot [Fintype α] {u v : V4 F → α → E} (hu : niceV u x) (hv : niceV v x) (a) :
    fd (fun y => u y ⬝ᵥ v y) x a = fdV u x a ⬝ᵥ v x + u x ⬝ᵥ fdV v x a := by
  unfold dotProduct
  rw [fd_sum (fun i => (hu i).mul (hv i)), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => fd_mul (hu i) (hv i) _

lemma fdM_mul [Fintype β] {C : V4 F → Matrix β γ E} (h : niceM A x) (g : niceM C x) (a) :
    fdM (fun y => A y * C y) x a = fdM A x a * C x + A x * fdM C x a := by
  ext i j
  exact fd_dot (h i) (g.transpose j) _

lemma fdV_mulVec [Fintype β] {v : V4 F → β → E} (h : niceM A x) (g : niceV v x) (a) :
    fdV (fun y => A y *ᵥ v y) x a = fdM A x a *ᵥ v x + A x *ᵥ fdV v x a := by
  ext i
  exact fd_dot (h i) g _
end Derivative

def toFrame (h : Disk F E) (x : V4 F) : M4 E :=
  (fr E x)ᵀ * h x * fr E x

section Proper

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Spots F E] [Laws F E]

open Ext.EE.Spot

variable (E)

lemma map_christ [Algebra ℚ E] [Collar.Theory] (x : V4 F) (i) :
    cm E (Hyp.christMat Collar.g x i) =
      (of fun j k => christ (base E) x j i k) := by
  ext j k
  have dm_eq (p) : cm E (dm Collar.g x p) = dm (base E) x p := by
    ext b c
    exact (D_map (Collar.nice_g x b c) p).symm
  have dg : (fun p => (dm Collar.g x p).map φ) = dm (base E) x := funext dm_eq
  change φ (christ _ _ _ _ _) = christ _ _ _ _ _
  rw [christ, christ, EE.map_christ, dg]
  congr 1
  exact cm_inv ..

variable [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma nice_fr (x : V4 F) : niceM (fr E) x :=
  fun i j => nice_map (Hyp.nice_frame x i j)

variable [Collar.Theory]

lemma fd_Z (x : V4 F) (a) : fd (Z E) x a = d E x a := by
  rw [fd_eq, d, ← dz_eq]
  rfl

variable [Algebra ℚ E]

lemma fd_fr (x : V4 F) (a) :
    fdM (fr E) x a = fr E x * conn a -
      (of fun i b => ∑ p, ∑ q, fr E x p a * fr E x q b * christ (base E) x i p q) := by
  let := Algebra.charZero_of_charZero F E
  have h (p) :
      dm (fr E) x p = fr E x * (∑ c, cofr E x c p • conn c) -
        (of fun i q => christ (base E) x i p q) * fr E x := by
    have dm_eq : cm E (dm Hyp.frame x p) = dm (fr E) x p := by
      ext b c
      exact (D_map (Hyp.nice_frame x b c) p).symm
    have h := congrArg (cm E) (Hyp.frame_conn x p)
    rw [cm_add, dm_eq, cm_mul, map_christ, cm_mul, cm_gamma] at h
    exact eq_sub_of_add_eq h
  have fd_dm (i b) :
      fdM (fr E) x a i b = ∑ p, fr E x p a * dm (fr E) x p i b := fd_eq ..
  tensor_linear [fd_dm, h, co_fr E x]

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
lemma base_christ_symm (x : V4 F) (i j k) :
    christ (base E) x i j k = christ (base E) x i k j :=
  EE.christ_symm _ metric_base.jet.d_symm ..

variable {E} {x : V4 F}

lemma fd_comm {f : V4 F → E} (hf : nice f x) (a b) :
    fd (fun y => fd f y b) x a - fd (fun y => fd f y a) x b =
      2 * ∑ c, conn a c b * fd f x c := by
  let := Algebra.charZero_of_charZero F E
  have eq (a b) :
      fd (fun y => fd f y b) x a = ∑ i, (fdM (fr E) x a i b * D i f x +
        fr E x i b * fd (D i f) x a) := by
    simp only [fd_eq f]
    rw [fd_sum (fun i => (nice_fr E x i b).mul (hf.diff i))]
    exact Finset.sum_congr rfl fun i _ => fd_mul (nice_fr E x i b) (hf.diff i) _
  rw [eq, eq]
  simp only [fd_eq]
  tensor_linear [fd_fr E x, D_comm hf, base_christ_symm E x, conn_alt (E := E)]

lemma cd_frame {h : Disk F E} (hh : niceM h x) (a) :
    cd (toFrame h) x a = (fr E x)ᵀ *
      (∑ i, fr E x i a • nabla (base E) h x i) * fr E x := by
  let := Algebra.charZero_of_charZero F E
  have n := nice_fr E x
  have dh (i j) : fdM h x a i j = ∑ p, fr E x p a * dm h x p i j := fd_eq ..
  unfold cd toFrame
  rw [fdM_mul (n.transpose.mul hh) n, fdM_mul n.transpose hh, fdM_t]
  tensor_linear unfolding [nabla, EE.nabla] [fd_fr E x, dh]
end Proper

section Trace

def untrace (T : M4 E) : M4 E :=
  (2 : E) • T - (2 * EE.pair η4 T) • η4

variable [CharZero E]

lemma eta_pair : EE.pair (η4 (F := E)) η4 = 4 := by
  tensor_linear unfolding [EE.pair] [eta4_symm (E := E), eta4_sq (E := E)]

lemma untrace_pair (T : M4 E) :
    EE.pair η4 (untrace T) = -6 * EE.pair η4 T := by
  tensor_linear unfolding [untrace, EE.pair] [eta_pair (E := E)]

lemma untrace_eq (H : M4 E) :
    untrace ((2 : E)⁻¹ • H - (EE.pair η4 H / 6) • η4) = H := by
  tensor_linear unfolding [untrace, EE.pair] [eta_pair (E := E)]

variable [Streets F] [Spots F F] [Spots F E] [Laws F E]

lemma cd_untrace {x : V4 F} {T : Disk F E} (h : niceM T x) (a) :
    cd (fun y => untrace (T y)) x a = untrace (cd T x a) := by
  have n (i j) := (nice_const (η4 i j)).mul (h i j)
  have tr : nice (fun y => EE.pair η4 (T y)) x := nice_sum fun i => nice_sum (n i)
  have dt : fd (fun y => EE.pair η4 (T y)) x a = EE.pair η4 (fdM T x a) := by
    unfold EE.pair
    rw [fd_sum (fun i => nice_sum (n i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fd_sum (n i)]
    exact Finset.sum_congr rfl fun j _ => fd_cmul _ (h i j) _

  have da (i j) :
      fdM (fun y => untrace (T y)) x a i j = untrace (fdM T x a) i j := by
    simp only [fdM, of_apply, untrace, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [fd_sub ((nice_const _).mul (h i j))
          (((nice_const _).mul tr).mul (nice_const _)),
      fd_cmul _ (h i j), fd_mul ((nice_const _).mul tr) (nice_const _), fd_cmul _ tr,
      fd_const, dt, mul_zero, add_zero]
    rfl
  rw [cd, show fdM (fun y => untrace (T y)) x a = _ from Matrix.ext da]
  tensor_linear unfolding [cd, untrace, EE.pair] [conn_eta (E := E) a => [0,1],
    conn_skew (E := E), (eta4_symm (E := E)).apply]
end Trace

section Hook
open scoped TensorRing.Gen

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma pair_frame (H : Disk F E) (x : V4 F) :
    EE.pair η4 (toFrame H x) = EE.pair (base E x)⁻¹ (H x) := by
  let := Algebra.charZero_of_charZero F E
  rw [toFrame, pair_adj, ← inv_base]

lemma toFrame_sch (H : Disk F E) :
    toFrame H = fun y => untrace (schFrame H y) := by
  let := Algebra.charZero_of_charZero F E
  funext y
  have h : schFrame H y = (2 : E)⁻¹ • toFrame H y - (EE.pair η4 (toFrame H y) / 6) • η4 := by
    change (fr E y)ᵀ * _ * fr E y = _
    rw [sch, pair_frame]
    simp only [toFrame, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← fr_metric E y]
  rw [h, untrace_eq]

variable [Spots F E]

lemma src_eq (H : Disk F E) (x : V4 F) (a i j) :
    srcCurl H x a i j =
      Z E x * (cd (schFrame H) x i a j - cd (schFrame H) x j a i) +
      3 * (d E x i * schFrame H x a j - d E x j * schFrame H x a i) -
      (η4 a i * (schFrame H x *ᵥ d E x) j - η4 a j * (schFrame H x *ᵥ d E x) i) := by
  have h : φ ∘ ((Hyp.frame x)ᵀ *ᵥ Hyp.v x) = d E x := cv_mulVec ..
  simp only [srcCurl, h, d_dual]
  rfl

def hook (H : Disk F E) (x : V4 F) (a : Fin 4) : M4 E := of (srcCurl H x a)

variable [Laws F E] [Collar.Theory] {x : V4 F} {H : Disk F E}

lemma sym_sch (h : SymSide H x) : SymSide (schFrame H) x := by
  refine ⟨nice_schFrame h.nice, ?_⟩
  filter_upwards [h.symm] with y hy
  simp only [schFrame, sch, Matrix.IsSymm, transpose_mul, transpose_sub, transpose_smul,
    transpose_transpose, hy.eq, (good E y).isSymm.eq, Matrix.mul_assoc]

lemma sym_cd (hx : 0 ≤ z x) (h : SymSide H x) (a) : (cd H x a).IsSymm := by
  have eq : (fdM H x a)ᵀ = fdM H x a := by
    apply side_eqM (nice_fdM h.nice a).transpose (nice_fdM h.nice a) hx
    filter_upwards [side_hood h.symm, h.nice.eventually.filter_mono side_le] with y hy n
    exact fdM_congr n.transpose hy _
  rw [cd, Matrix.IsSymm, transpose_sub, transpose_sub, eq, transpose_mul, transpose_mul,
    (h.isSymm hx).eq, transpose_transpose]
  abel

lemma cyclic_src (hx : 0 ≤ z x) (h : SymSide H x) (i j k) :
    srcCurl H x i j k + srcCurl H x j k i + srcCurl H x k i j = 0 := by
  let := Algebra.charZero_of_charZero F E
  rw [src_eq, src_eq, src_eq]
  have t := sym_sch h
  tensor_ring [(t.isSymm hx).apply, (eta4_symm (E := E)).apply, fun a => (sym_cd hx t a).apply]

variable [Algebra ℚ E]

lemma div_frame (h : niceM H x) (i) :
    ((fr E x)ᵀ *ᵥ divC z (base E) H x) i =
    Z E x * (∑ a, ∑ b, η4 a b * cd (toFrame H) x a b i) +
    EE.pair η4 (toFrame H x) * d E x i := by
  let := Algebra.charZero_of_charZero F E
  rw [pair_frame, divC, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, dz_eq, d,
    Pi.smul_apply, Algebra.smul_def]
  congr 2
  tensor_linear unfolding [EE.Spot.divCov, EE.divCov, EE.Spot.nabla]
    [cd_frame h, inv_base E x]

lemma trace_src (hx : 0 ≤ z x) (h : SymSide H x) (i) :
    ∑ a, ∑ b, η4 a b * srcCurl H x a b i =
    ((fr E x)ᵀ *ᵥ divC z (base E) H x) i / 2 := by
  let := Algebra.charZero_of_charZero F E
  have t := sym_sch h
  rw [div_frame h.nice, toFrame_sch, untrace_pair]
  simp only [cd_untrace t.nice, src_eq]
  tensor_linear unfolding [untrace, EE.pair] [(t.isSymm hx).apply,
    (eta4_symm (E := E)).apply, eta4_sq (E := E), eta_pair (E := E), d_dual E x]

lemma is_hook (hx : 0 ≤ z x) (h : SymSide H x) (hd : divC z (base E) H x = 0) :
    Hook (hook H x) := by
  refine ⟨fun a => ?_, cyclic_src hx h, fun i => ?_⟩
  · ext i j
    change srcCurl H x a j i = -srcCurl H x a i j
    rw [src_eq, src_eq]
    ring
  · simp [hook, trace_src hx h, hd]

lemma flux_match {χ : E} (hc : χ ^ 2 = -1) (hz : z x = 0) (h : SymSide H x)
    (hd : divC z (base E) H x = 0) :
    FluxMatch χ (cv E (tail x)) (source χ H x) (source (-χ) H x) := by
  let := Algebra.charZero_of_charZero F E
  apply (is_hook hz.ge h hd).flux_match _ hc ((2 : E) • (schFrame H x *ᵥ d E x))
  · have hz0 : Z E x = 0 := by simp [Z, hz]
    rw [show ∑ i, cv E (tail x) i • hook H x i.succ =
      ∑ a, (-d E x a) • hook H x a by simp [d_wall E hz, sum4, Collar.put]]
    have w : put 0 (cv E (tail x)) = -d E x := by rw [d_wall E hz, neg_neg]
    tensor_linear unfolding [hook, skewWall] [w, src_eq H x, hz0,
      ((sym_sch h).isSymm hz.ge).apply, d_dual E x, (eta4_symm (E := E)).apply]
  · rw [← cv_dot, z_eq_zero.mp hz, map_one]
end Hook

section Project

variable [Cal.Circle F]

def loft (E : Type) [Field E] [Algebra F E] (x : V4 F) :=
  ee E x * fr E x

/-- Change from ambient covariant bivectors to frame, weighted
so Weyl flux becomes the Weyl field. -/
def project (x : V4 F) : M5 E →ₗ[E] M4 E where
  toFun B := Z E x • ((loft E x)ᵀ * B * loft E x)
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

def rho (χ : E) (x : V4 F) : M5 E →ₗ[E] V3 E where
  toFun B := sel χ (project x B)
  map_add' _ _ := by rw [map_add, sel_add]
  map_smul' _ _ := by rw [map_smul, sel_smul]; rfl

structure Proper (x : V4 F) (B : M5 E) : Prop where
  skew : Skew B
  hor : B *ᵥ X E x = 0

variable {x : V4 F} {B : M5 E}

lemma project_eq (x : V4 F) (B : M5 E) :
    project x B = Z E x • ((loft E x)ᵀ * B * loft E x) := rfl

lemma Proper.skew_proj (h : Proper x B) : (project x B)ᵀ = -project x B := by
  rw [project_eq, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, h.skew,
    Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]

lemma Proper.left (h : Proper x B) : X E x ᵥ* B = 0 := by
  rw [← mulVec_transpose, h.skew, neg_mulVec, h.hor, neg_zero]

def phase (E : Type) [Field E] [Algebra F E] (x : V4 F) : V3 E :=
  tail ((Z E x)⁻¹ • d E x)

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [CircleLaw F] [Hyp.API]

lemma put_phase (x : V4 F) : put 0 (phase E x) = (Z E x)⁻¹ • d E x := by
  rw [phase, d_put]
  ext a
  cases a using Fin.cases
  · simp [Collar.put]
  · rfl

lemma phase_d (hz : z x ≠ 0) : Z E x • put 0 (phase E x) = d E x := by
  rw [put_phase, smul_inv_smul₀ (Z_ne E hz)]

lemma e_loft (hz : z x ≠ 0) : e E x = Z E x • (loft E x * cofr E x) := by
  rw [loft, Matrix.mul_assoc, fr_co, Matrix.mul_one, ee_eq, smul_inv_smul₀ (Z_ne E hz)]

lemma Proper.zero (h : Proper x B) (hz : z x ≠ 0) {χ : E} (hc : χ ^ 2 = -1)
    (hp : rho χ x B = 0) (hn : rho (-χ) x B = 0) : B = 0 := by
  let := Algebra.charZero_of_charZero F E
  have g := sel_zero h.skew_proj hc hp hn
  rw [project_eq] at g
  apply skew_zero hz h.skew h.hor
  rw [e_loft hz]
  tensor_linear [g]

lemma loft_zero (hz : z x ≠ 0) (w : V5 E) (hx : X E x ⬝ᵥ w = 0)
    (hl : (loft E x)ᵀ *ᵥ w = 0) : w = 0 := by
  apply column_zero hz w hx
  simp [e_loft hz, smul_mulVec, ← mulVec_mulVec, hl]

variable [Spots F E] [Laws F E] (hz : z x ≠ 0)
include hz

lemma fd_X (a) : fdV (X E) x a = (loft E x).col a := by
  ext i
  rw [fdV, fd_eq, col, loft, transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [D_X hz, mul_comm]

lemma nice_loft : niceM (loft E) x :=
  (nice_ee hz).mul (nice_fr E x)

variable [Collar.Theory] {b : V4 F → M5 E}

lemma nice_proj (hb : niceM b x) : niceM (fun y => project y (b y)) x :=
  (((nice_loft hz).transpose.mul hb).mul (nice_loft hz)).smul (nice_map (Collar.nice_z x))

variable [Algebra ℚ E] [EE.Theory]

lemma fd_loft (a) :
    Z E x • fdM (loft E) x a =
      Z E x • vecMulVec (X E x) (((fr E x)ᵀ * G E x * fr E x) a)
      - d E x a • loft E x
      - Z E x • (loft E x * (twistOne (phase E x) a)ᵀ) := by
  let := Algebra.charZero_of_charZero F E
  have ds : (fr E x)ᵀ *ᵥ v E x = d E x := rfl
  have sd : s E x = fr E x *ᵥ d E x := by
    rw [← s_frame, mulVec_mulVec, fr_co, one_mulVec]
  have de (i j) : fdM (ee E) x a i j = ∑ p, fr E x p a * D p (fun y => ee E y i j) x := fd_eq ..
  unfold loft
  rw [fdM_mul (nice_ee hz) (nice_fr E x), fd_fr]
  tensor_linear unfolding [twistOne] [de, D_ee (E := E) hz, christ_G (E := E) hz,
    ds, sd, fr_metric E x, phase_d (E := E) hz]

lemma project_fd (hb : niceM b x) (hp : Proper x (b x)) (a) :
    project x (fdM b x a) =
      fdM (fun y => project y (b y)) x a + twist (phase E x) a (project x (b x)) := by
  let := Algebra.charZero_of_charZero F E
  have nl := nice_loft (E := E) hz
  have nz : nice (Z E) x := nice_map (Collar.nice_z x)
  simp only [project_eq]
  rw [fdM_smul nz ((nl.transpose.mul hb).mul nl), fd_Z,
    fdM_mul (nl.transpose.mul hb) nl, fdM_mul nl.transpose hb, fdM_t]
  tensor_linear unfolding [twist, spinPair] [fd_loft (E := E) hz a,
    phase_d (E := E) hz, hp.hor, hp.left]

lemma project_fd_of_eq (hb : niceM b x) (hp : Proper x (b x))
    {f : Disk F E} (hf : (fun y => project y (b y)) =ᶠ[hood x] f) (a) :
    project x (fdM b x a) = fdM f x a + twist (phase E x) a (f x) := by
  have h : project x (b x) = f x := (hood_self hf :)
  rw [project_fd hz hb hp, fdM_congr (nice_proj hz hb) hf, h]

lemma rho_fd {χ : E} (hc : χ ^ 2 = -1) (hb : niceM b x) (hp : Proper x (b x))
    {f : V4 F → V3 E} (hf : (fun y => rho χ y (b y)) =ᶠ[hood x] f) (a) :
    rho χ x (fdM b x a) = fdV f x a + shift χ (phase E x) a *ᵥ f x := by
  let := Algebra.charZero_of_charZero F E
  have h : sel χ (project x (b x)) = f x := (hood_self hf :)
  change sel χ (project x _) = _
  rw [project_fd hz hb hp, sel_add, sel_twist hp.skew_proj hc, h]
  congr 1
  ext i
  have e := nice_proj hz hb 0 i.succ
  have r := nice_proj hz hb (fstC i).succ (sndC i).succ
  refine Eq.trans ?_ (fd_congr (e.sub ((nice_const χ).mul r))
    (hf.mono fun y eq => congrFun eq i) a)
  rw [fd_sub e ((nice_const χ).mul r), fd_cmul χ r]
  rfl
end Project

section Exterior

variable [Spots F E] (b : V4 F → Form2 E) (x : V4 F)

/-- Bare frame differentiation of two-form components. -/
def fd2 (i j k : Fin 4) : M5 E := fdM (fun y => b y j k) x i

/-- Covariant on spacetime indices (ambient indices bare). -/
def cd2 (i j k : Fin 4) : M5 E :=
  fd2 b x i j k - (∑ p, conn (E := E) i p j • b x p k) -
    (∑ p, conn (E := E) i p k • b x j p)

/-- Exterior derivative when `b` is two-form components in frame. -/
def ext2 (i j k : Fin 4) : M5 E :=
  cd2 b x i j k + cd2 b x j k i + cd2 b x k i j

/-- Spatial triple component of exterior derivative. -/
def compS : M5 E :=
  ∑ i : Fin 3, fd2 b x i.succ (fstC i).succ (sndC i).succ

/-- Temporal triple components. -/
def compR (i : Fin 3) : M5 E :=
  fd2 b x 0 (fstC i).succ (sndC i).succ -
    (∑ j : Fin 3, ∑ k : Fin 3, eps E i j k • fd2 b x j.succ 0 k.succ) -
    (2 : E) • b x 0 i.succ

variable {x b} [Streets F] [Spots F F] [Laws F E]

lemma fdM_sum {α β γ : Type} [Fintype α] {f : V4 F → α → Matrix β γ E}
    (h : ∀ i, niceM (fun y => f y i) x) (a) :
    fdM (fun y => ∑ i, f y i) x a = ∑ i, fdM (fun y => f y i) x a := by
  ext p q
  simp only [Matrix.sum_apply, fdM, of_apply]
  exact fd_sum (fun i => h i p q) _

lemma nice_sumM {α β γ : Type} [Fintype α] {f : V4 F → α → Matrix β γ E}
    (h : ∀ i, niceM (fun y => f y i) x) : niceM (fun y => ∑ i, f y i) x := by
  intro p q
  simp only [Matrix.sum_apply]
  exact nice_sum fun i => h i p q

lemma fdM_const_smul {α β : Type} {f : V4 F → Matrix α β E}
    (c : E) (hf : niceM f x) (a) :
    fdM (fun y => c • f y) x a = c • fdM f x a := by
  simp [fdM_smul (nice_const c) hf, fd_const]

lemma ext_add {c : V4 F → Form2 E} (hb : nice2 b x) (hc : nice2 c x) (i j k) :
    ext2 (b+c) x i j k = ext2 b x i j k + ext2 c x i j k := by
  simp only [ext2, cd2, fd2, Pi.add_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib,
    fun i j => fdM_add (hb i j) (hc i j)]
  abel

variable (hb : nice2 b x) (hs : ∀ᶠ y in hood x, Skew2 (b y))

include hb hs in
lemma alt_fd2 (i j k) : fd2 b x i j k = -fd2 b x i k j := by
  unfold fd2
  rw [← fdM_neg (hb k j)]
  exact fdM_congr (hb j k) (hs.mono fun _ h => h.2 j k) _

variable [LinearOrder F] [IsStrictOrderedRing F] [City F]

include hb hs

lemma alt_ext (i j k) : ext2 b x i j k = -ext2 b x i k j := by
  let := Algebra.charZero_of_charZero F E
  tensor_linear unfolding [ext2, cd2] [alt_fd2 hb hs, (hood_self hs).2]

omit hb [Laws F E] in
lemma ext_bare (i j k) :
    ext2 b x i j k =
    fd2 b x i j k + fd2 b x j k i + fd2 b x k i j - (2 : E) •
      ((∑ p, conn (E := E) i p j • b x p k) +
       (∑ p, conn (E := E) j p k • b x p i) +
       (∑ p, conn (E := E) k p i • b x p j)) := by
  let := Algebra.charZero_of_charZero F E
  tensor_linear unfolding [ext2, cd2] [(hood_self hs).2, conn_alt (E := E)]

omit hb hs in
lemma conn_cycle {B : Form2 E} (i : Fin 3) (k) :
    ∑ p, conn (E := E) (fstC i).succ p (sndC i).succ • B p k =
    -B i.succ k := by
  rw [sum4, conn_t1, zero_smul, zero_add]
  have e (p : Fin 3) : conn (E := E) (fstC i).succ p.succ (sndC i).succ =
      -(if i = p then 1 else 0) := by
    rw [conn_sp, ← eps_rot E p, eps_pair]
  simp [e]

omit hb [Laws F E] in
lemma compS_ext : compS b x = ext2 b x 1 2 3 := by
  let := Algebra.charZero_of_charZero F E
  have zero : ∀ i, b x i i = 0 := by
    tensor_linear [(hood_self hs).2]
  rw [ext_bare hs, compS, Fin.sum_univ_three]
  rw [show (∑ p, conn (E := E) 1 p 2 • b x p 3) = -b x 3 3 from conn_cycle 2 _,
      show (∑ p, conn (E := E) 2 p 3 • b x p 1) = -b x 1 1 from conn_cycle 0 _,
      show (∑ p, conn (E := E) 3 p 1 • b x p 2) = -b x 2 2 from conn_cycle 1 _]
  simp only [zero, neg_zero, add_zero, smul_zero, sub_zero]
  rfl

lemma compR_ext (i : Fin 3) :
    compR b x i = ext2 b x 0 (fstC i).succ (sndC i).succ := by
  let := Algebra.charZero_of_charZero F E
  rw [ext_bare hs, compR, conn_cycle, (hood_self hs).2 i.succ 0, neg_neg]
  simp only [conn_t, Matrix.zero_apply, conn_t2, zero_smul, Finset.sum_const_zero, zero_add,
    add_zero]
  rw [alt_fd2 hb hs _ _ 0]
  ext
  simp only [Matrix.sum_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [eps_sum]
  abel

lemma ext_zero_iff :
    (∀ i j k, ext2 b x i j k = 0) ↔ compS b x = 0 ∧ ∀ i, compR b x i = 0 := by
  let := Algebra.charZero_of_charZero F E
  simp only [compS_ext hs, compR_ext hb hs]
  refine ⟨fun h => ⟨h .., fun _ => h ..⟩, fun ⟨s,r⟩ i j k => ?_⟩
  ext p q
  refine triple_zero (fun i j k => ext2 b x i j k p q) ?_ ?_ ?_ ?_ i j k
  · intros; rw [alt_ext hb hs, Matrix.neg_apply]
  · intros; unfold ext2; rw [add_assoc, add_comm]
  · rw [s]; rfl
  · intro i; rw [r]; rfl

omit hs
variable [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma nice_fd2 (i j k) : niceM (fun y => fd2 b y i j k) x := nice_fdM (hb j k) _

lemma nice_compS : niceM (compS b) x := nice_sumM fun _ => nice_fd2 hb _ _ _

lemma nice_compR (i) : niceM (fun y => compR b y i) x :=
  ((nice_fd2 hb _ _ _).sub
    (nice_sumM fun _ => nice_sumM fun _ => (nice_fd2 hb _ _ _).smul (nice_const _))).sub
      ((hb _ _).smul (nice_const _))

variable [Algebra ℚ E] [Collar.Theory]

lemma comm_fd2 (a i j k) :
    fdM (fun y => fd2 b y i j k) x a - fdM (fun y => fd2 b y a j k) x i =
    (2 : E) • (∑ p, conn (E := E) a p i • fd2 b x p j k) := by
  ext p q
  simp only [Matrix.smul_apply, Matrix.sum_apply]
  exact fd_comm (hb j k p q) a i

/-- d squared = 0. -/
lemma exterior_squared :
    fdM (compS b) x 0 =
    ∑ i : Fin 3, fdM (fun y => compR b y i) x i.succ := by
  let := Algebra.charZero_of_charZero F E
  have t (i j k) :
      fdM (fun y => fd2 b y i j k) x 0 = fdM (fun y => fd2 b y 0 j k) x i := by
    apply sub_eq_zero.mp
    simp [comm_fd2 hb, conn_t]
  have r (i : Fin 3) :
      fdM (fun y => compR b y i) x i.succ =
      fdM (fun y => fd2 b y 0 (fstC i).succ (sndC i).succ) x i.succ -
        (∑ j, ∑ k, eps E i j k • fdM (fun y => fd2 b y j.succ 0 k.succ) x i.succ) -
        (2 : E) • fd2 b x i.succ 0 i.succ := by
    have n (j k : Fin 3) := (nice_fd2 hb j.succ 0 k.succ).smul (nice_const (eps E i j k))
    have s := nice_sumM fun j => nice_sumM (n j)
    unfold compR
    rw [fdM_sub ((nice_fd2 hb _ _ _).sub s) ((hb _ _).smul (nice_const _)),
      fdM_sub (nice_fd2 hb _ _ _) s, fdM_const_smul _ (hb _ _),
      fdM_sum (fun j => nice_sumM (n j))]
    simp only [fun j => fdM_sum (n j), fun j k => fdM_const_smul (eps E i j k)
      (nice_fd2 hb j.succ 0 k.succ)]
    rfl
  have sp (i j k : Fin 3) :
      fdM (fun y => fd2 b y j.succ 0 k.succ) x i.succ -
      fdM (fun y => fd2 b y i.succ 0 k.succ) x j.succ =
      (2 : E) • (∑ p : Fin 3, (-eps E i j p) • fd2 b x p.succ 0 k.succ) := by
    rw [comm_fd2 hb, sum4, conn_t1, zero_smul, zero_add]
    simp only [conn_sp]
  unfold compS
  rw [fdM_sum (fun _ => nice_fd2 hb _ _ _)]
  simp only [t, r, Finset.sum_sub_distrib]
  rw [sub_sub, eq_sub_iff_add_eq, add_eq_left]
  tensor_linear [sp, eps_skew E, eps_rot E, eps_eps E]
end Exterior

section Ready

variable [Spots F E] [Streets F] [Cal.Circle F]

/-- A frame two-form representing a curvature field, with the latter
having cyclic symmetry at x. -/
structure Ready (b : V4 F → Form2 E) (R : V4 F → R4 E) (x : V4 F) : Prop where
  hz : z x ≠ 0
  nice : nice2 b x
  skew : ∀ᶠ y in hood x, Skew2 (b y)
  proper : ∀ᶠ y in hood x, ∀ i j, Proper y (b y i j)
  proj : ∀ᶠ y in hood x, ∀ i j, project y (b y i j) = leaf (R y) i j
  cyclic : ∀ a i j k, R x a i j k + R x a j k i + R x a k i j = 0

namespace Ready

variable [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [City F]
variable {b : V4 F → Form2 E} {R : V4 F → R4 E} {x} (h : Ready b R x)
include h

lemma proper_at (i j) : Proper x (b x i j) := (hood_self h.proper :) i j

lemma proj_at (i j) : project x (b x i j) = leaf (R x) i j := (hood_self h.proj :) i j

variable [Laws F E]

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] in
lemma skew_fd (i j k) : (fd2 b x i j k)ᵀ = -fd2 b x i j k := by
  unfold fd2
  rw [← fdM_t, ← fdM_neg (h.nice j k)]
  exact fdM_congr (h.nice j k).transpose (h.skew.mono fun _ g => g.1 j k) i

variable [Laws F F] [CircleLaw F] [Hyp.API]

lemma fd_hor (i j k) :
    fd2 b x i j k *ᵥ X E x + b x j k *ᵥ (loft E x).col i = 0 := by
  rw [← fd_X h.hz, fd2, ← fdV_mulVec (h.nice j k) (nice_X h.hz)]
  ext a
  exact (fd_congr (((h.nice j k).mulVec (nice_X h.hz)) a)
    (h.proper.mono fun _ g => congrFun (g j k).hor a) i).trans (fd_const ..)

lemma proper_ext (i j k) : Proper x (ext2 b x i j k) := by
  let := Algebra.charZero_of_charZero F E
  have sk (i j) : (b x i j)ᵀ = -b x i j := (h.proper_at i j).skew
  have sk' : (ext2 b x i j k)ᵀ = -ext2 b x i j k := by
    tensor_linear unfolding [ext2, cd2] [h.skew_fd, sk]
  refine ⟨sk', loft_zero h.hz _ (by tensor_linear [sk']) ?_⟩
  have proj0 (i j) := h.proj_at i j
  simp only [project_eq] at proj0
  have cd_hor (i j k) :
      cd2 b x i j k *ᵥ X E x + b x j k *ᵥ (loft E x).col i = 0 := by
    tensor_linear unfolding [cd2] [h.fd_hor, fun i j => (h.proper_at i j).hor]
  apply smul_right_injective _ (Z_ne E h.hz)
  tensor_linear unfolding [ext2, leaf] [cd_hor, proj0, h.cyclic]

lemma proper_S : Proper x (compS b x) := compS_ext h.skew ▸ h.proper_ext 1 2 3
lemma proper_R (i) : Proper x (compR b x i) := by
  rw [compR_ext h.nice h.skew]
  exact h.proper_ext ..

end Ready
end Ready

section Change

def sheet (b : V4 F → Form2 E) (p q : Fin 5) : Disk F E :=
  fun x => of fun i j => b x i j p q

/-- Switch spacetime slots to frame. -/
def switch (b : V4 F → Form2 E) (x : V4 F) : Form2 E :=
  of fun i j => of fun p q => toFrame (sheet b p q) x i j

variable {b : V4 F → Form2 E} {x : V4 F}

lemma switch_eval [CharZero E] (b : V4 F → Form2 E) (x) (i j) :
    switch b x i j = eval2 (b x) ((fr E x).col i) ((fr E x).col j) := by
  tensor_linear unfolding [switch, sheet, toFrame, eval2]

lemma switch_skew [CharZero E] (hs : Skew2 (b x)) : Skew2 (switch b x) := by
  have t (i j) : (b x i j)ᵀ = -b x i j := hs.1 i j
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · unfold Skew
    tensor_linear unfolding [switch, sheet, toFrame] [t]
  · tensor_linear unfolding [switch, sheet, toFrame] [hs.2]

lemma switch_add (b c : V4 F → Form2 E) : switch (b + c) = switch b + switch c := by
  have sh (p q x) : sheet (b+c) p q x = sheet b p q x + sheet c p q x := rfl
  funext x
  ext i j p q
  simp [switch, toFrame, sh, add_mul, mul_add]

variable [Spots F E]

omit [Field F] [Field E] [Algebra F E] in
lemma nice_sheet (hb : nice2 b x) (p q) : niceM (sheet b p q) x :=
  fun i j => hb i j p q

lemma cd2_sheet [CharZero E] (b : V4 F → Form2 E) (x) (i j k p q) :
    cd2 b x i j k p q = cd (sheet b p q) x i j k := by
  have f : fd2 b x i j k p q = fdM (sheet b p q) x i j k := rfl
  tensor_linear unfolding [cd2, cd, sheet] [f]

def exterior (b : V4 F → Form2 E) (x : V4 F) (i j k : Fin 4) : M5 E :=
  d0 (fun y => b y j k) x i + d0 (fun y => b y k i) x j + d0 (fun y => b y i j) x k

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API] [Laws F E]

lemma nice_switch (hb : nice2 b x) : nice2 (switch b) x :=
  fun i j p q => (((nice_fr E x).transpose.mul (nice_sheet hb p q)).mul (nice_fr E x)) i j

variable [Algebra ℚ E] [Collar.Theory]

open Ext.EE.Spot

omit [Cal.Circle F] [CircleLaw F] [Hyp.API] in
lemma exterior_sheet (hs : Skew2 (b x)) (i j k p q) :
    exterior b x i j k p q =
      nabla (base E) (sheet b p q) x i j k +
      nabla (base E) (sheet b p q) x j k i +
      nabla (base E) (sheet b p q) x k i j := by
  let := Algebra.charZero_of_charZero F E
  change dm (sheet b p q) x i j k + dm (sheet b p q) x j k i + dm (sheet b p q) x k i j = _
  tensor_linear unfolding [nabla, EE.nabla, sheet] [hs.2, base_christ_symm E x]

lemma ext_switch (hb : nice2 b x) (hs : Skew2 (b x)) (i j k) :
    ext2 (switch b) x i j k = ∑ l, ∑ m, ∑ n,
      (fr E x l i * fr E x m j * fr E x n k) • exterior b x l m n := by
  let := Algebra.charZero_of_charZero F E
  have e (p q) : sheet (switch b) p q = toFrame (sheet b p q) := rfl
  ext p q
  simp only [ext2, Matrix.add_apply, cd2_sheet, e, cd_frame (nice_sheet hb p q)]
  tensor_linear [exterior_sheet hs]

lemma switch_closed (hb : nice2 b x) (hs : Skew2 (b x)) :
    Closed b x ↔ ∀ i j k, ext2 (switch b) x i j k = 0 := by
  let := Algebra.charZero_of_charZero F E
  change (∀ i j k, exterior b x i j k = 0) ↔ _
  constructor
  · intro h i j k; simp [ext_switch hb hs, h]
  · intro h i j k
    have back : exterior b x i j k = ∑ l, ∑ m, ∑ n,
        (cofr E x l i * cofr E x m j * cofr E x n k) • ext2 (switch b) x l m n := by
      tensor_linear [ext_switch hb hs, fr_co E x]
    simp [back, h]

end Change
end

/-! ## Closure criterion -/

section

open Matrix Cal Ext FG WAction Filter
open Collar (V4 M4 z put tail)
open Hyp (V5 M5 eta η4)
open WCart.Frame

variable {F E : Type} [Field F] [Field E] [Algebra F E]

def ric (H : Disk F E) (x : V4 F) : R4 E :=
  Z E x • EE.kul η4 (schFrame H x)

def flow [Cal.Circle F] (H : Disk F E) (W : V4 F → R4 E) : V4 F → Form2 E :=
  switch (flux H W)

variable {H : Disk F E} {W : V4 F → R4 E} {x : V4 F} {χ : E}

section Encode

lemma flow_split [Cal.Circle F] (H : Disk F E) (W : V4 F → R4 E) :
    flow H W = flow 0 W + flow H 0 := by
  unfold flow
  rw [← switch_add]
  congr 1
  funext y
  simp [flux, ← fluxAt_add]

lemma ric_zero : ric (0 : Disk F E) = 0 := by
  funext x i j k l
  simp [ric, EE.kul, schFrame, sch, EE.pair]

lemma zero_w : IsW (0 : R4 E) := by
  constructor <;> simp

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma proj_flow (hz : z x ≠ 0) (hw : IsW (W x)) (i j) :
    project x (flow H W x i j) = leaf ((W + ric H) x) i j := by
  let := Algebra.charZero_of_charZero F E
  have he (k l) :
      Z E x • ((ee E x)ᵀ * flux H W x k l * ee E x) =
      leaf (full x (H x) (W x)) k l := by
    simp only [flux, fluxAt, of_apply]
    rw [push_ee hz (full_left x _ hw _ _), smul_inv_smul₀ (Z_ne E hz)]
    rfl
  have hf : pull (fr E x) (full x (H x) (W x)) = (W + ric H) x := by
    have hf : pull (fr E x) (disk x (W x)) = W x := frameR_disk ..
    rw [fullZ, pull_add, hf, pull_smul, ric_eq, pull_kul, fr_metric]
    rfl
  rw [project_eq, ← hf]
  tensor_linear unfolding [flow, switch, sheet, toFrame, loft, leaf, pull] [he]

lemma hor_flow (hz : z x ≠ 0) (hw : IsW (W x)) (i j) :
    flow H W x i j *ᵥ X E x = 0 := by
  let := Algebra.charZero_of_charZero F E
  tensor_linear unfolding [flow, switch, sheet, toFrame, flux] [flux_X hz (H x) hw]

variable [Spots F E] [Laws F E] [Collar.Theory]

lemma ready_flow (hx : 0 < z x) (h : SymSide H x) (nw : niceR W x)
    (hw : ∀ᶠ y in hood x, IsW (W y)) :
    Ready (flow H W) (W + ric H) x := by
  let := Algebra.charZero_of_charZero F E
  have hz := (Collar.nice_z x).eventually_ne hx.ne'
  have sk : ∀ᶠ y in hood x, Skew2 (flow H W y) :=
    hw.mono fun y wy => switch_skew (skew_flux y _ wy)
  refine ⟨hx.ne', nice_switch (nice_flux h.nice nw), sk, ?_, ?_, ?_⟩
  · filter_upwards [sk, hz, hw] with y sy z w i j
    exact ⟨sy.1 i j, hor_flow z w i j⟩
  · filter_upwards [hz, hw] with y z w using proj_flow z w
  · tensor_linear unfolding [ric, EE.kul] [(hood_self hw).cyclic, eta4_symm (E := E),
      ((sym_sch h).isSymm hx.le).apply]

lemma ready_ric (hx : 0 < z x) (h : SymSide H x) :
    Ready (flow H 0) (ric H) x := by
  simpa only [zero_add] using ready_flow (W := 0) hx h
    (fun _ _ _ _ => nice_const 0) (Eventually.of_forall fun _ => zero_w)

lemma ready_w (hx : 0 < z x) (nw : niceR W x)
    (hw : ∀ᶠ y in hood x, IsW (W y)) :
    Ready (flow 0 W) W x := by
  simpa only [ric_zero, add_zero] using ready_flow (H := 0) hx
    ⟨niceM.const 0, Eventually.of_forall fun _ => by simp [Matrix.IsSymm]⟩ nw hw
end Encode

section Chiral

variable [Spots F E]

def lhs (χ : E) (W : V4 F → R4 E) (x : V4 F) : RHS E :=
  dirac χ (chiral χ (W x)) (fdM (fun y => chiral χ (W y)) x)

variable [Streets F] [Spots F F] [Laws F E]

lemma fdV_const_smul {α : Type} {f : V4 F → α → E} (c : E) (nf : niceV f x) (a) :
    fdV (fun y => c • f y) x a = c • fdV f x a := by
  ext i
  exact fd_cmul c (nf i) a

lemma fd_stf {c : V4 F → M3 E} (nc : niceM c x)
    (hc : ∀ᶠ y in hood x, Stf (c y)) (a) : Stf (fdM c x a) := by
  refine ⟨fdM_congr nc.transpose (hc.mono fun _ h => h.1) a, ?_⟩
  change ∑ i, fd (fun y => c y i i) x a = 0
  rw [← fd_sum (fun i => nc i i)]
  exact (fd_congr (nice_sum fun i => nc i i)
    (hc.mono fun _ h => stf_tr h) a).trans (fd_const ..)

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
  [Cal.Circle F] [CircleLaw F] [Hyp.API] [Algebra ℚ E] [Collar.Theory] [EE.Theory]
variable {b : V4 F → Form2 E}

lemma rho_w [DiracTheory] (h : Ready b W x) (hc : χ ^ 2 = -1)
    (nw : niceR W x) (hw : ∀ᶠ y in hood x, IsW (W y)) :
    rho χ x (compS b x) = χ • (lhs χ W x).2 ∧
      ∀ i, rho χ x (compR b x i) = χ • (fullR χ (lhs χ W x)).col i := by
  let := Algebra.charZero_of_charZero F E
  let c (y) := chiral χ (W y)
  have stf : ∀ᶠ y in hood x, Stf (c y) := hw.mono fun _ g => chiral_stf g χ
  have nc : niceM c x := nice_chiral χ nw
  have t (i : Fin 3) :
      (fun y => rho χ y (b y 0 i.succ)) =ᶠ[hood x] (fun y => (c y).col i) :=
    h.proj.mono fun y eq => (congrArg (sel χ) (eq ..)).trans (sel_leaf_t ..)
  have s (i : Fin 3) :
      (fun y => rho χ y (b y (fstC i).succ (sndC i).succ)) =ᶠ[hood x]
        (fun y => χ • (c y).col i) := by
    filter_upwards [h.proj, hw] with y eq wy
    exact (congrArg (sel χ) (eq ..)).trans (sel_leaf_s wy hc i)
  have tv (i : Fin 3) : rho χ x (b x 0 i.succ) = (c x).col i := (hood_self (t i) :)
  have td (i : Fin 3) (a) : rho χ x (fd2 b x a 0 i.succ) =
      (fdM c x a).col i + shift χ (phase E x) a *ᵥ (c x).col i :=
    rho_fd h.hz hc (h.nice _ _) (h.proper_at _ _) (t i) a
  have sd (i : Fin 3) (a) : rho χ x (fd2 b x a (fstC i).succ (sndC i).succ) =
      χ • (fdM c x a).col i + shift χ (phase E x) a *ᵥ (χ • (c x).col i) := by
    rw [fd2, rho_fd h.hz hc (h.nice _ _) (h.proper_at _ _) (s i),
      fdV_const_smul (f := fun y => (c y).col i) _ (nc.transpose i)]
    rfl
  constructor
  · simp only [compS, map_sum, sd]
    exact dirac_s _ (hood_self stf :) (fd_stf nc stf)
  · intro i
    simp only [compR, map_sub, map_sum, map_smul, sd, td, tv]
    exact dirac_r _ (hood_self stf :) (fd_stf nc stf) hc _

end Chiral

section Cotton

def low (d : V4 E) (R : R4 E) (i j k : Fin 4) : M4 E := of fun a b =>
  2 * d i * R a b j k + d a * R i b j k + d b * R a i j k -
    η4 i a * (∑ p, d p * R p b j k) -
    η4 i b * (∑ p, d p * R a p j k)

def part (Z : E) (T : M4 E) (T' : Fin 4 → M4 E) (d : V4 E) (i j k : Fin 4) : M4 E :=
  Z • leaf (EE.kul η4 (T' i)) j k + low d (EE.kul η4 T) i j k

lemma cotton [CharZero E] (Z : E) {T : M4 E} (ht : T.IsSymm) (T' : Fin 4 → M4 E)
    {d : V4 E} (hd : η4 *ᵥ d = d) (L : Fin 4 → M4 E)
    (hl : ∀ a i j, L a i j =
      Z * (T' i a j - T' j a i) + 3 * (d i * T a j - d j * T a i) -
      (η4 a i * (T *ᵥ d) j - η4 a j * (T *ᵥ d) i))
    (i j k) :
    part Z T T' d i j k + part Z T T' d j k i + part Z T T' d k i j = cur L i j k := by
  tensor_linear unfolding [part, low, leaf, EE.kul, cur, wedge]
    [hl, ht.apply, hd, (eta4_symm (E := E)).apply]

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API] [Spots F E] [Laws F E] [Collar.Theory]

lemma fd_ric (h : niceM H x) (i j k) :
    fdM (fun y => leaf (ric H y) j k) x i =
      d E x i • leaf (EE.kul η4 (schFrame H x)) j k +
      Z E x • leaf (EE.kul η4 (fdM (schFrame H) x i)) j k := by
  have t := nice_schFrame h
  have n (a b j k) := (nice_const (η4 a j)).mul (t b k)
  have m (a b) := ((n a b j k).sub (n b a j k)).sub (n a b k j)
  have nz : nice (Z E) x := nice_map (Collar.nice_z x)
  ext a b
  simp only [fdM, ric, leaf, EE.kul, of_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.smul_apply]
  rw [fd_mul nz ((m a b).add (n ..)), fd_Z, fd_add (m a b) (n ..),
    fd_sub ((n ..).sub (n ..)) (n ..), fd_sub (n ..) (n ..)]
  simp only [fun c a b => fd_cmul c (t a b)]

variable [Algebra ℚ E] [EE.Theory] {b : V4 F → Form2 E} (r : Ready b (ric H) x)
include r

lemma proj_cd_ric (h : niceM H x) (i j k) :
    project x (cd2 b x i j k) =
    part (Z E x) (schFrame H x) (cd (schFrame H) x) (d E x) i j k := by
  let := Algebra.charZero_of_charZero F E
  have p : (fun y => project y (b y j k)) =ᶠ[hood x] (fun y => leaf (ric H y) j k) :=
    r.proj.mono fun _ g => g j k
  simp only [cd2, map_sub, map_sum, map_smul, r.proj_at]
  rw [fd2, project_fd_of_eq r.hz (r.nice j k) (r.proper_at ..) p, fd_ric h]
  tensor_linear unfolding [twist, twistOne, spinPair, part, cd, low, ric, leaf, EE.kul]
    [phase_d (E := E) r.hz, conn_eta (E := E) i => [0,1]]

lemma proj_ext_ric (hx : 0 < z x) (h : SymSide H x) (i j k) :
    project x (ext2 b x i j k) = cur (hook H x) i j k := by
  let := Algebra.charZero_of_charZero F E
  simp only [ext2, map_add, proj_cd_ric r h.nice]
  exact cotton _ ((sym_sch h).isSymm hx.le) _ (d_dual E x) _ (src_eq H x) i j k

lemma rho_ric (hc : χ ^ 2 = -1) (hx : 0 < z x) (h : SymSide H x)
    (hd : divC z (base E) H x = 0) :
    rho χ x (compS b x) = (-χ) • (source χ H x).2 ∧
      ∀ i, rho χ x (compR b x i) = (-χ) • (fullR χ (source χ H x)).col i := by
  let := Algebra.charZero_of_charZero F E
  constructor
  · change sel χ (project x _) = (-χ) • χ • curS χ (hook H x)
    rw [compS_ext r.skew, proj_ext_ric r hx h, smul_smul, neg_mul, ← sq, hc, neg_neg, one_smul]
    rfl
  · intro i
    change sel χ (project x _) = _
    rw [compR_ext r.nice r.skew, proj_ext_ric r hx h]
    exact congrArg (fun A => Matrix.col A i) ((is_hook hx.le h hd).rhs_R hc)
end Cotton

section Closure

lemma ch_ne (hc : χ ^ 2 = -1) : χ ≠ 0 := by
  intro hz
  exact neg_ne_zero.mpr one_ne_zero (by rw [← hc, hz, sq, mul_zero])

variable [LinearOrder F] [IsStrictOrderedRing F] [Streets F] [Spots F F]
  [City F] [Laws F F] [Cal.Circle F] [CircleLaw F] [Hyp.API] [Spots F E] [Laws F E]
  [Collar.Theory] [Algebra ℚ E] [EE.Theory] [DiracTheory]
  (hx : 0 < z x) (h : SymSide H x) (hd : divC z (base E) H x = 0)
  (nw : niceR W x) (hw : ∀ᶠ y in hood x, IsW (W y))
include hx h hd nw hw

lemma rho_zero_iff (hc : χ ^ 2 = -1) :
    (rho χ x (compS (flow H W) x) = 0 ∧
      ∀ i, rho χ x (compR (flow H W) x i) = 0) ↔
    ChiralEq χ H W x := by
  have u := ready_w hx nw hw
  have r := ready_ric hx h
  have f := ready_flow hx h nw hw
  have split (i j k) :
      ext2 (flow H W) x i j k = ext2 (flow 0 W) x i j k + ext2 (flow H 0) x i j k := by
    rw [flow_split H W]
    exact ext_add u.nice r.nice ..
  obtain ⟨ws,wr⟩ := rho_w u hc nw hw
  obtain ⟨rs,rr⟩ := rho_ric r hc hx h hd
  have s : compS (flow H W) x = compS (flow 0 W) x + compS (flow H 0) x := by
    rw [compS_ext f.skew, compS_ext u.skew, compS_ext r.skew, split]
  have t (i) : compR (flow H W) x i = compR (flow 0 W) x i + compR (flow H 0) x i := by
    rw [compR_ext f.nice f.skew, compR_ext u.nice u.skew, compR_ext r.nice r.skew, split]
  simp only [s, t, map_add, ws, wr, rs, rr, neg_smul, ← sub_eq_add_neg, sub_eq_zero,
    (smul_right_injective _ (ch_ne hc)).eq_iff]
  change _ ↔ lhs χ W x = source χ H x
  exact ⟨fun p => fullR_ext (χ := χ) p.1 (Matrix.ext fun i j => congrFun (p.2 j) i),
    fun e => by simp [e]⟩

theorem closed_criterion (hc : χ ^ 2 = -1) :
    Closed (flux H W) x ↔ ChiralEq χ H W x ∧ ChiralEq (-χ) H W x := by
  let := Algebra.charZero_of_charZero F E
  have f := ready_flow hx h nw hw
  rw [← rho_zero_iff hx h hd nw hw hc,
      ← rho_zero_iff hx h hd nw hw ((neg_sq χ).trans hc),
      switch_closed (nice_flux h.nice nw) (skew_flux x _ (hood_self hw :))]
  change (∀ i j k, ext2 (flow H W) x i j k = 0) ↔ _
  rw [ext_zero_iff f.nice f.skew]
  refine ⟨fun ⟨s,r⟩ => by simp [s, r], ?_⟩
  rintro ⟨⟨p,u⟩, q,v⟩
  exact ⟨f.proper_S.zero f.hz hc p q, fun i => (f.proper_R i).zero f.hz hc (u i) (v i)⟩

end Closure

section Compatibility

variable [Streets F] [Spots F F] [Spots F E] [Laws F E]
variable {g : V4 F → RHS E}

lemma nice_fullR (χ : E) (ng : niceRHS g x) :
    niceM (fun y => fullR χ (g y)) x :=
  fun i k => (ng.1 i k).add ((nice_const _).mul
    (nice_sum (s := Finset.univ) fun j => (nice_const (eps E i j k)).mul (ng.2 j)))

lemma fd_fullR (χ : E) (ng : niceRHS g x) (i a) :
    fdV (fun y => (fullR χ (g y)).col i) x a =
      (fullR χ (fdB g x a)).col i := by
  ext p
  have n (j) := (nice_const (eps E p j i)).mul (ng.2 j)
  simp only [fdV, col, fullR, rCore, ax, transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    of_apply, smul_eq_mul]
  rw [fd_add (ng.1 p i) ((nice_const _).mul (nice_sum n)), fd_cmul _ (nice_sum n),
    fd_sum n]
  simp only [fun j => fd_cmul (eps E p j i) (ng.2 j)]
  rfl

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F]
  [Cal.Circle F] [CircleLaw F] [Hyp.API]

lemma nice_compat (χ : E) (ng : niceRHS g x) :
    niceV (fun y => compat χ (g y) (fdB g y)) x := by
  intro i
  have a := nice_sum (s := Finset.univ) fun j : Fin 3 => nice_fd (ng.1 j i) j.succ
  have b (j k : Fin 3) := nice_fd (ng.2 k) j.succ
  exact (a.sub (nice_fd (ng.2 i) 0)).sub ((nice_const _).mul
    (((b _ _).sub (b _ _)).add ((nice_const _).mul (ng.2 i))))

variable [Collar.Theory] [Algebra ℚ E] [EE.Theory]

lemma compat_zero {b : V4 F → Form2 E} {R : V4 F → R4 E}
    (r : Ready b R x) (hc : χ ^ 2 = -1) (ng : niceRHS g x)
    (st : ∀ᶠ y in hood x, Stf (g y).1)
    (h : ∀ᶠ y in hood x,
      rho χ y (compS b y) = (-χ) • (g y).2 ∧
      ∀ i, rho χ y (compR b y i) = (-χ) • (fullR χ (g y)).col i) :
    compat χ (g x) (fdB g x) = 0 := by
  let := Algebra.charZero_of_charZero F E
  have ds : rho χ x (fdM (compS b) x 0) =
      (-χ) • ((fdB g x 0).2 + shift χ (phase E x) 0 *ᵥ (g x).2) := by
    rw [rho_fd r.hz hc (nice_compS r.nice) r.proper_S (h.mono fun y hy => hy.1),
      fdV_const_smul _ ng.2, mulVec_smul, smul_add]
    rfl
  have dr (i) : rho χ x (fdM (fun y => compR b y i) x i.succ) =
      (-χ) • ((fullR χ (fdB g x i.succ)).col i +
        shift χ (phase E x) i.succ *ᵥ (fullR χ (g x)).col i) := by
    have n : niceV (fun y => (fullR χ (g y)).col i) x := (nice_fullR χ ng).transpose i
    rw [rho_fd r.hz hc (nice_compR r.nice i) (r.proper_R i) (h.mono fun y hy => hy.2 i),
      fdV_const_smul _ n, fd_fullR χ ng, mulVec_smul, smul_add]
  rw [← neg_eq_zero, ← compat_shift (phase E x) (hood_self st :)
    (fun a => (fd_stf ng.1 st a).1), sub_eq_zero]
  apply smul_right_injective _ (neg_ne_zero.mpr (ch_ne hc))
  dsimp only
  rw [← ds, exterior_squared r.nice, map_sum, Finset.smul_sum]
  simp only [dr]

theorem compat_src (hc : χ ^ 2 = -1) (hx : 0 ≤ z x) (h : SymSide H x)
    (hd : ∀ᶠ y in side x, divC z (base E) H y = 0) :
    Stf (source χ H x).1 ∧ compat χ (source χ H x) (fdB (source χ H) x) = 0 := by
  let := Algebra.charZero_of_charZero F E
  have e : ∀ᶠ y in side x, 0 < z y ∧ SymSide H y ∧ divC z (base E) H y = 0 :=
    side_pos.and ((h.eventually.filter_mono side_le).and hd)
  have s : ∀ᶠ y in side x, Stf (source χ H y).1 :=
    e.mono fun _ ⟨hy,h,d⟩ => (is_hook hy.le h d).rhs_stf χ
  have n := nice_source χ h.nice
  have t : nice (fun y => (source χ H y).1.trace) x :=
    nice_sum (s := Finset.univ) fun i => n.1 i i
  refine ⟨⟨side_eqM n.1.transpose n.1 hx (s.mono fun _ hs => hs.1),
    side_eq t (nice_const 0) hx (s.mono fun _ hs => hs.2)⟩,
    side_eqV (nice_compat χ n) (niceV.const 0) hx ?_⟩
  filter_upwards [e, side_hood s, side_hood e] with y hy st ee
  apply compat_zero (ready_ric hy.1 hy.2.1) hc (nice_source χ hy.2.1.nice) st
  exact ee.mono fun _ ⟨hw,h,d⟩ => rho_ric (ready_ric hw h) hc hw h d

end Compatibility

theorem theory [DiracTheory] [WAction.Theory] [EE.Theory] [Collar.Theory] [Hyp.API] :
    FluxTheory where
  pull_isW := border_isW
  pull_pack := border_pack
  reflects_iff := reflects_chiral
  srcCurl_trace hx h hd := (is_hook hx h hd).trace_split
  srcCurl_cyclic := cyclic_src
  compat_source := compat_src
  fluxMatch_source := flux_match
  fluxAt_valid := valid
  fluxAt_trace := flux_trace _
  closed_iff hc hx h hd nw hw := closed_criterion hx h hd nw hw hc
  fluxAt_pull τ x H W ho := (covariance x τ ho).1 H W
  seed_solves := seed_result
  seedAt_pull τ x a ho := (covariance x τ ho).2 a
  skewConst_deriv hp _ _ := Radius.dotSkew hp.ne'
  seed_radial hp _ := Radius.radial hp.ne'
  extract_nice := extract_smooth
  extract_isW := extract_w
  corner_law := Cartan.corner_law
  form_nice := form_regular
  form_identity hx ho hh hH eqn :=
    identity_result hx ho hh hH eqn (extract_smooth ho).2.1
  seed_form := seed_left
  generator_rate _ := rate_eq ..
  seed_d0 := gauge_result
  gaugeConst_deriv hp hr hw := Radius.dotGauge (z_ray hw hp hr) hp.ne'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WCart.Cartan.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WCart.Cartan
