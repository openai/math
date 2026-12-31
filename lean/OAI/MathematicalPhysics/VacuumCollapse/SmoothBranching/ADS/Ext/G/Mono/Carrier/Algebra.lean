module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Waves.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Transport along a pulse ruling: algebra

Payloads and scaling. Common formulas for covariant vectors and two-tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open ZoomCalc Set Waves
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open EE.Spot Cal
open Tint (wash)

@[expose] def kappa (g : X → RM) (θ : X → X) (x : X) : X :=
  (g x)⁻¹ *ᵥ θ x

@[expose] def spin (g : X → RM) (x v : X) : RM :=
  Matrix.of fun j i => ∑ k, v k * christ g x i k j

@[expose] def divergence (g : X → RM) (θ : X → X) (x : X) : K :=
  ∑ i, ∑ j, (g x)⁻¹ i j * nablaCov g θ x i j

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

structure Hold (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] where
  tr : (X → RM) → (X → X) → (X → A) → X → A
  rho : RM →ₗ[K] A →ₗ[K] A
  bound {B : RM} {R : K} : 0 ≤ R → (∀ i j, |B i j| ≤ R) →
    ∀ a, size (rho B a) ≤ 8 * R * size a
  eq {x : X} {g : X → RM} {θ : X → X} {h : X → A} :
    niceM g x → (g x).IsSymm → niceV θ x → HolAt h x →
    tr g θ h x = divergence g θ x • h x +
      (2:K) • (difZ h x (kappa g θ x) - rho (spin g x (kappa g θ x)) (h x))

variable {x : X} {g : X → RM} {θ : X → X}

/-- Change to radial parametrization (`v` points in the increasing z direction).
The scalar factor S is used to replace the divergence by a simpler expression. -/
structure Frame (g : X → RM) (θ : X → X) (x v : X) (S : X → K) (E β : K) : Prop where
  kap : kappa g θ x = E • v
  regular : HolAt S x
  fac : S x ≠ 0
  speed : E ≠ 0
  log_deriv :
    S x * divergence g θ x + 2 * E * difZ S x v = 2 * E * S x * β

/-- Right hand side for the normalized transport equation along the ruling. -/
@[expose] def Hold.W (p : Hold A) (B : RM) (β c : K) (f h : A) : A :=
  p.rho B h - β • h + c • f

lemma Hold.lip [GenericTheory] (p : Hold A) {B : RM} {R : K}
    (hr : 0 ≤ R) (hb : ∀ i j, |B i j| ≤ R) (β c : K) (f h k : A) :
    size (p.W B β c f h - p.W B β c f k) ≤ (8*R + |β|) * size (h-k) := by
  rw [W, W, add_sub_add_right_eq_sub, sub_sub_sub_comm, ← map_sub, ← smul_sub,
      sub_eq_add_neg (p.rho _ _), add_mul]
  refine (Cart.size_add_le ..).trans (add_le_add (p.bound hr hb _) ?_)
  rw [Cart.size_neg, Cart.size_smul]

lemma spin_smul (g : X → RM) (x v : X) (e : K) :
    spin g x (e • v) = e • spin g x v := by
  ext
  simp [spin, Finset.mul_sum, mul_assoc]

open Filter in
lemma Hold.transport [ArcTheory] (p : Hold A)
    (hg : niceM g x) (hs : (g x).IsSymm) (ht : niceV θ x)
    {v : X} {S : X → K} {E β : K} (fr : Frame g θ x v S E β)
    {h y : X → A} (hy : HolAt y x) (e : h =ᶠ[nhdsZ x] fun u => S u • y u) (f : A) :
    p.tr g θ h x = f ↔ difZ y x v = p.W (spin g x v) β ((2*E*S x)⁻¹) f (y x) := by
  have hh := (fr.regular.smul hy).congr e.symm
  have hn : 2*E*S x ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) fr.speed) fr.fac
  have d :
      p.tr g θ h x - f = (2*E*S x) •
        (difZ y x v - p.W (spin g x v) β ((2*E*S x)⁻¹) f (y x)) := by
    rw [p.eq hg hs ht hh, fr.kap, hh.difZ_dir_smul, difZ_congr e v,
      fr.regular.difZ_smul hy, eq_of_eventuallyEq_nhdsZ e, spin_smul, map_smul,
      map_smul, LinearMap.smul_apply, W, sub_add_eq_sub_sub, smul_sub (2*E*S x), smul_inv_smul₀ hn]
    linear_combination (norm := module) fr.log_deriv • (y x)
  rw [← sub_eq_zero, d, smul_eq_zero, or_iff_right hn, sub_eq_zero]

open Filter in
lemma Hold.zero (p : Hold A)
    (hg : niceM g x) (hs : (g x).IsSymm) (ht : niceV θ x)
    {h : X → A} (e : h =ᶠ[nhdsZ x] fun _ => 0) :
    p.tr g θ h x = 0 := by
  rw [p.eq hg hs ht (.congr (.const _) e.symm), eq_of_eventuallyEq_nhdsZ e, difZ_congr e]
  simp

private def rhoV : RM →ₗ[K] V →ₗ[K] V :=
  LinearMap.mk₂ K (fun B a i => ∑ j, B i j • a j)
    (by intros; ext1; simp only [Matrix.add_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib])
    (by intros; ext1; simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.smul_sum,
        mul_smul])
    (by intros; ext1; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])
    (by intro c B a; ext1; simp only [Pi.smul_apply, Finset.smul_sum, smul_comm c])

private def rhoM : RM →ₗ[K] M →ₗ[K] M :=
  LinearMap.mk₂ K (fun B a => Matrix.of fun i j =>
      (∑ l, B i l • a l j) + ∑ l, B j l • a i l)
    (by intros; ext1; simp only [Matrix.add_apply, Matrix.of_apply, add_smul,
        Finset.sum_add_distrib]; abel)
    (by intros; ext1; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_smul,
        smul_add, Finset.smul_sum])
    (by intros; ext1; simp only [Matrix.add_apply, Matrix.of_apply, smul_add,
        Finset.sum_add_distrib]; abel)
    (by intro c B a; ext1; simp only [Matrix.smul_apply, Matrix.of_apply, smul_add,
        Finset.smul_sum, smul_comm c])

private lemma entry {a : V} {r : X} {R S : K} (hR : 0 ≤ R)
    (hr : ∀ i, |r i| ≤ R) (j : Cart.Index KC)
    (ha : ∀ i, |Cart.coord (a i) j| ≤ S) :
    |Cart.coord (∑ i, r i • a i) j| ≤ 4 * R * S := by
  rw [map_sum, Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [mul_assoc]
  have : 4 * (R*S) = ∑ _ : Fin 4, R*S := by simp
  rw [this]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul (hr i) (ha i) (abs_nonneg _) hR

private lemma boundV [GenericTheory] {B : RM} {R : K} (hR : 0 ≤ R)
    (hr : ∀ i j, |B i j| ≤ R) (a : V) :
    size (rhoV B a) ≤ 8 * R * size a := by
  have ha := Cart.size_nonneg a
  refine Cart.size_le_iff.mpr ⟨by positivity, ?_⟩
  rintro ⟨i, z⟩
  refine (entry (a:=a) (S:=size a) hR (hr i) z fun j =>
      (by exact Cart.abs_coord_le_size a (⟨j,z⟩ : Cart.Index V))).trans ?_
  gcongr; norm_num

private lemma boundM [GenericTheory] {B : RM} {R : K} (hR : 0 ≤ R)
    (hr : ∀ i j, |B i j| ≤ R) (a : M) :
    size (rhoM B a) ≤ 8 * R * size a := by
  have ha := Cart.size_nonneg a
  refine Cart.size_le_iff.mpr ⟨by positivity, ?_⟩
  rintro ⟨i, j, z⟩
  change |Cart.coord ((∑ l, B i l • a l j) + ∑ l, B j l • a i l) z| ≤ _
  rw [map_add, Pi.add_apply, show (8:K) = 4 + 4 by norm_num, add_mul, add_mul]
  apply (abs_add_le ..).trans
  exact add_le_add
    (entry (a:=fun l => a l j) hR (hr i) z fun l =>
      (by exact Cart.abs_coord_le_size a (⟨l,j,z⟩ : Cart.Index M)))
    (entry (a:=fun l => a i l) hR (hr j) z fun l =>
      (by exact Cart.abs_coord_le_size a (⟨i,l,z⟩ : Cart.Index M)))

private lemma coe_smul {Z : Type} [AddCommGroup Z] [Module K Z] [Module KC Z]
    [IsScalarTower K KC Z] (a : K) (z : Z) : (a : KC) • z = a • z :=
  algebraMap_smul KC a z

private lemma amap (x : K) : algebraMap K KC x = x := rfl

private lemma sum_complex {Z : Type} [AddCommGroup Z] [Module K Z] [Module KC Z]
    [IsScalarTower K KC Z] (hs : (g x).IsSymm) (v : Fin 4 → Z) :
    (∑ i, ∑ j, ((wash g x)⁻¹ i j * wash θ x i) • v j)
      = ∑ j, kappa g θ x j • v j := by
  rw [Finset.sum_comm, show wash g x = wash (g x) from rfl,
      show wash θ x = wash (θ x) from rfl, ← wash_inv, washM, washV]
  simp only [Matrix.map_apply, kappa, Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hs.inv.apply j i, amap, ← KC.ofK_mul, coe_smul]

section
variable [Cal.ZoomTheory]

private lemma expand_complex (hg : niceM g x) (ht : niceV θ x) :
    expand (wash g) (wash θ) x = divergence g θ x := by
  rw [expand, show wash g x = wash (g x) from rfl, ← wash_inv, washM]
  simp only [Matrix.map_apply, amap, divergence, nablaCov, EE.nablaCov,
    show wash θ x = wash (θ x) from rfl, washV, christ_wash hg,
    KC.ofK_sum, KC.ofK_mul, KC.ofK_sub]
  have e : ∀ i j, dv (wash θ) x i j = dv θ x i j := by
    intro i j
    rw [show wash θ = (fun y => wash (θ y)) from rfl]
    simp only [washV]
    exact D_map (E:=KC) (ht j) i
  simp_rw [e]

private lemma entryDv (hg : niceM g x)
    (k : X) (v : X → V) (i : Fin 4) :
    (∑ j, k j • nablaCov (wash g) v x j) i =
      (∑ j, k j • dv v x j i) - rhoV (spin g x k) (v x) i := by
  simp only [Finset.sum_apply, Pi.smul_apply, nablaCov, EE.nablaCov, christ_wash hg,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  change _ = _ - ∑ l, spin g x k i l • v x l
  congr 1
  rw [Finset.sum_comm]
  simp [spin, Finset.sum_smul, ← smul_eq_mul, coe_smul]

private lemma entryDm (hg : niceM g x)
    (k : X) (h : X → M) (i m : Fin 4) :
    (∑ j, k j • nabla (wash g) h x j) i m =
      (∑ j, k j • dm h x j i m) - rhoM (spin g x k) (h x) i m := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, nabla, EE.nabla, Matrix.of_apply, christ_wash hg,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  change _ = _ - ((∑ l, spin g x k i l • h x l m) + ∑ l, spin g x k m l • h x i l)
  congr 1
  rw [Finset.sum_comm]
  simp [spin, smul_add, Finset.sum_add_distrib, Finset.sum_smul,
    ← smul_eq_mul, coe_smul]

end

section
variable [ArcTheory]

lemma difZ_D {f : X → A} (hf : HolAt f x) (v : X) :
    (∑ j, v j • D j f x) = difZ f x v := by
  simp_rw [D_zoom, ← hf.difZ_dir_smul, ← hf.difZ_dir_sum]
  congr 1
  ext
  simp [Pi.single_apply]

variable [Cal.ZoomTheory] [GenericTheory]

def holdV : Hold V where
  tr g θ := trV (wash g) (wash θ)
  rho := rhoV
  bound := boundV
  eq := by
    intro x g θ v hg hs ht hv
    rw [trV, sum_complex hs, expand_complex hg ht, coe_smul,
      show (2:KC) = ((2:K):KC) by simp, coe_smul, ← difZ_D hv]
    congr 2
    ext1 i
    rw [entryDv hg]
    simp only [dv, D_zoom, hv.difZ_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]

def holdM : Hold M where
  tr g θ := trM (wash g) (wash θ)
  rho := rhoM
  bound := boundM
  eq := by
    intro x g θ h hg hs ht hh
    rw [trM, sum_complex hs, expand_complex hg ht, coe_smul,
      show (2:KC) = ((2:K):KC) by simp, coe_smul, ← difZ_D hh]
    congr 2
    ext1 i j
    rw [entryDm hg]
    simp only [dm, Matrix.of_apply, D_zoom, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply]
    change HolAt (h : X → Fin 4 → Fin 4 → KC) x at hh
    simp_rw [(hh.apply i).difZ_apply, hh.difZ_apply]
    rfl

lemma holdV_tr : holdV.tr g θ = trV (wash g) (wash θ) := by rw [holdV]

lemma holdM_tr : holdM.tr g θ = trM (wash g) (wash θ) := by rw [holdM]

end

/-! ## The ruling density

Write `v` for the ruling derivative. Suppose kappa = E v, and a chart q with
Jacobian J sends v to w. Then

* divergence θ = E div(v) + v E + E tr(spin),
* div(v) = (div w)(q) - v(log |det J|).

So choosing S = sqrt |det J / E| leaves the scalar term
`β = ((div w)(q) + tr(spin)) / 2`.
Here div without a metric is the coordinate divergence.
-/

open Filter

section
variable [Cal.ZoomTheory] {v : X → X}

open EE.Spot.Fiber in
private lemma det_D {m : X → RM} (hm : niceM m x) (hn : (m x).det ≠ 0) (i : Fin 4) :
    D i (fun y => (m y).det) x = (m x).det * ((m x)⁻¹ * dm m x i).trace := by
  have h := Fiber.frame hm hn
  have p := h.inv.mul (h.rep.dm i)
  exact (h.rep.det.deriv i).eq (h.rep.det.mul (Rep.sum (fun j => p j j)))
    (EE.deriv_det _ h.isUnit_det)

private lemma mv {m : X → RM} (hm : niceM m x) (hv : niceV v x)
    {f : X → X} (eq : f =ᶠ[nhdsZ x] fun y => m y *ᵥ v y) (i j : Fin 4) :
    D i (fun y => f y j) x = (∑ k, dm m x i j k * v x k) + (m x * Jac v x) j i := by
  rw [← D_congr ((hm.mulVec hv) j) (eq.symm.mono fun _ e => congrFun e j)]
  simp only [Matrix.mulVec, dotProduct]
  rw [D_sum fun k => (hm j k).mul (hv k)]
  simp only [D_mul (hm j _) (hv _), Finset.sum_add_distrib]
  rfl

variable [ArcTheory]

private lemma chart_trace {q w : X → X}
    (hq : niceV q x) (hv : niceV v x) (hw : niceV w (q x))
    (hn : (Jac q x).det ≠ 0)
    (hwv : (fun y => Jac q y *ᵥ v y) =ᶠ[nhdsZ x] fun y => w (q y)) :
    difZ (fun y => (Jac q y).det) x (v x) =
      (Jac q x).det * ((Jac w (q x)).trace - (Jac v x).trace) := by
  have hc :
      (∑ i, v x i • dm (Jac q) x i) = Jac w (q x) * Jac q x - Jac q x * Jac v x := by
    rw [← Jac_comp hw hq]
    ext j i
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
    change _ = D i (fun y => w (q y) j) x - _
    rw [mv hq.jac hv hwv.symm i j, add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro k _
    change _ = D i (D k (fun y => q y j)) x * _
    rw [D_comm (hq j)]
    exact mul_comm ..
  have ht : (Jac w (q x)).trace - (Jac v x).trace =
      ((Jac q x)⁻¹ * ∑ i, v x i • dm (Jac q) x i).trace := by
    rw [hc, mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc _ _ (Jac v x),
      Matrix.nonsing_inv_mul _ hn.isUnit, one_mul]
    rw [Matrix.trace_mul_comm _ (Jac q x), ← mul_assoc, Matrix.mul_nonsing_inv _ hn.isUnit, one_mul]
  rw [← difZ_D (nice_zoom.mp hq.jac.det), ht]
  simp_rw [det_D hq.jac hn]
  simp [Finset.mul_sum, mul_left_comm]

omit [ArcTheory] in
private lemma nabla_mv (hg : IsMetricAt g x) (hv : niceV v x)
    (eq : θ =ᶠ[nhdsZ x] fun y => g y *ᵥ v y) (i j : Fin 4) :
    nablaCov g θ x i j =
      (g x * Jac v x) j i + ∑ a, g x j a * spin g x (v x) i a := by
  have hk (k : Fin 4) :
      dm g x i j k = ∑ a, (christ g x a i j * g x a k + christ g x a i k * g x j a) :=
    sub_eq_zero.mp (show nabla g g x i j k = 0 by rw [hg.nabla_self]; rfl)
  have hu :
      (∑ k, dm g x i j k * v x k) =
      (∑ a, christ g x a i j * (g x *ᵥ v x) a) +
      ∑ a, g x j a * spin g x (v x) i a := by
    simp_rw [hk, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp only [spin, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hg.isSymmAt.christ_symm a k i]
    ring
  rw [nablaCov, EE.nablaCov, dv, mv hg.nice hv eq, hu, eq_of_eventuallyEq_nhdsZ eq]
  abel

omit [ArcTheory] in
private lemma div_trace (hg : IsMetricAt g x) (hv : niceV v x)
    (eq : kappa g θ =ᶠ[nhdsZ x] v) :
    divergence g θ x = (Jac v x).trace + (spin g x (v x)).trace := by
  have e : θ =ᶠ[nhdsZ x] fun y => g y *ᵥ v y := by
    filter_upwards [eq, show ∀ᶠ y in nhdsZ x, IsMetricAt g y from hg.eventually] with y e h
    rw [← e, kappa, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.det_ne.isUnit,
      Matrix.one_mulVec]
  let m := Jac v x + (spin g x (v x))ᵀ
  have u (i j : Fin 4) : nablaCov g θ x i j = (g x * m) j i := by
    rw [nabla_mv hg hv e]
    simp only [m, mul_add, Matrix.add_apply]
    rfl
  calc
    _ = ((g x)⁻¹ * (g x * m)).trace := by simp_rw [divergence, u]; rfl
    _ = _ := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ hg.det_ne.isUnit, one_mul]
      rw [show m = _ from rfl, Matrix.trace_add, Matrix.trace_transpose]

variable {E : X → K}

private lemma Jac_smul_trace (hE : nice E x) (hv : niceV v x) :
    (Jac (fun y => E y • v y) x).trace =
      E x * (Jac v x).trace + difZ E x (v x) := by
  rw [← difZ_D (nice_zoom.mp hE)]
  simp only [Matrix.trace, Matrix.diag_apply, Jac, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D_mul hE (hv i)]
  ring

@[expose] def ballast (q : X → X) (E : X → K) (x : X) : K :=
  K.sqrt (K.sqrt (((Jac q x).det / E x)^2))

@[expose] def dial (g : X → RM) (q w v : X → X) (x : X) : K :=
  ((Jac w (q x)).trace + (spin g x (v x)).trace) / 2

variable {q w : X → X}

omit [ArcTheory] [Cal.ZoomTheory] in
lemma ballast_eq (q : X → X) (hn : E x ≠ 0) :
    ballast q E x ^ 4 * E x ^ 2 = (Jac q x).det ^ 2 := by
  change ballast q E x ^ (2*2) * _ = _
  rw [ballast, pow_mul,
      K.sq_sqrt (K.sqrt_nonneg _), K.sq_sqrt (sq_nonneg _),
      ← mul_pow, div_mul_cancel₀ _ hn]

theorem Frame.ruling
    (hg : IsMetricAt g x) (hv : niceV v x) (hE : nice E x)
    (hn : E x ≠ 0)
    (hk : kappa g θ =ᶠ[nhdsZ x] fun y => E y • v y)
    (hq : niceV q x) (hd : (Jac q x).det ≠ 0)
    (hw : niceV w (q x))
    (hwv : (fun y => Jac q y *ᵥ v y) =ᶠ[nhdsZ x] fun y => w (q y))
    (hs : HolAt (ballast q E) x) :
    Frame g θ x (v x) (ballast q E) (E x) (dial g q w v x) := by
  have h0 : ballast q E x ≠ 0 :=
    fun e => pow_ne_zero 2 hd (by rw [← ballast_eq q hn, e]; ring)
  refine ⟨eq_of_eventuallyEq_nhdsZ hk, hs, h0, hn, ?_⟩
  have e : (fun y => ballast q E y ^ 4 * E y ^ 2) =ᶠ[nhdsZ x] fun y => (Jac q y).det ^ 2 :=
    (hE.eventually_ne hn).mono fun _ h => ballast_eq q h
  have r := difZ_congr e (v x)
  have he := nice_zoom.mp hE
  rw [(hs.pow _).difZ_mul (he.pow _), hs.difZ_pow, he.difZ_pow,
      (nice_zoom.mp hq.jac.det).difZ_pow, chart_trace hq hv hw hd hwv] at r
  norm_num at r
  rw [div_trace hg (hv.smul hE) hk, Jac_smul_trace hE hv, spin_smul,
      Matrix.trace_smul, smul_eq_mul, dial]
  apply mul_left_cancel₀
    (mul_ne_zero (mul_ne_zero (show (2:K) ≠ 0 by norm_num) (pow_ne_zero 3 h0)) hn)
  linear_combination
    r - 2 * ((Jac w (q x)).trace - (Jac v x).trace) * (ballast_eq q hn)

end

/-! ## Coefficient bounds in a conformally rescaled geometry -/

def Limit (B : RM) (β L : K) : Prop :=
  ∃ R, 0 ≤ R ∧ (∀ i j, |B i j| ≤ R) ∧ 2 * (8 * R + |β|) ≤ L

lemma Hold.half [GenericTheory] (p : Hold A)
    {B : RM} {β L : K} (ok : Limit B β L) (c : K) (f h k : A) :
    size (p.W B β c f h - p.W B β c f k) ≤ L/2 * size (h-k) := by
  obtain ⟨_, hr, hb, hl⟩ := ok
  exact (p.lip hr hb ..).trans (mul_le_mul_of_nonneg_right (by linarith) (Cart.size_nonneg _))

private lemma sum_le {f : X} {c : K} (hf : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ 4*c := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] using
    (Finset.abs_sum_le_sum_abs f Finset.univ).trans (Finset.sum_le_sum (fun i _ => hf i))

private lemma product_le {a b c d : K} (ha : |a| ≤ c) (hb : |b| ≤ d) :
    |a*b| ≤ c*d := by
  rw [abs_mul]
  gcongr
  all_goals first | exact ha | exact hb | exact (abs_nonneg _).trans ha

variable [EE.Theory] [Cal.ZoomTheory]
    {Ω : X → K}

private lemma gamma_le (hg : IsMetricAt g x) (ho : nice Ω x)
    {z χ : K} (hz : 0 < z) (hw : z/2 ≤ Ω x)
    (hd : ∀ i, |ds Ω x i| ≤ 1)
    (hb : ∀ i j, |g x i j| ≤ 10) (hi : ∀ i j, |(g x)⁻¹ i j| ≤ 10)
    {N : ℕ} (hl : ∀ i j k, |christ g x i j k| ≤ N/χ) (i j k : Fin 4) :
    |christ (scale Ω g) x i j k| ≤ N/χ + 1000/z := by
  have hp : 0 < Ω x := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, christ_conformal ho hp.ne' hg, abs_of_pos hp]
  have e₁ (j : Fin 4) : |(1:RM) i j| ≤ 1 := by
    simp only [Matrix.one_apply]; split <;> norm_num
  have e₂ : |((g x)⁻¹ *ᵥ ds Ω x) i| ≤ 4*(10*1) :=
    sum_le (fun a => product_le (hi i a) (hd a))
  refine ((abs_add_le ..).trans (add_le_add
    ((abs_sub ..).trans (add_le_add
      ((abs_sub ..).trans (add_le_add (product_le (abs_of_pos hp).le (hl i j k))
        (product_le (e₁ j) (hd k)))) (product_le (e₁ k) (hd j))))
      (product_le (hb j k) e₂))).trans ?_
  suffices 500 ≤ Ω x * (1000 / z) by linarith
  rw [← mul_div_assoc, le_div_iff₀ hz]
  linarith

/-- Radial and wall coefficient budgets in the Lipschitz estimate. -/
@[expose] def cap (N : ℕ) : ℕ := 80000*N + 100
@[expose] def toll : ℕ := 80000000

lemma Limit.ruling (hg : IsMetricAt g x) (ho : nice Ω x)
    {z χ : K} (hz : 0 < z) (hw : z/2 ≤ Ω x)
    (hd : ∀ i, |ds Ω x i| ≤ 1)
    (hb : ∀ i j, |g x i j| ≤ 10) (hi : ∀ i j, |(g x)⁻¹ i j| ≤ 10)
    {N : ℕ} (hl : ∀ i j k, |christ g x i j k| ≤ N/χ)
    {v q w : X → X} (hv : ∀ i, |v x i| ≤ 1000) (ht : |(Jac w (q x)).trace| ≤ 100/χ) :
    Limit (spin (scale Ω g) x (v x)) (dial (scale Ω g) q w v x) (toll/z + cap N/χ) := by
  let R := 4*(1000*(N/χ+1000/z))
  have h (i j : Fin 4) : |spin (scale Ω g) x (v x) i j| ≤ R :=
    sum_le (fun k => product_le (hv k) (gamma_le hg ho hz hw hd hb hi hl j k i))
  refine ⟨R, (abs_nonneg _).trans (h 0 0), h, ?_⟩
  have t : |(spin (scale Ω g) x (v x)).trace| ≤ 4*R := sum_le (fun i => h i i)
  have u : |(Jac w (q x)).trace + (spin (scale Ω g) x (v x)).trace| ≤ 100/χ + 4*R :=
    (abs_add_le ..).trans (add_le_add ht t)
  rw [dial, abs_div, abs_of_pos (show (0:K) < 2 by norm_num), toll, cap]
  push_cast
  dsimp [R] at u ⊢
  linear_combination u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.Carrier
