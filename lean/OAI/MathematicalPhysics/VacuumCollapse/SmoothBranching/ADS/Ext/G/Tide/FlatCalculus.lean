module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSExpansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# The flat stationary operator

Calculations used for leading terms at infinity. We write the operator
in Hessian form. For a symmetric stationary tensor `h`, fixing the
harmonic gauge by adding a Lie derivative reduces it to the Laplacian
(up to trace reversal and a constant).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Screen AxK
open Screen.SS hiding D
open scoped Matrix

scoped notation "X4" => KV 4
scoped notation "T4" => KMat 4 4
scoped notation "I4" => Fin 4

open Cal EE Filter

local notation "η" => keta 4

variable [Zoom]

def sgn (i : I4) : K := if i.val = 0 then -1 else 1

lemma sgn_zero : sgn 0 = -1 := rfl
lemma sgn_succ (i : Fin 3) : sgn i.succ = 1 := rfl

lemma keta_four : η = Matrix.diagonal sgn := rfl

lemma sgn_mul_self (i : I4) : sgn i * sgn i = 1 := by
  unfold sgn; split <;> simp

lemma sgn_cancel (i : I4) (a : K) : sgn i * (sgn i * a) = a := by
  rw [← mul_assoc, sgn_mul_self, one_mul]

lemma eta_inv : η⁻¹ = η := Matrix.inv_eq_left_inv (keta_mul_self 4)

lemma eta_metric : IsMetric η := by
  refine ⟨transpose_keta _, IsUnit.of_mul_eq_one (η).det ?_⟩
  rw [← Matrix.det_mul, keta_mul_self, Matrix.det_one]

lemma eta_rev_rev (h : T4) : EE.rev η η (EE.rev η η h) = h := by
  simpa only [eta_inv] using eta_metric.rev_rev (Fintype.card_fin 4) h

lemma price_sgn (i : I4) : Price 0 (sgn i) := by
  unfold sgn
  split
  · exact Price.one.neg
  · exact Price.one

lemma half_eq : (half : K) = 2⁻¹ := by
  unfold half
  rw [map_inv₀, map_ofNat]

lemma price_half : Price 0 (half : K) :=
  Price.one.of_abs_le (by rw [half_eq]; norm_num)

lemma price_eta : Price 0 η := by
  rw [keta_four, price_matrix_iff]
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact price_sgn i
  · exact Price.zero

lemma price_rev {q : ℝ} {h : T4} (hh : Price q h) : Price q (EE.rev η η h) := by
  have hp : Price q (pair η h) :=
    Price.sum fun i _ => Price.sum fun j _ =>
      ((price_eta.entry i j).mul (hh.entry i j)).mono (zero_add _).symm.le
  exact hh.sub (((price_half.mul hp).smul price_eta).mono (by rw [zero_add, add_zero]))

/-! ## Einstein and Ricci in terms of the Hessian -/

scoped notation "H4" => I4 → I4 → T4

/-- Flat Einstein operator on Hessians. -/
def hessianA : (H4) →ₗ[K] T4 :=
  (linEinstein_linear 0 η η 0 0).toLinearMap.comp
    (LinearMap.prod 0 (LinearMap.prod 0 LinearMap.id))

/-- Flat Ricci on Hessians. -/
def hessianRic (H : H4) : T4 :=
  contract (curl (fun i => christ η (H i)))

lemma hessianA_eq (H : H4) :
    hessianA H = EE.rev η η (hessianRic H) := by
  change linEinstein 0 η η 0 0 0 0 H = _
  rw [linEinstein_dd, linRicci_dd]
  rfl

lemma linDChrist_flat (h : T4) (dh : I4 → T4) (H : H4) :
    linDChrist η 0 0 h dh H = fun i => christ η (H i) := by
  funext i
  rw [linDChrist, linChrist]
  simp only [Pi.zero_apply, (linInv_linear ..).map_zero, (christ_linear_left ..).map_zero,
    (christ_linear ..).map_zero, add_zero]

lemma linRicci_flat (h : T4) (dh : I4 → T4) (H : H4) :
    linRicci η 0 0 h dh H = hessianRic H := by
  rw [linRicci, linRiemannUp, linDChrist_flat, (christ_linear ..).map_zero, hessianRic]
  congr 1
  funext i j k l
  simp only [wedge, Pi.zero_apply, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero,
    Pi.add_apply, add_zero]

lemma ricci_eta : EE.ricci η 0 0 = 0 := by
  have d : dChrist η 0 0 = 0 := by
    funext i; exact (linChrist_linear ..).zero
  unfold EE.ricci riemannUp
  rw [d, (christ_linear ..).map_zero]
  ext i j
  simp only [contract, curl, wedge, Matrix.of_apply, Matrix.zero_apply, Pi.add_apply,
    Pi.zero_apply, add_zero, mul_zero, sub_zero, Finset.sum_const_zero]

lemma linEinstein_flat (h : T4) (dh : I4 → T4) (H : H4) :
    linEinstein 0 η η 0 0 h dh H = hessianA H := by
  rw [linEinstein, scalar, linScalar, linRicci_flat, ricci_eta, pair_zero, pair_zero,
    add_zero, mul_zero, sub_zero, zero_smul, add_zero, hessianA_eq]
  rfl

lemma aFlat_eq [Cal.ZoomTheory] (h : Ten) (x : X4) :
    AFlat h x = hessianA (Spot.ddm h x) := by
  rw [AFlat, Spot.linEinstein, Spot.dm_const, Spot.ddm_const, eta_inv, linEinstein_flat]

lemma hessianRic_apply (H : H4) (i j : I4) :
    2 * hessianRic H i j =
      ∑ a, sgn a *
        ((H a j i a + H a i j a - H a a j i) -
          (H j a i a + H j i a a - H j a a i)) := by
  rw [hessianRic, contract, Matrix.of_apply, Finset.mul_sum, keta_four]
  apply Finset.sum_congr rfl
  intro a _
  rw [curl, christ, christ, ← mul_sub, ← mul_assoc, two_mul_half, one_mul]
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, ← mul_sub]

/-! ## Scalar Laplacian and harmonic gauge -/

scoped notation "F4" => X4 → K

def lapS (f : F4) (x : X4) : K :=
  ∑ i : Fin 3, D i.succ (D i.succ f) x

/-- Gauge functional, lowered index. -/
def breach (h : Ten) (j : I4) (x : X4) : K :=
  ∑ a : I4, sgn a * (Spot.dm h x a j a - half * Spot.dm h x j a a)

variable [Cal.ZoomTheory]
variable {f g : F4} {x : X4}

lemma nice_lapS (hf : nice f x) : nice (lapS f) x :=
  nice_sum (f := fun y (i : Fin 3) => D i.succ (D i.succ f) y) fun _ => (hf.diff _).diff _

lemma D_lapS (hf : nice f x) (j : I4) :
    D j (lapS f) x = lapS (D j f) x := by
  unfold lapS
  let f' (y) (i : Fin 3) := D i.succ (D i.succ f) y
  refine (D_sum (f := f') (fun i => (hf.diff _).diff _) j).trans ?_
  refine Finset.sum_congr rfl fun i _ => (D_comm (hf.diff _) _ _).trans ?_
  exact D_congr ((hf.diff _).diff _) (hf.eventually.mono fun _ h => D_comm h _ _) _

lemma lapS_congr (hf : nice f x) (he : f =ᶠ[hood x] g) :
    lapS f x = lapS g x := by
  apply Finset.sum_congr rfl
  intro i _
  exact D_congr (hf.diff _)
    ((hf.eventually.and (hood_hood he)).mono fun _ h => D_congr h.1 h.2 _) _

lemma lapS_sub (hf : nice f x) (hg : nice g x) :
    lapS (fun y => f y - g y) x = lapS f x - lapS g x := by
  unfold lapS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (D_sub (hf.diff _) (hg.diff _) _)
  exact D_congr ((hf.sub hg).diff _)
    ((hf.eventually.and hg.eventually).mono fun _ h => D_sub h.1 h.2 _) _

variable {h : Ten}

lemma D_breach (hh : niceM h x) (i j : I4) :
    D i (breach h j) x =
      ∑ a : I4, sgn a * (Spot.ddm h x i a j a - half * Spot.ddm h x i j a a) := by
  have h1 (a : I4) : nice (fun y => Spot.dm h y a j a) x := (hh j a).diff _
  have h2 (a : I4) : nice (fun y => Spot.dm h y j a a) x := (hh a a).diff _
  let f (y) (a : I4) := sgn a * (Spot.dm h y a j a - half * Spot.dm h y j a a)
  have hf a := (h1 a).sub ((nice_const half).mul (h2 a))
  refine (D_sum (f := f) (fun a => (nice_const _).mul (hf a)) i).trans ?_
  refine Finset.sum_congr rfl fun a _ => (D_const_mul _ (hf a) _).trans ?_
  rw [D_sub (h1 _) ((nice_const half).mul (h2 _)), D_const_mul _ (h2 _)]
  rfl

omit [Cal.ZoomTheory] in
lemma D_zero (hf : StationaryAt f x) : D 0 f x = 0 := by
  have e (t : K) : x + t • Pi.single 0 1 = shiftT t x := by
    ext i
    cases i using Fin.cases <;> simp [shiftT, ksp_apply]
  rw [D_zoom, ← difZ_line]
  simp only [e, hf _, difZ_const]

lemma ddm_tt (hh : niceM h x) (ht : ∀ᶠ y in hood x, StationaryAt h y) (i j : I4) :
    Spot.ddm h x 0 0 i j = 0 := by
  rw [Spot.ddm_apply]
  refine (D_congr ((hh i j).diff _) ?_ _).trans (D_const _ 0)
  exact ht.mono fun _ hy =>
    D_zero fun t => congrArg (fun v => v i j) (hy t)

lemma lapS_eq (hh : niceM h x) (ht : ∀ᶠ y in hood x, StationaryAt h y) (i j : I4) :
    lapS (fun y => h y i j) x = ∑ a : I4, sgn a * Spot.ddm h x a a i j := by
  rw [Fin.sum_univ_succ, ddm_tt hh ht, mul_zero, zero_add]
  simp only [sgn_succ, one_mul]
  rfl

/-- Ricci identity used to separate the Laplacian. -/
lemma breach_identity (hh : niceM h x)
    (ht : ∀ᶠ y in hood x, StationaryAt h y)
    (hs : ∀ᶠ y in hood x, (h y).IsSymm)
    (i j : I4) :
    lapS (fun y => h y i j) x - D i (breach h j) x - D j (breach h i) x =
      -2 * EE.rev η η (AFlat h x) i j := by
  rw [lapS_eq hh ht, D_breach hh, D_breach hh,
    aFlat_eq, hessianA_eq, eta_rev_rev, neg_mul, hessianRic_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← mul_sub, ← mul_sub, ← mul_neg]
  refine congrArg (sgn a * ·) ?_
  rw [(Spot.ddm_isSymm hh hs a a).apply i j,
    (Spot.ddm_isSymm hh hs j a).apply i a,
    Spot.ddm_comm hh a j, Spot.ddm_comm hh a i, Spot.ddm_comm hh i j, half_eq]
  ring

/-! ## Lie derivatives -/

lemma lFlat_apply (v : Vec) (x : X4) (i j : I4) :
    LFlat v x i j =
      sgn j * D i (fun y => v y j) x + sgn i * D j (fun y => v y i) x := by
  rw [LFlat, Spot.lieCov, Spot.dm_const, lieCov, Matrix.of_apply, keta_four]
  simp only [Pi.zero_apply, Matrix.zero_apply, mul_zero, zero_add, Matrix.diagonal_apply,
    Finset.sum_add_distrib, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [mul_comm _ (sgn j), mul_comm _ (sgn i)]; rfl

lemma lFlat_symmetric (v : Vec) (x : X4) : (LFlat v x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, lFlat_apply, lFlat_apply, add_comm]

/-- Raise indices using η. -/
def up (Y : I4 → (F4)) : Vec := fun x j => sgn j * Y j x

variable {Y : I4 → (F4)}

/-- Subtract pure gauge (component notation). -/
def corrected (h : Ten) (Y : I4 → (F4)) (i j : I4) : F4 :=
  fun x => h x i j - D i (Y j) x - D j (Y i) x

lemma corrected_eq (h : Ten) (hY : ∀ i, nice (Y i) x) (i j : I4) :
    corrected h Y i j x = h x i j - LFlat (up Y) x i j := by
  rw [lFlat_apply, corrected]
  simp only [up, D_const_mul _ (hY _), sgn_cancel, ← sub_sub]

lemma lapS_corrected (hh : niceM h x)
    (ht : ∀ᶠ y in hood x, StationaryAt h y)
    (hs : ∀ᶠ y in hood x, (h y).IsSymm)
    (hY : ∀ i, nice (Y i) x)
    (he : ∀ i, lapS (Y i) =ᶠ[hood x] breach h i)
    (i j : I4) :
    lapS (corrected h Y i j) x = -2 * EE.rev η η (AFlat h x) i j := by
  have d (a b : I4) : lapS (D a (Y b)) x = D a (breach h b) x :=
    (D_lapS (hY _) _).symm.trans (D_congr (nice_lapS (hY _)) (he _) _)
  unfold corrected
  rw [lapS_sub ((hh i j).sub ((hY _).diff _)) ((hY _).diff _),
    lapS_sub (hh _ _) ((hY _).diff _), d, d]
  exact breach_identity hh ht hs i j

/-! ## Inversion symmetry -/

omit [Cal.ZoomTheory] in
section

def signP (i : I4) : K := -sgn i
lemma signP_mul_self (i : I4) : signP i * signP i = 1 := by
  rw [signP, neg_mul_neg, sgn_mul_self]
lemma signP_cancel (i : I4) (a : K) : signP i * (signP i * a) = a := by
  rw [← mul_assoc, signP_mul_self, one_mul]

lemma parity_slot (y : X4) (i : I4) :
    parity y i = signP i * y i := by
  unfold parity signP
  cases i using Fin.cases with
  | zero => rw [ktx_zero, sgn_zero, neg_neg, one_mul]
  | succ j => rw [ktx_succ, sgn_succ, neg_one_mul]; rfl

lemma parityM_diag :
    parityM = Matrix.diagonal signP := by
  ext i j
  rw [parityM, keta_four, Matrix.neg_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split
  · rfl
  · exact neg_zero

lemma even_iff :
    EvenAt h x ↔ ∀ i j, h (parity x) i j = signP i * signP j * h x i j := by
  rw [EvenAt, parityM_diag, ← Matrix.ext_iff]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm]

structure ParDomain (s : Set X4) : Prop where
  wide : ∀ ⦃x⦄, x ∈ s → s ∈ hood x
  stable : ∀ ⦃x⦄, x ∈ s → parity x ∈ s

structure Character (s : Set X4) (c : K) (f : F4) : Prop where
  smooth : ∀ x ∈ s, nice f x
  acts : ∀ x ∈ s, f (parity x) = c * f x

end

lemma nice_parity : niceV parity x := by
  intro i
  simp only [parity_slot]
  exact (nice_const _).mul (nice_proj _)

lemma D_parity (hf : nice f (parity x)) (i : I4) :
    D i (fun y => f (parity y)) x = signP i * D i f (parity x) := by
  rw [D_comp hf nice_parity]
  simp only [parity_slot, D_const_mul _ (nice_proj _), D_proj, smul_eq_mul, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable {s : Set X4} {c : K}

namespace Character

lemma sub (hf : Character s c f) (hg : Character s c g) :
    Character s c (fun y => f y - g y) := by
  refine ⟨fun y hy => (hf.smooth y hy).sub (hg.smooth y hy), fun y hy => ?_⟩
  rw [hf.acts y hy, hg.acts y hy, mul_sub]

lemma scale (hf : Character s c f) (a : K) :
    Character s c (fun y => a * f y) := by
  refine ⟨fun y hy => (nice_const _).mul (hf.smooth y hy), fun y hy => ?_⟩
  rw [hf.acts y hy, mul_left_comm]

lemma sum {κ : Type} [Fintype κ] {g : X4 → κ → K}
    (hg : ∀ i, Character s c (fun y => g y i)) :
    Character s c (fun y => ∑ i, g y i) := by
  refine ⟨fun y hy => nice_sum (fun i => (hg i).smooth y hy), fun y hy => ?_⟩
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (hg i).acts y hy

lemma diff (hf : Character s c f) (hs : ParDomain s) (i : I4) :
    Character s (signP i * c) (D i f) := by
  refine ⟨fun y hy => (hf.smooth y hy).diff _, fun y hy => ?_⟩
  have hf' := hf.smooth _ (hs.stable hy)
  have d : signP i * D i f (parity y) = c * D i f y := by
    rw [← D_parity hf', ← D_const_mul _ (hf.smooth y hy)]
    exact D_congr (hf'.comp nice_parity)
      (mem_of_superset (hs.wide hy) fun z hz => hf.acts z hz) _
  rw [mul_assoc, ← d, signP_cancel]

lemma lap (hf : Character s c f) (hs : ParDomain s) : Character s c (lapS f) := by
  unfold lapS
  apply sum
  intro i
  exact signP_cancel _ c ▸ ((hf.diff hs i.succ).diff hs i.succ)

end Character

lemma breach_char (hs : ParDomain s)
    (hh : ∀ i j, Character s (signP i * signP j) (fun y => h y i j))
    (j : I4) : Character s (signP j) (breach h j) := by
  unfold breach
  apply Character.sum
  intro a
  have t := (hh j a).diff hs a
  rw [mul_comm (signP j), signP_cancel] at t
  have u := (hh a a).diff hs j
  rw [signP_mul_self, mul_one] at u
  exact (t.sub (u.scale _)).scale _

lemma corrected_char (hs : ParDomain s)
    (hh : ∀ i j, Character s (signP i * signP j) (fun y => h y i j))
    (hY : ∀ i, Character s (signP i) (Y i)) (i j : I4) :
    Character s (signP i * signP j) (corrected h Y i j) := by
  have t := (hY i).diff hs j
  rw [mul_comm] at t
  exact ((hh i j).sub ((hY _).diff hs i)).sub t

lemma up_even (hY : ∀ i, Character s (signP i) (Y i)) {y : X4} (hy : y ∈ s) :
    up Y (parity y) = parity (up Y y) := by
  ext i; rw [parity_slot]
  exact ((hY _).scale _).acts y hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide
