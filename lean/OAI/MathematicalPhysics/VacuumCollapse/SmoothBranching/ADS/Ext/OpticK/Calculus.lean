module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Hamiltonian calculus for exterior optics

Pointwise Poisson and homogeneity formulas in the zoom field.
We use `HolAt` (regular germ) throughout. Homogeneity here is
*local*: a germ at one point of phase space satisfying the Euler equation.
This notion is both simple to propagate through optical algebra and strong
enough to justify local finite rescaling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Filter Set

variable [Zoom] {n : ℕ} {z : Phase n}

/-! ## Coordinate calculus -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : Phase n → A}

theorem dx_const (a : A) (z : Phase n) : dx (fun _ => a) z = 0 :=
  funext fun _ => difZ_const ..

theorem dx_congr (h : f =ᶠ[nhdsZ z] g) : dx f z = dx g z :=
  funext fun _ => difZ_congr h _

theorem dp_const (a : A) (z : Phase n) : dp (fun _ => a) z = 0 :=
  funext fun _ => difZ_const ..

theorem dp_congr (h : f =ᶠ[nhdsZ z] g) : dp f z = dp g z :=
  funext fun _ => difZ_congr h _

variable [ArcTheory]

theorem hol_dx {U} (h : Hol f U) (hw : WideZ U) : Hol (dx f) U :=
  hol_pi_iff.mpr fun _ => h.hol_difZ_const hw _

theorem holAt_dx (h : HolAt f z) : HolAt (dx f) z :=
  holAt_pi_iff.mpr fun _ => h.holAt_difZ_const _

theorem dx_add (hf : HolAt f z) (hg : HolAt g z) :
    dx (fun u => f u + g u) z = dx f z + dx g z :=
  funext fun _ => hf.difZ_add hg _

theorem dx_neg (hf : HolAt f z) :
    dx (fun u => -f u) z = -dx f z :=
  funext fun _ => hf.difZ_neg _

theorem dx_linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (hf : HolAt f z) (L : A →ₗ[K] B) (i) :
    dx (fun u => L (f u)) z i = L (dx f z i) :=
  hf.difZ_linear L _

theorem hol_dp {U} (h : Hol f U) (hw : WideZ U) : Hol (dp f) U :=
  hol_pi_iff.mpr fun _ => h.hol_difZ_const hw _

theorem holAt_dp (h : HolAt f z) : HolAt (dp f) z :=
  holAt_pi_iff.mpr fun _ => h.holAt_difZ_const _

theorem dp_add (hf : HolAt f z) (hg : HolAt g z) :
    dp (fun u => f u + g u) z = dp f z + dp g z :=
  funext fun _ => hf.difZ_add hg _

theorem dp_neg (hf : HolAt f z) :
    dp (fun u => -f u) z = -dp f z :=
  funext fun _ => hf.difZ_neg _

theorem dp_linear {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    (hf : HolAt f z) (L : A →ₗ[K] B) (i) :
    dp (fun u => L (f u)) z i = L (dp f z i) :=
  hf.difZ_linear L _

theorem difZ_eq_xp (h : HolAt f z) (u) :
    difZ f z u = (∑ i, u.1 i • dx f z i) + (∑ i, u.2 i • dp f z i) :=
  map_eq_xp h.difZLinear u

end

section
variable [ArcTheory] {A : Type} [CommRing A] [Algebra K A] [Prices A] [Arcs A] [Cart A]
  {f g : Phase n → A}

theorem dx_mul (hf : HolAt f z) (hg : HolAt g z) (i) :
    dx (fun u => f u * g u) z i = dx f z i * g z + f z * dx g z i :=
  hf.difZ_mul hg _

theorem dp_mul (hf : HolAt f z) (hg : HolAt g z) (i) :
    dp (fun u => f u * g u) z i = dp f z i * g z + f z * dp g z i :=
  hf.difZ_mul hg _

end

/-! ## Hamilton fields and Poisson bracket -/

section
variable {F G H : Phase n → K}

theorem X_const (c : K) (z : Phase n) : X (fun _ => c) z = 0 := by
  simp [X, dp_const, dx_const]

theorem X_congr (e : F =ᶠ[nhdsZ z] G) : X F z = X G z := by
  rw [X, X, dp_congr e, dx_congr e]

theorem br_congr {F' G' : Phase n → K} (e : F =ᶠ[nhdsZ z] F') (d : G =ᶠ[nhdsZ z] G') :
    br F G z = br F' G' z := by
  rw [br, br, X_congr e, difZ_congr d]

theorem br_const_right (F : Phase n → K) (c : K) (z) :
    br F (fun _ => c) z = 0 :=
  difZ_const ..

theorem br_const_left (c : K) (F : Phase n → K) (z) :
    br (fun _ => c) F z = 0 := by
  simp [br, X_const]

variable [ArcTheory]

theorem hol_X {U} (h : Hol F U) (hw : WideZ U) : Hol (X F) U :=
  (hol_dp h hw).pair (hol_dx h hw).neg

theorem holAt_X (h : HolAt F z) : HolAt (X F) z :=
  (holAt_dp h).pair (holAt_dx h).neg

theorem hol_br {U} (hf : Hol F U) (hg : Hol G U) (hw : WideZ U) : Hol (br F G) U :=
  fun _ ha d => hg.arc_difZ hw ha (hol_X hf hw ha d) d

theorem holAt_br (hf : HolAt F z) (hg : HolAt G z) : HolAt (br F G) z :=
  (hg.holAt_difZ _).comp (f := fun x => (x, X F x)) (HolAt.id.pair (holAt_X hf))

theorem X_add (hf : HolAt F z) (hg : HolAt G z) :
    X (fun u => F u + G u) z = X F z + X G z := by
  rw [X, dp_add hf hg, dx_add hf hg, neg_add]
  rfl

theorem X_neg (hf : HolAt F z) : X (fun u => -F u) z = -X F z := by
  rw [X, dp_neg hf, dx_neg hf]
  rfl

theorem X_mul (hf : HolAt F z) (hg : HolAt G z) :
    X (fun u => F u * G u) z = G z • X F z + F z • X G z := by
  ext i
  · change dp (fun u => F u * G u) z i = _
    rw [dp_mul hf hg, mul_comm _ (G z)]
    rfl
  simp only [X, Prod.snd_add, Prod.smul_snd, Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, dx_mul hf hg]
  rw [mul_comm _ (G z), mul_neg, mul_neg, neg_add]

theorem difZ_eq_dot (hf : HolAt F z) (u) :
    difZ F z u = dx F z ⬝ᵥ u.1 + dp F z ⬝ᵥ u.2 :=
  map_eq_dot hf.difZLinear u

theorem omega_X (hf : HolAt F z) (u) :
    omega (X F z) u = -difZ F z u := by
  dsimp only [omega, X]
  rw [difZ_eq_dot hf,
    neg_dotProduct, sub_eq_add_neg, neg_add]

theorem liouville_X (hf : HolAt F z) :
    liouville z (X F z) = difZ F z (euler z) := by
  rw [← omega_euler, omega_skew, omega_X hf, neg_neg]

theorem br_eq_omega (F : Phase n → K) (hg : HolAt G z) :
    br F G z = omega (X F z) (X G z) := by
  rw [omega_skew, omega_X hg, neg_neg]
  rfl

theorem br_skew (hf : HolAt F z) (hg : HolAt G z) :
    br F G z = -br G F z := by
  rw [br_eq_omega F hg, br_eq_omega G hf, omega_skew]

theorem br_self (hf : HolAt F z) : br F F z = 0 := by
  rw [br_eq_omega F hf, omega_self]

theorem br_eq_sum (F : Phase n → K) (hg : HolAt G z) :
    br F G z = ∑ i, (dp F z i * dx G z i - dx F z i * dp G z i) := by
  rw [br, difZ_eq_dot hg]
  dsimp only [X]
  rw [dotProduct_neg,
    dotProduct_comm _ (dp F z), dotProduct_comm _ (dx F z),
    Finset.sum_sub_distrib]
  exact (sub_eq_add_neg _ _).symm

theorem br_add_right (F : Phase n → K) (hg : HolAt G z) (hh : HolAt H z) :
    br F (fun u => G u + H u) z = br F G z + br F H z :=
  hg.difZ_add hh _

theorem br_neg_right (F : Phase n → K) (hg : HolAt G z) :
    br F (fun u => -G u) z = -br F G z :=
  hg.difZ_neg _

theorem br_mul_right (F : Phase n → K) (hg : HolAt G z) (hh : HolAt H z) :
    br F (fun u => G u * H u) z = br F G z * H z + G z * br F H z :=
  hg.difZ_mul hh _

theorem br_add_left (hf : HolAt F z) (hg : HolAt G z) (hh : HolAt H z) :
    br (fun u => F u + G u) H z = br F H z + br G H z := by
  rw [br, X_add hf hg]
  exact hh.difZ_dir_add ..

theorem br_neg_left (hf : HolAt F z) (hg : HolAt G z) :
    br (fun u => -F u) G z = -br F G z := by
  rw [br, X_neg hf]
  exact hg.difZ_dir_neg ..

theorem br_mul_left (hf : HolAt F z) (hg : HolAt G z) (hh : HolAt H z) :
    br (fun u => F u * G u) H z = br F H z * G z + F z * br G H z := by
  rw [br, X_mul hf hg, hh.difZ_dir_add, hh.difZ_dir_smul, hh.difZ_dir_smul,
    mul_comm _ (G z)]
  rfl

end

/-! ## Complex bracket -/

section
variable {F G H : Phase n → KC}

theorem brC_congr {F' G' : Phase n → KC} (e : F =ᶠ[nhdsZ z] F') (d : G =ᶠ[nhdsZ z] G') :
    brC F G z = brC F' G' z := by
  rw [brC, brC, dx_congr e, dp_congr e, dx_congr d, dp_congr d]

theorem brC_const_left (c : KC) (F : Phase n → KC) (z) :
    brC (fun _ => c) F z = 0 := by
  simp [brC, dx_const, dp_const]

theorem brC_const_right (F : Phase n → KC) (c : KC) (z) :
    brC F (fun _ => c) z = 0 := by
  rw [brC_skew, brC_const_left, neg_zero]

variable [ArcTheory]

theorem hol_brC {U} (hf : Hol F U) (hg : Hol G U) (hw : WideZ U) : Hol (brC F G) U :=
  Hol.sum fun i _ => (((hol_dp hf hw).apply i).mul ((hol_dx hg hw).apply i)).sub
    (((hol_dx hf hw).apply i).mul ((hol_dp hg hw).apply i))

theorem holAt_brC (hf : HolAt F z) (hg : HolAt G z) : HolAt (brC F G) z :=
  let ⟨w, hf, hg⟩ := (hf.discs.and hg.discs).exists
  ⟨w, hol_brC hf hg (.disc _ _)⟩

theorem brC_add_right (F : Phase n → KC) (hg : HolAt G z) (hh : HolAt H z) :
    brC F (fun u => G u + H u) z = brC F G z + brC F H z := by
  rw [brC, dp_add hg hh, dx_add hg hh, brC, brC, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Pi.add_apply, Pi.add_apply, mul_add, mul_add, add_sub_add_comm]

theorem brC_neg_right (F : Phase n → KC) (hg : HolAt G z) :
    brC F (fun u => -G u) z = -brC F G z := by
  rw [brC, dp_neg hg, dx_neg hg, brC, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Pi.neg_apply, Pi.neg_apply, mul_neg, mul_neg, neg_sub_neg, neg_sub]

theorem brC_mul_right (F : Phase n → KC) (hg : HolAt G z) (hh : HolAt H z) :
    brC F (fun u => G u * H u) z = brC F G z * H z + G z * brC F H z := by
  unfold brC
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [dx_mul hg hh, dp_mul hg hh]; ring

theorem brC_add_left (hf : HolAt F z) (hg : HolAt G z) (H : Phase n → KC) :
    brC (fun u => F u + G u) H z = brC F H z + brC G H z := by
  rw [brC_skew F, brC_skew G, brC_skew, brC_add_right H hf hg, neg_add]

theorem brC_neg_left (hf : HolAt F z) (G : Phase n → KC) :
    brC (fun u => -F u) G z = -brC F G z := by
  rw [brC_skew F, brC_skew, brC_neg_right G hf]

theorem brC_mul_left (hf : HolAt F z) (hg : HolAt G z) (H : Phase n → KC) :
    brC (fun u => F u * G u) H z = brC F H z * G z + F z * brC G H z := by
  rw [brC_skew F, brC_skew G, brC_skew, brC_mul_right H hf hg, neg_add, neg_mul, mul_neg]

theorem dx_ofK {f : Phase n → K} (hf : HolAt f z) (i) :
    dx (fun u => KC.ofK (f u)) z i = KC.ofK (dx f z i) :=
  dx_linear hf (Algebra.linearMap K KC) i

theorem dx_re (hf : HolAt F z) (i) :
    dx (fun u => (F u).re) z i = (dx F z i).re :=
  dx_linear hf KC.reₗ i

theorem dx_im (hf : HolAt F z) (i) :
    dx (fun u => (F u).im) z i = (dx F z i).im :=
  dx_linear hf KC.imₗ i

theorem dp_ofK {f : Phase n → K} (hf : HolAt f z) (i) :
    dp (fun u => KC.ofK (f u)) z i = KC.ofK (dp f z i) :=
  dp_linear hf (Algebra.linearMap K KC) i

theorem dp_re (hf : HolAt F z) (i) :
    dp (fun u => (F u).re) z i = (dp F z i).re :=
  dp_linear hf KC.reₗ i

theorem dp_im (hf : HolAt F z) (i) :
    dp (fun u => (F u).im) z i = (dp F z i).im :=
  dp_linear hf KC.imₗ i

theorem brC_ofK_left {f : Phase n → K} (hf : HolAt f z) (hg : HolAt G z) :
    brC (fun u => KC.ofK (f u)) G z = difZ G z (X f z) := by
  rw [brC, difZ_eq_xp hg, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [dx_ofK hf, dp_ofK hf, X, Pi.neg_apply, neg_smul, KC.smul_def, sub_eq_add_neg]

theorem brC_ofK {f g : Phase n → K} (hf : HolAt f z) (hg : HolAt g z) :
    brC (fun u => KC.ofK (f u)) (fun u => KC.ofK (g u)) z = KC.ofK (br f g z) := by
  have hk : HolAt (fun u => KC.ofK (g u)) z := hg.linear (Algebra.linearMap K KC)
  rw [brC_ofK_left hf hk]
  exact hg.difZ_linear (Algebra.linearMap K KC) _

theorem brC_re (hf : HolAt F z) (hg : HolAt G z) :
    (brC F G z).re = br (fun u => (F u).re) (fun u => (G u).re) z
      - br (fun u => (F u).im) (fun u => (G u).im) z := by
  have hr : HolAt (fun u => (G u).re) z := hg.linear KC.reₗ
  have hi : HolAt (fun u => (G u).im) z := hg.linear KC.imₗ
  rw [brC, KC.re_sum, br_eq_sum _ hr, br_eq_sum _ hi, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [KC.sub_re, KC.mul_re, KC.mul_re, dp_re hf, dx_re hf, dp_re hg, dx_re hg,
      dp_im hf, dx_im hf, dp_im hg, dx_im hg, sub_sub_sub_comm]

theorem brC_im (hf : HolAt F z) (hg : HolAt G z) :
    (brC F G z).im = br (fun u => (F u).re) (fun u => (G u).im) z
      + br (fun u => (F u).im) (fun u => (G u).re) z := by
  have hr : HolAt (fun u => (G u).re) z := hg.linear KC.reₗ
  have hi : HolAt (fun u => (G u).im) z := hg.linear KC.imₗ
  rw [brC, KC.im_sum, br_eq_sum _ hr, br_eq_sum _ hi, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [KC.sub_im, KC.mul_im, KC.mul_im, dp_re hf, dx_re hf, dp_re hg, dx_re hg,
      dp_im hf, dx_im hf, dp_im hg, dx_im hg, add_sub_add_comm]

end

/-! ## Infinitesimal homogeneity -/

variable {A B C : Type} {d e : K}

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  {f g : Phase n → A}

theorem EulerGerm.eq (h : EulerGerm d f z) : difZ f z (euler z) = d • f z :=
  by have ht := of_eventually_nhdsZ h.eq_near; exact ht

theorem EulerGerm.eventually (h : EulerGerm d f z) : ∀ᶠ u in nhdsZ z, EulerGerm d f u := by
  filter_upwards [h.hol.eventually, eventually_eventually_nhdsZ h.eq_near] with _ hu he
  exact ⟨hu, he⟩

variable [Cart A]

theorem EulerGerm.congr (h : EulerGerm d f z) (eq : f =ᶠ[nhdsZ z] g) :
    EulerGerm d g z := by
  refine ⟨h.hol.congr eq, ?_⟩
  filter_upwards [h.eq_near, eventually_eventually_nhdsZ eq] with _ hu he
  rw [← difZ_congr he, hu, of_eventually_nhdsZ he]

theorem EulerGerm.const (a : A) : EulerGerm 0 (fun _ => a) z :=
  ⟨.const _, .of_forall fun _ => by rw [difZ_const, zero_smul]⟩

theorem EulerGerm.zero : EulerGerm d (fun _ => (0 : A)) z :=
  ⟨.const _, .of_forall fun _ => by rw [difZ_const, smul_zero]⟩

variable [ArcTheory]

theorem EulerGerm.add (hf : EulerGerm d f z) (hg : EulerGerm d g z) :
    EulerGerm d (fun u => f u + g u) z := by
  refine ⟨hf.hol.add hg.hol, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with _ a b
  rw [a.hol.difZ_add b.hol, a.eq, b.eq, smul_add]

theorem EulerGerm.neg (hf : EulerGerm d f z) :
    EulerGerm d (fun u => -f u) z := by
  refine ⟨hf.hol.neg, ?_⟩
  filter_upwards [hf.eventually] with _ a
  rw [a.hol.difZ_neg, a.eq, smul_neg]

theorem EulerGerm.sub (hf : EulerGerm d f z) (hg : EulerGerm d g z) :
    EulerGerm d (fun u => f u - g u) z := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem EulerGerm.sum {ι : Type*} {s : Finset ι} {f : Phase n → ι → A}
    (h : ∀ i ∈ s, EulerGerm d (fun u => f u i) z) :
    EulerGerm d (fun u => ∑ i ∈ s, f u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (EulerGerm.zero (A := A) (z := z) (d := d))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

theorem EulerGerm.linear (hf : EulerGerm d f z) (L : A →ₗ[K] B) :
    EulerGerm d (fun u => L (f u)) z := by
  refine ⟨hf.hol.linear L, ?_⟩
  filter_upwards [hf.eventually] with _ a
  rw [a.hol.difZ_linear, a.eq, map_smul]

theorem EulerGerm.bilinear [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    {g : Phase n → B} (hf : EulerGerm d f z) (hg : EulerGerm e g z)
    (L : A →ₗ[K] B →ₗ[K] C) :
    EulerGerm (d + e) (fun u => L (f u) (g u)) z := by
  refine ⟨hf.hol.bilinear hg.hol L, ?_⟩
  filter_upwards [hf.eventually, hg.eventually] with _ a b
  rw [a.hol.difZ_bilinear b.hol, a.eq, b.eq, map_smul, map_smul, add_smul]
  rfl

theorem EulerGerm.smul {f : Phase n → K}
    (hf : EulerGerm d f z) (hg : EulerGerm e g z) :
    EulerGerm (d + e) (fun u => f u • g u) z :=
  hf.bilinear hg (LinearMap.lsmul K A)

end

variable [ArcTheory]

theorem EulerGerm.mul [CommRing A] [Algebra K A] [Prices A] [Arcs A] [Cart A]
    {f g : Phase n → A} (hf : EulerGerm d f z) (hg : EulerGerm e g z) :
    EulerGerm (d + e) (fun u => f u * g u) z :=
  hf.bilinear hg (LinearMap.mul K A)

theorem EulerGerm.fst : EulerGerm 0 Prod.fst z := by
  refine ⟨HolAt.id.fst, .of_forall fun u => ?_⟩
  simpa only [difZ_id, euler, zero_smul] using HolAt.id.difZ_fst (x := u) (euler u)

theorem EulerGerm.snd : EulerGerm 1 Prod.snd z := by
  refine ⟨HolAt.id.snd, .of_forall fun u => ?_⟩
  simpa only [difZ_id, euler, one_smul] using HolAt.id.difZ_snd (x := u) (euler u)

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem difZ_difZ_field
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {V : A → A} {x} (hf : HolAt f x) (hv : HolAt V x) (u) :
    difZ (fun y => difZ f y (V y)) x u =
    difZ (fun y => difZ f y (V x)) x u + difZ f x (difZ V x u) := by
  let h := hf.holAt_difZ (V x)
  rw [h.difZ_comp (f := fun y => (y, V y)) (HolAt.id.pair hv),
    HolAt.id.difZ_pair hv, difZ_id,
    show (u, difZ V x u) = (u, (0 : A)) + (0, difZ V x u) from by ext <;> simp,
    h.difZ_dir_add]
  congr 1
  · exact difZ_congr_line (.of_forall fun _ => by simp)
  have e : difZ (fun v => difZ f x v) (V x) (difZ V x u) = difZ f x (difZ V x u) :=
    (HolAt.id.difZ_linear hf.difZLinear _).trans (by rw [difZ_id]; rfl)
  rw [← e]
  exact difZ_congr_line (.of_forall fun _ => by simp)

theorem EulerGerm.eq_difZ {f : Phase n → A} (h : EulerGerm d f z) (u) :
    difZ (fun v => difZ f v u) z (euler z) =
    d • difZ f z u - difZ f z (euler u) := by
  have hv : HolAt euler z := HolAt.id.linear eulerₗ
  have hd : difZ euler z u = euler u :=
    (HolAt.id.difZ_linear eulerₗ u).trans (by rw [difZ_id]; rfl)
  have e := difZ_congr h.eq_near u
  rw [difZ_difZ_field h.hol hv, hd, h.hol.difZ_comm, h.hol.difZ_const_smul] at e
  exact eq_sub_of_add_eq e

variable {f : Phase n → A}

theorem EulerGerm.dx (h : EulerGerm d f z) : EulerGerm d (dx f) z := by
  refine ⟨holAt_dx h.hol, ?_⟩
  filter_upwards [h.eventually] with v hv
  funext i
  rw [Pi.smul_apply, ← (holAt_dx hv.hol).difZ_apply]
  unfold OpticK.dx
  rw [hv.eq_difZ, show euler (Pi.single i 1, 0) = 0 from rfl, difZ_dir_zero, sub_zero]

theorem EulerGerm.dp (h : EulerGerm d f z) : EulerGerm (d - 1) (dp f) z := by
  refine ⟨holAt_dp h.hol, ?_⟩
  filter_upwards [h.eventually] with v hv
  funext i
  rw [Pi.smul_apply, ← (holAt_dp hv.hol).difZ_apply]
  unfold OpticK.dp
  rw [hv.eq_difZ, sub_smul, one_smul]
  rfl

theorem EulerGerm.apply {ι : Type} [Finite ι] {f : Phase n → ι → A}
    (h : EulerGerm d f z) (i) : EulerGerm d (fun u => f u i) z :=
  h.linear (LinearMap.proj i)

end

private theorem euler_br
    [CommRing A] [Algebra K A] [Prices A] [Arcs A] [Cart A]
    {f g : Phase n → A} (hf : EulerGerm d f z) (hg : EulerGerm e g z) :
    EulerGerm (d + e - 1)
      (fun u => ∑ i, (dp f u i * dx g u i - dx f u i * dp g u i)) z := by
  refine .sum fun i _ => .sub ?_ ?_
  · rw [add_sub_right_comm]
    exact (hf.dp.apply i).mul (hg.dx.apply i)
  · rw [add_sub_assoc]
    exact (hf.dx.apply i).mul (hg.dp.apply i)

theorem EulerGerm.br {f g : Phase n → K} (hf : EulerGerm d f z) (hg : EulerGerm e g z) :
    EulerGerm (d + e - 1) (br f g) z := by
  apply (euler_br hf hg).congr
  filter_upwards [hg.hol.eventually] with u h
  exact (br_eq_sum _ h).symm

theorem EulerGerm.brC {f g : Phase n → KC} (hf : EulerGerm d f z) (hg : EulerGerm e g z) :
    EulerGerm (d + e - 1) (brC f g) z :=
  euler_br hf hg

/-! ## From infinitesimal to finite homogeneity on a germ -/

omit [ArcTheory] in
private theorem power_z {x : K} (hx : x ≠ 0) (k : ℤ) :
    HasDifZ (fun s => s ^ k) x x (k * x ^ k) := by
  have hp (n : ℕ) : HasDifZ (fun s => s ^ n) x x (n * x ^ n) := by
    apply ((HasDifZ.id (x := x) (v := x)).pow n).congr_value
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ, mul_assoc]
  cases k with
  | ofNat n => simpa using hp n
  | negSucc n =>
    rw [show Int.negSucc n = -(n.succ : ℤ) from rfl]
    simp only [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast]
    apply ((hp n.succ).inv (pow_ne_zero _ hx)).congr_value
    rw [sq, ← neg_mul, mul_div_mul_right _ _ (pow_ne_zero n.succ hx), div_eq_mul_inv]

private theorem hol_power_z (k : ℤ) : HolAt (fun s : K => s ^ k) 1 := by
  cases k with
  | ofNat n => simpa using (HolAt.id (x := (1 : K))).pow n
  | negSucc n =>
    change HolAt (fun s : K => s ^ (-(n.succ : ℤ))) 1
    simp only [zpow_neg, zpow_natCast]
    exact (HolAt.id.pow _).inv (pow_ne_zero _ one_ne_zero)

omit [ArcTheory] in
theorem holAt_scale (a : K) (z : Phase n) :
    HolAt (fun v : K × Phase n => scale v.1 v.2) (a, z) :=
  HolAt.id.snd.fst.pair (HolAt.id.fst.smul HolAt.id.snd.snd)

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {k : ℤ} {f : Phase n → A}

omit [ArcTheory] in
theorem difZ_scale (a : K) (z : Phase n) :
    difZ (fun s => f (scale s z)) a a =
      difZ f (scale a z) (euler (scale a z)) := by
  apply difZ_congr_line
  exact .of_forall fun s => by rw [smul_eq_mul, scale_add, euler_scale, mul_smul]

omit [ArcTheory] in
theorem EulerGerm.of_scale (h : HolAt f z)
    (he : ∀ᶠ u in nhdsZ z, ∀ᶠ a in nhdsZ (1 : K),
      f (scale a u) = a ^ k • f u) :
    EulerGerm k f z := by
  refine ⟨h, ?_⟩
  filter_upwards [he] with u hu
  have hv := difZ_congr hu 1
  rw [difZ_scale, scale_one, ((power_z one_ne_zero k).smul (.const (f u))).difZ] at hv
  simpa only [one_zpow, mul_one, smul_zero, add_zero] using hv

private theorem eq_of_zero {g : K → A} {a t : K} {w : ℝ} (h : Hol g (disc w a))
    (e : ∀ s ∈ disc w a, ∀ u, difZ g s u = 0) (ht : t ∈ disc w a) : g t = g a := by
  have hd := Price.mon w
  have hm := (mon_pos w).ne'
  have hu : (t-a)*(mon w)⁻¹ ∈ delta := by
    have h' := (mem_disc.mp ht).mul_price (ExactPrice.mon w).low.inv
    rwa [add_neg_cancel] at h'
  have eq (s) (hs : s ∈ delta) :
      difZ (fun v => g (a + v • mon w)) s 1 = 0 := by
    have hp : a + s • mon w ∈ disc w a := mapsTo_line_disc _ hd hs
    have hf : HolAt (fun v : K => a + v • mon w) s :=
      (HolAt.const _).add (HolAt.id.smul (HolAt.const _))
    rw [HolAt.difZ_comp (f := fun v => a + v • mon w) (h.at_disc hp) hf]
    exact e _ hp _
  have hr := (h.line hd).eq_of_difZ_zero eq hu
  rwa [zero_smul, add_zero, smul_eq_mul, inv_mul_cancel_right₀ hm, add_sub_cancel] at hr

private theorem difZ_ratio_zero {a : K} (ha : a ≠ 0)
    (h : EulerGerm (k : K) f (scale a z)) (v : K) :
    difZ (fun s => s ^ (-k) • f (scale s z)) a v = 0 := by
  have hs : HolAt (fun s => scale s z) a :=
    (HolAt.const _).pair (HolAt.id.smul (HolAt.const _))
  have hp : HolAt (fun s => f (scale s z)) a := h.hol.comp (f := fun s => scale s z) hs
  have he := (power_z ha (-k)).smul (hp.hasDifZ a)
  rw [difZ_scale, h.eq, Int.cast_neg, mul_comm (-_), mul_smul, neg_smul,
    smul_neg, neg_add_cancel] at he
  have he' := (he.dir_smul (v/a)).difZ
  rwa [smul_zero, smul_eq_mul, div_mul_cancel₀ _ ha] at he'

/-- An integral degree Euler germ respects finite scaling locally, uniformly
on a neighbourhood. This is a germ statement, via the arc test; it does *not*
require liftability through an order interval. -/
theorem EulerGerm.scale_disc (h : EulerGerm (k : K) f z) :
    ∃ w : ℝ, ∀ u ∈ disc w z, ∀ a ∈ disc w 1, f (scale a u) = a ^ k • f u := by
  let s : K × Phase n → Phase n := fun v => scale v.1 v.2
  let g : K × Phase n → A := fun v => v.1 ^ (-k) • f (s v)
  have hs : HolAt s (1, z) := holAt_scale ..
  have hs1 : EulerGerm (k : K) f (s (1, z)) := by
    simpa only [s, scale_one] using h
  have hg : HolAt g (1, z) :=
    ((hol_power_z (-k)).comp (x := (1, z)) (f := Prod.fst) HolAt.id.fst).smul
      (hs1.hol.comp hs)
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := mem_nhdsZ.mp (hs.contAtZ.tendsto.eventually hs1.eventually)
  let w := max (max p q) 0
  refine ⟨w, fun u hu a ha => ?_⟩
  have hne {t : K} (ht : t ∈ disc w 1) : t ≠ 0 := by
    have ht' : t ∈ disc 0 1 := disc_anti (le_max_right ..) ht
    have hlow := ExactPrice.one.low.add (mem_disc.mp ht')
    rw [add_sub_cancel] at hlow
    exact hlow.ne_zero
  have hv {t : K} (ht : t ∈ disc w 1) : (t, u) ∈ disc w (1, z) := by
    rw [disc_prod]
    exact ⟨ht, hu⟩
  have eq : g (a, u) = g (1, u) := by
    apply eq_of_zero (g := fun t => g (t, u)) _ _ ha
    · exact hp.comp (.pair .id (.const _)) fun _ ht =>
        disc_anti ((le_max_left ..).trans (le_max_left ..)) (hv ht)
    · intro t ht
      exact difZ_ratio_zero (hne ht)
        (hq (disc_anti ((le_max_right ..).trans (le_max_left ..)) (hv ht)))
  dsimp only [g, s] at eq
  rw [one_zpow, one_smul, scale_one, zpow_neg] at eq
  rw [← eq, smul_inv_smul₀ (zpow_ne_zero _ (hne ha))]

theorem eulerGerm_iff_scale :
    EulerGerm (k : K) f z ↔ HolAt f z ∧
      ∀ᶠ u in nhdsZ z, ∀ᶠ a in nhdsZ (1 : K), f (scale a u) = a ^ k • f u := by
  refine ⟨fun h => ⟨h.hol, ?_⟩, fun h => .of_scale h.1 h.2⟩
  obtain ⟨w, hw⟩ := h.scale_disc
  exact (eventually_high_nhdsZ w).mono fun u hu =>
    (eventually_high_nhdsZ w).mono (hw u hu)

end

/-! ## Infinitesimal canonical transformations -/

theorem omega_difZ_X {F : Phase n → K} (hf : HolAt F z) (u v) :
    omega (difZ (X F) z u) v = -difZ (fun y => difZ F y v) z u := by
  have e : (fun y => omegaₗ.flip v (X F y)) =ᶠ[nhdsZ z] (fun y => -difZ F y v) :=
    hf.eventually.mono fun _ h => omega_X h v
  have de := difZ_congr e u
  rw [(holAt_X hf).difZ_linear, (hf.holAt_difZ_const v).difZ_neg] at de
  exact de

theorem difZ_X_symp {F : Phase n → K} (hf : HolAt F z) (u v) :
    omega (difZ (X F) z u) v + omega u (difZ (X F) z v) = 0 := by
  rw [omega_skew u, omega_difZ_X hf, omega_difZ_X hf, hf.difZ_comm, add_neg_cancel]

theorem difZ_X_euler {F : Phase n → K} (h : EulerGerm 1 F z) :
    difZ (X F) z (euler z) = euler (X F z) := by
  rw [show X F = (fun y => (dp F y, -dx F y)) from rfl,
    h.dp.hol.difZ_pair h.dx.hol.neg, h.dx.hol.difZ_neg, h.dx.eq, h.dp.eq,
    one_smul, sub_self, zero_smul]
  rfl

omit [ArcTheory] in
theorem omega_sub_left (u v w : Phase n) :
    omega (u-v) w = omega u w - omega v w :=
  map_sub (omegaₗ.flip w) u v

theorem X_br {F G : Phase n → K} (hf : HolAt F z) (hg : HolAt G z) :
    X (br F G) z = difZ (X G) z (X F z) - difZ (X F) z (X G z) := by
  apply ext_omega
  intro v
  rw [omega_X (holAt_br hf hg)]
  unfold br
  rw [difZ_difZ_field hg (holAt_X hf), neg_add, ← omega_X hg,
    omega_skew (X G z), omega_difZ_X hf, omega_sub_left,
    omega_difZ_X hg, omega_difZ_X hf, hg.difZ_comm, hf.difZ_comm,
    sub_eq_add_neg]

/-! ## Canonical maps -/

variable {φ ψ : Phase n → Phase n}

omit [ArcTheory] in
theorem CanonAt.id (z : Phase n) : CanonAt (fun x => x) z :=
  ⟨.id, fun _ _ => by rw [difZ_id, difZ_id]⟩

omit [ArcTheory] in
theorem HCanonAt.id (z : Phase n) : HCanonAt (fun x => x) z :=
  ⟨.id _, difZ_id ..⟩

omit [ArcTheory] in
theorem CanonAt.congr (h : CanonAt φ z) (eq : φ =ᶠ[nhdsZ z] ψ) : CanonAt ψ z :=
  ⟨h.hol.congr eq, fun _ _ => by rw [← difZ_congr eq, ← difZ_congr eq, h.symp]⟩

omit [ArcTheory] in
theorem HCanonAt.congr (h : HCanonAt φ z) (eq : φ =ᶠ[nhdsZ z] ψ) : HCanonAt ψ z :=
  ⟨h.toCanonAt.congr eq, by rw [← difZ_congr eq, h.maps_euler, of_eventually_nhdsZ eq]⟩

theorem CanonAt.comp (g : CanonAt ψ (φ z)) (h : CanonAt φ z) :
    CanonAt (fun x => ψ (φ x)) z :=
  ⟨g.hol.comp h.hol, fun _ _ => by
    rw [g.hol.difZ_comp h.hol, g.hol.difZ_comp h.hol, g.symp, h.symp]⟩

theorem HCanonAt.comp (g : HCanonAt ψ (φ z)) (h : HCanonAt φ z) :
    HCanonAt (fun x => ψ (φ x)) z :=
  ⟨g.toCanonAt.comp h.toCanonAt, by rw [g.hol.difZ_comp h.hol, h.maps_euler, g.maps_euler]⟩

theorem CanonAt.bijective (h : CanonAt φ z) : Function.Bijective (difZ φ z) :=
  have hi : Function.Injective h.hol.difZLinear := injective_of_symp h.symp
  ⟨hi, LinearMap.surjective_of_injective (f := h.hol.difZLinear) hi⟩

theorem CanonAt.inv_left (h : CanonAt φ z) (hg : HolAt ψ (φ z))
    (eq : ∀ᶠ x in nhdsZ z, ψ (φ x) = x) : CanonAt ψ (φ z) := by
  refine ⟨hg, fun u v => ?_⟩
  obtain ⟨a, rfl⟩ := h.bijective.2 u
  obtain ⟨b, rfl⟩ := h.bijective.2 v
  rw [h.symp a, ← hg.difZ_comp h.hol, ← hg.difZ_comp h.hol]
  rw [difZ_congr eq, difZ_congr eq, difZ_id, difZ_id]

theorem HCanonAt.inv_left (h : HCanonAt φ z) (hg : HolAt ψ (φ z))
    (eq : ∀ᶠ x in nhdsZ z, ψ (φ x) = x) : HCanonAt ψ (φ z) :=
  ⟨h.toCanonAt.inv_left hg eq, by
    rw [← h.maps_euler, ← hg.difZ_comp h.hol, difZ_congr eq, difZ_id, of_eventually_nhdsZ eq]⟩

theorem CanonAt.inv_right (h : CanonAt ψ (φ z)) (hf : HolAt φ z)
    (eq : ∀ᶠ x in nhdsZ z, ψ (φ x) = x) : CanonAt φ z :=
  ⟨hf, fun _ _ => by
    rw [← h.symp, ← h.hol.difZ_comp hf, ← h.hol.difZ_comp hf,
      difZ_congr eq, difZ_congr eq, difZ_id, difZ_id]⟩

theorem HCanonAt.inv_right (h : HCanonAt ψ (φ z)) (hf : HolAt φ z)
    (eq : ∀ᶠ x in nhdsZ z, ψ (φ x) = x) : HCanonAt φ z :=
  ⟨h.toCanonAt.inv_right hf eq, h.bijective.1 (by
    rw [← h.hol.difZ_comp hf, difZ_congr eq, difZ_id, h.maps_euler, of_eventually_nhdsZ eq])⟩

theorem CanonAt.X_comp (h : CanonAt φ z) {F : Phase n → K} (hf : HolAt F (φ z)) :
    difZ φ z (X (fun x => F (φ x)) z) = X F (φ z) := by
  apply ext_omega
  intro u
  obtain ⟨a, rfl⟩ := h.bijective.2 u
  rw [h.symp, omega_X (hf.comp h.hol), omega_X hf, hf.difZ_comp h.hol]

theorem CanonAt.br_comp (h : CanonAt φ z) {F G : Phase n → K}
    (hf : HolAt F (φ z)) (hg : HolAt G (φ z)) :
    br (fun x => F (φ x)) (fun x => G (φ x)) z = br F G (φ z) := by
  rw [br, hg.difZ_comp h.hol, h.X_comp hf]
  rfl

theorem CanonAt.brC_comp (h : CanonAt φ z) {F G : Phase n → KC}
    (hf : HolAt F (φ z)) (hg : HolAt G (φ z)) :
    brC (fun x => F (φ x)) (fun x => G (φ x)) z = brC F G (φ z) := by
  have fr : HolAt (fun x => (F x).re) (φ z) := hf.linear KC.reₗ
  have fi : HolAt (fun x => (F x).im) (φ z) := hf.linear KC.imₗ
  have gr : HolAt (fun x => (G x).re) (φ z) := hg.linear KC.reₗ
  have gi : HolAt (fun x => (G x).im) (φ z) := hg.linear KC.imₗ
  apply KC.ext
  · rw [brC_re (hf.comp h.hol) (hg.comp h.hol), brC_re hf hg,
      h.br_comp fr gr, h.br_comp fi gi]
  · rw [brC_im (hf.comp h.hol) (hg.comp h.hol), brC_im hf hg,
      h.br_comp fr gi, h.br_comp fi gr]

/-! ## Liouville form test -/

omit [ArcTheory] in
theorem HCanonAt.liouville (h : HCanonAt φ z) (u) :
    liouville (φ z) (difZ φ z u) = liouville z u := by
  rw [← omega_euler, ← h.maps_euler, h.symp, omega_euler]

theorem CanonAt.hCanon (h : CanonAt φ z)
    (eq : ∀ u, liouville (φ z) (difZ φ z u) = liouville z u) : HCanonAt φ z := by
  refine ⟨h, ext_omega fun v => ?_⟩
  obtain ⟨u, rfl⟩ := h.bijective.2 v
  rw [h.symp, omega_euler, omega_euler, eq]

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {m : ℕ} {f : A → Phase n} {g : A → Phase m} {x : A}

/-- Exterior derivative of the pullback. The Hessian terms cancel. -/
theorem omega_pullback (hf : HolAt f x) (u v) :
    omega (difZ f x u) (difZ f x v) =
    difZ (fun y => liouville (f y) (difZ f y v)) x u -
    difZ (fun y => liouville (f y) (difZ f y u)) x v := by
  rw [omega_eq_sub]
  simp only [← liouvilleₗ_apply,
    hf.difZ_bilinear (hf.holAt_difZ_const v),
    hf.difZ_bilinear (hf.holAt_difZ_const u)]
  rw [hf.difZ_comm v u, add_sub_add_right_eq_sub]

theorem omega_pullback_eq (hf : HolAt f x) (hg : HolAt g x)
    {F : A → K} (hF : HolAt F x)
    (eq : ∀ᶠ y in nhdsZ x, ∀ u, liouville (f y) (difZ f y u) =
      liouville (g y) (difZ g y u) + difZ F y u)
    (u v) :
    omega (difZ f x u) (difZ f x v) = omega (difZ g x u) (difZ g x v) := by
  have h (w) : HolAt (fun y => liouville (g y) (difZ g y w)) x :=
    hg.bilinear (hg.holAt_difZ_const w) liouvilleₗ
  rw [omega_pullback hf, omega_pullback hg,
    difZ_congr (eq.mono (fun _ e => e v)), difZ_congr (eq.mono (fun _ e => e u)),
    (h v).difZ_add (hF.holAt_difZ_const v),
    (h u).difZ_add (hF.holAt_difZ_const u), hF.difZ_comm,
    add_sub_add_right_eq_sub]

end

theorem CanonAt.of_liouville (h : HolAt φ z)
    {F : Phase n → K} (hF : HolAt F z)
    (eq : ∀ᶠ y in nhdsZ z, ∀ u, liouville (φ y) (difZ φ y u) =
      liouville y u + difZ F y u) :
    CanonAt φ z :=
  ⟨h, fun u v => by
    simpa only [difZ_id] using omega_pullback_eq h (g := fun y => y) .id hF
      (by simpa only [difZ_id] using eq) u v⟩

theorem HCanonAt.of_liouville (h : HolAt φ z)
    (eq : ∀ᶠ y in nhdsZ z, ∀ u, OpticK.liouville (φ y) (difZ φ y u) = OpticK.liouville y u) :
    HCanonAt φ z :=
  (CanonAt.of_liouville h (.const 0) (by simpa only [difZ_const, add_zero] using eq)).hCanon
    (of_eventually_nhdsZ eq)

/-! ## Mixed generating functions

For phase points `f=(x, p)`, `g=(y, P)` moving on the graph define
`chord f g = P·(y-x)`. We have

    dS(x, P) = d(chord f g) + f*λ - g*λ.

Consequently the map is canonical. Further, in the homogeneous case,
`S(x, P) = chord f g`, which also allows *recovering* a generator from
Liouville preservation when the graph admits the mixed parametrisation.
-/

omit [ArcTheory] in
/-- Pairing the target momentum with the displacement in position. -/
@[expose] def chord (x y : Phase n) : K := liouville y (y - x)

variable {S : Phase n → K} {w : Phase n}

omit [ArcTheory] in
theorem chord_eq (x y : Phase n) : chord x y = y.2 ⬝ᵥ (y.1 - x.1) := rfl

theorem Generated.euler_iff (h : Generated S z w) (hs : HolAt S (z.1, w.2)) :
    difZ S (z.1, w.2) (euler (z.1, w.2)) = S (z.1, w.2) ↔ S (z.1, w.2) = chord z w := by
  rw [difZ_eq_dot hs, chord_eq]
  dsimp only [euler]
  rw [dotProduct_zero, zero_add, h.pos, add_sub_cancel_left, dotProduct_comm, eq_comm]

theorem Generated.eq_chord (h : Generated S z w) (hs : EulerGerm 1 S (z.1, w.2)) :
    S (z.1, w.2) = chord z w :=
  (h.euler_iff hs.hol).mp (by rw [hs.eq, one_smul])

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {f g : A → Phase n} {x : A}

omit [ArcTheory] [Module K A] [Cart A] in
theorem holAt_chord (hf : HolAt f x) (hg : HolAt g x) :
    HolAt (fun y => chord (f y) (g y)) x :=
  hg.bilinear (hg.sub hf) liouvilleₗ

theorem difZ_chord (hf : HolAt f x) (hg : HolAt g x) (u) :
    difZ (fun y => chord (f y) (g y)) x u +
      (liouville (f x) (difZ f x u) - liouville (g x) (difZ g x u)) =
    ((f x).2 - (g x).2) ⬝ᵥ (difZ f x u).1 + ((g x).1 - (f x).1) ⬝ᵥ (difZ g x u).2 := by
  unfold chord
  simp only [← liouvilleₗ_apply]
  rw [hg.difZ_bilinear (hg.sub hf), hg.difZ_sub hf]
  simp only [liouvilleₗ_apply, liouville, Prod.fst_sub]
  rw [dotProduct_comm _ (difZ g x u).2, dotProduct_sub (g x).2, sub_dotProduct]
  abel

theorem Generated.difZ_mixed (h : Generated S (f x) (g x))
    (hf : HolAt f x) (hg : HolAt g x) (hs : HolAt S ((f x).1, (g x).2)) (u) :
    difZ (fun y => S ((f y).1, (g y).2)) x u =
      difZ (fun y => chord (f y) (g y)) x u +
      (liouville (f x) (difZ f x u) - liouville (g x) (difZ g x u)) := by
  rw [difZ_chord hf hg,
    hs.difZ_comp (f := fun y => ((f y).1, (g y).2)) (hf.fst.pair hg.snd),
    hf.fst.difZ_pair hg.snd, hf.difZ_fst, hg.difZ_snd,
    difZ_eq_dot hs, h.mom, h.pos, add_sub_cancel_left, add_sub_cancel_left]

theorem omega_generated (hf : HolAt f x) (hg : HolAt g x)
    (hs : HolAt S ((f x).1, (g x).2))
    (he : ∀ᶠ y in nhdsZ x, Generated S (f y) (g y))
    (u v) :
    omega (difZ f x u) (difZ f x v) = omega (difZ g x u) (difZ g x v) := by
  let m y := ((f y).1, (g y).2)
  have hm : HolAt m x := hf.fst.pair hg.snd
  refine omega_pullback_eq hf hg ((hs.comp (f := m) hm).sub (holAt_chord hf hg)) ?_ u v
  filter_upwards [hf.eventually, hg.eventually, hm.eventually,
    hm.contAtZ.tendsto.eventually hs.eventually, he] with y hf hg hm hs h
  intro w
  rw [(hs.comp hm).difZ_sub (holAt_chord hf hg)]
  dsimp only [m]
  rw [h.difZ_mixed hf hg hs, add_sub_cancel_left, add_sub_cancel]

theorem liouville_generated (hf : HolAt f x) (hg : HolAt g x)
    (hs : EulerGerm 1 S ((f x).1, (g x).2))
    (he : ∀ᶠ y in nhdsZ x, Generated S (f y) (g y)) (u) :
    liouville (f x) (difZ f x u) = liouville (g x) (difZ g x u) := by
  have e : ∀ᶠ y in nhdsZ x, S ((f y).1, (g y).2) = chord (f y) (g y) := by
    filter_upwards [he, (hf.fst.pair hg.snd).contAtZ.tendsto.eventually hs.eventually] with y h
    exact h.eq_chord
  have de := (of_eventually_nhdsZ he).difZ_mixed hf hg hs.hol u
  rw [difZ_congr e] at de
  exact sub_eq_zero.mp (add_eq_left.mp de.symm)

end

theorem CanonAt.of_generated (h : HolAt φ z)
    (hs : HolAt S (toMixed φ z)) (he : ∀ᶠ u in nhdsZ z, Generated S u (φ u)) :
    CanonAt φ z :=
  ⟨h, fun u v => by
    simpa only [difZ_id] using (omega_generated HolAt.id h hs he u v).symm⟩

theorem HCanonAt.of_generated (h : HolAt φ z)
    (hs : EulerGerm 1 S (toMixed φ z)) (he : ∀ᶠ u in nhdsZ z, Generated S u (φ u)) :
    HCanonAt φ z :=
  (CanonAt.of_generated h hs.hol he).hCanon fun u => by
    simpa only [difZ_id] using (liouville_generated HolAt.id h hs he u).symm

theorem Generated.of_chord {f g : Phase n → Phase n}
    (hf : HolAt f z) (hg : HolAt g z)
    (hm : ∀ᶠ x in nhdsZ z, ((f x).1, (g x).2) = x)
    (h : ∀ u, liouville (f z) (difZ f z u) = liouville (g z) (difZ g z u))
    (e : ∀ᶠ x in nhdsZ z, S x = chord (f x) (g x)) :
    Generated S (f z) (g z) := by
  have eq (u) : difZ S ((f z).1, (g z).2) u =
      ((f z).2 - (g z).2) ⬝ᵥ u.1 + ((g z).1 - (f z).1) ⬝ᵥ u.2 := by
    have em := difZ_congr hm u
    rw [hf.fst.difZ_pair hg.snd, hf.difZ_fst, hg.difZ_snd, difZ_id] at em
    have ec := difZ_chord hf hg u
    rw [h, sub_self, add_zero, ← difZ_congr e] at ec
    rw [of_eventually_nhdsZ hm, ec]
    exact congrArg
      (fun v : Phase n => ((f z).2 - (g z).2) ⬝ᵥ v.1 + ((g z).1 - (f z).1) ⬝ᵥ v.2) em
  constructor <;> ext i <;> simp [dx, dp, eq]

theorem mixed_of_liouville {f g : Phase n → Phase n}
    (hf : HolAt f z) (hg : HolAt g z)
    (hm : ∀ᶠ x in nhdsZ z, ((f x).1, (g x).2) = x)
    (h : ∀ᶠ x in nhdsZ z, ∀ u, liouville (f x) (difZ f x u) = liouville (g x) (difZ g x u))
    (e : ∀ᶠ x in nhdsZ z, S x = chord (f x) (g x)) :
    EulerGerm 1 S z ∧ ∀ᶠ x in nhdsZ z, Generated S (f x) (g x) := by
  have hs : HolAt S z := (holAt_chord hf hg).congr (EventuallyEq.symm e)
  have hgen : ∀ᶠ x in nhdsZ z, Generated S (f x) (g x) := by
    filter_upwards [hf.eventually, hg.eventually, eventually_eventually_nhdsZ hm,
      h, eventually_eventually_nhdsZ e] with _ hf hg hm h e
    exact .of_chord hf hg hm h e
  refine ⟨⟨hs, ?_⟩, hgen⟩
  filter_upwards [hgen, hm, hs.eventually, e] with x hx hm hs e
  have he := hx.euler_iff (by rwa [hm])
  rw [hm] at he
  rw [one_smul]
  exact he.mpr e

/-- Extracting the mixed generator of a homogeneous canonical map,
given a regular inverse branch of the mixed projection. -/
theorem writeS_spec (hf : HolAt (nearInv (toMixed φ)) z)
    (hm : ∀ᶠ x in nhdsZ z, toMixed φ (nearInv (toMixed φ) x) = x)
    (h : ∀ᶠ x in nhdsZ z, HCanonAt φ (nearInv (toMixed φ) x)) :
    EulerGerm 1 (writeS φ) z ∧ ∀ᶠ x in nhdsZ z,
      Generated (writeS φ) (nearInv (toMixed φ) x) (φ (nearInv (toMixed φ) x)) := by
  refine mixed_of_liouville hf ((of_eventually_nhdsZ h).hol.comp hf) hm ?_ ?_
  · filter_upwards [hf.eventually, h] with x hf h
    intro u
    rw [h.hol.difZ_comp hf, h.liouville]
  · filter_upwards [hm] with x hm
    rw [chord_eq]
    exact congrArg (fun t : Phase n => t.2 ⬝ᵥ ((φ (nearInv (toMixed φ) x)).1 - t.1)) hm.symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.OpticK
