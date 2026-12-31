module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.MendDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Retarded.Weighted
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorSecondChain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import Mathlib.MeasureTheory.Function.Jacobian
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Bookkeeping for the tube correction

Domination of weighted L² by pointwise domination.
The 'charge' of a field: the quantities controlled in L²
throughout. Calculus for pointwise charge estimates.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Common exponential weight, incl arbitrary origin for normalization. -/
structure Weight where
  d : ℝ
  c : ℝ

namespace Weight

def val (w : Weight) (x : X 4) := Real.exp (-w.d * x 0 + w.c)
theorem pos (w : Weight) (x) : 0 < w.val x := Real.exp_pos _
theorem continuous (w : Weight) : Continuous w.val :=
  (((continuous_apply 0).const_mul _).add_const _).rexp

/-- Weighted L² API specialized to our weight, compact regions. -/
def N (w : Weight) (S : Set (X 4)) (f : X 4 → E) :=
  Retarded.wn w.val S f

theorem nonneg (w : Weight) (S) (f : X 4 → E) : 0 ≤ w.N S f := Retarded.wn_nn ..

theorem sq (w : Weight) (S) (f : X 4 → E) :
    w.N S f ^ 2 = ∫ x in S, (w.val x * ‖f x‖)^2 := by
  simp only [N, Retarded.wn_sq, norm_smul, Real.norm_of_nonneg (w.pos _).le]

variable (w : Weight) {S : Set (X 4)} {f : X 4 → E}

theorem region (hs : IsCompact S) : Retarded.Charge w.val S :=
  ⟨⟨hs.measurableSet, hs.closure⟩, w.continuous.continuousOn, fun _ _ => w.pos _⟩

theorem scale (hs : IsCompact S) {g : X 4 → F} (hg : ContinuousOn g S)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, ‖f x‖ ≤ r * ‖g x‖) :
    w.N S f ≤ r * w.N S g :=
  (w.region hs).scale (hg.mono hs.isClosed.closure_subset) hr h

theorem neg : w.N S (-f) = w.N S f := Retarded.wn_neg ..

theorem lp (hs : IsCompact S) (hf : ContinuousOn f S) :
    MemLp (fun x => w.val x • f x) 2 (volume.restrict S) :=
  (w.region hs).mem (hf.mono hs.isClosed.closure_subset)

theorem subdomain (hs : IsCompact S) (hf : ContinuousOn f S) {T} (ht : T ⊆ S) :
    w.N T f ≤ w.N S f :=
  (w.region hs).restrict (hf.mono hs.isClosed.closure_subset) ht

theorem congr (hs : IsCompact S) {g} (h : EqOn f g S) : w.N S f = w.N S g :=
  Retarded.wn_congr hs.measurableSet h

theorem add_le (hs : IsCompact S) (hf : ContinuousOn f S) {g} (hg : ContinuousOn g S) :
    w.N S (fun x => f x + g x) ≤ w.N S f + w.N S g :=
  (w.region hs).add (hf.mono hs.isClosed.closure_subset) (hg.mono hs.isClosed.closure_subset)

theorem smul (c : ℝ) : w.N S (fun x => c • f x) = |c| * w.N S f :=
  Retarded.wn_smul _ _ _ _

theorem zero : w.N S (fun _ => (0 : E)) = 0 := Retarded.wn_zero ..

theorem norm : w.N S (fun x => ‖f x‖) = w.N S f := by
  simp [N, Retarded.wn, norm2, norm_smul]

end Weight

variable {w : ℋ Weight} {S : ℋ (Set (X 4))} {f : ℋ (X 4 → E)}

theorem transfer (hs : Ev (IsCompact S)) {g : ℋ (X 4 → F)} (hg : Ev (ContinuousOn g S))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → K.g.Dom (f x) ‖g x‖) :
    K.g.Dom (w.N S f) (w.N S g) := by
  intro ε hε
  have hu : Ev (∀ x ∈ S, ‖f x‖ ≤ K.val ^ ε * ‖g x‖) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    evt [h x hx ε hε] with ht
    simpa using ht
  evt [hu, hg, hs]
  have hp := (Real.rpow_pos_of_pos K.pos ε).le
  rw [Real.norm_of_nonneg (w.nonneg _ _), abs_of_nonneg (w.nonneg _ _)]
  exact w.scale hs hg hp hu

/-- Keep track of the topological hypotheses too. -/
structure Budget (K : Scale) (w : ℋ Weight) (S : ℋ (Set (X 4)))
    (f : ℋ (X 4 → E)) (r : ℋ ℝ) : Prop where
  compact : Ev (IsCompact S)
  cts : Ev (ContinuousOn f S)
  bound : K.g.Dom (w.N S f) r

namespace Budget
variable {r s : ℋ ℝ}

theorem test (hf : Budget K w S f r) {g : ℋ (X 4 → F)} (hg : Ev (ContinuousOn g S))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ S) → K.g.Dom (g x) ‖f x‖) :
    Budget K w S g r :=
  ⟨hf.compact, hg, (transfer hf.compact hf.cts h).trans hf.bound⟩

theorem trans (hf : Budget K w S f r) (h : K.g.Dom r s) :
    Budget K w S f s :=
  ⟨hf.compact, hf.cts, hf.bound.trans h⟩

theorem self (hs : Ev (IsCompact S)) (hf : Ev (ContinuousOn f S)) :
    Budget K w S f (w.N S f) :=
  ⟨hs, hf, .refl⟩

theorem mono (hf : Budget K w S f r) {T : ℋ (Set (X 4))}
    (ht : Ev (IsCompact T)) (h : Ev (T ⊆ S)) : Budget K w T f r := by
  refine ⟨ht, ?_, hf.bound.mono_left ?_⟩
  · evt [hf.cts, h] with hf h
    exact hf.mono h
  · evt [hf.compact, hf.cts, h] with hs hf h
    rw [Real.norm_of_nonneg (w.nonneg _ _), Real.norm_of_nonneg (w.nonneg _ _)]
    exact w.subdomain hs hf h

theorem norm (hf : Budget K w S f r) : Budget K w S (fun x => ‖f x‖) r :=
  ⟨hf.compact, hf.cts.mono fun h => h.norm, hf.bound.congr (Ev.all w.norm.symm)⟩

theorem smul (hf : Budget K w S f r) (a : ℋ ℝ) :
    Budget K w S (fun x => a • f x) (a * r) :=
  ⟨hf.compact, hf.cts.mono fun h => continuousOn_const.smul h,
    ((Gauge.Dom.refl.abs_left (a := a)).mul hf.bound).congr (Ev.all (w.smul a).symm)⟩

theorem mul {g : ℋ (X 4 → ℝ)} (hg : Budget K w S g r) (a : ℋ ℝ) :
    Budget K w S (fun x => a * g x) (a * r) :=
  hg.smul a

theorem add (hf : Budget K w S f r) {g : ℋ (X 4 → E)} (hg : Budget K w S g r) :
    Budget K w S (fun x => f x + g x) r := by
  refine ⟨hf.compact, ?_, (hf.bound.add hg.bound).mono_left ?_⟩
  · evt [hf.cts, hg.cts] with hf hg
    exact hf.add hg
  · evt [hf.compact, hf.cts, hg.cts] with hs hf hg
    rw [Real.norm_of_nonneg (w.nonneg _ _)]
    exact (w.add_le hs hf hg).trans (le_abs_self _)

theorem zero (hs : Ev (IsCompact S)) : Budget K w S (fun _ => (0 : E)) r :=
  ⟨hs, Ev.all continuousOn_const,
    Gauge.Dom.zero.congr (Ev.all w.zero.symm)⟩

theorem sum {ι : Type} {g : ℋ (ι → X 4 → E)} (hs : Ev (IsCompact S))
    (hg : ∀ i, Budget K w S (g i) r) (t : Finset ι) :
    Budget K w S (fun x => ∑ i ∈ t, g i x) r := by
  simpa only [Finset.sum_fn] using seq_sum_induction (A := X 4 → E) (s := t) (f := g)
    (fun f => Budget K w S f r) (fun h k => h.add k) (zero hs) (fun i _ => hg i)

theorem pi {ι : Type} [Fintype ι] {g : ℋ (X 4 → ι → E)} (hs : Ev (IsCompact S))
    (hg : ∀ i, Budget K w S (fun x => g x i) r) :
    Budget K w S g r := by
  refine (sum hs (fun i => (hg i).norm) Finset.univ).test ?_ ?_
  · have h : Ev (∀ i, ContinuousOn (fun x => g x i) S) :=
      eventually_all.mpr fun i => (hg i).cts
    exact h.mono fun h => continuousOn_pi.mpr h
  · refine fun x _ => .tuple fun i => .of_le (Ev.all ?_)
    intro
    rw [Real.norm_eq_abs, abs_abs]
    exact (Finset.single_le_sum (f := fun i => ‖g x i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (le_abs_self _)

end Budget

/-- Contraction of the Hessian. -/
def principal (A : Mat 4) (f : X 4 → E) (x : X 4) :=
  ∑ i, ∑ j, A i j • hes4 f x i j

def charge (k : ℝ) (A : Mat 4) (f : X 4 → E) (x : X 4) :=
  ‖f x‖ + ‖grad4 f x‖ + ‖principal A f x‖ + k⁻¹ * ‖hes4 f x‖

section
variable {S : Set (X 4)} {f : X 4 → E}

theorem grad_cts (hf : COn 1 f S) : ContinuousOn (grad4 f) S :=
  continuousOn_pi.mpr fun i => (hf.pd i (l := 0) le_rfl).continuousOn

theorem hes_cts (hf : COn 2 f S) : ContinuousOn (hes4 f) S :=
  continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
    ((hf.pd j le_rfl).pd i (l := 0) le_rfl).continuousOn

variable {A : X 4 → Mat 4}

theorem principal_cts (h : ContinuousOn A S) (hf : COn 2 f S) :
    ContinuousOn (fun x => principal (A x) f x) S :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((continuousOn_pi.mp (continuousOn_pi.mp h i)) j).smul
      (continuousOn_pi.mp (continuousOn_pi.mp (hes_cts hf) i) j)

theorem charge_cts {k} (h : ContinuousOn A S) (hf : COn 2 f S) :
    ContinuousOn (fun x => charge k (A x) f x) S :=
  ((hf.continuousOn.norm.add (grad_cts (hf.lower (by decide))).norm).add
    (principal_cts h hf).norm).add (continuousOn_const.mul (hes_cts hf).norm)

end

structure Charged (K : Scale) (A : ℋ (Mat 4)) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) (r : ℋ ℝ) : Prop where
  val : K.g.Dom (f x) r
  grad : K.g.Dom (grad4 f x) r
  princ : K.g.Dom (principal A f x) r
  hes : K.g.Dom (hes4 f x) (K.val * r)

variable {A B : ℋ (Mat 4)} {x : ℋ (X 4)} {r : ℋ ℝ}

namespace Charged

theorem total (h : Charged K A f x r) : K.g.Dom (charge K.val A f x) r := by
  refine ((h.val.norm.add h.grad.norm).add h.princ.norm).add ?_
  dominance only [h.hes]

theorem of_total (h : K.g.Dom (charge K.val A f x) r) : Charged K A f x r := by
  unfold charge at h
  constructor <;> dominance only [h]

theorem pd_dom (h : Charged K A f x r) (i : ℋ (Fin 4)) : K.g.Dom (pd i f x) r :=
  h.grad.coord i

theorem principal_dom (h : Charged K A f x r) (hb : K.g.Dom (B - A) K.val⁻¹) :
    K.g.Dom (principal B f x) r := by
  suffices herr : K.g.Dom (principal (B - A) f x) r from
    (herr.add h.princ).congr (Ev.all (by
      intro
      simp only [principal, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sub_add_cancel]))
  refine .sum _ fun i _ => .sum _ fun j _ => ?_
  exact (((hb.coord i).coord j).smul ((h.hes.coord i).coord j)).congr_right
    (Ev.all (inv_mul_cancel_left₀ K.pos.ne' _))

end Charged

theorem smul_dom {c : ℋ ℝ} {y : ℋ E} (hc : K.g.Dom c 1) (hy : K.g.Dom y r) :
    K.g.Dom (c • y) r :=
  (hc.smul hy).congr_right (Ev.all (one_mul _))

theorem mul_dom {c y : ℋ ℝ} (hc : K.g.Dom c 1) (hy : K.g.Dom y r) :
    K.g.Dom (c * y) r :=
  (hc.mul hy).congr_right (Ev.all (one_mul _))

theorem lift_dom (K : Scale) (r : ℋ ℝ) : K.g.Dom r (K.val * r) := by dominance

theorem Charged.comp {P : ℋ (X 4 → X 4)} (hf : Ev (CAt 2 f (P x))) (hp : Ev (CAt 2 P x))
    (h : Charged K B f (P x) r) (h₁ : K.g.Dom (grad4 P x) 1)
    (h₂ : K.g.Dom (hes4 P x) 1) (ha : K.g.Dom A 1)
    (hb : Ev (A.pull (jac P x).tp = B)) : Charged K A (f ∘ P) x r := by
  refine ⟨h.val, .tuple fun i => ?_, ?_, .tuple fun i => .tuple fun j => ?_⟩
  · have hg : K.g.Dom (∑ a, pd i P x a • pd a f (P x)) r :=
      .sum _ fun a _ => smul_dom ((h₁.coord i).coord a) (h.pd_dom a)
    refine hg.congr ?_
    evt [hf, hp]
    exact (pd_comp i (hf.diff (by decide)) (hp.diff (by decide))).symm
  · have hl : K.g.Dom (∑ i, ∑ j, A i j • ∑ a, hes4 P x i j a • pd a f (P x)) r :=
      .sum _ fun i _ => .sum _ fun j _ =>
        smul_dom ((ha.coord i).coord j)
          (.sum _ fun a _ => smul_dom (((h₂.coord i).coord j).coord a) (h.pd_dom a))
    refine (hl.add h.princ).congr ?_
    evt [hf, hp, hb]
    rw [← hb]
    exact (A.tr_pd_pd_comp hf hp).symm
  · have hl : K.g.Dom (∑ a, hes4 P x i j a • pd a f (P x)) r :=
      .sum _ fun a _ => smul_dom (((h₂.coord i).coord j).coord a) (h.pd_dom a)
    have ht : K.g.Dom (∑ a, ∑ b, (pd i P x a * pd j P x b) • hes4 f (P x) a b) (K.val * r) :=
      .sum _ fun a _ => .sum _ fun b _ =>
        smul_dom (mul_dom ((h₁.coord i).coord a) ((h₁.coord j).coord b))
          ((h.hes.coord a).coord b)
    refine ((hl.trans (lift_dom _ _)).add ht).congr ?_
    evt [hf, hp]
    exact (pd_pd_comp hf hp i j).symm

theorem clm_dom {L : ℋ (E →L[ℝ] F)} {y : ℋ E} (hl : K.g.Dom L 1) (hy : K.g.Dom y r) :
    K.g.Dom (L y) r :=
  (hl.clm_apply hy).congr_right (Ev.all (one_mul _))

section
variable {L : X 4 → (E →L[ℝ] F)} {f : X 4 → E} {x : X 4}

theorem hes_app (hl : CAt 2 L x) (hf : CAt 2 f x) (i j) :
    hes4 (fun x => L x (f x)) x i j = hes4 L x i j (f x) + pd j L x (pd i f x) +
      pd i L x (pd j f x) + L x (hes4 f x i j) :=
  pd_pd_bilinear (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) i j hl hf

end

theorem Charged.app {L : ℋ (X 4 → E →L[ℝ] F)}
    (hl : Ev (CAt 2 L x)) (hf : Ev (CAt 2 f x)) (h : Charged K A f x r)
    (h₀ : K.g.Dom (L x) 1) (h₁ : K.g.Dom (grad4 L x) 1)
    (h₂ : K.g.Dom (hes4 L x) 1) (ha : K.g.Dom A 1) :
    Charged K A (fun x => L x (f x)) x r := by
  let g : ℋ (X 4 → F) := fun x => L x (f x)
  have he (i j) : K.g.Dom (hes4 g x i j - L x (hes4 f x i j)) r := by
    refine (((clm_dom ((h₂.coord i).coord j) h.val).add
      (clm_dom (h₁.coord j) (h.pd_dom i))).add (clm_dom (h₁.coord i) (h.pd_dom j))).congr ?_
    evt [hl, hf]
    unfold g grad4
    rw [hes_app hl hf, add_sub_cancel_right]
  refine ⟨clm_dom h₀ h.val, .tuple fun i => ?_, ?_, .tuple fun i => .tuple fun j => ?_⟩
  · refine ((clm_dom (h₁.coord i) h.val).add (clm_dom h₀ (h.pd_dom i))).congr ?_
    evt [hl, hf]
    exact (pd_eval i (hl.diff (by decide)) (hf.diff (by decide))).symm
  · have hp : K.g.Dom (∑ i, ∑ j, A i j • (hes4 g x i j - L x (hes4 f x i j))) r :=
      .sum _ fun i _ => .sum _ fun j _ => smul_dom ((ha.coord i).coord j) (he i j)
    refine (hp.add (clm_dom h₀ h.princ)).congr (Ev.all ?_)
    intro
    simp only [principal, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul, g, sub_add_cancel]
  · exact (((he i j).trans (lift_dom _ _)).add
      (clm_dom h₀ ((h.hes.coord i).coord j))).congr (Ev.all (sub_add_cancel ..))

/-! ## Change of variables -/

theorem Weight.image (w : Weight) {P : X 4 → X 4} {S : Set (X 4)}
    (hs : IsCompact S)
    (hp' : ∀ x ∈ S, DifferentiableAt ℝ P x) (hi : InjOn P S) (f : X 4 → E) :
    w.N (P '' S) f =
      w.N S (fun x => √|(jac P x).det| * (w.val (P x) / w.val x) * ‖f (P x)‖) := by
  refine (sq_eq_sq₀ (w.nonneg _ _) (w.nonneg _ _)).mp ?_
  rw [w.sq, w.sq, integral_image_eq_integral_abs_det_fderiv_smul _
    hs.measurableSet (fun x hx => (hp' x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  congr 1
  ext x
  simp only [fderiv_det_eq, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (abs_nonneg _),
    smul_eq_mul, div_pow, mul_assoc]
  rw [mul_left_comm (w.val x ^ 2), ← mul_assoc (w.val x ^ 2),
    mul_div_cancel₀ _ (pow_ne_zero _ (w.pos x).ne')]

/-- Pull back continuous data. Assume a left inverse (only needs
derivative bounds at the points used). -/
theorem Budget.pull {P Q : ℋ (X 4 → X 4)} {T : ℋ (Set (X 4))}
    (hf : Budget K w S f r) (ht : Ev (IsCompact T))
    (hp : Ev (ContinuousOn P T)) (hm : Ev (MapsTo P T S))
    (hi : Ev (LeftInvOn Q P T))
    (hq : Ev (∀ x ∈ T, DifferentiableAt ℝ Q (P x)))
    (hb : ∀ x : ℋ (X 4), Ev (x ∈ T) → K.g.Dom (grad4 Q (P x)) 1)
    (hw : ∀ x : ℋ (X 4), Ev (x ∈ T) → K.g.Dom (w.val x / w.val (P x)) 1) :
    Budget K w T (f ∘ P) r := by
  refine ⟨ht, ?_, ?_⟩
  · evt [hf.cts, hp, hm] with hf hp hm
    exact hf.comp hp hm
  have hc : Ev (IsCompact (P '' T)) := by
    evt [ht, hp]
    exact ht.image_of_continuousOn hp
  let g : ℋ (X 4 → ℝ) := fun y =>
    √|(jac Q y).det| * (w.val (Q y) / w.val y) * ‖(f ∘ P) (Q y)‖
  have he : Ev (w.N (P '' T) g = w.N T (f ∘ P)) := by
    evt [hc, hi, hq]
    have h := w.image hc (P := Q) (forall_mem_image.mpr hq)
      (LeftInvOn.injOn hi.rightInvOn_image) (f ∘ P)
    rw [hi.image_image] at h
    exact h.symm
  have hj := hf.mono hc (hm.mono fun h => h.image_subset)
  refine ((transfer hc hj.cts ?_).trans hj.bound).congr he
  intro y hy
  have hxy : Ev (Q y ∈ T ∧ P (Q y) = y) := by
    evt [hy, hi]
    obtain ⟨x, hx, he⟩ := hy
    rw [← he, hi hx]
    exact ⟨hx, rfl⟩
  have hx := hxy.mono fun h => h.1
  have hh : K.g.Dom (grad4 Q y) 1 :=
    (hb _ hx).congr (hxy.mono fun h => by rw [h.2])
  unfold g
  refine mul_dom (mul_dom ?_ ((hw _ hx).congr ?_)) (.congr .refl ?_)
  · have hd : K.g.Dom (jac Q y).det 1 :=
      (Gauge.Dom.det (Gauge.Dom.tp hh)).congr_right (Ev.all (one_pow _))
    dominance only [hd]
  · exact hxy.mono fun h => by rw [h.2]
  · exact hxy.mono fun h => by rw [Function.comp_apply, h.2]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
