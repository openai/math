module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Shared tools for the affine comparison

Relative argument accuracy along arcs (`Breeze`). Some change-of-variable tools.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option linter.unusedSectionVars false -- uniform parameters in the internal lemmas

@[expose] public section
noncomputable section

/-!
## Arc-valued parameters with a budget for increments

Convenience lemmas used in the proofs for the affine comparison in the
ADS memory argument.
-/

section

open ZoomCalc

variable [Zoom]

/-- Relative precision calculus. The path moves holomorphically in a
region of size `Price p` and by increments on a finer scale
`High (r+p)`. We typically use a large positive `r`. -/
structure Breeze {A : Type} [Sub A] [Prices A] [Arcs A] (r p : ℝ) (x : K → A) : Prop where
  arc : Arc x
  price (i : K) : i ∈ delta → Price p (x i)
  step (i : K) : i ∈ delta → High (r+p) (x i - x 0)

namespace Breeze

variable {r p q : ℝ}

section
variable {A : Type} [Sub A] [Prices A] [Arcs A] {x : K → A}

theorem mono (h : Breeze r p x) (hq : q ≤ p) : Breeze r q x :=
  ⟨h.arc, fun i hi => (h.price i hi).mono hq,
    fun i hi => (h.step i hi).mono (by gcongr)⟩

theorem weaken (h : Breeze r p x) {s} (hs : s ≤ r) : Breeze s p x :=
  ⟨h.arc, h.price, fun i hi => (h.step i hi).mono (by gcongr)⟩

theorem center (h : Breeze r p x) : Price p (x 0) :=
  h.price _ zero_mem_delta

end

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  {x y : K → A}

theorem const {a : A} (h : Price p a) : Breeze r p (fun _ => a) :=
  ⟨.const a, fun _ _ => h, fun _ _ => by rw [sub_self]; exact .zero⟩

theorem add (h : Breeze r p x) (k : Breeze r p y) :
    Breeze r p (fun i => x i + y i) :=
  ⟨h.arc.add k.arc, fun i hi => (h.price i hi).add (k.price i hi),
    fun i hi => by rw [add_sub_add_comm]; exact (h.step i hi).add (k.step i hi)⟩

theorem neg (h : Breeze r p x) : Breeze r p (fun i => -x i) :=
  ⟨h.arc.neg, fun i hi => (h.price i hi).neg,
    fun i hi => by rw [neg_sub_neg]; exact (h.step i hi).sub_symm⟩

theorem sub (h : Breeze r p x) (k : Breeze r p y) :
    Breeze r p (fun i => x i - y i) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem smul {f : K → K} (h : Breeze r p f) (k : Breeze r q y) :
    Breeze r (p+q) (fun i => f i • y i) where
  arc := h.arc.smul k.arc
  price i hi := (h.price i hi).smul (k.price i hi)
  step i hi := by
    refine High.sub_trans (b := f i • y 0) ?_ ?_
    · rw [← smul_sub, add_left_comm]
      exact (h.price i hi).smul_high (k.step i hi)
    · rw [← sub_smul, ← add_assoc]
      exact (h.step i hi).smul_price k.center

end

section
variable {x y : K → K}

theorem mul (h : Breeze r p x) (k : Breeze r q y) :
    Breeze r (p+q) (fun i => x i * y i) :=
  h.smul k

theorem sq (h : Breeze r p x) : Breeze r (p+p) (fun i => x i ^ 2) := by
  simp only [pow_two]
  exact h.mul h

theorem inv [ArcTheory] (h : Breeze r p x) (l : ∀ i ∈ delta, Low p (x i)) :
    Breeze r (-p) (fun i => (x i)⁻¹) where
  arc := h.arc.inv h.price (l _ zero_mem_delta)
  price i hi := (l i hi).inv
  step i hi := by
    have l0 := l 0 zero_mem_delta
    rw [inv_sub_inv (l i hi).ne_zero l0.ne_zero,
      show r + -p = (r+p)-(p+p) by abel]
    exact (h.step i hi).sub_symm.div ((l i hi).mul l0)

theorem div [ArcTheory] (h : Breeze r p x) (k : Breeze r q y)
    (l : ∀ i ∈ delta, Low q (y i)) :
    Breeze r (p-q) (fun i => x i / y i) := by
  simp only [div_eq_mul_inv, sub_eq_add_neg]
  exact h.mul (k.inv l)

variable [ElemTheory]

theorem sqrt (h : Breeze r p x) (l : Low p (x 0)) (hn : ∀ i ∈ delta, 0 ≤ x i) :
    Breeze r (p/2) (fun i => K.sqrt (x i)) where
  arc := h.arc.sqrt l (fun i hi => (h.price i hi).sub h.center)
  price i hi := (h.price i hi).sqrt
  step i hi := by
    have l' := (ExactPrice.sqrt ⟨h.center,l⟩ (hn _ zero_mem_delta)).low
    have lb : Low (p/2) (K.sqrt (x i) + K.sqrt (x 0)) :=
      l'.of_abs_le (by
        rw [abs_of_nonneg (K.sqrt_nonneg _)]
        exact le_trans (le_add_of_nonneg_left (K.sqrt_nonneg _)) (le_abs_self _))
    rw [← mul_div_cancel_right₀ (K.sqrt (x i) - _) lb.ne_zero,
      mul_comm, ← sq_sub_sq, K.sq_sqrt (hn i hi), K.sq_sqrt (hn 0 zero_mem_delta),
      show r+p/2 = (r+p)-p/2 by ring]
    exact (h.step i hi).div lb

theorem abs (h : Breeze r p x) (l : Low p (x 0)) :
    Breeze r p (fun i => |x i|) := by
  have l' : Low (p+p) (x 0 ^ 2) := by rw [pow_two]; exact l.mul l
  simpa only [add_self_div_two, K.sqrt_sq_eq_abs] using
    h.sq.sqrt l' (fun _ _ => sq_nonneg _)

end

end Breeze

end

/-!
## Integration tools

Compact enclosures and affine change of variables.
-/

namespace WarpCov

open ZoomCalc

variable [Zoom] [IntegrationTheory]

theorem cov_scale {f : K → KC} (hf : IntegrableZ f volumeZ) {d} (hd : d ≠ 0) :
    ∫ᶻ x, f (x/d) = |d| • integralZ volumeZ f := by
  have one : Nat.card (Cart.Index K) = 1 := by change Nat.card Unit = 1; simp
  rw [← volumeZ_scale hf (inv_ne_zero hd), one, pow_one, abs_inv,
    smul_inv_smul₀ (abs_ne_zero.mpr hd)]
  simp only [smul_eq_mul, div_eq_inv_mul]

-- A compact set containing all points of a given price

theorem encl {A R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (p : ℝ) :
    ∃ s : Set A, CompactZ s ∧ ∀ x, Price p x → x ∈ s := by
  classical
  have : BoundSupportZ (fun x : A => if Price p x then 1 else 0) :=
    ⟨p, fun x hx => by_contra fun h => hx (ite_eq_right h)⟩
  obtain ⟨s, hs, -, hs'⟩ := this.hasCompactSupport
  exact ⟨s, hs, fun x hx => hs' x trivial (by beta_reduce; rw [ite_eq_left hx]; decide)⟩

theorem cov_affine {f : K → KC} (hf : IntegrableZ f volumeZ) {d} (hd : d ≠ 0) (τ : K) :
    ∫ᶻ x, f ((τ-x)/d) = |d| • integralZ volumeZ f := by
  let u := fun x => f (x/(-d))
  have hu : IntegrableZ u volumeZ := by
    obtain ⟨lf,p,hp⟩ := integrableZ_volumeZ.mp hf
    obtain ⟨q,hq⟩ := exists_price (-d)
    refine (lf.comp (.div .id (.const _) (fun _ _ => neg_ne_zero.mpr hd))
      (fun _ _ => trivial)).integrable_volumeZ ⟨p+q, fun x hx => ?_⟩
    rw [← div_mul_cancel₀ x (neg_ne_zero.mpr hd)]
    exact (hp _ hx).mul hq
  rw [← abs_neg d, ← cov_scale hf (neg_ne_zero.mpr hd), ← volumeZ_translate (-τ) hu]
  simp only [u, div_neg, ← neg_div, neg_add_rev, neg_neg, sub_eq_add_neg]

end WarpCov

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
