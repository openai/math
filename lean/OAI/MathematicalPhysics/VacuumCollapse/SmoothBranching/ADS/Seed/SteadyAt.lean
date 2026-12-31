module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Tilt

/-!
# Steady estimates

For evolution in the cap (ADS seed). Input fields into a repair or patch
can have bounded derivatives to a fixed order and only crude high-order
bounds. We use the following simple form: all derivatives through
order k cost 1; beyond that, charge T per additional derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Filter
open scoped Topology ContDiff
open scoped FastInstances FastInstances.Normed

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def SteadyAt (k : ℕ) (T : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  ∀ j : ℕ, JetAt .base (k + j) (T ^ j) f x

namespace SteadyAt

variable {k : ℕ} {T : Hy ℝ}

section
variable {f g : Hy (E → F)} {x : Hy E}

lemma low (h : SteadyAt k T f x) : JetAt .base k 1 f x := by
  simpa only [pow_zero, add_zero] using h 0

lemma val (h : SteadyAt k T f x) : ‖f x‖ ≲ 1 := Budget.bound_base.mp h.low.val

lemma of_le {l : ℕ} (h : SteadyAt k T f x) (hl : l ≤ k) :
    SteadyAt l T f x :=
  fun j => (h j).of_le (.of_forall (Nat.add_le_add_right hl j))

lemma congr (h : SteadyAt k T f x) (he : Ev (g =ᶠ[𝓝 x] f)) :
    SteadyAt k T g x :=
  fun j => (h j).congr he

lemma add (hf : SteadyAt k T f x) (hg : SteadyAt k T g x) :
    SteadyAt k T (fun y => f y + g y) x :=
  fun j => (hf j).add (hg j)

lemma sub (hf : SteadyAt k T f x) (hg : SteadyAt k T g x) :
    SteadyAt k T (fun y => f y - g y) x :=
  fun j => (hf j).sub (hg j)

lemma prodMk {g : Hy (E → G)} (hf : SteadyAt k T f x) (hg : SteadyAt k T g x) :
    SteadyAt k T (fun y => (f y, g y)) x :=
  fun j => (hf j).prodMk (hg j)

lemma map (hf : SteadyAt k T f x) (L : F →L[ℝ] G) :
    SteadyAt k T (fun y => L (f y)) x :=
  fun j => (hf j).map L

lemma fst {f : Hy (E → F × G)} (hf : SteadyAt k T f x) :
    SteadyAt k T (fun y => (f y).1) x :=
  fun j => (hf j).fst

lemma snd {f : Hy (E → F × G)} (hf : SteadyAt k T f x) :
    SteadyAt k T (fun y => (f y).2) x :=
  fun j => (hf j).snd

lemma pre {g : Hy (F → G)} (hg : SteadyAt k T g (f x))
    (hf : AllJetAt .base 1 f x) : SteadyAt k T (fun y => g (f y)) x :=
  fun j => (hf _).comp_left (hg j) (.const _)

lemma one_le_pow (hT : 1 ≲ T) (j : ℕ) : 1 ≲[Budget.base] T ^ j :=
  Budget.bound_base.mpr (by simpa only [one_pow] using hT.pow j)

lemma of_all (h : AllJetAt .base 1 f x) (hT : 1 ≲ T) :
    SteadyAt k T f x :=
  fun j => (h _).mono (one_le_pow hT j)

lemma step {d : Hy (E → E →L[ℝ] F)}
    (hd : SteadyAt k T d x) (hv : ‖f x‖ ≲ 1)
    (he : Ev (∀ᶠ y in 𝓝 x, HasFDerivAt f (d y) y)) (hT : 1 ≲ T) :
    SteadyAt (k+1) T f x := by
  intro j
  simpa only [Nat.add_right_comm k j 1] using
    (hd j).of_hasFDerivAt ((Budget.bound_base.mpr hv).trans (one_le_pow hT j)) he

protected lemma fderiv (hf : SteadyAt (k+1) T f x) :
    SteadyAt k T (fderiv ℝ f) x :=
  fun j => JetAt.fderiv (by simpa only [Nat.add_right_comm k 1 j] using hf j)

end

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : Hy ((ι → ℝ) → E)} {x : Hy (ι → ℝ)}

protected lemma pd (hf : SteadyAt (k+1) T f x) (i : ι) :
    SteadyAt k T (pd i f) x :=
  fun j => JetAt.pd i (by simpa only [Nat.add_right_comm k 1 j] using hf j)

lemma tilt_zero_iff (hT : 1 ≲ T) :
    SteadyAt 0 T f x ↔ TiltAt .base 1 (fun _ => T) f x := by
  constructor
  · intro h
    exact .of_jet (hT.nz (.of_forall one_ne_zero)) fun j =>
      by simpa only [zero_add, one_mul] using h j
  · intro h j
    simpa only [zero_add, one_mul] using h.jet (fun _ => .refl _) (Budget.bound_base.mpr hT) j

lemma tilt (hf : SteadyAt k T f x) (hT : 1 ≲ T) :
    TiltAt .base 1 (fun _ => T) f x :=
  (tilt_zero_iff hT).mp (hf.of_le (Nat.zero_le k))

/-- Postcomposition with a map with bounded jets. -/
lemma post {g : Hy (E → F)} (hf : SteadyAt k T f x)
    (hg : AllJetAt .base 1 g (f x)) (hT : 1 ≲ T) :
    SteadyAt k T (fun y => g (f y)) x := by
  induction k generalizing E F with
  | zero => exact (tilt_zero_iff hT).mpr ((hf.tilt hT).post hg)
  | succ k ih =>
    have hD := (hf.of_le (Nat.le_succ k)).prodMk hf.fderiv
    let H : Hy ((E × ((ι → ℝ) →L[ℝ] E)) → ((ι → ℝ) →L[ℝ] F)) :=
      fun z => (fderiv ℝ g z.1).comp z.2
    have hH : AllJetAt .base 1 H (f x, fderiv ℝ f x) := by
      have hid := AllJetAt.id hD.low.val
      exact ((hid.fst.comp_left hg.fderiv).bilinear (ContinuousLinearMap.compL ℝ _ _ _)
        hid.snd).mono (by simpa only [one_mul] using (Budget.Bound.refl (b := .base) 1))
    refine (ih hD hH).step (Budget.bound_base.mp hg.val) ?_ hT
    filter_upwards [(hf.of_le (Nat.succ_pos _)).low.cd, (hg 1).cd] with _ h₁ h₂
    filter_upwards [h₁.eventually (by simp), h₁.continuousAt.eventually
      (h₂.eventually (by simp))] with y u v
    exact (v.differentiableAt (by simp)).hasFDerivAt.comp y
      (u.differentiableAt (by simp)).hasFDerivAt

lemma post_smooth {g : E → F} {z : E} (hf : SteadyAt k T f x)
    (hg : ContDiffAt ℝ ∞ g z) (hz : Near (𝓝 z) (f x)) (hT : 1 ≲ T) :
    SteadyAt k T (fun y => g (f y)) x :=
  hf.post (.of_near hg hz) hT

/-- If the amplitude in tilted estimates pays for k derivatives
with a margin, the field satisfies steady estimates. -/
lemma of_small {b : Budget} {A : Hy ℝ} (hf : TiltAt b A (fun _ => T) f x)
    (hA : A * T ^ k ≺[b] 1) (hT : 1 ≲ T) : SteadyAt k T f x := by
  intro j
  have g := hf.jet (fun _ => .refl _) (b.of_bound hT) (k + j)
  have h : jnorm (k + j) f x ≺[b] T ^ j := by
    intro hh
    have hj := (hh.trans g.bound).mul (.refl (T^j)⁻¹)
    have hz := hT.nz (.of_forall one_ne_zero)
    apply hA
    refine .trans (.of_abs_le ?_) (hj.trans (.of_abs_le ?_))
    · filter_upwards [hz] with _ e using by rw [mul_inv_cancel₀ (pow_ne_zero _ e)]
    · filter_upwards [hz] with _ e
      rw [pow_add, ← mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ e), mul_one]
  exact ⟨g.cd, Budget.bound_base.mpr h.strict.bound⟩

end SteadyAt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
