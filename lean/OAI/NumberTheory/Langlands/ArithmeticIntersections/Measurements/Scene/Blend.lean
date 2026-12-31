module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Moving

/-!
# Convex interpolation via moving experiments

A probe is a blend of others (at fixed weights) if it is dominated by arbitrary sup
of experiments on affine-moving layouts, each dominated at the ends by the others.
This condition implies the convex price inequality, and crucially it is preserved by
basic operations like multiplication, label change and limits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

variable {C : Ac.{0}} [Tensor C] {N : Type} {good : C → Prop}
variable {L M ι : Type} [Finite L] [Finite M]
variable (p : Scene C (RayStar N) good) (w : Weight ι)
variable {J : Sort*}

/-- Convex blend, at the level of probes. -/
@[no_expose]
def Blend (z : Probe p.data L) (x : ι → Probe p.data L) : Prop :=
  z ≤ ⨆ (P : Moving C N L) (a : ι → P.Positions) (_ : ∀ i, P.Valid good (a i))
    (_ : P.Valid good (w.bary a)) (_ : ∀ i, P.eval p (a i) ≤ x i), P.eval p (w.bary a)

theorem blend_moving (P : Moving C N L) (a : ι → P.Positions)
    (h : ∀ i, P.Valid good (a i)) {b} (eq : b = w.bary a) (k : P.Valid good b) :
    p.Blend w (P.eval p b) (fun i => P.eval p (a i)) := by
  subst b
  unfold Blend
  exact le_iSup_of_le P <| le_iSup_of_le a <| le_iSup_of_le h <|
    le_iSup_of_le k (le_iSup_of_le (fun _ => le_rfl) le_rfl)

namespace Blend

variable {p w}
variable {z z' : Probe p.data L} {x x' : ι → Probe p.data L}

@[elab_as_elim]
theorem induction {motive : Probe p.data L → (ι → Probe p.data L) → Prop}
    (h : p.Blend w z x)
    (atom : ∀ (P : Moving C N L) (a : ι → P.Positions) (_ : ∀ i, P.Valid good (a i))
      (_ : P.Valid good (w.bary a)), motive (P.eval p (w.bary a)) (fun i => P.eval p (a i)))
    (mono : ∀ {z z' x x'}, z' ≤ z → (∀ i, x i ≤ x' i) → motive z x → motive z' x')
    (sup : ∀ {J : Type 1} (f : J → Probe p.data L) (x), (∀ j, motive (f j) x) →
      motive (⨆ j, f j) x) :
    motive z x := by
  let J : Type 1 := Σ (P : Moving C N L),
    {a : ι → P.Positions // (∀ i, P.Valid good (a i)) ∧ P.Valid good (w.bary a) ∧
      (∀ i, P.eval p (a i) ≤ x i)}
  let f (j : J) := j.1.eval p (w.bary j.2.val)
  refine mono (z := ⨆ j, f j) (h.trans ?_) (fun _ => le_rfl) (sup f x ?_)
  · simp only [iSup_le_iff]
    intro P a h k l
    exact le_iSup f ⟨P, a, h, k, l⟩
  · rintro ⟨P, a, h, k, l⟩
    exact mono le_rfl l (atom P a h k)

theorem mono (h : p.Blend w z x) (hz : z' ≤ z) (hx : ∀ i, x i ≤ x' i) :
    p.Blend w z' x' := by
  unfold Blend at *
  refine hz.trans (h.trans ?_)
  simp only [iSup_le_iff]
  exact fun P a h k l => le_iSup_of_le P (le_iSup_of_le a (le_iSup_of_le h (le_iSup_of_le k
    (le_iSup_of_le (fun i => (l i).trans (hx i)) le_rfl))))

theorem iSup_left {f : J → Probe p.data L} (h : ∀ j, p.Blend w (f j) x) :
    p.Blend w (⨆ j, f j) x := iSup_le h

theorem iSup {f : J → Probe p.data L} {g : J → ι → Probe p.data L}
    (h : ∀ j, p.Blend w (f j) (g j)) :
    p.Blend w (⨆ j, f j) (fun i => ⨆ j, g j i) :=
  iSup_left fun j => (h j).mono le_rfl fun i => le_iSup (fun j => g j i) j

theorem price [Finite ι] (h : p.Blend w z x) (hp : p.BookLaw good) :
    z.price ≤ w.ebary (fun i => (x i).price) := by
  refine Blend.induction h (fun P a h k => P.convex p hp w a h k) ?_ ?_
  · intro _ _ _ _ hz hx ih
    exact (Probe.price_mono hz).trans (ih.trans
      (w.ebary_mono fun i => Probe.price_mono (hx i)))
  · intro _ f x ih
    simpa only [Probe.price_iSup, iSup_le_iff] using ih

theorem pull (h : p.Blend w z x) (r : M → L) :
    p.Blend w (z.pull r) (fun i => (x i).pull r) := by
  refine Blend.induction h ?_ ?_ ?_
  · intro P a h k
    simp_rw [Moving.eval, p.pull_token (P.legal (h _)), p.pull_token (P.legal k)]
    exact p.blend_moving w (P.pull r) a (fun i => (h i).pull r) rfl (k.pull r)
  · exact fun hz hx ih => ih.mono (Probe.pull_mono r hz) (fun i => Probe.pull_mono r (hx i))
  · intro J f x ih
    rw [Probe.pull_iSup]
    exact iSup_left ih

theorem push (h : p.Blend w z x) (r : L → M) :
    p.Blend w (z.push r) (fun i => (x i).push r) := by
  refine Blend.induction h ?_ ?_ ?_
  · intro P a h k
    simp_rw [Moving.eval, p.push_token (P.legal (h _)), p.push_token (P.legal k)]
    exact p.blend_moving w (P.push r) a (fun i => (h i).push r) rfl (k.push r)
  · exact fun hz hx ih => ih.mono (Probe.push_mono r hz) (fun i => Probe.push_mono r (hx i))
  · intro J f x ih
    rw [Probe.push_iSup]
    exact iSup_left ih

theorem of_shift (h : ∀ ε : ℝ, 0 < ε → p.Blend w (z.shift (-ε : ℝ)) x) :
    p.Blend w z x := by
  unfold Blend at *
  apply Probe.le_of_le_shift
  intro ε he
  simpa only [Probe.shift_shift, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero,
    Probe.shift_zero] using Probe.shift_mono (h ε he) (le_refl (ε : EReal))

theorem mul [Finite ι] (h : p.Blend w z x) (k : p.Blend w z' x') :
    p.Blend w (z * z') (fun i => x i * x' i) := by
  refine Blend.induction h ?_ ?_ ?_
  · intro P a h g
    refine Blend.induction k ?_ ?_ ?_
    · intro Q b h' g'
      simp_rw [← P.pair_eval p Q g g', ← P.pair_eval p Q (h _) (h' _)]
      exact p.blend_moving w (P.pair Q) _ (fun i => P.joint_valid Q (h i) (h' i))
        (P.joint_bary Q w a b).symm (P.joint_valid Q g g')
    · exact fun hz hx ih => ih.mono (mul_le_mul' le_rfl hz)
        (fun i => mul_le_mul' le_rfl (hx i))
    · intro _ f x ih; rw [Probe.mul_iSup]; exact iSup_left ih
  · exact fun hz hx ih => ih.mono (mul_le_mul' hz le_rfl)
      (fun i => mul_le_mul' (hx i) le_rfl)
  · intro _ f x ih; rw [Probe.iSup_mul]; exact iSup_left ih

end Blend
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
