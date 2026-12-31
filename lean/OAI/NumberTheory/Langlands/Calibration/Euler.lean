module

public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.Calibration.Defs
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Euler sums

For a bounded cohomological probe the alternating sum is a charge.
We do not choose a suspension functor here: it suffices to rotate
two-arrows-at-a-time.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Law

/-- Alternating finite sum (zero by convention outside finite support). -/
@[expose] def alt (f : ℤ → ℝ) : ℝ := ∑ᶠ n : ℤ, (-1) ^ n * f n

open Function

private theorem signedFinite {f : ℤ → ℝ} (h : HasFiniteSupport f) :
    HasFiniteSupport (fun n => (-1)^n * f n) :=
  Set.Finite.subset h (support_mul_subset_right _ _)

theorem alt_add {f g : ℤ → ℝ} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    alt (fun n => f n + g n) = alt f + alt g := by
  simp only [alt, mul_add]
  exact finsum_add_distrib (signedFinite hf) (signedFinite hg)

theorem alt_mul (c : ℝ) (f : ℤ → ℝ) : alt (fun n => c * f n) = c * alt f := by
  unfold alt
  rw [mul_finsum]
  exact finsum_congr fun n => mul_left_comm ..

theorem finite_add {f g : ℤ → ℝ} (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    HasFiniteSupport (fun n => f n + g n) :=
  (Set.Finite.union hf hg).subset (support_add f g)

theorem finite_succ {f : ℤ → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun n => f (n+1)) :=
  Set.Finite.preimage (f := fun n => n + (1:ℤ)) (fun _ _ _ _ h => add_right_cancel h) hf

theorem alt_succ (f : ℤ → ℝ) : alt (fun n => f (n+1)) = -alt f := by
  have e := finsum_comp_equiv (Equiv.addRight (1:ℤ)) (f := fun n => (-1)^n * f n)
  change ∑ᶠ n, (-1)^(n+1) * f (n+1) = alt f at e
  rw [← e, ← finsum_neg_distrib]
  apply finsum_congr
  intro n
  rw [zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0), zpow_one]
  ring

theorem alt_cancel {x y z : ℤ → ℝ}
    (hx : HasFiniteSupport x) (hy : HasFiniteSupport y) (hz : HasFiniteSupport z)
    (d : ℤ → ℝ → Prop) (ex : ∀ n, ∃ r, d n r)
    (step : ∀ ⦃n r⦄, d n r → ∃ r', d (n+1) r' ∧ y n + (r + r') = x n + z n)
    (stop : ∀ ⦃n r⦄, d n r → x n = 0 → r = 0) :
    alt y = alt x + alt z := by
  obtain ⟨N, hN⟩ := Set.Finite.bddAbove hx
  have uniq (n : ℤ) : ∀ r s, d n r → d n s → r = s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (N - n)
    induction k generalizing n with

    | zero =>
      intro r s a b
      have h : x n = 0 := by
        by_contra h
        have le : n ≤ N := hN h
        omega
      rw [stop a h, stop b h]
    | succ k ih =>
      intro r s a b
      obtain ⟨r', a', p⟩ := step a
      obtain ⟨s', b', q⟩ := step b
      have eq := ih _ (by omega) _ _ a' b'
      linarith
  choose k hk using ex
  have fk : HasFiniteSupport k := Set.Finite.subset hx (fun n h e => h (stop (hk n) e))
  have eq : (fun n => y n + (k n + k (n+1))) = (fun n => x n + z n) := by
    funext n
    obtain ⟨r, a, h⟩ := step (hk n)
    rwa [uniq _ _ _ (hk (n+1)) a]
  rw [← alt_add hx hz, ← eq, alt_add hy (finite_add fk (finite_succ fk)),
    alt_add fk (finite_succ fk), alt_succ]
  ring

variable {C : TriCat.{0}} {w : C → ℝ}

structure Rhythm (w : C → ℝ) where
  rk : ∀ {X Y : C}, (X ⟶ Y) → ℝ
  nn : ∀ {X Y : C} (f : X ⟶ Y), 0 ≤ rk f
  cohom : ∀ ⦃X Y Z⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, C.tri f g → rk f + rk g = w Y

namespace Rhythm

variable (r : Rhythm w) {X Y Z : C}


theorem src (f : X ⟶ Y) : r.rk f ≤ w X := by
  obtain ⟨_, _, t⟩ := C.fiber f
  rw [← r.cohom t]
  exact le_add_of_nonneg_left (r.nn _)

theorem tgt (f : X ⟶ Y) : r.rk f ≤ w Y := by
  obtain ⟨_, _, t⟩ := C.cone f
  rw [← r.cohom t]
  exact le_add_of_nonneg_right (r.nn _)

include r

theorem nonneg (X : C) : 0 ≤ w X :=
  (r.nn (𝟙 X)).trans (r.src _)

theorem ext (t : C.ext X Y Z) : w Y ≤ w X + w Z := by
  obtain ⟨_, _, t⟩ := t
  rw [← r.cohom t]
  exact add_le_add (r.src _) (r.tgt _)

theorem charge (bw : Bounded w) : IsCharge (chi w) := by
  intro X Y Z t
  let d (n : ℤ) (k : ℝ) := ∃ (f : C.shift X n ⟶ C.shift Y n)
    (g : C.shift Y n ⟶ C.shift Z n), C.tri f g ∧ k = w (C.shift X n) - r.rk f
  refine alt_cancel (bw X) (bw Y) (bw Z) d ?_ ?_ ?_
  · intro n
    obtain ⟨_, _, tri⟩ := t.shift n
    exact ⟨_, _, _, tri, rfl⟩
  · rintro n _ ⟨f, g, h, rfl⟩
    obtain ⟨_, i⟩ := h.rot (C.susp_shift X n)
    obtain ⟨_, j⟩ := i.rot (C.susp_shift Y n)
    obtain ⟨_, k⟩ := j.rot (C.susp_shift Z n)
    refine ⟨_, ⟨_, _, k, rfl⟩, ?_⟩

    linarith [r.cohom h, r.cohom i, r.cohom j]
  · rintro n _ ⟨f, _, _, rfl⟩ e
    linarith [r.src f, r.nn f]

end Rhythm

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [Calc]
  {S : ActionA C.ac A}

namespace Probe

variable (h : Probe S w)

include h

theorem rhythm : Nonempty (Rhythm w) := by
  obtain ⟨L, k⟩ := h.exists_witness
  exact ⟨⟨fun f => L.rk (C.packMor f),
    fun _ => k.compatible.realizable.rk_nonneg _,
    fun _ _ _ _ _ t => (k.cohom t).trans (k.mass _)⟩⟩

theorem charge : IsCharge (chi w) :=
  h.rhythm.some.charge h.bounded

theorem nonneg (X : C) : 0 ≤ w X :=
  h.rhythm.some.nonneg X

theorem triangle {X Y Z : C} (t : C.ext X Y Z) : w Y ≤ w X + w Z :=
  h.rhythm.some.ext t

theorem iso {X Y : C} (e : X ≅ Y) : w X = w Y := by
  obtain ⟨_, k⟩ := h.exists_witness
  obtain ⟨B, _, _, _, _, _, F, _, rfl⟩ := Calc.represent k.compatible.realizable
  rw [← k.mass, ← k.mass, observe_mass, observe_mass]
  exact (len B).iso (F.iso
    ⟨C.packMor e.hom, C.packMor e.inv, congrArg C.packMor e.hom_inv_id, congrArg C.packMor e.inv_hom_id⟩)

end Probe

end OAI.NumberTheory.Langlands.Calibration
