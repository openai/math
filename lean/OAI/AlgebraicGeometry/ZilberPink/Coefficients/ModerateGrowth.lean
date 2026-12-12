module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PolynomialGrowth

/-!
# Closure under polynomial operations

Adapts in particular PeriodBounds.GeometricFamilies.Fast.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Growth

variable {X E ι m n d : Type*} {g : Growth X} {H : Hall}

lemma one (g : Growth X) (x) : 1 ≤ g.base x := (by norm_num : (1:ℝ) ≤ 2).trans (g.two x)
lemma nonneg (g : Growth X) (x) : 0 ≤ g.base x := zero_le_one.trans (g.one x)

open PurePeriod

lemma bound_iff_soft [Norm E] {f : X → E} :
    g.Bound f ↔ Soft ⊤ g.base f :=
  (Soft.top_iff g.two).symm

lemma Bound.soft [Norm E] {f : X → E} (h : g.Bound f) : Soft ⊤ g.base f :=
  bound_iff_soft.mp h

lemma bounded [Norm E] {f : X → E} {c : ℝ} (h : ∀ x, ‖f x‖ ≤ c) : g.Bound f :=
  bound_iff_soft.mpr ((Soft.const c).of_le (.of_forall h))

lemma const [Norm E] (c : E) : g.Bound (fun _ => c) := bounded (c := ‖c‖) fun _ => le_rfl

lemma Bound.congr [Norm E] {f h : X → E} (hf : g.Bound f) (e : ∀ x, f x = h x) :
    g.Bound h := (funext e : f = h) ▸ hf

lemma Bound.add [SeminormedAddCommGroup E] {f h : X → E}
    (hf : g.Bound f) (hh : g.Bound h) : g.Bound (fun x => f x + h x) :=
  bound_iff_soft.mpr (hf.soft.add hh.soft)

lemma Bound.mul [NormedRing E] {f h : X → E}
    (hf : g.Bound f) (hh : g.Bound h) : g.Bound (fun x => f x * h x) :=
  bound_iff_soft.mpr (hf.soft.mul hh.soft)

lemma Bound.of_sq {f : X → ℂ} (h : g.Bound (fun x => f x ^ 2)) : g.Bound f := by
  obtain ⟨j,w⟩ := h
  refine ⟨j, fun x => ?_⟩
  specialize w x; rw [norm_pow] at w
  rcases le_total ‖f x‖ 1 with a|a
  · exact a.trans (one_le_pow₀ (g.one x))
  · exact (le_self_pow₀ a (by decide : (2:ℕ) ≠ 0)).trans w

lemma sum [SeminormedAddCommGroup E] {s : Finset ι} {f : ι → X → E}
    (h : ∀ i ∈ s, g.Bound (f i)) : g.Bound (fun x => ∑ i ∈ s, f i x) :=
  bound_iff_soft.mpr (Soft.sum (fun i hi => (h i hi).soft))

lemma prod [NormedCommRing E] {s : Finset ι} {f : ι → X → E}
    (h : ∀ i ∈ s, g.Bound (f i)) : g.Bound (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (g := g) (1:E))
  | insert i s hn ih =>
    simp_rw [Finset.prod_insert hn]
    exact (h _ (by simp)).mul (ih fun j hj => h _ (by simp [hj]))

lemma mat_const (M : Matrix m n ℂ) : g.Mat (fun _ => M) :=
  fun i j => const (M i j)

lemma Mat.congr {A B : X → Matrix m n ℂ} (h : g.Mat A)
    (e : ∀ x, A x = B x) : g.Mat B :=
  (funext e : A = B) ▸ h

lemma Mat.mul [Fintype d] {A : X → Matrix m d ℂ} {B : X → Matrix d n ℂ}
    (ha : g.Mat A) (hb : g.Mat B) :
    g.Mat (fun x => A x * B x) :=
  fun i j => sum (fun k _ => (ha i k).mul (hb k j))

open scoped Matrix.Norms.Operator in
lemma mat_iff_bound [Fintype m] [Fintype n] {A : X → Matrix m n ℂ} :
    g.Mat A ↔ g.Bound A := by
  simp only [Mat, bound_iff_soft]
  exact ⟨Soft.matrix, Soft.entry⟩

lemma marks.mat {t : X → H.Mark} (h : g.marks t) (A : Matrix m n H.A) :
    g.Mat (fun x => A.map (H.eval (t x))) :=
  fun i j => h (A i j)

variable [DecidableEq n] [Fintype n]

lemma pair_const (M : GL n ℂ) : g.Pair (fun _ => M) :=
  ⟨mat_const _, mat_const _⟩

lemma Pair.congr {F G : X → GL n ℂ} (h : g.Pair F) (e : ∀ x, F x = G x) :
    g.Pair G := (funext e : F = G) ▸ h

lemma Pair.mul {F G : X → GL n ℂ} (h : g.Pair F) (k : g.Pair G) :
    g.Pair (fun x => F x * G x) :=
  ⟨h.1.mul k.1, (k.2.mul h.2).congr (fun x => by beta_reduce; rw [_root_.mul_inv_rev, Units.val_mul])⟩

lemma marks.pair {t : X → H.Mark} (h : g.marks t) (M : GL n H.A) :
    g.Pair (fun x => GeneralLinearGroup.map (H.eval (t x)) M) :=
  ⟨h.mat M.val, h.mat (M⁻¹).val⟩

end Growth

end OAI.AlgebraicGeometry.ZilberPink.Coefficients
