module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Intersections preserving asymptotic tightness
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High

open Filter Topology

variable {A B : Type*} {l : Filter A} {k : Filter B}

lemma stages {f : A × B → ℝ} {g : A → ℝ} {x : ℝ} (hg : Tendsto g l (𝓝 x))
    (hf : ∀ a, Tendsto (fun b => f (a, b)) k (𝓝 (g a))) :
    Tendsto f (l.curry k) (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  change ∀ᶠ a in l, ∀ᶠ b in k, f (a,b) ∈ s
  filter_upwards [hg.eventually (hs.mem_nhds hx)] with a ha
  exact (hf a).eventually (hs.mem_nhds ha)

lemma lower [l.NeBot] {f : B → ℝ} {x : ℝ}
    (h : Tendsto (fun z => f z.2) (l.curry k) (𝓝 x)) : Tendsto f k (𝓝 x) := by
  intro s hs
  have : ∀ᶠ _a in l, ∀ᶠ b in k, f b ∈ s := h hs
  exact this.exists.choose_spec

def Fits (l : Filter A) (f g : A → ℝ) : Prop := Tendsto (fun a => f a - g a) l (𝓝 0)

namespace Fits
variable {f g h ε : A → ℝ} {x : ℝ}

lemma trans (h₁ : Fits l f g) (h₂ : Fits l g h) : Fits l f h := by
  simpa [Fits] using h₁.add h₂

lemma symm (h : Fits l f g) : Fits l g f := by
  simpa [Fits] using h.neg

lemma of (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 x)) : Fits l f g := by
  simpa [Fits] using hf.sub hg

lemma tends (h : Fits l f g) (hg : Tendsto g l (𝓝 x)) : Tendsto f l (𝓝 x) := by
  simpa using h.add hg

lemma bound (he : Tendsto ε l (𝓝 0)) (hb : ∀ a, |f a - g a| ≤ ε a) : Fits l f g :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using he.neg) he
    (fun a => (abs_le.mp (hb a)).1) (fun a => (abs_le.mp (hb a)).2)

end Fits

structure Super {X : Type*} [Lattice X] (φ : X → ℝ) : Prop where
  mono : Monotone φ
  super (x y : X) : φ x + φ y ≤ φ (x ⊓ y) + φ (x ⊔ y)

variable {X : Type*} [Lattice X]

structure Snug (l : Filter A) (φ : A → X → ℝ) (x y : A → X) : Prop where
  le : ∀ a, x a ≤ y a
  tight : Fits l (fun a => φ a (y a)) (fun a => φ a (x a))

lemma Super.smul {φ : X → ℝ} (h : Super φ) {r : ℝ} (hr : 0 ≤ r) :
    Super (fun x => φ x / r) where
  mono _ _ hxy := div_le_div_of_nonneg_right (h.mono hxy) hr
  super x y := by rw [← add_div, ← add_div]; exact div_le_div_of_nonneg_right (h.super x y) hr

private lemma part {φ : X → ℝ} (h : Super φ) {x y : X} (hxy : x ≤ y) (z : X) :
    φ (y ⊓ z) - φ (x ⊓ z) ≤ φ y - φ x := by
  have a := h.super x (y ⊓ z)
  rw [← inf_assoc, inf_eq_left.mpr hxy] at a
  linarith [h.mono (sup_le hxy inf_le_left : x ⊔ (y ⊓ z) ≤ y)]

lemma Snug.inf {φ : A → X → ℝ} {x y z w : A → X}
    (h₁ : Snug l φ x y) (h₂ : Snug l φ z w) (hs : ∀ a, Super (φ a)) :
    Snug l φ (fun a => x a ⊓ z a) (fun a => y a ⊓ w a) := by
  have le a := inf_le_inf (h₁.le a) (h₂.le a)
  have hb := h₁.tight.add h₂.tight
  rw [add_zero] at hb
  refine ⟨le, Fits.bound hb (fun a => ?_)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((hs a).mono (le a)))]
  have h := part (hs a) (h₂.le a) (x a)
  rw [inf_comm, inf_comm (z a)] at h
  linarith only [h, part (hs a) (h₁.le a) (w a)]


lemma snug_finset_inf [OrderTop X] {φ : A → X → ℝ} (hs : ∀ a, Super (φ a))
    {x y : B → A → X} (h : ∀ b, Snug l φ (x b) (y b)) (s : Finset B) :
    Snug l φ (fun a => s.inf (fun b => x b a)) (fun a => s.inf (fun b => y b a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty]
    exact ⟨fun _ => le_rfl, by simp [Fits, tendsto_const_nhds]⟩
  | @insert b _ _ ih =>
    simp only [Finset.inf_insert]
    exact (h b).inf ih hs

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen.High
