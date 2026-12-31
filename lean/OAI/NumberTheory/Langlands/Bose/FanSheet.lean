module

public import OAI.NumberTheory.Langlands.Bose.Fan
public import OAI.NumberTheory.Langlands.Bose.Relocate
import OAI.NumberTheory.Langlands.Bose.Convolution
import Mathlib.Data.Fintype.BigOperators
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-! # Fan probes and coverage -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor


namespace Fan

variable {E ι : Type} {A : Type} [CommRing A]

def sheet (f : Fan E) (b : ℝ) (y : A) : Sheet E A :=
  ∏ i, tap b (f.e i) y

set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem sheet_single (b) (y : A) (e : AffineEnd E) :
    (single e).sheet b y = tap b e y := by simp [single, sheet]

@[simp] theorem sheet_max (f g : Fan E) (b) (y : A) :
    (f ⊔ g).sheet b y = f.sheet b y * g.sheet b y :=
  Fintype.prod_sum_type _

def panel (f : Fan E) (L : ι → ℤ) : Panel E ι :=
  ⟨f.I, fun _ => L, f.e⟩

@[simp] theorem panel_max (f g : Fan E) (L : ι → ℤ) :
    (f ⊔ g).panel L = f.panel L + g.panel L := by
  unfold panel
  congr 1
  funext i; cases i <;> rfl

theorem panel_sheet [Fintype ι] (f : Fan E) (L) (b) (y : ι → A) :
    (f.panel L).sheet b y = f.sheet b (Panel.dot L y) := rfl


theorem panel_has {f : Fan E} {a} (h : a ∈ f) (L : ι → ℤ) :
    (f.panel L).Has L a := by
  obtain ⟨i, rfl⟩ := h; exact (f.panel L).has i

@[simp] theorem panel_move [NormedAddCommGroup E] (f : Fan E) (w) (L : ι → ℤ) :
    (f.move w).panel L = (f.panel L).move w := rfl

theorem sheet_map {B} [CommRing B] {F : Type} [FunLike F A B] [RingHomClass F A B]
    (f : Fan E) (b) (y : A) (φ : F) :
    (f.sheet b y).map φ = f.sheet b (φ y) := by
  simp [sheet, Sheet.map_prod_hom, tap_map]

end Fan

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Field K] {A : Type} [CommRing A] [Algebra K A]

def Covers (σ : Stage E K) (s : Back E K A)
    (x : Sheet E A) (y : A) (f : Fan E) : Prop :=
  ∀ a ∈ f, Taps σ s x y a

theorem Fan.del (f : Fan E) (σ : Stage E K) (s : Back E K A) (y) :
    Under σ.p s 1 (f.sheet σ.b y) :=
  .del_finset_prod fun _ _ => σ.tap_del _ _ _

variable {σ : Stage E K} {s : Back E K A}
  {x : Sheet E A} {y : A} {f g : Fan E}

namespace Covers

theorem self : Covers σ s (f.sheet σ.b y) y f := by
  rintro _ ⟨i, rfl⟩
  exact Free.of_mem (Finset.mem_univ i) (σ.tap_self _ _ _)

theorem free (h : Covers σ s x y f) : Free σ.p s x (f.sheet σ.b y) :=
  .finset_prod fun _ _ => h _ (f.mem _)

theorem left (h : Covers σ s x y f) (z) : Covers σ s (z*x) y f :=
  fun _ ha => (h _ ha).left z

theorem right (h : Covers σ s x y f) (z) : Covers σ s (x*z) y f :=
  fun _ ha => (h _ ha).right z

theorem max (h : Covers σ s x y f) (k : Covers σ s x y g) :
    Covers σ s x y (f ⊔ g) :=
  fun _ ha => (Fan.mem_max.mp ha).elim (h _) (k _)

theorem single {a} (h : Taps σ s x y a) : Covers σ s x y (.single a) :=
  fun _ ha => (Fan.mem_single.mp ha).symm ▸ h

theorem neg (h : Covers σ s x y f) : Covers σ s x (-y) f :=
  fun _ ha => (h _ ha).neg

theorem zero : Covers σ s x 0 f := fun _ _ => Taps.zero

theorem panel_iff {ι} [Fintype ι] {z : ι → A} {L} :
    (f.panel L).Available σ s x z ↔ Covers σ s x (Panel.dot L z) f :=
  ⟨by rintro h _ ⟨i, rfl⟩; exact h i, fun h _ => h _ (f.mem _)⟩

theorem hull (h : Covers σ s x y f) {a}
    (ha : a ∈ convexHull ℝ (f.set : Set (AffineEnd E))) : Taps σ s x y a :=
  convexHull_min (fun _ he => h _ (Fan.mem_set.mp he)) (taps_convex ..) ha

variable [FiniteDimensional ℝ E]

theorem minor (h : Covers σ s x y f) {a} (ha : aff a ≤ f.prof) :
    Taps σ s x y a := by
  obtain ⟨_, hc, hm⟩ := (aff_le_sup'_iff f.nes).mp ha
  exact (h.hull hm).mono rfl hc

theorem mono (h : Covers σ s x y f) (le : g.prof ≤ f.prof) : Covers σ s x y g :=
  fun _ ha => h.minor ((Fan.le_prof ha).trans le)

end Covers

end OAI.NumberTheory.Langlands.Bose
