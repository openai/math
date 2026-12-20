module

public import OAI.NumberTheory.BSD.C07.Local.Cube.Marginal
import Mathlib.MeasureTheory.Measure.Support

/-!
# Phase separation

Given a rectangle charge K on a product of phase spaces:
* entries positive semidefinite;
* its lower marginal has small residual in direction y−l·x when
  l approximates lower phases; likewise upper for y−u·z;
* packing: K dominates, on span(x,z), a fixed psd pairing H times
  a joint mass.

Then H vanishes on l·x−u·z almost surely (l,u the phase marks).

This avoids needing measure extension for K: to integrate out
one axis at a time, finite additivity separately suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Local

open MeasureTheory Set
open scoped Quaternion


structure Prices (y x z : Axis) (K : Set Phase → Set Phase → QPair) : Prop where
  pos {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) : (K s t).Pos
  add_left {t} (ht : MeasurableSet t) : FA (fun s => K s t)
  add_right {s} (hs : MeasurableSet s) : FA (K s)
  marginX : Marginal y x (fun s => K s univ)
  marginZ : Marginal y z (K univ)

def row (x z : Axis) (a b : Phase) : QRow :=
  a.mark • x.qrow - b.mark • z.qrow

def Dominates (K : Set Phase → Set Phase → QPair)
    (x z : Axis) (μ : Measure (Phase × Phase)) (H : QPair) : Prop :=
  ∀ {s t}, MeasurableSet s → MeasurableSet t → ∀ a b,
    μ.real (s ×ˢ t) * H.diag (row x z a b) ≤ (K s t).diag (row x z a b)

namespace Prices

variable {y x z : Axis} {K L : Set Phase → Set Phase → QPair}

theorem zero : Prices y x z (fun _ _ => 0) where
  pos _ _ := .zero
  add_left _ := ⟨fun _ _ _ => (zero_add _).symm⟩
  add_right _ := ⟨fun _ _ _ => (zero_add _).symm⟩
  marginX := .zero
  marginZ := .zero

theorem add (h : Prices y x z K) (k : Prices y x z L) :
    Prices y x z (fun s t => K s t + L s t) where
  pos hs ht := (h.pos hs ht).add (k.pos hs ht)
  add_left ht := (h.add_left ht).add (k.add_left ht)
  add_right hs := (h.add_right hs).add (k.add_right hs)
  marginX := h.marginX.add k.marginX
  marginZ := h.marginZ.add k.marginZ

theorem sum {ι : Type*} {K : ι → Set Phase → Set Phase → QPair}
    (h : ∀ i, Prices y x z (K i)) (a : Finset ι) :
    Prices y x z (fun s t => ∑ i ∈ a, K i s t) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i a hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem diag_add (F G : QPair) (r : QRow) :
    (F + G).diag r = F.diag r + G.diag r := by simp [QPair.diag]

theorem leX (h : Prices y x z K) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (r) :
    (K s t).diag r ≤ (K s univ).diag r := by
  rw [← union_compl_self t, (h.add_right hs).union ht ht.compl disjoint_compl_right, diag_add]
  exact le_add_of_nonneg_right (h.pos hs ht.compl r)

theorem leZ (h : Prices y x z K) {s t} (hs : MeasurableSet s) (ht : MeasurableSet t) (r) :
    (K s t).diag r ≤ (K univ t).diag r := by
  have he := (h.add_left ht).union hs hs.compl disjoint_compl_right
  rw [← union_compl_self s, he, diag_add]
  exact le_add_of_nonneg_right (h.pos hs.compl ht r)

private theorem row_le (F : QPair) (pos : F.Pos) (y x z : Axis) (a b : Phase) :
    F.diag (row x z a b) ≤ 2 * (F.diag (err y x a) + F.diag (err y z b)) := by
  have h := pos (err y z b + err y x a)
  rw [QPair.diag_add] at h
  rw [show row x z a b = err y z b - err y x a by unfold row err; abel, QPair.diag_sub]
  linarith only [h]

variable {μ : Measure (Phase × Phase)} [IsFiniteMeasure μ] {H : QPair}

private theorem first (h : Prices y x z K) (d : Dominates K x z μ H)
    {S : Set Phase} (hS : IsCompact S) (b : Phase) {δ : ℝ}
    (hb : ∀ a ∈ S, 2 * δ ≤ H.diag (row x z a b))
    {t : Set Phase} (ht : MeasurableSet t) :
    μ.real (S ×ˢ t) * δ ≤ (K univ t).diag (err y z b) := by
  refine le_trans ?_ (h.leZ hS.measurableSet ht _)
  rw [← sub_nonpos]
  refine h.marginX.vanish (v := fun s => μ.real (s ×ˢ t) * δ - (K s t).diag (err y z b))
    ⟨?_⟩ hS ?_
  · intro s r hs hr disj
    rw [union_prod, measureReal_union (disj.set_prod_left _ _) (hr.prod ht),
      (h.add_left ht).union hs hr disj, add_mul, diag_add]
    abel
  intro a ha s hs _
  refine le_trans ?_ (h.leX hs ht _)
  have l := mul_le_mul_of_nonneg_left (hb a ha)
    (show 0 ≤ μ.real (s ×ˢ t) from measureReal_nonneg)
  have r := row_le _ (h.pos hs ht) y x z a b
  linarith only [l, r, d hs ht a b]

theorem zero_rect (h : Prices y x z K) (d : Dominates K x z μ H)
    {S T : Set Phase} (hS : IsCompact S) (hT : IsCompact T) {δ : ℝ} (hδ : 0 < δ)
    (sep : ∀ a ∈ S, ∀ b ∈ T, 2 * δ ≤ H.diag (row x z a b)) :
    μ (S ×ˢ T) = 0 := by
  have hg : FA (fun t => μ.real (S ×ˢ t) * δ) := by
    constructor
    intro s t hs ht disj
    rw [prod_union, measureReal_union (disj.set_prod_right _ _) (hS.measurableSet.prod ht), add_mul]
  have v := h.marginZ.vanish hg hT fun b hb _ ht _ =>
    h.first d hS b (fun a ha => sep a ha b hb) ht
  by_contra hn
  have : 0 < μ.real (S ×ˢ T) := ENNReal.toReal_pos hn (measure_ne_top _ _)
  exact (mul_pos this hδ).not_ge v

open Filter Topology Metric

theorem ae_zero (h : Prices y x z K) (d : Dominates K x z μ H) (hp : H.Pos) :
    ∀ᵐ q ∂μ, H.diag (row x z q.1 q.2) = 0 := by
  filter_upwards [μ.support_mem_ae] with q hq
  by_contra ne
  let f (q : Phase × Phase) := H.diag (row x z q.1 q.2)
  have hf : Continuous f := by
    unfold f row
    simp only [QPair.diag_sub, QPair.diag_smul, QPair.smul_left, QPair.smul_right]
    refine Continuous.sub (by fun_prop) (continuous_const.mul ?_)
    exact Quaternion.continuous_re.comp (by fun_prop)
  have pos : 0 < f q := (hp _).lt_of_ne' ne
  let δ := f q / 4
  have nh : {t | 2 * δ ≤ f t} ∈ 𝓝 q :=
    hf.continuousAt (le_mem_nhds (by unfold δ; linarith only [pos]))
  obtain ⟨r,hr,b⟩ := nhds_basis_closedBall.mem_iff.mp nh
  have e : closedBall q.1 r ×ˢ closedBall q.2 r = closedBall q r :=
    closedBall_prod_same _ _ _
  rw [← e] at b
  have u := h.zero_rect d (isCompact_closedBall q.1 r) (isCompact_closedBall q.2 r)
    (δ := δ) (div_pos pos (by norm_num))
    (fun a ha p hp => @b (a,p) ⟨ha,hp⟩)
  rw [e] at u
  exact ((μ.mem_support_iff_forall _).mp hq _ (closedBall_mem_nhds q hr)).ne' u

end Prices
end OAI.NumberTheory.BSD.C07.Local
