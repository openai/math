module

public import OAI.AlgebraicGeometry.Langlands.Betti.Scalar

/-! # Descent of forms along a locally split map -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti.L

open Form Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [PlotSpace X]
  [TopologicalSpace Y] [PlotSpace Y]
  [TopologicalSpace Z] [PlotSpace Z] {n : ℕ}

lemma restrict_plot (s : Set X) {p : V n → X} {x} (hp : Plot p x)
    (hs : ∀ᶠ y in 𝓝 x, p y ∈ s) :
    ∃ q : V n → s, Plot q x ∧ p =ᶠ[𝓝 x] Subtype.val ∘ q := by
  classical
  let q (y) : s := if h : p y ∈ s then ⟨_, h⟩ else ⟨_, hs.self_of_nhds⟩
  have e : p =ᶠ[𝓝 x] Subtype.val ∘ q :=
    hs.mono fun y h => by simp [q, h]
  exact ⟨q, hp.congr e, e⟩

def Split (f : X → Y) : Prop :=
  ∀ y, ∃ g : Y → X, HoloAt g y ∧ f ∘ g =ᶠ[𝓝 y] id

def Simply (f : X → Y) (a : Form X) : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [PlotSpace Z] {j k : Z → X}
    (hj : Holo j) (hk : Holo k), f ∘ j = f ∘ k → pull hj a = pull hk a

variable {f : X → Y}

lemma Split.from_plot (hs : Split f)
    {p : V n → Y} {x} (hp : Plot p x) :
    ∃ q, Plot q x ∧ p =ᶠ[𝓝 x] f ∘ q := by
  obtain ⟨g, hg, e⟩ := hs (p x)
  exact ⟨_, hg.plot hp, (e.comp_tendsto hp.continuousAt).symm⟩

lemma Split.injective (hs : Split f) (hf : Holo f) :
    Function.Injective (pull hf) := by
  intro a b eq
  apply Form.ext
  intro n p x hp
  obtain ⟨q, hq, e⟩ := hs.from_plot hp
  rw [a.ev_congr hp e, b.ev_congr hp e, ← ev_pull hf a hq, ← ev_pull hf b hq, eq]

lemma Split.mem_grade (hs : Split f) (hf : Holo f) {i} {a : Form Y}
    (h : pull hf a ∈ grade X i) : a ∈ grade Y i := by
  intro n p x hp
  obtain ⟨q, hq, e⟩ := hs.from_plot hp
  rw [a.ev_congr hp e, ← ev_pull hf a hq]
  exact h hq

omit [TopologicalSpace Y] [PlotSpace Y] in
lemma Simply.joint {a : Form X} (h : Simply f a)
    {p q : V n → X} {x} (hp : Plot p x) (hq : Plot q x)
    (e : f ∘ p =ᶠ[𝓝 x] f ∘ q) :
    a.ev p x = a.ev q x := by
  let s := {y : V n | HoloAt p y ∧ HoloAt q y ∧ f (p y) = f (q y)}
  have hp' : Holo (fun y : s => p y) :=
    holo_iff.mpr fun y => y.property.1.comp holo_val.holoAt
  have hq' : Holo (fun y : s => q y) :=
    holo_iff.mpr fun y => y.property.2.1.comp holo_val.holoAt
  have en : ∀ᶠ y in 𝓝 x, y ∈ s :=
    hp.holoAt.eventually.and (hq.holoAt.eventually.and e)
  obtain ⟨r, hr, er⟩ := restrict_plot s (plot_id x) en
  have u := h hp' hq' (funext fun y => y.property.2.2)
  have v := ev_pull hp' a hr
  rw [u, ev_pull _ _ hr] at v
  rw [a.ev_congr hp (er.fun_comp p), a.ev_congr hq (er.fun_comp q)]
  exact v.symm

lemma Split.descend (hs : Split f) (hf : Holo f) {a : Form X} (h : Simply f a) :
    ∃ b : Form Y, pull hf b = a := by
  choose g hg eg using hs
  let w : Raw Y := fun _ p x => a.ev (g (p x) ∘ p) x
  have hw (y) : w.Regular y := by
    apply ((a.regular _).pull (hg y)).congr
    filter_upwards [(hg y).eventually, (eg y).eventuallyEq_nhds] with z hz ez
    rintro n p x rfl hp
    exact h.joint (hz.plot hp) ((hg _).plot hp)
      ((ez.trans (eg _).symm).comp_tendsto hp.continuousAt)
  refine ⟨w.form hw, Form.ext ?_⟩
  intro n p x hp
  rw [ev_pull _ _ hp, w.form_ev _ (hf.plot hp)]
  exact h.joint ((hg _).plot (hf.plot hp)) hp
    ((eg _).comp_tendsto (hf.plot hp).continuousAt)

/-- Extend a local form with a weight supported in the open. -/
structure Extend {s : Set X} (a : Form s) (b : Form X) (w : X → ℂ) :
    Prop where
  in_ev {n : ℕ} {p : V n → s} {x} (hp : Plot p x) :
    b.ev (Subtype.val ∘ p) x = w (p x) • a.ev p x
  out_ev {n : ℕ} {p : V n → X} {x} (hp : Plot p x) :
    p x ∉ s → b.ev p x = 0

variable {s : Set X} {w : X → ℂ}

lemma extend (a : Form s) (hs : IsOpen s) (hw : PSmooth w)
    (hz : ∀ x ∉ s, w =ᶠ[𝓝 x] 0) :
    ∃ b, Extend a b w := by
  classical
  rcases isEmpty_or_nonempty s with h|h
  · exact ⟨0, fun {n p x} _ => isEmptyElim (p x), fun _ _ => rfl⟩
  obtain ⟨x₀⟩ := h
  let r (x : X) : s := if h : x ∈ s then ⟨x, h⟩ else x₀
  let g : Form s := c (hw.comp holo_val) * a
  let t : Raw X := fun _ p x => if p x ∈ s then g.ev (r ∘ p) x else 0
  have ht (x) : t.Regular x := by
    by_cases hx : x ∈ s
    · have hr : HoloAt r x := by
        apply holoAt_subtype_iff.mpr
        refine holo_id.holoAt.congr ?_
        filter_upwards [hs.mem_nhds hx] with y hy
        simp [r,hy]
      apply ((g.regular _).pull hr).congr
      filter_upwards [hs.mem_nhds hx] with y hy
      rintro _ _ _ rfl _
      exact (ite_eq_left hy).symm
    · apply ((0 : Form X).regular x).congr
      filter_upwards [hz x hx] with y hy
      rintro _ p z rfl _
      change 0 = if p z ∈ s then g.ev (r ∘ p) z else 0
      split
      · rename_i he
        have zero : w (r (p z)) = 0 := by simpa only [r, dite_eq_left he, Pi.zero_apply] using hy
        simp [g, zero]
      · rfl
  refine ⟨t.form ht, ?_, ?_⟩
  · intro _ p x hp
    rw [t.form_ev _ (holo_val.plot hp)]
    simp only [t, Function.comp_apply, Subtype.coe_prop, ite_true]
    have er : r ∘ Subtype.val ∘ p = p := by funext; simp [r]
    rw [er]
    exact ev_c_mul _ _ _ _
  · intro _ _ _ hp hx
    rw [t.form_ev _ hp]
    exact ite_eq_right hx

namespace Extend
variable {a : Form s} {b : Form X}

lemma zero_ev (h : Extend a b w) (hs : IsOpen s)
    {p : V n → X} {x} (hp : Plot p x) (hx : w (p x) = 0) :
    b.ev p x = 0 := by
  by_cases he : p x ∈ s
  · obtain ⟨_, hq, e⟩ := restrict_plot s hp (hp.continuousAt (hs.mem_nhds he))
    rw [b.ev_congr hp e, h.in_ev hq, ← Function.comp_apply (f := Subtype.val),
      ← e.eq_of_nhds, hx, zero_smul]
  exact h.out_ev hp he

lemma grade (h : Extend a b w) (hs : IsOpen s)
    {k} (ha : a ∈ Form.grade s k) : b ∈ Form.grade X k := by
  intro _ p x hp
  by_cases he : p x ∈ s
  · obtain ⟨_, hq, e⟩ := restrict_plot s hp (hp.continuousAt (hs.mem_nhds he))
    rw [b.ev_congr hp e, h.in_ev hq]
    exact Submodule.smul_mem _ _ (ha hq)
  rw [h.out_ev hp he]
  exact Submodule.zero_mem _

end Extend

end OAI.AlgebraicGeometry.Langlands.Betti.L
