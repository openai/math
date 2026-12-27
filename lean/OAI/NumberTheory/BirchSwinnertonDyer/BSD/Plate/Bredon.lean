module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

public section

/-!
# A Bredon induction lemma

Let P be a property of opens of a Stage which

* holds for opens homeomorphic to Euclidean space (and for the empty open),
* satisfies Mayer-Vietoris (union of U,V given U,V and overlap),
* is stable by directed unions.

Then P holds on every open. We formulate this and variants for convenience.

This directed union version rather than the disjoint union one will suffice in PD.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Set Topology TopologicalSpace

variable {X E : Type} [TopologicalSpace X]

/-- Hypotheses for the Bredon induction method with directed unions. -/
structure Bredon (P : Opens X → Prop) : Prop where
  bot : P ⊥
  merge {U V} : P U → P V → P (U ⊓ V) → P (U ⊔ V)
  dir {s : Set (Opens X)} :
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ U ∈ s, P U) → P (sSup s)

namespace Bredon

variable {P : Opens X → Prop}

/-- Cover criterion if the pieces satisfy P and are closed under intersections. -/
theorem cover (b : Bredon P) {W : Opens X} (q : Opens X → Prop)
    (work : ∀ U, q U → P U)
    (inter : ∀ U V, q U → q V → q (U ⊓ V))
    (covers : ∀ x ∈ W, ∃ U, q U ∧ x ∈ U ∧ U ≤ W) :
    P W := by
  -- Maintain P not only on the assembled region but also on its intersections with q-pieces.
  let s := {V | V ≤ W ∧ P V ∧ ∀ U, q U → P (U ⊓ V)}
  have start : ⊥ ∈ s := ⟨bot_le, b.bot, fun _ _ => by rw [inf_bot_eq]; exact b.bot⟩
  suffices ∃ V, (⊥ : Opens X) ≤ V ∧ Maximal (· ∈ s) V by
    obtain ⟨V, -, ⟨hvW,hv,hh⟩, maximal⟩ := this
    have : W ≤ V := by
      intro x hxW
      obtain ⟨U,hu,hxu,hus⟩ := covers x hxW
      have has : U ⊔ V ∈ s := by
        refine ⟨sup_le hus hvW, b.merge (work _ hu) hv (hh U hu), fun T ht => ?_⟩
        rw [inf_sup_left]
        have hh' := inter T U ht hu
        apply b.merge (work _ hh') (hh _ ht)
        have : T ⊓ U ⊓ (T ⊓ V) = T ⊓ U ⊓ V := by
          rw [← inf_assoc, inf_eq_left.mpr (inf_le_left (a := T) (b := U))]
        rw [this]
        exact hh _ hh'
      exact (le_sup_left.trans (maximal has le_sup_right)) hxu
    rwa [le_antisymm this hvW]
  refine zorn_le_nonempty₀ s ?_ ⊥ start
  intro c sub hc y hy
  refine ⟨sSup c, ⟨sSup_le (fun _ h => (sub h).1),
    b.dir ⟨y,hy⟩ hc.directedOn (fun _ h => (sub h).2.1),
    fun U hu => ?_⟩, fun _ => le_sSup⟩
  have : U ⊓ sSup c = sSup ((U ⊓ ·) '' c) := by rw [inf_sSup_eq, sSup_image]
  rw [this]
  apply b.dir
  · exact (show c.Nonempty from ⟨y,hy⟩).image _
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨x',hx',rfl⟩
    obtain ⟨z,hz,h,h'⟩ := hc.directedOn x hx x' hx'
    exact ⟨_, ⟨z,hz,rfl⟩, inf_le_inf_left _ h, inf_le_inf_left _ h'⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (sub hx).2.2 U hu

/-- Local criterion: on some cover, every smaller open works. -/
theorem of_local (b : Bredon P) {W : Opens X}
    (h : ∀ x ∈ W, ∃ U : Opens X, x ∈ U ∧ ∀ V ≤ U, P V) :
    P W := by
  apply b.cover (fun U => ∀ V ≤ U, P V)
  · exact fun U hh => hh _ le_rfl
  · exact fun U V hh _ _ hk => hh _ (hk.trans inf_le_left)
  · intro x hx
    obtain ⟨U, hu, up⟩ := h x hx
    exact ⟨U ⊓ W, fun _ hk => up _ (hk.trans inf_le_left), ⟨hu,hx⟩, inf_le_right⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

open Bornology

private theorem cell_homeo {s : Set E} (ho : IsOpen s) (hb : IsBounded s)
    (hc : Convex ℝ s) (hne : s.Nonempty) : Nonempty (s ≃ₜ E) := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc
    (ho.interior_eq.symm ▸ hne) hb
  rw [ho.interior_eq] at he
  exact ⟨(e.image s).trans ((Homeomorph.setCongr he).trans Homeomorph.unitBall.symm)⟩

/-- In a chart, suffices to test on opens homeomorphic to the model space.
We allow localization to chart subOpens in the testing hypothesis. -/
theorem on_chart (b : Bredon P) {W : Opens X} (e : OpenPartialHomeomorph X E)
    (hw : (W : Set X) ⊆ e.source)
    (test : ∀ V ≤ W, (V ≃ₜ E) → P V) :
    P W := by
  -- cells contained in chart
  apply b.cover (fun U => U ≤ W ∧
      IsBounded (e '' (U : Set X)) ∧ Convex ℝ (e '' (U : Set X)))
  · rintro U ⟨hu, hb, hc⟩
    have hus : (U : Set X) ⊆ e.source := (show (U : Set X) ⊆ W from hu).trans hw
    rcases (U : Set X).eq_empty_or_nonempty with emp|hne
    · rw [show U = ⊥ from Opens.ext emp]
      exact b.bot
    have ho := e.isOpen_image_of_subset_source U.isOpen hus
    obtain ⟨f⟩ := cell_homeo ho hb hc (hne.image _)
    exact test U hu ((e.homeomorphOfImageSubsetSource hus rfl).trans f)
  · rintro U V ⟨hu,hbu,hcu⟩ ⟨hv,-,hcv⟩
    refine ⟨inf_le_left.trans hu, hbu.subset (image_mono inter_subset_left), ?_⟩
    rw [Opens.coe_inf, e.injOn.image_inter (Subset.trans hu hw) (Subset.trans hv hw)]
    exact hcu.inter hcv
  · intro x hxw
    have ho := e.isOpen_image_of_subset_source W.isOpen hw
    obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp ho (e x) ⟨x,hxw,rfl⟩
    let U : Opens X := ⟨(W : Set X) ∩ e ⁻¹' Metric.ball (e x) r,
      (e.continuousOn.mono hw).isOpen_inter_preimage W.isOpen Metric.isOpen_ball⟩
    have eq : e '' (U : Set X) = Metric.ball (e x) r := by
      change e '' ((W : Set X) ∩ e ⁻¹' _) = _
      rw [image_inter_preimage, inter_eq_right.mpr hs]
    exact ⟨U, ⟨inter_subset_left, eq.symm ▸ Metric.isBounded_ball,
        eq.symm ▸ convex_ball _ _⟩, ⟨hxw, Metric.mem_ball_self hr⟩, inter_subset_left⟩

end Bredon

/-- Bredon induction on opens of pure stages. `E` any Euclidean model of
that dimension. -/
theorem Stage.bredon (A : Stage X) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hd : ∀ x, A.dim x = Module.finrank ℝ E)
    {P : Opens X → Prop} (b : Bredon P)
    (test : ∀ U : Opens X, (U ≃ₜ E) → P U) (U) :
    P U := by
  apply b.of_local
  intro x _
  obtain ⟨f,g,h,-⟩ := A.exists_chart_of_dim x (0:E) (hd x)
  obtain ⟨e,hx,-⟩ := h.exists_map
  exact ⟨⟨e.source, e.open_source⟩, hx, fun _ hv =>
    b.on_chart e hv (fun W _ => test W)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
