module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Construct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Aisle

/-! # Retained pairs and their limits -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS Node Raw
open scoped Topology

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable {D : Console R i} {H : D.Playback} {p : Recipe P i}

namespace Portion

variable (v : Portion H p) {A : Row L.cat}

set_option backward.isDefEq.respectTransparency.types false in
/-- If an accessible family is known to represent a point in the larger system,
that pair is retained. -/
theorem accessible {f : ∀ e : p.Sample, v.slice.site e A}
    (hf : Aisle v.d f) {z}
    (hz : D.d.Rel z (fun e => v.slice.inc e (f e))) :
    v.Retains z (fun e => v.slice.inc e (f e)) := by
  have hint : Integrable (fun e => dist (f e) 0 ^ 2) p.law := by
    refine p.thinner.restrict ((hf.aemeasurable ((Aisle.family v.d).zero A)).pow_const _) ?_
    refine (hz.integrable_dist_sq (D.d.rel_zero A)).congr (.of_forall fun e => ?_)
    dsimp only [Function.comp_apply]
    rw [← (v.slice.inc e).map_zero, Embedding.dist_map]
  obtain ⟨x,hx⟩ := hf.represents hint
  exact ⟨x, f, (v.sound hx).uniq hz, fun _ => rfl, hx⟩

variable {v}
variable {x : ℕ → D.T A} {f : ℕ → ∀ e, D.site e A}
    {y : D.T A} {g : ∀ e, D.site e A}

lemma Retains.rel (h : v.Retains y g) : D.d.Rel y g := by
  obtain ⟨_,_,rfl,he,h⟩ := h
  exact (v.sound h).congr (.of_forall he)

/-- For passing from retained approximations to represented pointwise limits.
No convergence assumption at aggregate level! -/
theorem retains_limit (hx : ∀ n, v.Retains (x n) (f n))
    (h : ∀ e, Tendsto (fun n => f n e) atTop (𝓝 (g e)))
    (hy : D.d.Rel y g) : v.Retains y g := by
  choose x' f' _ he hr using hx
  let ι e : v.slice.site e A → D.site e A := (v.slice.inc e).toFun
  have emb e : Topology.IsClosedEmbedding (ι e) :=
    ((v.slice.inc e).isometry A).isClosedEmbedding
  have hrange (e : p.Sample) : g e ∈ Set.range (ι e) :=
    (emb e).isClosed_range.mem_of_tendsto (h e) (.of_forall fun n => ⟨_,he n e⟩)
  choose g' hg using hrange
  have : g = fun e => ι e (g' e) := (funext hg).symm
  subst g
  refine v.accessible
    (Aisle.limits (fun n => Aisle.of_rep ⟨_,hr n⟩) (.of_forall fun e => ?_))
    hy
  exact (emb e).isInducing.tendsto_nhds_iff.mpr ((h e).congr fun n => (he n e).symm)

theorem closed_pair (hx : ∀ n, v.Retains (x n) (f n))
    (hy : Tendsto x atTop (𝓝 y)) (h : ∀ e, Tendsto (fun n => f n e) atTop (𝓝 (g e))) :
    v.Retains y g :=
  retains_limit hx h (D.d.rel_of_tendsto (fun n => (hx n).rel) hy (.of_forall h))

/-- Every cooked array with receptions everywhere has a retained point. -/
lemma received (v : Portion H p)
    {a} {ha : R.Rep a A} {x : P.Data i a} {u}
    (hr : H.receiver.Rx ha x u) (hc : p.Cooked x) :
    ∃ z, D.Link ha x z ∧ v.Retains z u := by
  obtain ⟨_,hz⟩ := H.plays hr
  have hl := H.link_iff.mpr ⟨_,hr,hz⟩
  exact ⟨_, hl, v.retain hr hl hc⟩

lemma represents (v : Portion H p) {f : ∀ e : p.Sample, v.slice.site e A}
    (h : p.Seen H.receiver (fun e => v.slice.inc e (f e))) : v.d.Represents f := by
  obtain ⟨_,_,_,hc,hr⟩ := h
  obtain ⟨_,_,_,_,_,he,h⟩ := v.received hr hc
  exact ⟨_, h.congr (.of_forall fun e => ((v.slice.inc e).isometry A).injective (he e))⟩

end Portion
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
