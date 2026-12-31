module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Conductor
public import OAI.NumberTheory.Langlands.LMS.Seeds.SeedsGeneric
import OAI.NumberTheory.Langlands.SeedBudget
import OAI.NumberTheory.Langlands.LMS.PullMore
import OAI.NumberTheory.Langlands.LMS.Generation
import OAI.NumberTheory.Langlands.LMS.BoundCore

/-!
# The synchronized generic assembly
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open LMS

variable [RelTheory.{0}]

private lemma glue
    {C : Ac.{0}} [Tensor C] [Rows C] {I : Type} [Nonempty I]
    {S T : LMS C} {M : I → LMS C}
    (e : ∀ i, S.Embedding (M i)) (f : ∀ i, T.Embedding (M i))
    {P : ∀ {A}, S A → Prop} (gen : S.Generates P)
    (h : ∀ {A} (x : S A), P x → ∃ y, ∀ i, f i y = e i x) :
    ∃ a : S.Embedding T, ∀ i {A} (x : S A), f i (a x) = e i x := by
  let r : S.Rel T := {
    has x y := ∀ i, f i y = e i x
    zero _ i := by rw [(f i).map_zero, (e i).map_zero]
    act h _ i := by rw [(f i).map_act, (e i).map_act, h]
    shift h _ i := by rw [(f i).map_shift, (e i).map_shift, h]
    sum h k _ i := by rw [(f i).map_sum, (e i).map_sum, h, k]
    mul h k i := by rw [(f i).map_mul, (e i).map_mul, h, k] }
  have is : r.Isometric := by
    intro _ _ _ _ _ hr ht
    let i : I := Classical.ofNonempty
    rw [← (f i).dist_map, hr, ht, (e i).dist_map]
  obtain ⟨a, ha⟩ := (RelTheory.embedding r is
    (fun U hu => gen U fun _ _ hx => hu (h _ hx))).exists
  refine ⟨a, fun i _ x => ?_⟩
  have he : a.trans (f i) = e i := Embedding.ext_of_generates gen <| by
    intro _ z hz
    obtain ⟨y, hy⟩ := h z hz
    rw [Embedding.trans_apply, ha hy]
    exact hy i
  rw [← he]
  rfl

public theorem makeAssembly [HaveSync.{0}] [JTheory.{0}]
    [HaveAggregation.{0,0}] [TitsTheory.{0}] [HaveTitsDisintegration.{0,0}] :
    AssemblyAPI where
  exists_assembly {C} _ _ {I} _ _ {B L} _ {M T} _ {S} _ _ {q e p R} gen bd b := by
    have h := q.seeds_budget e p R b
    obtain ⟨g⟩ := h.generic
    obtain ⟨a, ha⟩ := glue e (fun i => (g.e i).pull L.inclR) gen fun x hx =>
      g.hit (q.broadcast_old e _ x hx)
    let k := L.cellSection (a.toSolar.sectionMap p)
    have hk (A s) : k (L.cell A s) = g.G.mul (a (p A)) 0 := L.cellSection_cell ..
    let c : Conductor T 1 := {
      G := g.G
      cone := g.cone
      pure := g.pure
      sun := g.solar R
      k := k
      bounded D := by
        rw [← k.act (L.present D), hk]
        apply g.G.boundCore_act
        apply g.G.boundCore_mul _ (.refl _)
        obtain ⟨t, lo, hi⟩ := bd D.lBase
        have h₁ := a.monotone _ lo
        have h₂ := a.monotone _ hi
        rw [a.map_shift, a.map_zero] at h₁ h₂
        exact ⟨t, h₁, h₂⟩
      q := g.quotes
      gen := g.generates
      budget := g.budget h k <| by
        intro i D
        have he : g.e i (a (p D.lBase)) = _ := ha i _
        rw [← k.act (L.present D), hk, (g.e i).map_act, (g.e i).map_mul, he,
          (g.e i).map_zero, ← Requests.sky_cell, (Requests.sky e p i).act] }
    refine ⟨{
      c := c
      j := g.e
      old := a
      old_comm := ha
      sun := fun _ _ _ => rfl
      k_old := L.cellSection_old (a.toSolar.sectionMap p)
      k_sensor := L.cellSection_sensor (a.toSolar.sectionMap p)
      hit := ?_
    }⟩
    intro s X r hx
    have hb := q.broadcast_sensor e hx
    obtain ⟨z, hz⟩ := g.hit hb
    refine ⟨z, ?_, hz⟩
    change q.Broadcast e (fun i => g.e i z) r
    exact (funext hz).symm ▸ hb

end OAI.NumberTheory.Langlands.ArithmeticIntersections
