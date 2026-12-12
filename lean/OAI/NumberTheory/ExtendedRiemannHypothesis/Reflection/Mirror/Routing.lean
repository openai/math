module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Pages
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Routing labels

If two diagonals share a site, they supply a diagonal on the
union simply by local enforcement of equality. In particular
a tensor on the pair of pages is supplied by a product of two
single-page tensors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K X I J : Type} [Field K]

/-- Joining diagonals by local equality. -/
lemma label_join [Finite I] [Finite J] (f : I → X) (g : J → X)
    (D : Type) [Finite D] {i : I} {j : J} (h : f i = g j) :
    ((Raw.label K f D).obj * (Raw.label K g D).obj).Res
      (Raw.label K (Sum.elim f g) D).obj := by
  let L := Layout.shared (Sum.elim f g) D
  rw [← Raw.prod_obj, Obj.res_obj]
  let u := tmul (shared I D K) (shared J D K)
  let e (x : I ⊕ J → D) := (x ∘ Sum.inl, x ∘ Sum.inr)
  let test (x : I ⊕ J → D) := if x (.inl i) = x (.inr j) then (1 : K) else 0
  have ht : L.At (f i) test := fun _ _ r => by
    unfold test
    rw [r (.inl i) rfl, r (.inr j) h]
  change ((Layout.shared f D).prod (Layout.shared g D)).Res u L (shared (I ⊕ J) D K)
  suffices shared (I ⊕ J) D K = fun x => u (e x) * test x by
    rw [this]
    exact Layout.res_pull_mul _ (fun _ _ _ r =>
      ⟨fun a => r (.inl a), fun b => r (.inr b)⟩) ht.pure
  funext x
  have eq : (∀ a b, x a = x b) ↔
      (∀ a b, x (.inl a) = x (.inl b)) ∧
      (∀ a b, x (.inr a) = x (.inr b)) ∧ x (.inl i) = x (.inr j) := by
    refine ⟨fun g => ⟨fun _ _ => g .., fun _ _ => g .., g ..⟩, ?_⟩
    rintro ⟨g₁, g₂, g₃⟩
    have hh : ∀ a, x a = x (.inl i) :=
      Sum.rec (fun _ => g₁ ..) (fun _ => (g₂ _ j).trans g₃.symm)
    exact fun a b => (hh a).trans (hh b).symm
  simp only [u, e, tmul_apply, shared, eq, test, Function.comp_apply,
    and_assoc, ite_mul, zero_mul, one_mul, ← ite_and]

lemma edge_route (a b c : X) (D : Type) [Finite D] [Nonempty D] :
    ((Raw.edge K a b D).obj * (Raw.edge K c b D).obj).Res (Raw.edge K a c D).obj := by
  simp only [Raw.edge_label]
  refine Obj.Res.trans (label_join _ _ D (i := true) (j := true) ?_) (Raw.label_drop K ?_)
  · rfl
  rintro _ ⟨t, rfl⟩
  cases t
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inr false, rfl⟩

lemma supply_pages {S : Finset Plane} [Nonempty ↥S] (x : Obj K (Pages S)) :
    ∃ y z, (Obj.map (page1 S) y * Obj.map (page2 S) z).Res x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1, 1, Obj.Res.zero _⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  have : Nonempty r.X := ⟨(r.exists_ne hx).choose⟩
  let a := Classical.arbitrary ↥S
  have : Finite r.lay.supp := r.lay.finite_supp
  let f : Option r.lay.supp → Plane := (Option.elim · a.val (fun s => foldPages s.val))
  let y := (Raw.label K f r.X).obj
  refine ⟨y, y, ?_⟩
  simp only [y, ← Raw.map_obj, Raw.map_label]
  refine Obj.Res.trans (label_join _ _ _ (i := none) (j := none) ?_) (r.format _ ?_)
  · exact page_eq a.property
  · intro s hs
    cases s with
    | inl b => exact ⟨.inl (some ⟨_, hs⟩), rfl⟩
    | inr b => exact ⟨.inr (some ⟨_, hs⟩), page2_of_notMem b.property⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
