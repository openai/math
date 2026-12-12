module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Wiring
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

/-!
# Restrictions by wiring

Compare WireGeometry.Crossing, TensorPrice.relay,
OAI/LinearAlgebra/SpectralBooks/RawPriceTransport. Here we prove
also the explicit statements about the local maps equating labels,
and producing diagonals this way from a tree (even allowing non-trees).
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

variable {K S I J X : Type} [Field K]

namespace Wiring

lemma Couples.res {x y : Raw K S} {k : x.X × y.X → K}
    (h : Couples x y k) : x.obj.Res y.obj := by
  rw [Obj.res_obj]
  exact ⟨k,h⟩

private lemma pure_all [Finite X] (L : Layout S X) (p : X → S → Prop)
    (h : ∀ s x y, L.rel s x y → p x s → p y s) :
    L.Pure (fun x => if ∀ s, p x s then (1:K) else 0) := by
  let D := {x // ¬ (∀ s, p x s)}
  let := Fintype.ofFinite D
  choose f hf using fun i : D => not_forall.mp i.property
  have hp : L.Pure (fun x => ∏ i : D, if p x (f i) then (1:K) else 0) :=
    Layout.pure_prod fun i _ => Layout.At.pure (s := f i)
      (fun x y e => if_congr ⟨h _ _ _ e, h _ _ _ (L.symm e)⟩ rfl rfl)

  refine hp.congr ?_
  intro x
  rw [Finset.prod_boole]
  split_ifs with g u u
  · rfl
  · exact (hf ⟨x,u⟩ (g _ (Finset.mem_univ _))).elim
  · exact (g (fun _ _ => u _)).elim
  · rfl

private lemma couple_tree [Finite I] [Fintype J] [Finite X]
    (f : I → S) (a b : J → S) (h : Spans f a b) (d : X) :
    Couples (Raw.pi (fun j => Raw.edge K (a j) (b j) X)) (Raw.label K f X)
      (fun p => if ∀ s, Vertex f a b d p s then 1 else 0) := by
  refine ⟨pure_all _ _ ?_, ?_⟩
  · rintro s p q e ⟨x,l,w,u,v⟩
    exact ⟨x,l,fun i hi => by subst s; exact (e.2 i rfl).symm.trans (w i rfl),
      fun j hj => by subst s; exact ((e.1 j).1 rfl).symm.trans (u j rfl),
      fun j hj => by subst s; exact ((e.1 j).2 rfl).symm.trans (v j rfl)⟩
  intro (o : I → X)
  change (shared I X K) o =
    ∑ᶠ e : J → X × X, (∏ j, wire X K (e j)) *
      if ∀ s, Vertex f a b d (e,o) s then 1 else 0

  obtain ⟨r,hr⟩ : ∃ r : X, (∀ i j, o i = o j) → ∀ i, o i = r := by
    cases isEmpty_or_nonempty I
    · exact ⟨d,fun _ i => isEmptyElim i⟩
    · exact ⟨o Classical.ofNonempty, fun g i => g _ _⟩
  let v s := if Linked f a b s then r else d
  let g (j : J) := (v (a j), v (b j))
  have iff (e : J → X × X) :
      ((∀ j, (e j).1 = (e j).2) ∧ (∀ s, Vertex f a b d (e,o) s)) ↔
      (∀ i j, o i = o j) ∧ e = g := by
    constructor
    · rintro ⟨E,V⟩
      choose u L o' a' b' using V
      have A (j) : (e j).1 = u (a j) := a' _ _ rfl
      have B (j) : (e j).2 = u (b j) := b' _ _ rfl
      have O (i) : o i = u (f i) := o' _ _ rfl
      have eq (j) : u (a j) = u (b j) := by rw [← A,← B,E]
      have iso (x : X) (j) :
          a j ∈ {s | u s = x} ↔ b j ∈ {s | u s = x} := by simp only [Set.mem_ofPred_eq,eq]
      have R (i j) : o i = o j := (O i).trans ((h _ (iso (o j)) i j).mpr (O j).symm)

      have uq (s) : u s = v s := by
        unfold v
        split_ifs with l
        · exact l _ (fun i => (O i).symm.trans (hr R i)) (iso r)
        exact L s l
      exact ⟨R,funext fun j => Prod.ext ((A j).trans (uq _)) ((B j).trans (uq _))⟩
    · rintro ⟨R,rfl⟩
      refine ⟨fun j => if_congr ?_ rfl rfl, fun s =>
        ⟨v s,fun h => ite_eq_right h,?_,fun _ h => congrArg v h,fun _ h => congrArg v h⟩⟩
      · exact ⟨fun ha c i k => (k j).mp (ha c i k),fun hb c i k => (k j).mpr (hb c i k)⟩
      · rintro i rfl
        exact (hr R i).trans (ite_eq_left (show Linked f a b (f i) from fun _ hf _ => hf i)).symm
  let := Fintype.ofFinite X
  simp only [finsum_eq_sum_of_fintype, wire, Finset.prod_boole, Finset.mem_univ,
    forall_const, ite_mul, one_mul, zero_mul, ← ite_and, iff]
  simp [shared, and_comm (a := ∀ i j, o i = o j), ite_and]

end Wiring

theorem explicitWiring : ExplicitWiring where
  tree := Wiring.couple_tree
  contract {K S X Y} _ _ _ L t a b := by
    refine ⟨Layout.pure_eq (M := L.prod (.wire a b Y)) ?_ ?_, ?_⟩
    · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
    · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩

    rintro ⟨x,y⟩
    change t (x,y) = ∑ᶠ p : (X × Y) × (Y × Y),
      t p.1 * wire Y K p.2 *
        if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
    rw [finsum_eq_single _ ((x,y),(y,y))]
    · simp [wire]
    · rintro ⟨⟨_,_⟩,u,v⟩ h
      simp only [Prod.mk.injEq, wire]
      split_ifs with e g
      · obtain ⟨rfl,rfl,rfl⟩ := g
        subst_vars; contradiction
      all_goals simp

lemma wiring : Wiring K S := by
  let := explicitWiring
  have move {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (t : X × Y → K) (a b : S) :
      let x s := (Raw.of (L.prod (Layout.atom s Y)) t).obj
      (x a * (Raw.edge K a b Y).obj).Res (x b) := by
    simpa only [Raw.prod_obj] using (ExplicitWiring.contract L t a b).res
  refine ⟨?_,?_,fun a b c X _ _ => move (.atom a X) (wire X K) b c,@move⟩
  · intros I J _ _ f a b h X _ _
    rw [← Raw.pi_obj]
    exact (ExplicitWiring.tree f a b h (Classical.ofNonempty : X)).res
  · intros I _ f i j X _ _
    rw [Raw.edge_label]
    refine Raw.label_drop K ?_
    rintro _ ⟨b,rfl⟩
    cases b
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
