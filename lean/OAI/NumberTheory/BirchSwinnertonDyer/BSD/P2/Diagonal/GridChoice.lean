module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal

open Filter Function

open Finset Fintype in
private lemma column (C : Type*) [Finite C] [Nonempty C] (n : ℕ) :
    ∃ m : ℕ, ∀ color : Fin m → C, ∃ c, ∃ f : Fin n ↪ Fin m, ∀ j, color (f j) = c := by
  classical
  let := Fintype.ofFinite C
  refine ⟨Fintype.card C * n,fun color => ?_⟩
  obtain ⟨c,h⟩ := exists_le_card_fiber_of_mul_le_card color (n := n) (by simp)
  let s := univ.filter fun j => color j = c
  obtain ⟨e⟩ : Nonempty (Fin n ↪ s) :=
    Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨c,e.trans (Embedding.subtype _),fun j => (mem_filter.mp (e j).property).2⟩

private lemma pools (ι C : Type*) [Fintype ι] [Finite C] [Nonempty C] (n : ℕ) :
    ∃ M : ι → ℕ, ∀ color : (∀ i, Fin (M i)) → C,
      ∃ c, ∃ f : ∀ i, Fin n ↪ Fin (M i), ∀ j : ι → Fin n,
        color (fun i => f i (j i)) = c := by
  classical
  -- Pools for active coordinates. Initially one candidate per coordinate.
  suffices aux : ∀ s : Finset ι, ∃ M : ι → ℕ, ∀ color : (∀ i, Fin (M i)) → C,
      ∃ c, ∃ f : ∀ i, Fin n → Fin (M i), (∀ i ∈ s, Injective (f i)) ∧
        ∀ j : ι → Fin n, color (fun i => f i (j i)) = c by
    obtain ⟨M,h⟩ := aux Finset.univ
    refine ⟨M,fun color => ?_⟩
    obtain ⟨c,f,inj,hf⟩ := h color
    exact ⟨c,fun i => ⟨f i,inj i (Finset.mem_univ i)⟩,hf⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,fun color => ⟨color (fun _ => 0),fun _ _ => 0,by simp,fun _ => rfl⟩⟩
  | @insert i s _ ih =>
    obtain ⟨M,prev⟩ := ih
    obtain ⟨m,pick⟩ := column ((∀ k, Fin (M k)) → C) n
    let N := update M i m
    refine ⟨N,fun color => ?_⟩
    let fill (k : ι) (b : Fin m) (a : Fin (M k)) : Fin (N k) :=
      if h : k = i then b.cast (by simp [h,N]) else a.cast (by simp [h,N])
    obtain ⟨pattern,g,hg⟩ := pick fun b x => color (fun k => fill k b (x k))
    obtain ⟨c,f,inj,hf⟩ := prev pattern
    refine ⟨c,fun k j => fill k (g j) (f k j),?_,?_⟩
    · intro k hk j j' e
      have eq := congrArg Fin.val e
      by_cases h : k = i
      · apply g.injective
        exact Fin.ext (by simpa only [fill,_root_.dite_eq_left h,Fin.val_cast] using eq)
      · apply inj k ((Finset.mem_insert.mp hk).resolve_left h)
        exact Fin.ext (by simpa only [fill,_root_.dite_eq_right h,Fin.val_cast] using eq)
    · intro j
      refine Eq.trans ?_ (hf j)
      rw [← hg (j i)]
      refine congrArg color ?_
      funext k
      by_cases h : k = i
      · subst k; rfl
      · simp only [fill,_root_.dite_eq_right h]

variable {A ι S : Type*} [Fintype A] [Fintype ι] [Finite S]

/-- Choosing samples simultaneously. There are countably many
candidates in each arithmetic coordinate (`A`), at each stage `z`;
and countably many fixed candidates in each curve coordinate (`ι`).
At stage `z`, each predicate on the product (`good` for a given
request) is hit somewhere in each x-sized box. Then we can choose a
y-sized box, with curve coordinates independent of `z`, on which
every predicate holds (eventually on the ultrafilter). -/
lemma choose_grids {Z : Type*} (u : Ultrafilter Z)
    {nx ny : ℕ} {mx my : Z → ℕ} (hn : nx ≤ ny) (hm : ∀ z, mx z ≤ my z)
    (good : Z → (A → ℕ) → (ι → ℕ) → S → Prop)
    (hit : ∀ (z : Z) (a : A → Fin (mx z) ↪ ℕ) (e : ι → Fin nx ↪ ℕ) (s : S),
        ∃ (l : A → Fin (mx z)) (j : ι → Fin nx),
          good z (fun i => a i (l i)) (fun i => e i (j i)) s) :
    ∃ (e : ι → Fin ny ↪ ℕ) (a : ∀ z, A → Fin (my z) ↪ ℕ), ∀ᶠ z in u.toFilter,
      ∀ (l : A → Fin (my z)) (j : ι → Fin ny) s,
        good z (fun i => a z i (l i)) (fun i => e i (j i)) s := by
  obtain ⟨M,curve⟩ := pools ι (S → Prop) ny
  have step (z : Z) :
      ∃ (e : ∀ i, Fin ny ↪ Fin (M i)) (a : A → Fin (my z) ↪ ℕ),
      ∀ (l : A → Fin (my z)) (j : ι → Fin ny) s,
        good z (fun i => a i (l i)) (fun i => e i (j i)) s := by
    obtain ⟨N,arith⟩ := pools A ((∀ i, Fin (M i)) → S → Prop) (my z)
    obtain ⟨pattern,a,ha⟩ := arith fun b x => good z (fun i => b i) (fun i => x i)
    obtain ⟨c,e,he⟩ := curve pattern
    have mono (l : A → Fin (my z)) (j : ι → Fin ny) :
        good z (fun i => a i (l i)) (fun i => e i (j i)) = c :=
      (congrFun (ha l) (fun i => e i (j i))).trans (he j)
    refine ⟨e,fun i => (a i).trans Fin.valEmbedding,fun l j s => ?_⟩
    obtain ⟨l',j',g⟩ := hit z (fun i => (Fin.castLEEmb (hm z)).trans
      ((a i).trans Fin.valEmbedding))
      (fun i => (Fin.castLEEmb hn).trans ((e i).trans Fin.valEmbedding)) s
    change good z (fun i => a i (l i)) _ s
    rw [mono, ← mono (fun i => Fin.castLEEmb (hm z) (l' i))
      (fun i => Fin.castLEEmb hn (j' i))]
    exact g
  choose e a mono using step
  have stabilize : ∃ f, ∀ᶠ z in u.toFilter, f = e z :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun z => ⟨_,rfl⟩)
  obtain ⟨f,h⟩ := stabilize
  refine ⟨fun i => (f i).trans Fin.valEmbedding,a,?_⟩
  filter_upwards [h] with z hz
  rw [hz]
  exact mono z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Diagonal
