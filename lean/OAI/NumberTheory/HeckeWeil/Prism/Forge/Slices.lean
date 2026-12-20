module
public import OAI.NumberTheory.HeckeWeil.Prism.Forge.Parts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

/-!
## The exact Bell monotonicity trick

At a fixed dish covering supports, every fee and hence volume of the multiplex
is monotone in each Bell. This is **not** just an estimate up to the width of
the dish. To get it exactly we slice the n'th power by the type (number of
left branches). At negligible cost per copy (`fee_sieve`) we then only have
to dominate each slice. A slice uses fixed numbers of each factor. There's
also a controlled permutation, implemented by a GHZ-like tag on the dish, remembering
the pattern of left and right choices; this factors the slice as a fixed
Feature-of-linear-maps acting on fixed powers of both inputs. So we can
apply Bell domination.
-/
namespace Forge

open Feature Bell
open T
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

abbrev pre (K : Type) [Field K] (f : S → R) : (R → K) →ₐ[K] (S → K) :=
  AlgHom.pi (fun i => Pi.evalAlgHom K _ (f i))

variable [Quiet T] [SaleAPI] {u : Finset Site}

lemma bell_tenPi_le {I : Type} [Fintype I] {X : I → Type} {F G : ∀ i, Packet K (X i)}
    (h : ∀ i, bell P (F i) ≤ bell P (G i)) :
    bell P (tenPi F) ≤ bell P (tenPi G) := by
  have eq (F : ∀ i, Packet K (X i)) :
      bell P (tenPi F) = ∏ i, (bell P (F i)).send (pre K fun x => x i) := by
    simp_rw [send_bell, ← bell_prod]
    exact eq_congr id Function.surjective_id (fun _ _ _ => Iff.rfl)
      (fun _ => rfl) (fun z => funext fun x =>
        (Finset.prod_apply x Finset.univ (fun i y => (F i).val (z i) (y i))).symm)
  rw [eq, eq]
  exact Finset.prod_le_prod fun _ _ => send_mono _ (h _)

namespace Slice

variable {N : ℕ}

def lefts (x : Fin N → Bool) : Fin (N + 1) :=
  ⟨Fintype.card {i // x i}, Nat.lt_succ_of_le (by simpa using Fintype.card_subtype_le (x ·))⟩

variable (k : Fin (N + 1))
abbrev Slots := Fin k.val ⊕ Fin (N - k.val)
abbrev Tag := {x // lefts x = k}
variable {k}

omit [SaleAPI] in
lemma permutes (x : Tag k) : ∃ e : Slots k ≃ Fin N, ∀ i, x.val (e i) = i.isLeft := by
  have h : Fintype.card {i // x.val i} = k.val := congrArg Fin.val x.2
  let a := (Fintype.equivFinOfCardEq h).symm
  have h' : Fintype.card {i // ¬x.val i} = N - k.val := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, h]
  let b := (Fintype.equivFinOfCardEq h').symm
  refine ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl _), ?_⟩
  rintro (i | i)
  · exact (a i).2
  · exact Bool.eq_false_iff.mpr (b i).2

def perm (x : Tag k) := (permutes x).choose

variable (k) (F G : Packet K R) (u : Finset Site)

/-- Slice with k left branches. -/
abbrev part :=
  ((F.mux G u).stretch (Fin N)).cut {x | lefts (Sum.isLeft ∘ x) = k}

abbrev side (b : Bool) := (F.mux G u).cut {x | Sum.isLeft x = b}

lemma side_price (b : Bool) :
    bell P (side F G u b) = if b then bell P F else bell P G := by
  symm
  cases b
  · refine eq_congr (fun x => ⟨.inr x, rfl⟩) ?_ (fun _ _ _ => mux_right.symm)
      (fun _ => rfl) (fun _ => rfl)
    rintro ⟨x | x, h⟩
    · cases h
    · exact ⟨_, rfl⟩
  · refine eq_congr (fun x => ⟨.inl x, rfl⟩) ?_ (fun _ _ _ => mux_left.symm)
      (fun _ => rfl) (fun _ => rfl)
    rintro ⟨x | x, h⟩
    · exact ⟨_, rfl⟩
    · cases h

variable {u} (K R) in
/-- Applying the permutation prescribed by shared tag. -/
abbrev selector (hu : u.Nonempty) :=
  (ghz K hu (fun _ : Tag k => 0)).set fun x =>
    (pre K (fun y : Fin N → R => y ∘ perm x)).toLinearMap

omit [SaleAPI] in
lemma left_eq {A B : Type} {x y : A ⊕ B} (h : x.isRight = y.isRight) :
    x.isLeft = y.isLeft := by cases x <;> cases y <;> cases h <;> rfl

lemma factor (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) :
    bell P (part k F G u) = via (selector K R k ⟨_, hu⟩)
      (bell P (tenPi fun i : Slots k => side F G u i.isLeft)) := by
  let X := (i : Slots k) → (side F G u i.isLeft).X
  let out (t : Tag k) (x : X) : Fin N → F.X ⊕ G.X := fun j => (x ((perm t).symm j)).val
  have ht (t : Tag k) (i) : t.val (perm t i) = i.isLeft := (permutes t).choose_spec i
  have out_perm (t : Tag k) (x : X) (i) : out t x (perm t i) = (x i).val :=
    congrArg (fun j => (x j).val) ((perm t).symm_apply_apply i)
  have tag (t : Tag k) (x : X) : Sum.isLeft ∘ out t x = t.val := by
    ext j
    obtain ⟨i, rfl⟩ := (perm t).surjective j
    simp only [Function.comp_apply, out_perm, ht]
    exact (x i).2
  rw [via_bell]
  symm
  refine eq_congr (fun p => ⟨out p.1 p.2, ?_⟩) ?_ ?_ ?_ ?_
  · change lefts _ = _
    rw [tag]
    exact p.1.2
  · rintro ⟨x, hx⟩
    let t : Tag k := ⟨Sum.isLeft ∘ x, hx⟩
    exact ⟨(t, fun i => ⟨x (perm t i), ht t i⟩), Subtype.ext (funext fun j =>
      congrArg x ((perm t).apply_symm_apply j))⟩
  · rintro a ⟨t, x⟩ ⟨s, y⟩
    let rel := (F.mux G u).v.rel a
    change ((a ∈ u → t = s) ∧ (∀ i, rel (x i) (y i))) ↔
      ∀ j, rel (out t x j) (out s y j)
    by_cases ha : a ∈ u
    · refine ⟨fun ⟨e, h⟩ => ?_, fun h => ?_⟩
      · obtain rfl := e ha
        exact fun j => h _
      have e : t = s := by
        apply Subtype.ext
        rw [← tag t x, ← tag s y]
        funext j
        exact left_eq (mux_sep ha (h j))
      subst s
      refine ⟨fun _ => rfl, fun i => ?_⟩
      simpa only [out_perm] using h (perm t i)
    have l := (local_iff ..).mp (f.mux hu g) a ha
    exact iff_of_true ⟨fun h => (ha h).elim, fun _ => l _ _⟩ (fun _ => l _ _)
  · rintro ⟨t, x⟩
    exact (zero_add _).trans ((perm t).symm.sum_comp
      (fun i => (F.mux G u).s (x i))).symm
  · rintro ⟨t, x⟩
    funext r
    change ∏ i, (F.mux G u).val (x i) (r (perm t i)) =
      ∏ j, (F.mux G u).val (out t x j) (r j)
    rw [← (perm t).prod_comp (fun j => (F.mux G u).val (out t x j) (r j))]
    simp only [out_perm]

lemma embedded : bell P (part k F G u) ≤ bell P ((F.mux G u).stretch (Fin N)) := by
  refine select Subtype.val (fun _ _ _ => id) ?_ (fun _ => rfl) (fun _ _ => le_rfl)
  intro x _ h
  obtain ⟨y, hy⟩ := h 0
  have e : Sum.isLeft ∘ x = Sum.isLeft ∘ y.val := funext fun i => left_eq (mux_zero (hy i))
  exact ⟨⟨x, (congrArg lefts e).trans y.2⟩, rfl⟩

end Slice

open Slice

variable [Finite R] [Nonempty R] [WidthAPI] [Price.ScoreRules]

lemma book_sieve {V W : Packet K R}
    (h : F.Stock T) (j : G.Stock T) (k : V.Stock T) (l : W.Stock T)
    (hu : 0 ∈ u) (f : F.Local u) (g : G.Local u) (v : V.Local u) (w : W.Local u)
    (hm : Gibbs m) (a : bell P F ≤ bell P V) (b : bell P G ≤ bell P W) :
    (F.mux G u).book P m ≤ (V.mux W u).book P m := by
  refine le_of_tendsto_of_tendsto' (book_limit (h.mux j _) hm) (book_limit (k.mux l _) hm)
    (fun _ => fee_sieve (h.mux j _) (k.mux l _) (f.mux hu g) ?_ _ _)
  intro N
  refine ⟨fun x => lefts (Sum.isLeft ∘ x), fun i => le_trans ?_ (embedded i V W u)⟩
  change bell P (part i F G u) ≤ _
  rw [factor _ _ _ _ hu f g, factor _ _ _ _ hu v w]
  refine via_mono _ (bell_tenPi_le fun _ => ?_)
  rw [side_price, side_price]
  split <;> assumption

end Forge
end OAI.NumberTheory.HeckeWeil.Prism
