module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Ten
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum

/-!
# Peeling the head from a tensor index set

When we tensor over a finite type via `Finset.ten univ` a particularly
convenient way of splitting is compatible with list order by successively
peeling off the head. We give an induction principle for such decompositions.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open Finset
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- A split compatible with peeling the head. -/
structure GoodSplit (e : J ⊕ K ≃ I) : Prop where
  card : Fintype.card J = 1
  list : univ.toList = univ.toList.map (fun i => e (.inl i)) ++
                        univ.toList.map (fun i => e (.inr i))

private lemma exists_perm {A B : Type*} {a : List A} {b : List B}
    (ha : a.Nodup) (ha' : ∀ x, x ∈ a) (hb : b.Nodup) (hb' : ∀ x, x ∈ b)
    (hlen : a.length = b.length) :
    ∃ e : A ≃ B, b = a.map e := by
  classical
  let fa := ha.getEquivOfForallMemList a ha'
  let fb := hb.getEquivOfForallMemList b hb'
  refine ⟨fa.symm.trans ((finCongr hlen).trans fb), List.ext_get (by simp [hlen]) ?_⟩
  intro i hb₁ ha₁
  have ha₂ : i < a.length := hlen.symm ▸ hb₁
  have h : fa.symm (a[i]'ha₂) = ⟨i,ha₂⟩ :=
    fa.symm_apply_apply (⟨i,ha₂⟩ : Fin a.length)
  simp only [List.get_eq_getElem, List.getElem_map, Equiv.trans_apply, h]
  rfl

/-- Existence for given sizes. -/
theorem GoodSplit.exists (hJ : Fintype.card J = 1)
    (h : Fintype.card I = 1 + Fintype.card K) : ∃ e : J ⊕ K ≃ I, GoodSplit e := by
  let l : List (J ⊕ K) := univ.toList.map Sum.inl ++ univ.toList.map Sum.inr
  have hl : l.Nodup := List.nodup_append.2
    ⟨(nodup_toList _).map Sum.inl_injective, (nodup_toList _).map Sum.inr_injective, by simp⟩
  obtain ⟨e, he⟩ := exists_perm hl (by rintro (_|_) <;> simp [l])
    (nodup_toList (univ : Finset I)) (by simp) (by simp [l,h,hJ])
  exact ⟨e, hJ, by simpa only [l, List.map_append, List.map_map, Function.comp_def] using he⟩

/-- Induction peeling the head. -/
theorem GoodSplit.induction (P : ∀ (I : Type) [Fintype I] [Nonempty I], Prop)
    (one : ∀ (I : Type) [Fintype I] [Unique I], P I)
    (step : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [Nonempty I]
        [Nonempty J] [Nonempty K], P J → P K → ∀ e : J ⊕ K ≃ I, GoodSplit e → P I) :
    ∀ (I : Type) [Fintype I] [Nonempty I], P I := by
  suffices h : ∀ n (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ n → P I from
    fun I _ _ => h _ I le_rfl
  intro n
  induction n with
  | zero =>
    intro I _ _ h
    exact ((Fintype.card_pos (α := I)).not_ge h).elim
  | succ n ih =>
    intro I _ _ h
    have hpos : 0 < Fintype.card I := Fintype.card_pos
    by_cases h1 : Fintype.card I = 1
    · obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp h1
      exact one I
    let k := Fintype.card I - 1
    have : NeZero k := ⟨by dsimp [k]; omega⟩
    obtain ⟨e, he⟩ := GoodSplit.exists (I:=I) (J:=Unit) (K:=Fin k)
      Fintype.card_unique (by rw [Fintype.card_fin]; dsimp [k]; omega)
    exact step I Unit (Fin k) (one _) (ih _ (by rw [Fintype.card_fin]; dsimp [k]; omega)) e he

/-- Variant with chosen decidability instances. -/
theorem GoodSplit.induction_dec (P : ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I], Prop)
    (one : ∀ (I : Type) [Fintype I] [Unique I] [DecidableEq I], P I)
    (step : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K] [Nonempty I]
        [Nonempty J] [Nonempty K] [DecidableEq I] [DecidableEq J] [DecidableEq K],
        P J → P K → ∀ e : J ⊕ K ≃ I, GoodSplit e → P I) :
    ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I], P I := by
  refine GoodSplit.induction (fun I _ _ => ∀ [DecidableEq I], P I) (fun I _ _ _ => one _) ?_
  intro I J K _ _ _ _ _ _ hJ hK e he _
  classical
  exact step I J K hJ hK e he

end OAI.NumberTheory.BSD.RADCOM

theorem OAI.NumberTheory.BSD.RADCOM.GoodSplit.ten {A : Type*} [Monoid A] {I J K : Type} [Fintype I] [Fintype J]
    [Fintype K] {e : J ⊕ K ≃ I} (h : GoodSplit e) (x : I → A) :
    Finset.univ.ten x =
      (Finset.univ.ten fun j => x (e (.inl j))) * (Finset.univ.ten fun k => x (e (.inr k))) := by
  unfold Finset.ten
  rw [h.list, List.map_append, List.map_map, List.map_map, List.prod_append]
  rfl

/-- Restriction to two subwords given the index equivalence. -/
def OAI.NumberTheory.BSD.RADCOM.splitPi {I J K : Type*} (e : J ⊕ K ≃ I) (γ : I → Type*) :
    ((i : I) → γ i) ≃ ((j : J) → γ (e (.inl j))) × ((k : K) → γ (e (.inr k))) :=
  (Equiv.piCongrLeft γ e).symm.trans (Equiv.sumPiEquivProdPi _)

@[simp] theorem OAI.NumberTheory.BSD.RADCOM.splitPi_apply {I J K : Type*} (e : J ⊕ K ≃ I) (γ : I → Type*)
    (x : ∀ i, γ i) : splitPi e γ x = (fun j => x (e (.inl j)), fun k => x (e (.inr k))) :=
  rfl
