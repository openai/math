module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Semiring
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Support

/-!
# Separation into blocks

Continuing the multiplexing and padding techniques of
Tensor/Flat/Profile (`Block.extract` etc.), Tensor/Flat/Laws.
Also compare the tensor semiring in OAI/LinearAlgebra/SpectralBooks
(a different formalism).
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel TensorPrice

variable {K S J X Y : Type} [Field K] {L : Layout S X} {M : Layout S Y}

lemma tensorClass_onto : Function.Surjective (tensorClass : Obj K S → _) := Quotient.mk_surjective

lemma tensorClass_eq {x y : Obj K S} : tensorClass x = tensorClass y ↔ x.Res y ∧ y.Res x :=
  ⟨Quotient.exact, @Quotient.sound _ (mutualSetoid K S) _ _⟩

/-- Zero padding. Adapted from `pad_price` in Tensor/Flat/Laws. -/
lemma tensorClass_embed [Finite X] [Finite Y] {e : X → Y} (he : L.Local M e)
    (hi : Function.Injective e)
    {t : X → K} {u : Y → K} (hp : ∀ x, u (e x) = t x)
    (hz : ∀ y ∉ Set.range e, u y = 0) :
    tensorClass (Raw.of L t).obj = tensorClass (Raw.of M u).obj := by
  classical
  let := Fintype.ofFinite X
  refine tensorClass_eq.mpr ⟨Obj.res_obj.mpr ?_, Obj.res_obj.mpr ?_⟩
  · change L.Res t M u
    rw [Layout.res_iff]
    refine ⟨_,Layout.pure_eq (he.comp (L.local_fst M)) (L.local_snd M), fun y => ?_⟩
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy
      simp [hp,hi.eq_iff]
    · rw [hz y hy]
      have hn (x : X) : e x ≠ y := fun h => hy ⟨x,h⟩
      simp [hn]
  · change M.Res u L t
    rw [← funext hp]
    exact Layout.res_pull _ he

section Disjoint
variable (A : J → S → Type) (j : J)

lemma embedBlock_inj : Function.Injective (embedBlock A j) := by
  intro x y h
  funext s
  simpa [embedBlock] using congrFun h s

lemma embedBlock_local : (cart _).Local (cart _) (embedBlock A j) := by
  intro s x y h i he
  simp [embedBlock,h i he]

lemma block_embed (t : (∀ s, A j s) → K) (x) :
    block A j t (embedBlock A j x) = t x :=
  (embedBlock_inj A j).extend_apply ..

lemma block_zero (t : (∀ s, A j s) → K) (y) (hy : y ∉ Set.range (embedBlock A j)) :
    block A j t y = 0 := Function.extend_apply' _ _ _ hy

lemma tensorClass_block [Finite J] [Finite S] [∀ j s, Finite (A j s)] (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj :=
  (tensorClass_embed (embedBlock_local A j) (embedBlock_inj A j) (block_embed A j t)
    (block_zero A j t)).symm

lemma block_site (t : (∀ s, A j s) → K) {x} (h : block A j t x ≠ 0) (s : S) :
    (x s).fst = j := by
  by_cases hx : x ∈ Set.range (embedBlock A j)
  · obtain ⟨_,rfl⟩ := hx
    rfl
  exact (h (block_zero A j t x hx)).elim

lemma reads_block (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s := by
  intro i j x y hx hy e
  exact (block_site A i _ hx s).symm.trans
    ((congrArg Sigma.fst (e s rfl)).trans (block_site A j _ hy s))

end Disjoint

lemma readingRules (K S : Type) [Field K] [Finite S] : ReadingRules K S where
  embed _ _ _ := ⟨block_embed _ _ _,block_zero _ _ _⟩
  pad A _ j t := tensorClass_block A j t
  reads := reads_block
  exists_rep x := by
    choose z hz using fun j => tensorClass_onto (x j)
    choose A hfin u hu using fun j => obj_cart (z j)
    refine ⟨_,inferInstance,cart _,_,reads_block A u, fun j => ?_⟩
    rw [tensorClass_block,← hu,hz]

/-! ## Multiplexing -/

lemma Reads.decode [Nonempty J] {t : J → X → K} {s : S} (h : Reads L t s) :
    ∃ d : X → J, L.At s d ∧ ∀ j x, t j x ≠ 0 → d x = j := by
  classical
  have (i : L.Leg s) : ∃ j : J, ∀ k x, t k x ≠ 0 → L.coord s x = i → j = k := by
    by_cases hi : ∃ k x, t k x ≠ 0 ∧ L.coord s x = i
    · obtain ⟨j,y,hj,rfl⟩ := hi
      exact ⟨j,fun k x hx e => h j k y x hj hx ((L.coord_eq_iff ..).mp e.symm)⟩
    exact ⟨Classical.arbitrary _,fun k x hx e => (hi ⟨k,x,hx,e⟩).elim⟩
  choose d hd using this
  exact ⟨_,(L.at_coord s).then_apply d, fun j x hx => hd _ j x hx rfl⟩

section
variable [Fintype S] [Fintype X] [Fintype J]

lemma send_sum (f : LegMaps K L M) (t : J → X → K) :
    send f (∑ j, t j) = ∑ j, send f (t j) := by
  funext y
  simp only [send, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma send_congr {f g : LegMaps K L M} (t : X → K)
    (h : ∀ s x y, t x ≠ 0 → f.entry s (x,y) = g.entry s (x,y)) :
    send f t = send g t := by
  funext y
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : t x = 0
  · simp [hx]
  exact congrArg _ (Finset.prod_congr rfl (fun s _ => h s x y hx))

lemma multiplex [Nonempty J] (t : J → X → K) (h : ∀ s, Reads L t s)
    (f : J → LegMaps K L M) :
    ∃ g : LegMaps K L M,
      (∀ s z, ∃ j, g.entry s z = (f j).entry s z) ∧
      send g (∑ j, t j) = ∑ j, send (f j) (t j) := by
  choose d hd hr using fun s => (h s).decode
  let g : LegMaps K L M := {
    entry := fun s z => (f (d s z.1)).entry s z
    at_leg := by
      intro s z w e
      dsimp only
      rw [hd s _ _ e.1]
      exact (f _).at_leg _ _ _ e
  }
  refine ⟨g, fun _ _ => ⟨_,rfl⟩,?_⟩
  rw [send_sum]
  refine Finset.sum_congr rfl fun j _ => send_congr _ fun s x y hx => ?_
  simp [g,hr s j x hx]

end

lemma reads_res [Finite S] [Nonempty S] [Finite X] [Fintype J]
    (t : J → X → K) (h : ∀ s, Reads L t s) (u : Y → K) :
    L.Res (∑ j, t j) M u ↔
      ∃ v : J → Y → K, (∀ j, L.Res (t j) M (v j)) ∧ ∑ j, v j = u := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite S
  simp only [res_legMaps]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_, fun _ => ⟨f,rfl⟩,(send_sum f t).symm⟩
  · rintro ⟨v,hv,rfl⟩
    cases isEmpty_or_nonempty J
    · let g : LegMaps K L M := ⟨fun _ _ => 0,fun _ _ _ _ => rfl⟩
      exact ⟨g, by rw [send_sum]; simp⟩
    choose f hf using hv
    obtain ⟨g,_,hg⟩ := multiplex t h f
    exact ⟨g, by simp [hg,hf]⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
