module
public import OAI.NumberTheory.HeckeWeil.Prism.ForgeAPI
public import OAI.NumberTheory.HeckeWeil.Prism.StockOps

/-!
# Masses and radii
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T
open scoped Classical

variable {K R S : Type} [Field K] {T : Tariff K} {P : Price Site T}
variable {F G : Packet K R} {m : R → ℝ} {n : S → ℝ}

variable {r s : ℝ}
variable {I : Type} [Fintype I] {R' : I → Type} {F' : ∀ i, Packet K (R' i)}

lemma Gibbs.fair [Finite R] [Nonempty R] : Gibbs (fair R) := by
  cases nonempty_fintype R
  refine ⟨fun _ => by unfold Prism.fair; rw [Nat.card_eq_fintype_card]; positivity, ?_⟩
  simp [Prism.fair, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_ne_zero]

lemma Gibbs.sum [Fintype R] (hm : Gibbs m) : ∑ i, m i = 1 := by
  simpa [finsum_eq_sum_of_fintype] using hm.total

lemma Gibbs.prod [Finite R] [Finite S] (hm : Gibbs m) (hn : Gibbs n) :
    Gibbs (fun i : R × S => m i.1 * n i.2) := by
  cases nonempty_fintype R
  cases nonempty_fintype S
  refine ⟨fun _ => mul_pos (hm.pos _) (hn.pos _), ?_⟩
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type, ← Finset.sum_mul_sum, hm.sum, hn.sum,
    mul_one]

lemma Gibbs.rows (hm : Gibbs m) (e : S ≃ R) : Gibbs (m ∘ e) := by
  exact ⟨fun _ => hm.pos _, (finsum_eq_of_bijective e e.bijective (fun _ => rfl)).trans hm.total⟩

lemma Gibbs.pi [∀ i, Finite (R' i)] {m : ∀ i, R' i → ℝ} (hm : ∀ i, Gibbs (m i)) :
    Gibbs (fun x : ∀ i, R' i => ∏ i, m i (x i)) := by
  let : ∀ i, Fintype (R' i) := fun i => Fintype.ofFinite _
  refine ⟨fun _ => Finset.prod_pos fun i _ => (hm i).pos _, ?_⟩
  rw [finsum_eq_sum_of_fintype, ← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (hm i).sum

namespace Feature

lemma Short.mono {A : Type} {F : Feat A} (h : F.Short r) (k : r ≤ s) : F.Short s :=
  fun a ha => (h a ha).trans k

lemma Short.left [Fintype R] (h : F.Short r) (M : Matrix S R K) : (F.left M).Short r := h

omit [Field K] in
lemma Short.rows (h : F.Short r) (f : S → R) : (F.rows f).Short r := h

lemma Short.shift {A : Type} {F : Feat A} (h : F.Short r) (c : ℝ) : (F.shift c).Short r := h

lemma Short.rescore {A : Type} {F : Feat A} (h : F.Short r) {s} (hs : F.v.Score s) :
    (F.rescore s hs).Short r := h

lemma lamp_mux {S A : Type} [Zero S] {F G : Feature S A} {t}
    {a : S} (h : a ∈ (F.mux G t).v.supp) :
    (a ∈ F.v.supp ∨ a ∈ G.v.supp) ∨ (a = 0 ∨ a ∈ t) := by
  rcases h with ⟨_, _, n⟩
  exact (Classical.not_imp.mp n).1.imp id Finset.mem_insert.mp

lemma Short.mux {A : Type} {F G : Feat A} (h : F.Short r) (k : G.Short r) (hr : 0 ≤ r)
    {t} (ht : ∀ a ∈ t, ‖a‖ ≤ r) : (F.mux G t).Short r := by
  intro a ha
  rcases lamp_mux ha with (h' | k') | rfl | z
  · exact h a h'
  · exact k a k'
  · simpa using hr
  exact ht a z

lemma Short.tensor {G : Packet K S} (h : F.Short r) (k : G.Short r) :
    (F.tensor G).Short r := by
  rintro a ⟨_, _, n⟩
  rcases not_and_or.mp n with n | n
  · exact h a ⟨_, _, n⟩
  · exact k a ⟨_, _, n⟩

lemma Short.tenPi (h : ∀ i, (F' i).Short r) : (tenPi F').Short r := by
  rintro a ⟨_, _, n⟩
  rcases not_forall.mp n with ⟨i, n⟩
  exact h i a ⟨_, _, n⟩

variable (I) in
lemma Short.stretch (h : F.Short r) : (F.stretch I).Short r := Short.tenPi fun _ => h

lemma Lot.mono (h : F.Lot T r) (k : r ≤ s) : F.Lot T s :=
  ⟨h.toStock, h.short.mono k⟩

lemma Lot.rows (h : F.Lot T r) {f : S → R} (hf : Function.Injective f) :
    (F.rows f).Lot T r := ⟨h.toStock.rows hf, h.short.rows _⟩

lemma Lot.left [Fintype R] [Finite S] (h : F.Lot T r) {M : Matrix S R K}
    (hM : Function.Surjective M.mulVec) : (F.left M).Lot T r :=
  ⟨h.toStock.left hM, h.short.left _⟩

lemma Lot.shift (h : F.Lot T r) (c : ℝ) : (F.shift c).Lot T r :=
  ⟨h.toStock.shift _, h.short.shift _⟩

lemma Lot.rescore (h : F.Lot T r) {s} (hs : F.v.Score s)
    (c : ℝ) (hc : ∀ x, F.val x ≠ 0 → s x ≤ F.s x + c) : (F.rescore s hs).Lot T r :=
  ⟨h.toStock.rescore hs c hc, h.short.rescore hs⟩

lemma Lot.mux (h : F.Lot T r) (k : G.Lot T r) (hr : 0 ≤ r)
    {t} (ht : ∀ a ∈ t, ‖a‖ ≤ r) : (F.mux G t).Lot T r :=
  ⟨h.toStock.mux k.toStock _, h.short.mux k.short hr ht⟩

lemma Lot.tensor [Finite R] [Finite S] {G : Packet K S} (h : F.Lot T r) (k : G.Lot T r) :
    (F.tensor G).Lot T r :=
  ⟨h.toStock.tensor k.toStock, h.short.tensor k.short⟩

lemma Lot.tenPi [∀ i, Finite (R' i)] (h : ∀ i, (F' i).Lot T r) : (tenPi F').Lot T r :=
  ⟨Stock.tenPi fun i => (h i).toStock, Short.tenPi fun i => (h i).short⟩

variable (I) in
lemma Lot.stretch [Finite R] (h : F.Lot T r) : (F.stretch I).Lot T r := Lot.tenPi fun _ => h

end Feature
end OAI.NumberTheory.HeckeWeil.Prism
