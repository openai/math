module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Wash
public import OAI.NumberTheory.EllipticRank.ANG.Algebra

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind
variable {ι : Type} [Fintype ι] {E : Studio ι}
variable {A B D : Type}

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open LEX.Env Filter

variable {k : Sector ι} {m : ℕ} [NeZero m]

open Spectrum

variable {τ : E.lex.Trace} {X : Exact E.Ω}

lemma fee_add [Add A] (g : τ.Good X) {x y : E.Ω → A}
    (h : τ.Live X x) (j : τ.Live X y) :
    τ.H X (x+y) ≤ τ.H X x + τ.H X y :=
  (g.H_mono (h.pair j) (fun _ _ => congrArg (fun z : A × A => z.1 + z.2))).trans (g.H_pair h j)

lemma live_const {x : E.Ω → A} (e : ∀ u v, x u = x v) : τ.Live X x :=
  .le (Flow.Test.exact_le.mpr fun _ _ _ => e _ _)

variable {T : SKU E.K A} {r r' s s' b b' : ℝ}
    {x y u v : E.Ω → A → ℤ}
    {f g : E.Ω → A → ZMod m}

lemma Clear.mono (h : Clear k T r s x) (hr : r ≤ r') (hs : s ≤ s') :
    Clear k T r' s' x where
  lit := h.lit.mono fun _ m => m.mono hr
  typed := h.typed
  fits u i := (h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

namespace Shade

lemma mono (h : Shade τ X k T r s b f x u)
    (hr : r ≤ r') (hs : s ≤ s') (hb : b ≤ b') :
    Shade τ X k T r' s' b' f x u :=
  { h with
    fits := fun u i => (h.fits u i).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)
    wash := h.wash.mono fun _ m => m.mono hr
    price := h.price.trans hb }

lemma ghost_color (h : Shade τ X k T r s b f x u) (i : A) :
    Colorful (fun t => castLetter m u t i) :=
  h.colorful.map fun z => (z i : ZMod m)

lemma diff_holds [Finite A]
    (h : Shade τ X k T r s b f x u)
    {R : Realm E} {p} (e : R.Holds u p) :
    R.Holds (f - castLetter _ x) p :=
  Realm.Holds.pi fun i => (h.tracks i).symm.holds (proj_holds k (h.ghost_color i)
    (e.map fun z => (z i : ZMod m)))

lemma zero (good : τ.Good X) :
    Shade τ X k T r 0 0 (0 : E.Ω → A → ZMod m) 0 0 where
  typed := .zero
  fits _ _ := by simp
  colorful := .zero
  live := live_const fun _ _ => rfl
  ghost := live_const fun _ _ => rfl
  price := (good.H_zero fun _ _ => rfl).le
  wash := .of_forall fun _ => Wash.zero
  tracks i := by
    simp only [castLetter,Pi.zero_apply,Int.cast_zero,sub_zero]
    exact (agree_zero.mpr (proj_black (x := (0 : E.Ω → ZMod m)) k .zero .zero)).symm

lemma neg (h : Shade τ X k T r s b f x u)
    (good : τ.Good X) :
    Shade τ X k T r s b (-f) (-x) (-u) where
  typed := h.typed.neg
  fits z i := by simpa using h.fits z i
  colorful := h.colorful.neg
  live := h.live.map (-·)
  ghost := h.ghost.map (-·)
  price := (good.H_mono h.ghost (fun _ _ => congrArg (-·))).trans h.price
  wash := h.wash.mono fun _ m => m.neg
  tracks i := by
    simp only [castLetter,Pi.neg_apply,Int.cast_neg,show ∀ x y : ZMod m, -x - -y = -(x-y) from fun _ _ => by abel]
    exact (h.tracks i).neg.trans (proj_neg _ (h.ghost_color i)).symm

lemma add (h : Shade τ X k T r s b f x u)
    (j : Shade τ X k T r s' b' g y v)
    (good : τ.Good X) :
    Shade τ X k T r (s+s') (b+b') (f+g) (x+y) (u+v) where
  typed := h.typed.add j.typed
  fits z i := by
    simp only [Pi.add_apply,Int.cast_add,add_mul]
    exact (abs_add_le ..).trans (add_le_add (h.fits z i) (j.fits z i))
  colorful := h.colorful.add j.colorful
  live := h.live.map₂ j.live (·+·)
  ghost := h.ghost.map₂ j.ghost (·+·)
  price := (fee_add good h.ghost j.ghost).trans (add_le_add h.price j.price)
  wash := (h.wash.and j.wash).mono fun _ m => m.1.add m.2
  tracks i := by
    simp only [castLetter,Pi.add_apply,Int.cast_add,← sub_add_sub_comm]
    exact ((h.tracks i).add (j.tracks i)).trans (proj_add _ (h.ghost_color i) (j.ghost_color i)).symm

end Shade

lemma Clear.shade [PrismAPI] [IsGalois ℚ E.K]
    (h : Clear k T r s x) (good : τ.Good X) (l : τ.Live X x) :
    Shade τ X k T r s 0 (castLetter m x) x 0 where
  typed := h.typed
  fits := h.fits
  colorful := .zero
  live := l
  ghost := live_const fun _ _ => rfl
  price := (good.H_zero fun _ _ => rfl).le
  wash := h.lit.mono fun _ q => q.wash
  tracks i := by
    simp only [castLetter,Pi.zero_apply,Int.cast_zero,sub_self]
    exact (agree_zero.mpr (proj_black (x := (0 : E.Ω → ZMod m)) k .zero .zero)).symm

namespace Shaded

lemma mono (h : Shaded τ X k T r s b f)
    (hr : r ≤ r') (hs : s ≤ s') (hb : b ≤ b') :
    Shaded τ X k T r' s' b' f := by
  obtain ⟨_,_,a⟩ := h; exact ⟨_,_,a.mono hr hs hb⟩

lemma zero (good : τ.Good X) :
    Shaded τ X k T r 0 0 (0 : E.Ω → A → ZMod m) :=
  ⟨_,_,Shade.zero good⟩

lemma neg (h : Shaded τ X k T r s b f) (good : τ.Good X) :
    Shaded τ X k T r s b (-f) := by
  obtain ⟨_,_,a⟩ := h; exact ⟨_,_,a.neg good⟩

lemma add (h : Shaded τ X k T r s b f)
    (j : Shaded τ X k T r s' b' g) (good : τ.Good X) :
    Shaded τ X k T r (s+s') (b+b') (f+g) := by
  obtain ⟨_,_,a⟩ := h
  obtain ⟨_,_,c⟩ := j
  exact ⟨_,_,a.add c good⟩

lemma sum {I : Type*} (good : τ.Good X) (w : Finset I)
    (s b : I → ℝ) (f : I → E.Ω → A → ZMod m)
    (h : ∀ i ∈ w, Shaded τ X k T r (s i) (b i) (f i)) :
    Shaded τ X k T r (∑ i ∈ w, s i) (∑ i ∈ w, b i) (∑ i ∈ w, f i) := by
  classical
  induction w using Finset.induction_on with
  | empty => simpa using zero good
  | @insert i w n ih =>
    simp only [Finset.sum_insert n]
    exact (h _ (by simp)).add (ih fun _ a => h _ (Finset.mem_insert_of_mem a)) good

lemma finsum {I : Type*} [Finite I] (good : τ.Good X)
    (f : I → E.Ω → A → ZMod m)
    (h : ∀ i, Shaded τ X k T r s b (f i)) :
    Shaded τ X k T r (Nat.card I * s) (Nat.card I * b) (∑ᶠ i, f i) := by
  have := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
  simpa using sum good Finset.univ (fun _ => s) (fun _ => b) f (fun i _ => h i)

end Shaded

end OAI.NumberTheory.EllipticRank.ANG
