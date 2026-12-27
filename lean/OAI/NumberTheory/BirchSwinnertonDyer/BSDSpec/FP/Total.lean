module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Tools
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Matrix
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Unrestricted computation by existential projection

We won't need any statement about a general notion of computability.
Instead, where we want functions or predicates whose computation or
recognition we can time out, we use the following classes.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.FP

open scoped Classical
variable {α β γ : Type} [Code α] [Code β] [Code γ]

/-- Existential projection of an FP predicate. -/
def RE (p : α → Prop) : Prop :=
  ∃ v : α × ℕ → Prop, F v ∧ ∀ x, p x ↔ ∃ i, v (x,i)

/-- Total function whose graph is RE. -/
@[fun_prop]
def R (f : α → β) : Prop := RE (fun x : α × β => f x.1 = x.2)

namespace RE

variable {p q : α → Prop}

theorem congr (hp : RE p) (h : ∀ x, p x ↔ q x) : RE q :=
  (funext fun x => propext (h x)) ▸ hp

theorem compF (hp : RE p) {g : β → α} (hg : F g) : RE (fun y => p (g y)) := by
  rcases hp with ⟨v,hv,h⟩
  exact ⟨_, hv.comp ((hg.comp .first).pair .second), fun x => h (g x)⟩

theorem ofF (hp : F p) : RE p := ⟨_, hp.comp .first, by simp⟩

theorem existsF {p : α × β → Prop} (hp : F p) : RE (fun x => ∃ y, p (x,y)) :=
  ⟨_, hp.comp (F.first.pair F.second.enumF), fun _ => (enum_surjective β).exists⟩

theorem ex {r : α → β → Prop} (hr : RE (fun x : α × β => r x.1 x.2)) :
    RE (fun x => ∃ y, r x y) := by
  rcases hr with ⟨v,hv,h⟩
  apply (existsF (p := fun x : α × β × ℕ => v ((x.1,x.2.1),x.2.2)) (by fun_prop)).congr
  intro x
  simp only [Prod.exists]
  exact exists_congr fun _ => (h _).symm

theorem and (hp : RE p) (hq : RE q) : RE (fun x => p x ∧ q x) := by
  rcases hp with ⟨v,hv,h⟩
  rcases hq with ⟨w,hw,k⟩
  apply (existsF (p := fun x : α × ℕ × ℕ => v (x.1,x.2.1) ∧ w (x.1,x.2.2))
    (by fun_prop)).congr
  simp [h,k]

theorem or (hp : RE p) (hq : RE q) : RE (fun x => p x ∨ q x) := by
  rcases hp with ⟨v,hv,h⟩
  rcases hq with ⟨w,hw,k⟩
  exact ⟨_, hv.or hw, by simp [h,k, exists_or]⟩

theorem comp (hp : RE p) {g : β → α} (hg : R g) : RE (fun y => p (g y)) := by
  apply (ex (r := fun y x => g y = x ∧ p x) (and hg (hp.compF .second))).congr
  simp

theorem allInF {s : α → List β} {r : α → β → Prop} (hs : F s)
    (hr : RE (fun x : α × β => r x.1 x.2)) :
    RE (fun x => AllIn (s x) (r x)) := by
  rcases hr with ⟨v,hv,h⟩
  apply (existsF (p := fun x : α × List ℕ =>
    AllIn (s x.1) (fun y => ExIn x.2 (fun i => v ((x.1,y),i)))) (by fun_prop)).congr
  intro x
  constructor
  · rintro ⟨_,hv⟩ y hy
    obtain ⟨i,_,hi⟩ := hv y hy
    exact (h (x,y)).mpr ⟨i,hi⟩
  · intro hr
    choose! g hg using fun y hy => (h (x,y)).mp (hr y hy)
    exact ⟨(s x).map g, fun y hy => ⟨g y, List.mem_map_of_mem hy, hg y hy⟩⟩

end RE

@[fun_prop] theorem F.r {f : α → β} (hf : F f) : R f :=
  .ofF ((hf.comp .first).eq .second)

namespace R

variable {f : α → β}

theorem graph (hf : R f) : RE (fun x : α × β => f x.1 = x.2) := hf

theorem congr {g : α → β} (hf : R f) (h : ∀ x, f x = g x) : R g := funext h ▸ hf

@[fun_prop] theorem ident : R (fun x : α => x) := F.ident.r

@[fun_prop] theorem const (b : β) : R (fun _ : α => b) := (F.const _).r

@[fun_prop] theorem pair {g : α → γ} (hf : R f) (hg : R g) : R (fun x => (f x, g x)) := by
  exact ((hf.graph.compF (F.first.pair F.second.fst)).and
    (hg.graph.compF (F.first.pair F.second.snd))).congr fun _ => by symm; exact Prod.ext_iff

theorem preF {g : γ → α} (hf : R f) (hg : F g) : R (fun x => f (g x)) :=
  hf.graph.compF ((hg.comp .first).pair .second)

@[fun_prop] theorem comp {g : γ → α} (hf : R f) (hg : R g) : R (fun x => f (g x)) :=
  hf.graph.comp ((hg.preF .first).pair F.second.r)

@[fun_prop] theorem fst {g : α → β × γ} (hg : R g) : R (fun x => (g x).1) :=
  F.first.r.comp hg

@[fun_prop] theorem snd {g : α → β × γ} (hg : R g) : R (fun x => (g x).2) :=
  F.second.r.comp hg

@[fun_prop] theorem ite {p : α → Prop} [d : DecidablePred p] {g : α → β}
    (hp : R p) (hf : R f) (hg : R g) :
    R (fun x => @_root_.ite _ (p x) (d x) (f x) (g x)) :=
  (F.select.r.comp (hp.pair (hf.pair hg))).congr (by intro x; by_cases h : p x <;> simp [h])

@[fun_prop] theorem decision {p : α → Prop} [d : DecidablePred p] (hp : R p) :
    R (fun x => @Decidable.decide (p x) (d x)) := by
  apply R.congr (f := fun x => if p x then true else false)
  · fun_prop
  · intro x; by_cases h : p x <;> simp [h]

@[fun_prop] theorem getElemD {s : α → List β} {i : α → ℕ}
    (hs : R s) (hi : R i) (hf : R f) :
    R (fun x => (s x)[i x]?.getD (f x)) :=
  F.read.r.comp (hs.pair (hi.pair hf))

theorem re {p : α → Prop} (hp : R p) : RE p :=
  (hp.graph.compF (F.ident.pair (.const True))).congr (by simp)

theorem of_both {p : α → Prop} (hp : RE p) (hn : RE (fun x => ¬p x)) : R p := by
  apply (((hp.compF .first).and (RE.ofF F.second)).or
    ((hn.compF .first).and (RE.ofF F.second.not))).congr
  intro x; rw [eq_iff_iff]; tauto

theorem of_graph {p : α → β → Prop} (hp : RE (fun x : α × β => p x.1 x.2))
    (h : ∀ x b, p x b ↔ f x = b) : R f :=
  hp.congr fun _ => h _ _

end R

attribute [fun_prop] RE
attribute [fun_prop] R.re RE.comp RE.and RE.or RE.ex RE.ofF

@[fun_prop] theorem RE.const (p : Prop) : RE (fun _ : α => p) := .ofF (.const _)

@[fun_prop] theorem RE.ident : RE (fun x => x) := .ofF .ident

section Bounded
variable {s : α → List β} {p : α → β → Prop} {n : α → ℕ} {q : α → ℕ → Prop}

@[fun_prop] theorem RE.allIn (hs : R s)
    (hp : RE (fun x : α × β => p x.1 x.2)) :
    RE (fun x => AllIn (s x) (p x)) :=
  (RE.allInF (r := fun (x : α × List β) => p x.1) .second
    (hp.compF (F.first.fst.pair .second))).comp (R.ident.pair hs)

@[fun_prop] theorem RE.exIn (hs : R s)
    (hp : RE (fun x : α × β => p x.1 x.2)) :
    RE (fun x => ExIn (s x) (p x)) := by
  apply ex
  exact and (R.re (by with_reducible_and_instances fun_prop)) hp

@[fun_prop] theorem RE.allLt (hn : R n)
    (hq : RE (fun x : α × ℕ => q x.1 x.2)) :
    RE (fun x => AllLt (n x) (q x)) :=
  (RE.allIn (s := fun x => List.range (n x)) (by fun_prop) hq).congr (by simp [AllLt, AllIn])

@[fun_prop] theorem RE.exLt (hn : R n)
    (hq : RE (fun x : α × ℕ => q x.1 x.2)) :
    RE (fun x => ExLt (n x) (q x)) := by
  unfold ExLt
  fun_prop

@[fun_prop] theorem R.allIn (hs : R s)
    (hp : R (fun x : α × β => p x.1 x.2)) :
    R (fun x => AllIn (s x) (p x)) :=
  of_both (RE.allIn hs hp.re)
    ((RE.exIn (p := fun x b => ¬p x b) hs (R.re (by fun_prop))).congr
      (by simp [AllIn, ExIn]))

@[fun_prop] theorem R.exIn (hs : R s)
    (hp : R (fun x : α × β => p x.1 x.2)) :
    R (fun x => ExIn (s x) (p x)) := by
  apply R.congr (f := fun x => ¬AllIn (s x) (fun b => ¬p x b))
  · fun_prop
  · simp [AllIn, ExIn]

@[fun_prop] theorem R.allLt (hn : R n)
    (hq : R (fun x : α × ℕ => q x.1 x.2)) :
    R (fun x => AllLt (n x) (q x)) :=
  (R.allIn (s := fun x => List.range (n x)) (by fun_prop) hq).congr (by simp [AllLt, AllIn])

@[fun_prop] theorem R.exLt (hn : R n)
    (hq : R (fun x : α × ℕ => q x.1 x.2)) :
    R (fun x => ExLt (n x) (q x)) :=
  (R.exIn (s := fun x => List.range (n x)) (by fun_prop) hq).congr (by simp [ExLt, ExIn])

@[fun_prop] theorem R.find [d : ∀ x, DecidablePred (q x)]
    (hex : ∀ x, ∃ i, q x i)
    (hq : R (fun x : α × ℕ => q x.1 x.2)) :
    R (fun x => @Nat.find (q x) (d x) (hex x)) :=
  of_graph (p := fun x i => q x i ∧ AllLt i (fun j => ¬q x j))
    (R.re (by fun_prop)) (fun _ _ => (Nat.find_eq_iff _).symm)

@[fun_prop] theorem R.firstLtR (hn : R n)
    (hq : R (fun x : α × ℕ => q x.1 x.2)) :
    R (fun x => firstLt (n x) (q x)) := by
  unfold firstLt
  fun_prop

@[fun_prop] theorem R.findGreatest [d : ∀ x, DecidablePred (q x)] (hn : R n)
    (hq : R (fun x : α × ℕ => q x.1 x.2)) :
    R (fun x => @Nat.findGreatest (q x) (d x) (n x)) := by
  apply R.of_graph (p := fun x i => i ≤ n x ∧ Imp (i ≠ 0) (q x i) ∧
    AllLt (n x + 1) (fun j => Imp (i < j) (¬q x j)))
  · exact R.re (by fun_prop)
  · intro x i; simp only [Nat.findGreatest_eq_iff, AllLt, Imp, Nat.lt_succ_iff]; grind

end Bounded

namespace R

/-- Prove unrestricted recursion by checking an entire transcript. -/
theorem rec_of_step (val : α → ℕ → β) (step : α → ℕ → β → β)
    (hs : R (fun x : α × ℕ × β => step x.1 x.2.1 x.2.2))
    (hi : R (fun x => val x 0)) {n : α → ℕ} (hn : R n)
    (hr : ∀ x, ∀ i < n x, step x i (val x i) = val x (i+1)) :
    R (fun x => val x (n x)) := by
  let get (s : List β) (i : ℕ) := s[i]?.getD (defaultOf β)
  apply R.of_graph (p := fun x b => ∃ s, val x 0 = get s 0 ∧
    AllLt (n x) (fun i => step x i (get s i) = get s (i+1)) ∧ get s (n x) = b)
  · apply RE.ex
    apply R.re
    unfold get
    with_reducible_and_instances fun_prop
  · intro x b
    constructor
    · rintro ⟨s,h0,hs,rfl⟩
      suffices ∀ i ≤ n x, val x i = get s i from this _ le_rfl
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih => rw [← hr x i hi, ih (by omega), hs i hi]
    · rintro rfl
      let s := (List.range (n x+1)).map (val x)
      have he (i) (hi : i ≤ n x) : get s i = val x i := by
        simp [get, s, Nat.lt_succ_of_le hi]
      exact ⟨s, (he _ (by omega)).symm, fun i hi => by simp only [he i hi.le, he _ hi, hr x i hi],
        he _ le_rfl⟩

@[fun_prop] theorem iterate {step : α → β → β} {n : α → ℕ} {b : α → β}
    (hs : R (fun x : α × β => step x.1 x.2)) (hn : R n) (hb : R b) :
    R (fun x => (step x)^[n x] (b x)) :=
  rec_of_step (fun x i => (step x)^[i] (b x)) (fun x _ => step x)
    (by fun_prop) hb hn (by simp [Function.iterate_succ_apply'])

@[fun_prop] theorem nat_rec {step : α → ℕ → β → β} {n : α → ℕ} {b : α → β}
    (hb : R b) (hs : R (fun x : α × ℕ × β => step x.1 x.2.1 x.2.2)) (hn : R n) :
    R (fun x => Nat.rec (motive := fun _ => β) (b x) (step x) (n x)) :=
  rec_of_step _ step hs hb hn (fun _ _ _ => rfl)

section List
variable {s : α → List β} {c : α → γ}

@[fun_prop] theorem foldl {step : α → γ → β → γ}
    (h : R (fun x : α × γ × β => step x.1 x.2.1 x.2.2)) (hc : R c) (hs : R s) :
    R (fun x => (s x).foldl (step x) (c x)) := by
  have hn : R (fun x => (s x).length) := by fun_prop
  refine (rec_of_step (fun x i => ((s x).take i).foldl (step x) (c x))
    (fun x i y => step x y ((s x)[i]?.getD (defaultOf β))) (by fun_prop) (by simpa) hn ?_).congr
    (by simp)
  intro x i hi
  simp only [List.take_succ_eq_append_getElem hi, List.foldl_append]; simp [hi]

@[fun_prop] theorem foldr {step : α → β → γ → γ}
    (h : R (fun x : α × β × γ => step x.1 x.2.1 x.2.2)) (hc : R c) (hs : R s) :
    R (fun x => (s x).foldr (step x) (c x)) := by
  apply R.congr (f := fun x => (s x).reverse.foldl (fun y b => step x b y) (c x))
  · fun_prop
  · simp

@[fun_prop] theorem map {f : α → β → γ} (hf : R (fun x : α × β => f x.1 x.2)) (hs : R s) :
    R (fun x => (s x).map (f x)) := by simp_rw [List.map_eq_foldr]; fun_prop

@[fun_prop] theorem flatMap {f : α → β → List γ}
    (hf : R (fun x : α × β => f x.1 x.2)) (hs : R s) :
    R (fun x => (s x).flatMap (f x)) := by unfold List.flatMap; fun_prop

variable {p : α → β → Bool}

@[fun_prop] theorem filter (hp : R (fun x : α × β => p x.1 x.2)) (hs : R s) :
    R (fun x => (s x).filter (p x)) := by
  simp_rw [List.filter_eq_foldr, Bool.cond_eq_ite]
  fun_prop

@[fun_prop] theorem countP (hp : R (fun x : α × β => p x.1 x.2)) (hs : R s) :
    R (fun x => (s x).countP (p x)) := by
  simp_rw [List.countP_eq_length_filter]
  fun_prop

@[fun_prop] theorem all (hp : R (fun x : α × β => p x.1 x.2)) (hs : R s) :
    R (fun x => (s x).all (p x)) := by
  apply R.congr (f := fun x => decide (AllIn (s x) (fun b => p x b)))
  · fun_prop
  · intro; simp [AllIn, List.all_eq]

@[fun_prop] theorem any (hp : R (fun x : α × β => p x.1 x.2)) (hs : R s) :
    R (fun x => (s x).any (p x)) := by
  apply R.congr (f := fun x => decide (ExIn (s x) (fun b => p x b)))
  · fun_prop
  · intro; simp [ExIn, List.any_eq]

@[fun_prop] theorem seekR {d : α → β} {q : α → β → Prop}
    (hd : R d) (hs : R s) (hq : R (fun x : α × β => q x.1 x.2)) :
    R (fun x => seek (d x) (s x) (q x)) := by unfold seek; fun_prop

@[fun_prop] theorem findIdx (hp : R (fun x : α × β => p x.1 x.2)) (hs : R s) :
    R (fun x => (s x).findIdx (p x)) :=
  ((F.findIdx (p := fun _ => id) F.second F.ident).r.comp (hp.map hs)).congr (by simp [List.findIdx_map])

end List

@[fun_prop] theorem toNat {f : α → ℤ} (hf : R f) : R (fun x => (f x).toNat) := by
  apply R.of_graph (p := fun x (n : ℕ) => max 0 (f x) = (n:ℤ))
  · exact R.re (by fun_prop)
  · intros; omega

@[fun_prop] theorem natAbs {f : α → ℤ} (hf : R f) : R (fun x => (f x).natAbs) := by
  apply R.congr (f := fun x => |f x|.toNat)
  · fun_prop
  · intro; rw [← Int.natCast_natAbs, Int.toNat_natCast]

@[fun_prop] theorem den {f : α → ℚ} (hf : R f) : R (fun x => (f x).den) := by
  apply R.congr (f := fun x => (denZ (f x)).toNat)
  · fun_prop
  · simp [denZ]

@[fun_prop] theorem factorial {f : α → ℕ} (hf : R f) : R (fun x => (f x).factorial) := by
  apply R.congr (f := fun x => (facZ (f x)).toNat)
  · fun_prop
  · simp [facZ]

@[fun_prop] theorem choose {f g : α → ℕ} (hf : R f) (hg : R g) :
    R (fun x => (f x).choose (g x)) := by
  apply R.congr (f := fun x => (chooseZ (f x) (g x)).toNat)
  · fun_prop
  · simp [chooseZ]

class HasProducts (β : Type) [Code β] [CommMonoid β] : Prop where
  product : R (fun x : List β => x.prod)

instance [CommMonoid β] [Products β] : HasProducts β := ⟨Products.product.r⟩

instance : HasProducts ℕ := ⟨by unfold List.prod; fun_prop⟩

section Product
variable [CommMonoid β] [HasProducts β]

@[fun_prop] theorem list_prod {s : α → List β} (hs : R s) :
    R (fun x => (s x).prod) := HasProducts.product.comp hs

@[fun_prop] theorem pow {f : α → β} {g : α → ℕ} (hf : R f) (hg : R g) :
    R (fun x => f x ^ g x) := by
  apply R.congr (f := fun x => (List.replicate (g x) (f x)).prod)
  · fun_prop
  · simp

@[fun_prop] theorem prod_range {n : α → ℕ} {g : α → ℕ → β}
    (hn : R n) (hg : R (fun x : α × ℕ => g x.1 x.2)) :
    R (fun x => ∏ i ∈ Finset.range (n x), g x i) := by
  apply R.congr (f := fun x => ((List.range (n x)).map (g x)).prod)
  · fun_prop
  · intro; rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

@[fun_prop] theorem prod_Icc {m n : α → ℕ} {g : α → ℕ → β}
    (hm : R m) (hn : R n) (hg : R (fun x : α × ℕ => g x.1 x.2)) :
    R (fun x => ∏ i ∈ Finset.Icc (m x) (n x), g x i) := by
  simp_rw [Icc_eq_filter, Finset.prod_filter]
  fun_prop

end Product

section Sum
variable [AddCommMonoid β] [Sums β]

@[fun_prop] theorem sum_range {n : α → ℕ} {g : α → ℕ → β}
    (hn : R n) (hg : R (fun x : α × ℕ => g x.1 x.2)) :
    R (fun x => ∑ i ∈ Finset.range (n x), g x i) := by
  apply R.congr (f := fun x => ((List.range (n x)).map (g x)).sum)
  · fun_prop
  · intro; rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

@[fun_prop] theorem sum_Icc {m n : α → ℕ} {g : α → ℕ → β}
    (hm : R m) (hn : R n) (hg : R (fun x : α × ℕ => g x.1 x.2)) :
    R (fun x => ∑ i ∈ Finset.Icc (m x) (n x), g x i) := by
  simp_rw [Icc_eq_filter, Finset.sum_filter]
  fun_prop

end Sum

@[fun_prop] theorem sup_range [LinearOrder β] [OrderBot β] [Compare β]
    {n : α → ℕ} {g : α → ℕ → β}
    (hn : R n) (hg : R (fun x : α × ℕ => g x.1 x.2)) :
    R (fun x => (Finset.range (n x)).sup (g x)) := by
  have hf : F (fun s : List β => (Finset.range s.length).sup fun i => s[i]?.getD ⊥) :=
    by fun_prop
  apply (hf.r.comp (g := fun x => (List.range (n x)).map (g x)) (by fun_prop)).congr
  intro x
  simp only [List.length_map, List.length_range]
  apply Finset.sup_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

section Matrix
variable [CommRing β] [CharCoeffs β] {n i j : α → ℕ} {a : α → ℕ → ℕ → β}

@[fun_prop] theorem charN' (hn : R n) (ha : R (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : R i) : R (fun x => charN (n x) (a x) (i x)) := by
  have hf : F (fun x : ℕ × List (List β) × ℕ => charN x.1
      (fun i j => (x.2.1[i]?.getD [])[j]?.getD 0) x.2.2) := by fun_prop
  have ht : R (fun x => (n x, (List.range (n x)).map fun k =>
      (List.range (n x)).map (a x k), i x)) := by fun_prop
  apply (hf.r.comp ht).congr
  intro x
  unfold charN
  apply congrArg (fun M : Matrix (Fin (n x)) (Fin (n x)) β => M.charpoly.coeff (i x))
  ext k l
  simp

variable [Products β]

@[fun_prop] theorem det (hn : R n) (ha : R (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2)) :
    R (fun x => detN (n x) (a x)) := by
  simp_rw [detN_eq]
  fun_prop

@[fun_prop] theorem adj (hn : R n) (ha : R (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : R i) (hj : R j) : R (fun x => adjN (n x) (a x) (i x) (j x)) := by
  simp_rw [adjN_eq]
  fun_prop

@[fun_prop] theorem invN' [Inverses β] (hn : R n)
    (ha : R (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hi : R i) (hj : R j) : R (fun x => invN (n x) (a x) (i x) (j x)) := by
  simp_rw [invN_eq]
  fun_prop

end Matrix
end R

end BSDSpec.FP

/-!
# Matrix powers (unary exponents)

Bidiagonal block shift inverse, to reduce to the available matrix
operations in FP without having to analyze costs of an iteration.
-/

namespace BSDSpec.FP

variable {K : Type} [CommRing K]

def powN (n : ℕ) (a : ℕ → ℕ → K) (k i j : ℕ) : K := entryN ((matN n a)^k) i j

@[simp] theorem matN_powN (n : ℕ) (a : ℕ → ℕ → K) (k : ℕ) :
    matN n (powN n a k) = (matN n a)^k := by ext; simp [powN]

/-- Bidiagonal block matrix to invert. -/
def powerBlock (n : ℕ) (a : ℕ → ℕ → K) (i j : ℕ) : K :=
  (if i = j then 1 else 0) -
    (if i / n = j / n + 1 then a (i % n) (j % n) else 0)

theorem powN_eq (n : ℕ) (a : ℕ → ℕ → K) (k i j : ℕ) :
    powN n a k i j =
      if i < n ∧ j < n then invN ((k+1)*n) (powerBlock n a) (i + n*k) j else 0 := by
  let I := Fin (k+1)
  let E : I × Fin n ≃ Fin ((k+1)*n) := finProdFinEquiv
  let A := matN n a
  let S : Matrix (Fin ((k+1)*n)) (Fin ((k+1)*n)) K := Matrix.of fun x y =>
    if (E.symm x).1.val = (E.symm y).1.val + 1 then A (E.symm x).2 (E.symm y).2 else 0
  have hblock : matN ((k+1)*n) (powerBlock n a) = 1 - S := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.ext_iff]
    rfl
  let B : Matrix (Fin ((k+1)*n)) (Fin ((k+1)*n)) K := Matrix.of fun x y =>
    if (E.symm y).1.val ≤ (E.symm x).1.val then
      (A ^ ((E.symm x).1.val - (E.symm y).1.val)) (E.symm x).2 (E.symm y).2 else 0
  have hinv : (1 - S)⁻¹ = B := by
    apply Matrix.inv_eq_right_inv
    rw [sub_mul, one_mul]
    ext x y
    obtain ⟨⟨r,u⟩, rfl⟩ := E.surjective x
    obtain ⟨⟨s,v⟩, rfl⟩ := E.surjective y
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, ← E.sum_comp, Fintype.sum_prod_type]
    simp only [S, B, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
      Prod.mk.injEq, ite_mul, mul_ite, zero_mul, mul_zero]
    by_cases hrs : r.val ≤ s.val
    · rw [Finset.sum_eq_zero, sub_zero]
      · rcases hrs.eq_or_lt with h|h
        · have : r = s := Fin.ext h; subst s
          simp [Matrix.one_apply]
        · rw [_root_.ite_eq_right (by omega), _root_.ite_eq_right]
          rintro ⟨rfl,_⟩; omega
      · intro t _
        exact Finset.sum_eq_zero fun w _ => by split_ifs <;> first | rfl | omega
    · let t : I := ⟨r.val-1, by have := r.isLt; omega⟩
      rw [_root_.ite_eq_left (by omega), _root_.ite_eq_right (by rintro ⟨rfl,_⟩; omega), sub_eq_zero]
      rw [Finset.sum_eq_single t]
      · have hr : r.val = t.val+1 := by dsimp [t]; omega
        rw [show r.val - s.val = (t.val - s.val)+1 by omega, pow_succ', Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => by rw [_root_.ite_eq_left (by omega), _root_.ite_eq_left hr]
      · intro t' _ hne
        have : ¬ r.val = t'.val + 1 := by
          intro h; apply hne; ext; dsimp [t]; omega
        simp [this]
      · simp
  split
  · next h =>
      rw [invN, hblock, hinv]
      let u : Fin n := ⟨i,h.1⟩
      let v : Fin n := ⟨j,h.2⟩
      have hj : (E (0, v)).val = j := by change j + n * 0 = j; simp
      conv_rhs => rw [← hj]
      change entryN (A^k) u v = entryN B (E (Fin.last k,u)) (E (0,v))
      simp [B]
  · unfold powN entryN
    split_ifs <;> grind

variable {α : Type} [Code α] {n k i j : α → ℕ}

section Basic
variable [Code K] [Products K] [Sums K] [CharCoeffs K] [Inverses K]
variable {a : α → ℕ → ℕ → K}

@[fun_prop] theorem F.powN' (hn : F n)
    (ha : F (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hk : F k) (hi : F i) (hj : F j) :
    F (fun x => powN (n x) (a x) (k x) (i x) (j x)) := by
  simp_rw [powN_eq]
  unfold powerBlock
  fun_prop

@[fun_prop] theorem R.powN' (hn : R n)
    (ha : R (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hk : R k) (hi : R i) (hj : R j) :
    R (fun x => powN (n x) (a x) (k x) (i x) (j x)) := by
  simp_rw [powN_eq]
  unfold powerBlock
  fun_prop

end Basic

@[fun_prop] theorem FE.powN' {L M : Type} [Field L] [Field M] [Code L]
    [Products L] [Sums L] [CharCoeffs L] [Inverses L]
    {ι : L →+* M} {a : α → ℕ → ℕ → M}
    (hn : F n) (ha : FE ι (fun x : α × ℕ × ℕ => a x.1 x.2.1 x.2.2))
    (hk : F k) (hi : F i) (hj : F j) :
    FE ι (fun x => powN (n x) (a x) (k x) (i x) (j x)) := by
  simp_rw [powN_eq]
  unfold powerBlock
  fun_prop

end BSDSpec.FP

end OAI.NumberTheory.BirchSwinnertonDyer
