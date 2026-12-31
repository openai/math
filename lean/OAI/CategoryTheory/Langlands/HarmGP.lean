module

public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.AbelLength
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Good predicates, with harmonic length proviso

Variant of `OAI.NumberTheory.Langlands.GP`: the closure under meet and join only
applies when the **length of the meet is harmonic**. Nevertheless
arrows with good graph still form an additive category! One can apply
them to good predicates under appropriate length hypotheses.

Used e.g. to leverage `JAction` closure properties for graphs,
kernels and images in variable-width windows.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {I : Type*} {B : I → Ac} [∀ i, Abel (B i)] [∀ i, Measured (B i)]

structure HarmGP (F : ∀ i, AF C (B i)) (H : Submodule ℝ (I → ℝ)) where
  Good : ∀ {X : C}, (∀ i, Sb (F i X)) → Prop
  mass (X : C) : (fun i ↦ len _ (F i X)) ∈ H
  bot (X : C) : Good fun i ↦ (⊥ : Sb (F i X))
  top (X : C) : Good fun i ↦ (⊤ : Sb (F i X))
  prod_iff {X Y : C} (S : ∀ i, Sb (F i X)) (T : ∀ i, Sb (F i Y)) :
    Good (fun i ↦ (F i).prodSb (S i) (T i)) ↔ Good S ∧ Good T
  inf {X : C} {S T : ∀ i, Sb (F i X)} : Good S → Good T →
    (fun i ↦ (len _).sb (S i ⊓ T i)) ∈ H → Good fun i ↦ S i ⊓ T i
  sup {X : C} {S T : ∀ i, Sb (F i X)} : Good S → Good T →
    (fun i ↦ (len _).sb (S i ⊓ T i)) ∈ H → Good fun i ↦ S i ⊔ T i
  graph {X Y : C} (f : Mor X Y) : Good fun i ↦ (F i).graphSb ((F i).map f)

namespace HarmGP
section

/- Small tools on lengths of predicates. -/

variable {D : Ac} [Abel D] [Measured D]

theorem len_of_image {X Y : D}
    (f : Mor X Y) (S : Sb X) (T : Sb Y)
    (h : f.push S = T)
    (hk : ∀ x, x ∈ S → f x = 0 → x = 0) :
    (len _).sb S = (len _).sb T := by
  have hk' : S ⊓ f.ker = ⊥ := bot_unique (fun x hx ↦ hk x hx.1 hx.2)
  rw [← (len D).sb_push_add f S, h, hk', Length.sb_bot, add_zero]

variable (G : AF C D) {X Y : C}

theorem len_of_unique (S : Sb (G (bip X Y))) (T : Sb (G X))
    (h : ∀ x, (∃ y, G.pair x y ∈ S) ↔ x ∈ T)
    (hu : ∀ y, G.pair 0 y ∈ S → y = 0) :
    (len _).sb S = (len _).sb T :=
  len_of_image (G.map fst) S T
    (Sb.ext (fun x ↦ by rw [Mor.mem_push, G.exists_pair]; simp [h]))
    (by
      rw [G.forall_pair]
      simp only [AF.fst_pair]
      rintro _ y hy rfl
      rw [hu _ hy, AF.pair_zero_zero])

theorem len_graph (f : Mor (G X) (G Y)) :
    (len _).sb (G.graphSb f) = len _ (G X) := by
  rw [len_of_unique G _ ⊤ (by simp) (by simp [eq_comm]), Length.sb_top]

end
variable {F : ∀ i, AF C (B i)} {H : Submodule ℝ (I → ℝ)}
  (P : HarmGP F H) {X Y Z : C}

theorem congr {S T : ∀ i, Sb (F i X)} (hs : P.Good S) (h : ∀ i, S i = T i) :
    P.Good T := funext h ▸ hs

theorem prod {S : ∀ i, Sb (F i X)} {T : ∀ i, Sb (F i Y)}
    (hs : P.Good S) (ht : P.Good T) :
    P.Good fun i ↦ (F i).prodSb (S i) (T i) :=
  (P.prod_iff S T).mpr ⟨hs, ht⟩

private theorem mem_congr {f g : I → ℝ} (hf : f ∈ H) (h : ∀ i, f i = g i) :
    g ∈ H := funext h ▸ hf

private theorem killed {X Y : C}
    (f : ∀ i, Mor (F i X) (F i Y)) (S : ∀ i, Sb (F i X))
    (ls : (fun i ↦ (len _).sb (S i)) ∈ H)
    (l : (fun i ↦ (len _).sb ((f i).push (S i))) ∈ H) :
    (fun i ↦ (len _).sb (S i ⊓ (f i).ker)) ∈ H := by
  refine mem_congr (H.sub_mem ls l) (fun i ↦ ?_)
  rw [Pi.sub_apply, ← (len _).sb_push_add (f i) (S i), add_sub_cancel_left]

theorem push_fst {S : ∀ i, Sb (F i (bip X Y))} (hs : P.Good S)
    (ls : (fun i ↦ (len _).sb (S i)) ∈ H)
    (l : (fun i ↦ (len _).sb (((F i).map fst).push (S i))) ∈ H) :
    P.Good fun i ↦ ((F i).map fst).push (S i) := by
  have h : P.Good (fun i ↦ ((F i).map (fst (X := X) (Y := Y))).ker) :=
    P.congr (P.prod (P.bot X) (P.top Y)) (fun i ↦ by
      rw [AF.prodSb, Mor.pull_top, Mor.pull_bot, inf_top_eq])
  refine ((P.prod_iff (Y := Y) _ (fun _ ↦ ⊤)).mp ?_).1
  refine P.congr (P.sup hs h (killed _ _ ls l)) (fun i ↦ ?_)
  rw [AF.prodSb, Mor.pull_top, inf_top_eq, Mor.pull_push]

theorem push_snd {S : ∀ i, Sb (F i (bip X Y))} (hs : P.Good S)
    (ls : (fun i ↦ (len _).sb (S i)) ∈ H)
    (l : (fun i ↦ (len _).sb (((F i).map snd).push (S i))) ∈ H) :
    P.Good fun i ↦ ((F i).map snd).push (S i) := by
  have h : P.Good (fun i ↦ ((F i).map (snd (X := X) (Y := Y))).ker) :=
    P.congr (P.prod (P.top X) (P.bot Y)) (fun i ↦ by
      rw [AF.prodSb, Mor.pull_top, Mor.pull_bot, top_inf_eq])
  refine ((P.prod_iff (X := X) (fun _ ↦ ⊤) _).mp ?_).2
  refine P.congr (P.sup hs h (killed _ _ ls l)) (fun i ↦ ?_)
  rw [AF.prodSb, Mor.pull_top, top_inf_eq, Mor.pull_push]

/-- A common pattern, existential projection with unique witnesses. -/
theorem via_unique (S : ∀ i, Sb (F i (bip X Y))) {T : ∀ i, Sb (F i X)}
    (lt : (fun i ↦ (len _).sb (T i)) ∈ H)
    (hs : (fun i ↦ (len _).sb (S i)) ∈ H → P.Good S)
    (h : ∀ i x, (∃ y, (F i).pair x y ∈ S i) ↔ x ∈ T i)
    (hu : ∀ i y, (F i).pair 0 y ∈ S i → y = 0) :
    P.Good T := by
  have ls := mem_congr lt (fun i ↦ (len_of_unique _ _ _ (h i) (hu i)).symm)
  have he i : ((F i).map fst).push (S i) = T i :=
    Sb.ext (fun v ↦ by rw [Mor.mem_push, (F i).exists_pair]; simp [h])
  exact P.congr (P.push_fst (hs ls) ls (by simpa only [he] using lt)) he

def Arrow (f : ∀ i, Mor (F i X) (F i Y)) : Prop :=
  P.Good fun i ↦ (F i).graphSb (f i)

theorem map (f : Mor X Y) : P.Arrow fun i ↦ (F i).map f :=
  P.graph f

variable {f : ∀ i, Mor (F i X) (F i Y)}

theorem pull (hf : P.Arrow f) {S} (hs : P.Good S)
    (l : (fun i ↦ (len _).sb ((f i).pull (S i))) ∈ H) :
    P.Good fun i ↦ (f i).pull (S i) := by
  refine P.via_unique _ l (P.inf hf (P.prod (P.top X) hs)) ?_ ?_
  · simp
  · simp [eq_comm]

theorem push (hf : P.Arrow f) {S} (hs : P.Good S)
    (ls : (fun i ↦ (len _).sb (S i)) ∈ H)
    (l : (fun i ↦ (len _).sb ((f i).push (S i))) ∈ H) :
    P.Good fun i ↦ (f i).push (S i) := by
  let T i := (F i).graphSb (f i) ⊓ (F i).prodSb (S i) (⊤ : Sb (F i Y))
  have lt : (fun i ↦ (len _).sb (T i)) ∈ H :=
    mem_congr ls fun i ↦ (len_of_unique _ _ _ (by simp [T]) (by simp [T, eq_comm])).symm
  have he i : ((F i).map snd).push (T i) = (f i).push (S i) :=
    Sb.ext (fun v ↦ by rw [Mor.mem_push, (F i).exists_pair, Mor.mem_push]; simp [T, and_comm])
  exact P.congr (P.push_snd (P.inf hf (P.prod hs (P.top Y)) lt) lt
    (mem_congr l (fun i ↦ by rw [he]))) he

theorem ker (hf : P.Arrow f)
    (l : (fun i ↦ (len _).sb (f i).ker) ∈ H) :
    P.Good fun i ↦ (f i).ker :=
  P.congr (P.pull hf (P.bot Y) (by simpa only [Mor.pull_bot])) (fun _ ↦ Mor.pull_bot _)

theorem range (hf : P.Arrow f)
    (l : (fun i ↦ (len _).sb (f i).range) ∈ H) :
    P.Good fun i ↦ (f i).range :=
  P.congr (P.push hf (P.top X)
    (by simpa only [Length.sb_top] using P.mass X)
    (by simpa only [Mor.push_top])) (fun _ ↦ Mor.push_top _)

private theorem from_two {A B' W : C} (f : ∀ i, Mor (F i X) (F i Z))
    {S : ∀ i, Sb (F i A)} (hs : P.Good S)
    {T : ∀ i, Sb (F i B')} (ht : P.Good T)
    (a : Mor (bip (bip X Z) W) A) (b : Mor (bip (bip X Z) W) B')
    (h : ∀ i v, (∃ w, (F i).map a ((F i).pair v w) ∈ S i ∧
      (F i).map b ((F i).pair v w) ∈ T i) ↔ v ∈ (F i).graphSb (f i))
    (hu : ∀ i w, (F i).map a ((F i).pair 0 w) ∈ S i → w = 0) :
    P.Arrow f := by
  have l := mem_congr (P.mass X) fun i ↦ (len_graph _ (f i)).symm
  refine P.via_unique _ l (P.pull (P.map (lift a b)) (P.prod hs ht)) ?_ ?_
  · simpa only [Mor.mem_pull, AF.map_lift_apply, AF.mem_prodSb, AF.fst_pair, AF.snd_pair]
  · simp only [Mor.mem_pull, AF.map_lift_apply, AF.mem_prodSb, AF.fst_pair, AF.snd_pair]
    exact fun i w hw ↦ hu i w hw.1

theorem seq (hf : P.Arrow f)
    {g : ∀ i, Mor (F i Y) (F i Z)} (hg : P.Arrow g) :
    P.Arrow fun i ↦ f i ≫ₐ g i := by
  refine P.from_two _ hf hg (lift (fst ≫ₐ fst) snd) (lift snd (fst ≫ₐ snd)) ?_ ?_
  · simp [AF.map_lift_apply]
  · simp [AF.map_lift_apply, eq_comm]

theorem add (hf : P.Arrow f)
    {g : ∀ i, Mor (F i X) (F i Y)} (hg : P.Arrow g) :
    P.Arrow fun i ↦ f i + g i := by
  refine P.from_two _ hg hf (lift (fst ≫ₐ fst) snd)
    (lift (fst ≫ₐ fst) (fst ≫ₐ snd - snd)) ?_ ?_
  · simp [AF.map_lift_apply, eq_sub_iff_add_eq]
  · simp [AF.map_lift_apply, eq_comm]

theorem zero (X Y : C) : P.Arrow fun i ↦ (0 : Mor (F i X) (F i Y)) := by
  simpa only [AF.map_zero] using P.map (0 : Mor X Y)

theorem sum {κ : Type*} {f : ∀ i, κ → Mor (F i X) (F i Y)}
    {s : Finset κ} (h : ∀ k ∈ s, P.Arrow fun i ↦ f i k) :
    P.Arrow fun i ↦ ∑ k ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using P.zero X Y
  | @insert k s hk ih =>
    simpa only [Finset.sum_insert hk] using
      P.add (h _ (Finset.mem_insert_self ..)) (ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha)))

theorem id (X : C) : P.Arrow fun i ↦ aid (F i X) := by
  simpa only [AF.map_aid] using P.map (aid X)

theorem neg (hf : P.Arrow f) : P.Arrow fun i ↦ -f i := by
  simpa only [AF.map_neg, AF.map_aid, Mor.seq_neg, Mor.seq_aid]
    using P.seq hf (P.map (-aid Y))

theorem inv (e : ∀ i, IsoA (F i X) (F i Y))
    (h : P.Arrow fun i ↦ (e i).hom) : P.Arrow fun i ↦ (e i).inv := by
  let s : Mor (bip Y X) (bip X Y) := lift snd fst
  have he i :
      ((F i).map s).pull ((F i).graphSb (e i).hom) =
      (F i).graphSb (e i).inv := by
    refine Sb.ext fun v ↦ ?_
    rw [Mor.mem_pull, AF.map_lift_apply, AF.pair_mem_graphSb, AF.mem_graphSb]
    constructor <;> intro hv <;> rw [← hv] <;> simp
  exact P.congr (P.pull (P.map s) h (by simpa only [he, len_graph] using P.mass Y)) he

end HarmGP
end OAI.CategoryTheory.Langlands
