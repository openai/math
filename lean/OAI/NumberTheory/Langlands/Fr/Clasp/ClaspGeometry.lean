module

public import OAI.NumberTheory.Langlands.Fr.Clasp
public import OAI.NumberTheory.Langlands.Fr.RibbonMelt
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Concatenating a hot and a cold ribbon. Elementary geometry:
admissibility; and a path at the join given by zero offset.
Also helpers for representatives that differ off-slit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Fr.Clasp

open Matrix Digit LatticeModifications.Period MeasureTheory
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type}
variable {r : ℝ → Clasp p ι α} {c : α → Cell p ι}
variable {g b : GL ι ℚ_[p]} {T B h k : ℝ}
variable {d d' : α → ι → ℝ}

local notation "rs" => (fun u => Clasp.joined (r u))
local notation "ctr" => (fun u => Clasp.mid (r u))
local notation "P" => physical p (Rel g b)
local notation "sh" => shell r c g b

/-- Label the steps all hot, or all cold. -/
def mark (s : Bool) (a : Ribbon p ι α) : Ribbon p ι (Bool × α) :=
  ⟨a.first, a.last, a.steps.map (s, ·)⟩

lemma mark_fit (s : Bool) {a : Ribbon p ι α} (h : a.Fit c) :
    (mark s a).Fit (cells c) := by
  suffices ∀ l U L, Ribbon.Joins c l U L →
      Ribbon.Joins (cells c) (l.map (s, ·)) U L from this _ _ _ h
  intro l
  induction l with
  | nil => simp [Ribbon.Joins]
  | cons _ _ ih =>
    simp only [List.map_cons, Ribbon.Joins]
    rintro U L ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ih _ _ h3⟩

lemma Fit.joined {a : Clasp p ι α} (h : a.Fit c) :
    a.joined.Fit (cells c) :=
  (mark_fit true h.head).append (mark_fit false h.tail) rfl

namespace Based

variable (hr : Based r c g b T B h k)
include hr

lemma ribbon : Ribbon.Based rs (cells c) g b T :=
  ⟨hr.step.map _, fun _ hu => (hr.fit _ hu).joined, hr.le, hr.lower, hr.upper⟩

lemma center : Bounds g b ctr T :=
  ⟨hr.step.map _, hr.le, hr.lower.trans
    (fun _ hu => subAt_of_deck_le (hr.fit _ hu).tail.last_le_first _), fun _ hu =>
    (subAt_of_deck_le (hr.fit _ hu).head.last_le_first _).trans (hr.upper _ hu)⟩

lemma half_le : h ≤ B := le_trans (le_add_of_nonneg_right hr.nonneg) hr.small
lemma nonnegB : 0 ≤ B := hr.nonneg.trans hr.half_le
lemma nonnegT : 0 ≤ T := hr.nonnegB.trans hr.range

lemma weights (hd : Spaced r c h d) {t : ℝ} (ht : B ≤ t) :
    Ribbon.Weights rs (cells c) t (temp d t) := by
  refine ⟨hr.nonnegB.trans ht, ?_, fun u hu => ?_⟩
  · intro a i
    unfold temp
    fun_prop
  obtain ⟨hot, cold, deco, deci⟩ := hd u hu
  have hp := (Real.exp_pos u).le
  have he : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu.2
  have h2 := hr.small.trans ht
  have h1 := hr.half_le.trans ht
  have hot' : ∀ a ∈ (r u).hot, ∀ i ∈ (c a).pick,
      temp d t u (true,a) i ∈ Set.Icc h t := by
    intro a ha i hi
    change t + Real.exp u * d a i ∈ _
    obtain ⟨h3,h4⟩ := hot a ha i hi
    exact ⟨by linarith [mul_le_mul_of_nonpos_right he h4], add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hp h4)⟩
  have cold' : ∀ a ∈ (r u).cold, ∀ i ∈ (c a).pick,
      temp d t u (false,a) i ∈ Set.Icc (0:ℝ) h := by
    intro a ha i hi
    obtain ⟨h3,h4⟩ := cold a ha i hi
    simp only [temp, Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ⟨by positivity, (mul_le_of_le_one_left h3 he).trans h4⟩
  refine Ribbon.Ordered.append (r:=mark true (r u).head)
    (s:=mark false (r u).tail) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_
  · intro a ha0 i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha0
    exact Set.Icc_subset_Icc_left hr.nonneg (hot' a ha i hi)
  · exact List.pairwise_map.mpr (deco.imp fun h i hi j hj =>
      add_le_add_right (mul_le_mul_of_nonneg_left (h i hi j hj) hp) _)
  · intro a ha0 i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha0
    exact Set.Icc_subset_Icc_right h1 (cold' a ha i hi)
  · exact List.pairwise_map.mpr (deci.imp fun h i hi j hj =>
      add_le_add_right (mul_le_mul_of_nonneg_left (h i hi j hj) hp) _)
  · intro a ha0 b hb0 i hi j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ha0
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hb0
    exact le_trans (cold' _ hb _ hj).2 (hot' _ ha _ hi).1

lemma zero : Spaced r c h 0 := by
  intro u _
  exact ⟨fun _ _ _ _ => ⟨neg_nonpos.mpr hr.nonneg, le_rfl⟩,
    fun _ _ _ _ => ⟨le_rfl, hr.nonneg⟩,
    List.pairwise_of_forall fun _ _ _ _ _ _ => le_rfl,
    List.pairwise_of_forall fun _ _ _ _ _ _ => le_rfl⟩

end Based

lemma eqOn (d : α → ι → ℝ) (t : ℝ) :
    Set.EqOn (sh d t) (Ribbon.shell rs (cells c) g b t (temp d t)) (slit p) :=
  fun _ hu => ite_eq_left hu

lemma Based.path (hr : Based r c g b T B h k) (t : ℝ) :
    Set.EqOn (sh 0 t) (path g b ctr t) (slit p) := by
  refine (eqOn 0 t).trans ?_
  intro u hu
  let f : Bool × α → ι → ℝ := fun a i => temp 0 t u a i * Real.exp (-u)
  let x := mark true (r u).head
  let y := mark false (r u).tail
  let z := t * Real.exp (-u)
  suffices (x.append y).melt (cells c) f ⊔ deep p ι z = deck y.first ⊔ deep p ι z from
    congrArg (shape g b) this
  rw [Ribbon.melt_prepend_deep, (mark_fit false (hr.fit u hu).tail).zero_melt]
  all_goals
    intro a ha i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
    simp [z, f, temp]

variable {x y z z' : DShell p (Rel g b)}

lemma gap_congr (h : Set.EqOn x y (slit p)) (h' : Set.EqOn z z' (slit p)) :
    (P).gap x z = (P).gap y z' :=
  setIntegral_congr_fun measurableSet_Ioc fun u hu => by rw [h hu, h' hu]

lemma cost_congr (h : Set.EqOn x y (slit p)) :
    (P).cost x = (P).cost y :=
  congrArg₂ (· - ·) (gap_congr (fun _ _ => rfl) h) (gap_congr h (fun _ _ => rfl))

lemma dSq_congr (h : Set.EqOn x y (slit p)) (h' : Set.EqOn z z' (slit p)) :
    (P).dSq x z = (P).dSq y z' := by
  have d {a v} (e : Set.EqOn a v (slit p)) (t : ℝ) :
      Set.EqOn ((P).delta t a) ((P).delta t v) (slit p) :=
    fun u hu => congrArg (Digit.shift (t * Real.exp (-u))) (e hu)
  simp only [Geometry.dSq, gap_congr (d h _) h', gap_congr (d h' _) h]

lemma window (h : Set.EqOn x y (slit p)) (hy : (P).Window 0 T y) :
    (P).Window 0 T x := by
  refine ⟨?_, (gap_congr h (fun _ _ => rfl)).trans hy.lo, (gap_congr (fun _ _ => rfl) h).trans hy.hi⟩
  obtain ⟨⟨a,b,hb⟩,V,hV,hW,he⟩ := hy.valid
  refine ⟨⟨a,b, fun _ hu => ?_⟩, V,hV,hW,?_⟩
  · rw [h hu]
    exact hb hu
  filter_upwards [he, ae_restrict_mem measurableSet_Ioc] with u he hu
  rwa [h hu]

end OAI.NumberTheory.Langlands.Fr.Clasp
