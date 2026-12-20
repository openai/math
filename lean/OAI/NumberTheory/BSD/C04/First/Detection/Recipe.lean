module
public import OAI.NumberTheory.BSD.C04.First.Criterion
public import OAI.NumberTheory.BSD.C05.Flags.Scut

/-!
# Detection from cut-level recipes

The criterion for obtaining **specified** flags in the first ambient
(`FirstCriterion`) is formulated via syntactic operations on generating flags
(dilation and joins with zero). Here we package a witness for such a recipe,
working at the level of strict cuts of the flags throughout; this is convenient
for detection via down sets.

We prove existence of specified limit flags from these recipes and give the exact
comparison between their strict cuts and the limits of the prescribed cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter

namespace OAI.NumberTheory.BSD.C04.First

variable {γ : Type*}

/-- Evaluate a finite list as a join with zero. -/
def joinFlag {X : Type*} [Flags X] (eval : γ → X) (ps : List (ℝ × γ)) : X :=
  ps.foldr (fun p z => dil p.1 (eval p.2) ⊔ z) 0

theorem joinFlag_nonneg {X : Type*} [Flags X] (eval : γ → X) (ps : List (ℝ × γ)) :
    0 ≤ joinFlag eval ps := by
  induction ps with
  | nil => exact le_rfl
  | cons _ _ ih => exact le_sup_of_le_right ih

theorem joinFlag_append {X : Type*} [Flags X] (eval : γ → X)
    (ps qs : List (ℝ × γ)) :
    joinFlag eval (ps ++ qs) = joinFlag eval ps ⊔ joinFlag eval qs := by
  induction ps with
  | nil => exact (sup_eq_right.mpr (joinFlag_nonneg eval qs)).symm
  | cons p ps ih =>
    change dil p.1 (eval p.2) ⊔ joinFlag eval (ps ++ qs) = _
    rw [ih, ← sup_assoc]
    rfl

variable {I : Type*} {L : I → Type*} [∀ i, RankLat (L i)]

/-- The cuts `D` are prescribed by a single recipe, on stages satisfying `P`.
We will use this separately for every value of the outer number. -/
def Recipe (eval : ∀ i, γ → F (L i)) (P : I → Prop) (D : ∀ i, ℝ → L i) : Prop :=
  ∃ ps : List (ℝ × γ), ∀ i, P i → ∀ t : ℝ, 0 ≤ t →
    D i t = scut (joinFlag (eval i) ps) t

variable {eval : ∀ i, γ → F (L i)}
namespace Recipe
variable {P : I → Prop} {D D' : ∀ i, ℝ → L i}

theorem congr (h : Recipe eval P D)
    (e : ∀ i, P i → ∀ t : ℝ, 0 ≤ t → D i t = D' i t) :
    Recipe eval P D' := by
  obtain ⟨ps, h⟩ := h
  exact ⟨ps, fun i hi t ht => (e i hi t ht).symm.trans (h i hi t ht)⟩

theorem mono (h : Recipe eval P D) {P' : I → Prop} (hp : ∀ i, P' i → P i) :
    Recipe eval P' D := by
  obtain ⟨ps, h⟩ := h
  exact ⟨ps, fun i hi => h i (hp i hi)⟩

theorem bot : Recipe eval P fun _ _ => ⊥ := by
  refine ⟨[], fun i _ t ht => ?_⟩
  rw [show joinFlag (eval i) [] = 0 from rfl, scut_zero, ite_eq_right ht.not_gt]

theorem of_dil (c : ℝ) (a : γ)
    (h : ∀ i, P i → ∀ t : ℝ, 0 ≤ t → D i t = scut (dil c (eval i a)) t) :
    Recipe eval P D := by
  refine ⟨[(c, a)], fun i hi t ht => ?_⟩
  change _ = scut (dil c (eval i a) ⊔ 0) _
  rw [scut_sup, scut_zero, ite_eq_right ht.not_gt, sup_bot_eq]
  exact h i hi t ht

theorem of_gen (a : γ)
    (h : ∀ i, P i → ∀ t : ℝ, 0 ≤ t → D i t = scut (eval i a) t) :
    Recipe eval P D := by
  apply of_dil 1 a
  simpa only [dil_one] using h

theorem sup (h : Recipe eval P D) (h' : Recipe eval P D') :
    Recipe eval P fun i t => D i t ⊔ D' i t := by
  obtain ⟨ps, h⟩ := h
  obtain ⟨qs, h'⟩ := h'
  exact ⟨ps ++ qs, fun i hi t ht => by
    rw [joinFlag_append, scut_sup, ← h i hi t ht, ← h' i hi t ht]⟩

theorem finset_sup {α : Type*} {s : Finset α} {d : ∀ i, ℝ → α → L i}
    (h : ∀ a ∈ s, Recipe eval P fun i t => d i t a) :
    Recipe eval P fun i t => s.sup (d i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact bot
  | @insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact (h a (Finset.mem_insert_self ..)).sup
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end Recipe

/-- Flag compared to a cut family at nonnegative levels. Typically the family
will be a pointwise limit, sandwiched between strict and non-strict cuts of
the flag. -/
structure Slices {K : Type*} [RankLat K] (y : F K) (d : ℝ → K) : Prop where
  nonneg : 0 ≤ y
  scut_le {t} (ht : 0 ≤ t) : scut y t ≤ d t
  le_cut {t} (ht : 0 ≤ t) : d t ≤ cut y t

namespace Slices
variable {K : Type*} [RankLat K]

theorem le_scut {y : F K} {d} (h : Slices y d) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    d t ≤ scut y s :=
  (h.le_cut (hs.trans hst.le)).trans (cut_le_scut y hst)

theorem of_scut {y : F K} {d} (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 ≤ t → scut y t = d t) : Slices y d :=
  ⟨hy, fun ht => (h _ ht).le, fun ht => (h _ ht).ge.trans (scut_le_cut ..)⟩

/-- Strictly positive levels suffice on both sides; arbitrarily small
shifts suffice. -/
theorem le_of_lt {x y : F K} {d e} (hx : Slices x d) (hy : Slices y e)
    (h : ∀ s t : ℝ, 0 < s → s < t → d t ≤ e s) : x ≤ y := by
  apply le_iff_scut.mpr
  intro t
  by_cases ht : t < 0
  · apply le_trans _ (scut_mono hy.nonneg t)
    rw [scut_zero, ite_eq_left ht]
    exact le_top
  replace ht : 0 ≤ t := not_lt.mp ht
  rw [scut_eq_iSup]
  refine iSup₂_le fun t' ht' => ?_
  obtain ⟨s, hs, hs'⟩ := exists_between ht'
  exact (hx.scut_le (ht.trans ht'.le)).trans
    ((h s t' (ht.trans_lt hs) hs').trans (hy.le_scut ht hs))

theorem push {M : Type*} [RankLat M] {f : K → M} {c : ℝ}
    {y : F K} {d} (h : Slices y d) (p : Push c f) :
    Slices (pushF f y) fun t => f (d t) where
  nonneg := p.pushF_zero.ge.trans (p.pushF_mono h.nonneg)
  scut_le ht := (p.scut_pushF ..).le.trans (p.mono (h.scut_le ht))
  le_cut ht := (p.mono (h.le_cut ht)).trans (p.cut_pushF ..).ge

theorem scut_le_of_slices {y : F K} {d} (h : Slices y d) {t : ℝ} (ht : 0 ≤ t)
    {z : K} (hz : ∀ s : ℝ, t < s → d s ≤ z) :
    scut y t ≤ z := by
  rw [scut_eq_iSup]
  exact iSup₂_le fun s hs => (h.scut_le (ht.trans hs.le)).trans (hz s hs)

end Slices

variable {K : Type*} [RankLat K]
variable {u : Ultrafilter I} {k : I → ℝ} {n : I → ℕ} {r : RLim u k L K} {S : F K → Prop}

/-- Detection from recipes. Obtain a specified limit flag `y` whose strict
and non-strict cuts sandwich pointwise limits of the prescribed cut sequences.
Needs eventual gate valid, and a common upper bound. No bound on recipe length. -/
theorem detection (crit : FirstCriterion r n eval S)
    {P : ℕ → I → Prop} {D : ℕ → ∀ i, ℝ → L i}
    (h : ∀ j, Recipe eval (P j) (D j))
    (hp : ∀ᶠ i in (u : Filter I), P (n i) i)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ᶠ i in (u : Filter I), D (n i) i A = ⊥) :
    ∃ y, S y ∧ Slices y (fun t => r.lim (fun i => D (n i) i t)) := by
  unfold Recipe at h
  choose ps h using h
  let x (i : I) := joinFlag (eval i) (ps (n i))
  have x0 i : 0 ≤ x i := joinFlag_nonneg ..
  have cap : ∀ᶠ i in (u : Filter I), InCap 0 A (x i) := by
    filter_upwards [hp, hb] with i hi hb
    refine ⟨by rw [anchor_zero]; exact x0 i, le_iff_scut.mpr fun t => ?_⟩
    rw [scut_anchor]
    split
    · exact le_top
    · next ht =>
      exact (antitone_scut (x i) (not_lt.mp ht)).trans_eq
        (((h _ i hi A hA).symm).trans hb)
  obtain ⟨y, hy, hy'⟩ := crit ps x (.of_forall fun _ => rfl) ⟨A, cap⟩
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · refine le_iff_cut.mpr fun t => le_cut_of_forall_lt fun s hs => ?_
    refine le_trans ?_ (hy' s t hs).2
    rw [cut_zero]
    split
    · next ht =>
      apply le_trans r.lim_top.ge
      exact r.monotone fun i => by
        simpa only [cut_zero, ite_eq_left ht] using cut_mono (x0 i) t
    · exact bot_le
  · intro t ht
    refine iSup₂_le fun s hs => ?_
    obtain ⟨a, ha, ha'⟩ := exists_between hs
    exact (hy' a s ha').1.trans (r.lim_mono <| hp.mono fun i hi =>
      (cut_le_scut (x i) ha).trans (h _ i hi t ht).ge)
  · intro t ht
    refine le_cut_of_forall_lt (x := y) fun s hs => le_trans ?_ (hy' s t hs).2
    exact r.lim_mono <| hp.mono fun i hi =>
      (h _ i hi t ht).le.trans (scut_le_cut ..)

end OAI.NumberTheory.BSD.C04.First
