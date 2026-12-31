module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI

/-!
# Potential method for common diagonal limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Section Topology Filter
open scoped ENNReal

def diag (t : ℝ) : Width := fun _ => t
def Coherent {β : Type} [TopologicalSpace β] (L : Width → β) :=
  ∃ x, ∀ u, Tendsto (fun t => L (diag t + u)) atTop (𝓝 x)
def jump (L : Width → ℝ) (i : Bool) (a b c : ℝ) :=
  L (wp i b c) - L (wp i a c)

private theorem wave (f : Width → ℝ) (C : ℝ)
    (jump : ∀ i a b c, a ≤ b → c ≤ a+C → f (wp i b c) ≤ f (wp i a c))
    (hC : 0 < C)
    {s t} (hst : s ≤ t) :
    f (diag t) ≤ f (diag s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-s)/C)
  rw [div_lt_iff₀ hC] at hn
  induction n generalizing t with
  | zero => simp at hn; exact (not_lt.mpr hst hn).elim
  | succ n ih =>
    let b := max s (t-C)
    have hi : f (diag b) ≤ f (diag s) := by
      rcases max_choice s (t-C) with e|e
      · rw [show b = s from e]
      apply ih (le_max_left ..)
      rw [e]
      push_cast at hn
      linarith only [hn]
    have bt := (show b ≤ t from max_le hst (by linarith only [hC]))
    have a := jump false b t b bt (by linarith only [hC])
    have d := jump true b t t bt (sub_le_iff_le_add.mp (le_max_right ..))
    have e (i) (x) : wp i x x = diag x := by ext j; cases i <;> cases j <;> rfl
    rw [e] at a d
    rw [← wp_flip] at d
    exact d.trans (a.trans hi)


theorem valley {f : Width → ℝ} (pos : ∀ w, 0 ≤ f w)
    (h : ∀ C : ℝ, 0 < C → ∃ p : Width → ℝ, (∃ c, ∀ w, p w ≤ c) ∧ Coherent p ∧
      ∀ i a b c, a ≤ b → c ≤ a+C → jump f i a b c ≤ jump p i a b c) :
    Coherent f := by
  have k (u : Width) : ∃ l, Tendsto (fun t => f (diag t)) atTop (𝓝 l) ∧
      Tendsto (fun t => f (diag t + u)) atTop (𝓝 l) := by
    obtain ⟨i,a,b,rfl,ab⟩ : ∃ i a b, u = wp i a b ∧ a ≤ b := by
      rcases le_total (u false) (u true) with h|h
      · exact ⟨false,_,_,by ext j; cases j <;> rfl,h⟩
      · exact ⟨true,_,_,by ext j; cases j <;> rfl,h⟩
    let C := b-a+1
    have hC : 0 < C := by unfold C; linarith only [ab]
    obtain ⟨p,⟨d,bd⟩,⟨c,lim⟩,j⟩ := h C hC
    let g := f - p
    have move i a b c (ab : a ≤ b) (cb : c ≤ a+C) : g (wp i b c) ≤ g (wp i a c) :=
      by have v := j i a b c ab cb; unfold jump at v; simp only [g, Pi.sub_apply]; linarith only [v]
    have v := tendsto_atTop_ciInf (f := fun t => g (diag t))
      (fun _ _ => wave g C move hC)
      ⟨0-d,Set.forall_mem_range.mpr fun t => sub_le_sub (pos _) (bd _)⟩
    have lo := v.comp (tendsto_atTop_add_const_right _ b tendsto_id)
    have hi := v.comp (tendsto_atTop_add_const_right _ a tendsto_id)
    refine ⟨_, (v.add (lim 0)).congr (by simp [g]), ?_⟩
    have e (t) : diag t + wp i a b = wp i (t+a) (t+b) := by
      ext j; cases i <;> cases j <;> rfl
    have eq i x : wp i x x = diag x := by ext j; cases i <;> cases j <;> rfl
    have mid := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (f := fun t => g (diag t + wp i a b)) lo hi
      (fun t => by
        dsimp only [Function.comp_def,id_eq]
        rw [e,← eq i]
        exact move _ _ _ _ (by gcongr) (by dsimp [C]; linarith only))
      (fun t => by
        dsimp only [Function.comp_def,id_eq]
        rw [e,← wp_flip,← eq (!i)]
        exact move _ _ _ _ (by gcongr) (by linarith only [hC]))
    exact (mid.add (lim (wp i a b))).congr (by simp [g])
  obtain ⟨l,m,_⟩ := k 0
  refine ⟨l,fun u => ?_⟩
  obtain ⟨r,n,v⟩ := k u
  rwa [tendsto_nhds_unique m n]

def diff (H : Width → ℝ) (i : Bool) (A : ℝ) (w : Width) :=
  H w - H (w - wp i A 0)

/-- Bounded budget for joint deficit and clipped joint differences. -/
structure Hooks (H J : Width → ℝ) : Prop where
  mono : Monotone (J-H)
  bounds : ∃ c, ∀ w, 0 ≤ (J-H) w ∧ (J-H) w ≤ c
  clip (i : Bool) (A C : ℝ) (p : 0 ≤ A) (q : 0 < C) :
    ∃ v : Width → ℝ, Monotone v ∧ (∃ d, ∀ w, v w ≤ d) ∧
      ∀ a b c, a ≤ b → c ≤ a+C → jump (diff J i A) i a b c ≤ jump v i a b c

lemma diag_top (u) : Tendsto (fun t => diag t + u) atTop atTop := by
  refine tendsto_atTop.mpr fun w => ?_
  obtain ⟨d,bd⟩ := (Set.finite_range (w-u)).bddAbove
  filter_upwards [eventually_ge_atTop d] with t ht i
  exact sub_le_iff_le_add.mp ((bd (Set.mem_range_self i)).trans ht)

theorem Hooks.coherent {H J : Width → ℝ} (h : Hooks H J)
    (f : Width → ℝ) (pos : ∀ w, 0 ≤ f w) (A : Width) (p : 0 ≤ A)
    (step : ∀ i a b c, a ≤ b → jump f i a b c ≤ jump (diff H i (A i)) i a b c) :
    Coherent f := by
  apply valley pos
  intro C hC
  let D := J-H
  obtain ⟨d,bd⟩ := h.bounds
  choose v m ub step' using fun i => h.clip i _ C (p i) hC
  let g i w := v i w + D (w - wp i (A i) 0)
  have gm i : Monotone (g i) := fun _ _ z =>
    add_le_add (m i z) (h.mono (fun i => sub_le_sub_right (z i) _))
  let G := g false + g true
  obtain ⟨c,bG⟩ : ∃ c, ∀ w, G w ≤ c := by
    choose r hr using ub
    have k i w : g i w ≤ r i + d := add_le_add (hr i w) (bd _).2
    exact ⟨_,fun w => add_le_add (k false w) (k true w)⟩
  refine ⟨G-D,⟨_,fun w => sub_le_sub (bG w) (bd w).1⟩,?_,?_⟩
  · have one := tendsto_atTop_ciSup h.mono ⟨d,Set.forall_mem_range.mpr fun w => (bd w).2⟩
    have two := tendsto_atTop_ciSup (f := G)
      ((gm false).add (gm true)) ⟨c,Set.forall_mem_range.mpr bG⟩
    exact ⟨_,fun u => (two.sub one).comp (diag_top u)⟩
  intro i a b c ab ca
  apply (step i a b c ab).trans
  rw [show G = g i + g (!i) by cases i; exact rfl; exact add_comm ..]
  have oth := gm (!i) (show wp i a c ≤ wp i b c from by intro j; cases i <;> cases j <;> first | exact ab | exact le_rfl)
  have k := step' i a b c ab ca
  simp only [g,D,jump,diff,Pi.add_apply,Pi.sub_apply] at k oth ⊢
  linarith only [k,oth]

end OAI.NumberTheory.Langlands.BlochKato.Sheets
