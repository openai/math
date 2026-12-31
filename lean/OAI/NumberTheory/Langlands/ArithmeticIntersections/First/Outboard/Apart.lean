module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.LegPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.Scout
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Windows: exact joins on fitting orbit-disjoint families

Like `Scout` for color splitting, but for general profiles as long as their
rolled supports are on distinct residue sheets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open ArithmeticGeometry.Langlands

open OrdFrame Mixed Price
open scoped Ac

set_option autoImplicit false

variable {F : GField} {o : OrdFrame}

section
open Digit Filter
variable [BoxBranchAPI] {p : Nat.Primes} {v : FinPlace F} {σ : F →+* Cp p}
  {f g : Profile F.G}

private lemma coprime (hp : PlaceNorm v σ) (h : Away v f g) (u : ℝ) (n : ℕ) :
    IsCoprime (glyph σ u n f) (glyph σ u n g) := by
  unfold glyph word Finsupp.prod
  refine IsCoprime.prod_left ?_
  rintro ⟨i, a⟩ ha
  refine IsCoprime.prod_right ?_
  rintro ⟨j, b⟩ hb
  have h₁ := Finsupp.mem_support_iff.mp (rollN_support _ _ _ _ ha)
  have h₂ := Finsupp.mem_support_iff.mp (rollN_support _ _ _ _ hb)
  rw [Profile.roll_apply] at h₁ h₂
  have hm : ¬Matched v (j-i) a b := by
    intro hm
    refine h.not_orbit h₁ h₂ ⟨j-i, ?_, hm⟩
    have e : logPrime v.p = logP p := by unfold logPrime; rw [hp.prime]
    simp [e]
    ring
  have e : BoxMatch _ (seed σ (i, a)) (seed σ (j, b)) 0 :=
    (BoxBranchAPI.branch _ _).match_diff ((sheet_iff hp ..).not.mpr hm)
  apply IsCoprime.pow
  apply mem_boxPair.mp
  rw [e.eq, boxSlice_of_nonpos _ _ le_rfl]
  trivial

private lemma silent (hp : PlaceNorm v σ) (h : Away v f g) (H : ℝ) :
    printLimit σ o f g H = 0 := by
  have hi (i : ℕ) (u : ℝ) : slotIdeal σ f 0 H i u ⊔ slotIdeal σ g 0 H i u = ⊤ := by
    rw [slotIdeal_eq, slotIdeal_eq]
    exact (Ideal.eq_top_iff_one _).mpr ((boxPair_le _).mpr
      ⟨Submodule.mem_sup_left (boxPair_left _ _), Submodule.mem_sup_right (boxPair_left _ _)⟩
      (mem_boxPair.mpr (coprime hp h u _)))
  have z : printRun σ f g H = (fun _ => 0) := by
    funext i
    simp [printRun, hi, boxReal, boxLen_subsingleton]
  have : Tendsto (printRun σ f g H) o.U.f (nhds 0) := z.symm ▸ tendsto_const_nhds
  exact this.limUnder_eq

end

variable {I : Type}

lemma step_hull (s : Finset I) {f : I → Profile F.G} (hf : ∀ i, (f i).Step) :
    (s.sup f).Step := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Profile.Step.zero
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hf i).sup ih

lemma mass_hull (s : Finset I) {f : I → Profile F.G}
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) :
    (s.sup f).mass = ∑ i ∈ s, (f i).mass := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Profile.mass_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, ← ih, ← Profile.mass_sup_add_mass_inf]
    have he : f i ⊓ s.sup f = 0 :=
      (Finset.disjoint_sup_right.mpr (fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm)).eq_bot
    rw [he, Profile.mass_zero, add_zero]

lemma disjoint_of_away {v : FinPlace F} {f : I → Profile F.G}
    (hd : Pairwise fun i j => Away v (f i) (f j)) :
    Pairwise fun i j => Disjoint (f i) (f j) :=
  fun _ _ h => disjoint_iff.mpr (hd h).inf_zero

lemma away_hull {s : Finset I} {v : FinPlace F} {g : Profile F.G}
    {f : I → Profile F.G} (hd : ∀ i ∈ s, Away v g (f i)) :
    Away v g (s.sup f) := by
  intro x y h
  classical
  induction s using Finset.induction_on with
  | empty => exact mul_zero _
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Profile.sup_apply]
    rcases max_choice (f i y) (s.sup f y) with e|e
    · rw [e]
      exact hd i (Finset.mem_insert_self ..) x y h
    · rw [e]
      exact ih fun j hj => hd j (Finset.mem_insert_of_mem hj)

namespace Yoke
variable {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
  {W U : o.Width}
local notation "K" => T.K n

lemma zero_cut (W : o.Width) : y.M.slot K y.m W 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot, y.full.slot_rank Profile.Step.zero, Profile.mass_zero,
    min_eq_right W.nonneg, mul_zero]

lemma hull_cut (W : o.Width) (s : Finset I) {f : I → Profile (T.K n).G}
    (hf : ∀ i, (f i).Step) :
    s.sup (fun i => y.M.slot K y.m W (f i)) = y.M.slot K y.m W (s.sup f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (y.zero_cut W).symm
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih, y.full.slot_sup (hf i) (step_hull s hf)]

variable [BoxBranchAPI] (v : FinPlace (T.K n)) {a b : ℝ}

lemma apart {f g : Profile (T.K n).G} (hf : f.Step) (hg : g.Step)
    (hd : Away v f g) (hw : (f ⊔ g).mass ≤ W.w) (hab : a ≤ b) :
    y.M.sp n v (y.M.slot K y.m W f) a b ⊓
      y.M.sp n v (y.M.slot K y.m W g) a b = ⊥ := by
  let d : AbovePrime K v.p := ⟨v, rfl⟩
  have hp : PlaceNorm v (through T le_rfl d) := by
    simpa [GField.incl, FinPlace.restrict_id, d] using through_norm le_rfl d
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [rk_bot]
  exact ((y.full.tests le_rfl d).meet hf hg hw hab).trans_le
    (by rw [silent hp hd, mul_zero])

lemma hull_sp (s : Finset I) {f : I → Profile (T.K n).G} (hf : ∀ i, (f i).Step)
    (hd : Pairwise fun i j => Away v (f i) (f j))
    (hw : (s.sup f).mass ≤ W.w) (hab : a ≤ b) :
    s.sup (fun i => y.M.sp n v (y.M.slot K y.m W (f i)) a b) =
      y.M.sp n v (y.M.slot K y.m W (s.sup f)) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (∅ : Finset I).sup f = 0 from rfl, y.zero_cut]
    exact ((y.M.ar n).sp_bot ..).symm
  | @insert i s hi ih =>
    rw [Finset.sup_insert] at hw
    rw [Finset.sup_insert, Finset.sup_insert,
      ih ((Profile.mass_le_mass le_sup_right).trans hw),
      y.full.slot_sup (hf i) (step_hull s hf)]
    refine AR.sp_sup_of_disjoint (R := y.M.ar n) (v := v)
      (U := y.M.slot K y.m W (f i)) (V := y.M.slot K y.m W (s.sup f))
      (a := a) (b := b) ?_
    exact (y.apart v (hf i) (step_hull s hf)
      (away_hull (fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm)) hw hab)

lemma span [Fintype I] {f : I → Piece K}
    (hd : Pairwise fun i j => Away v (f i).f (f j).f)
    (hw : (Finset.univ.sup fun i => (f i).f).mass ≤ W.w) (hab : a ≤ b) :
    (Finset.univ.sup fun i => y.image (f i) W v a b) =
      y.M.sp n v (y.M.slot K y.m W (Finset.univ.sup fun i => (f i).f)) a b := by
  rw [← y.hull_sp v _ (fun i => (f i).step) hd hw hab]
  refine Finset.sup_congr rfl (fun i hi => (y.strip v ?_ hab).symm)
  exact (Profile.mass_le_mass (Finset.le_sup (f := fun i => (f i).f) hi)).trans hw

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
