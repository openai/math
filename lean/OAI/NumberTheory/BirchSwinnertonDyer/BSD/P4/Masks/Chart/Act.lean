module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Slotwise masks

Advancing a slot by the allowance. Such actions will come for free once
the global splitting problem is solved. We need only their naturality,
additivity and output vanishing. They annihilate every kernel they
should (use Laurent duration and detection). No archimedean estimates
or concrete orthonormal bases enter the rank calculations here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Masks.Chart
open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P3.Jets

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {P : ProCompletion C} {R : Run P} {I J : Type}
variable (T : Chart R I)

/-- Slotwise actions at fee c. -/
structure Action (c : ℝ) where
  nonneg : 0 ≤ c
  detects : T.Detects
  act (S : Set I) (h d : ℝ) : R.slot h d ⟶ R.slot (h+c) d
  natural (S) {h d h' d'} (hh : h ≤ h') (hl : h-d ≤ h'-d') :
    R.move hh hl ≫ act S h' d' =
      act S h d ≫ R.move (by gcongr) (by linarith)
  add (h d) {S V} (disj : Disjoint S V) : act S h d + act V h d = act (S ∪ V) h d
  univ (h d) : act Set.univ h d =
    R.move (le_add_of_nonneg_right nonneg) (by linarith [nonneg])
  range (S h d) : imageSubobject (act S h d) ≤ R.image d (T.K (h+c) Sᶜ)

namespace Action

variable {T} {c : ℝ} (a : T.Action c)

lemma compl (S h d) :
    a.act S h d + a.act Sᶜ h d =
      R.move (le_add_of_nonneg_right a.nonneg) (by linarith [a.nonneg]) := by
  rw [a.add h d disjoint_compl_right, Set.union_compl_self, a.univ]

lemma empty (h d) : a.act ∅ h d = 0 := by
  simpa using a.add h d (S := ∅) (V := ∅) (by simp)

/-- As a Laurent action. -/
def laur (S : Set I) (h : ℝ) : R.L h ⟶ R.L (h+c) :=
  R.lift (fun d => R.π h d ≫ P.i.map (a.act S h d)) (by
    intro d d' hd
    rw [Category.assoc, ← Functor.map_comp, Run.short,
      ← a.natural S le_rfl (sub_le_sub_left hd h), Functor.map_comp,
      ← Category.assoc, R.π_move])

lemma laur_π (S h d) :
    a.laur S h ≫ R.π (h+c) d = R.π h d ≫ P.i.map (a.act S h d) := by
  rw [laur, R.lift_π]

lemma image_laur (S h d) (X : Subobject (R.L h)) :
    R.image d (X.push (a.laur S h)) = (R.image d X).push (a.act S h d) :=
  R.image_push _ _ (a.laur_π S h d).symm X

lemma laur_range (S h) (X : Subobject (R.L h)) :
    X.push (a.laur S h) ≤ T.K (h+c) Sᶜ := by
  rw [R.le_iff_image]
  intro d
  rw [a.image_laur]
  exact (Subobject.push_le_image ..).trans (a.range S h d)

lemma laur_compl (S h) :
    a.laur S h + a.laur Sᶜ h = R.incl (le_add_of_nonneg_right a.nonneg) := by
  apply R.hom_ext
  intro d
  rw [Preadditive.add_comp, a.laur_π, a.laur_π,
    ← Preadditive.comp_add, ← Functor.map_add, a.compl, ← R.incl_π]

open Subobject

lemma solves (S h) :
    T.tower.Solves S (R.incl (le_add_of_nonneg_right a.nonneg)) (a.laur S h) := by
  constructor
  · rw [Shuttle.In, ← a.laur_compl S h, add_sub_cancel_left, ← push_top]
    simpa only [compl_compl] using! a.laur_range Sᶜ h ⊤
  · rw [Shuttle.In, ← push_top]
    exact a.laur_range ..

lemma kills (S h d) :
    R.image d (T.K h S) ≤ kernelSubobject (a.act S h d) := by
  have : (T.K h S).push (a.laur S h) = ⊥ := by
    suffices (T.K h S).arrow ≫ a.laur S h = 0 from image_eq_bot_iff.mpr this
    refine ((a.solves S h).pre _).unique (detects_tower a.detects) ⟨?_,.zero⟩
    rw [sub_zero]
    exact (Shuttle.In.arrow (T.K h S)).post _ (push_le_iff_le_pull.mpr (T.pull_K _ S).ge)
  rw [← pull_bot, ← push_le_iff_le_pull, ← a.image_laur, this, R.image_bot]

/-- Exact many-jet killing on a single slot. -/
lemma kills_each [Finite I] {h d} {X : Subobject (R.slot h d)} (S : Set I)
    (hX : ∀ i ∈ S, X ≤ R.image d ((T.jet i).van h (T.dep i))) :
    X ≤ kernelSubobject (a.act S h d) := by
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => simp [a.empty]
  | @insert i S hi _ ih =>
    have hk : X ≤ kernelSubobject (a.act {i} h d) := by
      apply le_trans _ (a.kills ..)
      simpa using hX i (Set.mem_insert ..)
    have hs := ih (fun j hj => hX j (Set.mem_insert_of_mem i hj))
    rw [le_kernel_iff, ← Set.singleton_union, ← a.add h d (by simpa using hi),
      Preadditive.comp_add, le_kernel_iff.mp hk, le_kernel_iff.mp hs, add_zero]

lemma shorter (S : Set I) {h d} {X : Subobject (R.slot h (d+c))}
    (hX : X ≤ kernelSubobject (a.act S h (d+c))) :
    X.push (R.short h (le_add_of_nonneg_right a.nonneg)) ≤ R.image d (T.K h S) := by
  have hh : h ≤ h+c := le_add_of_nonneg_right a.nonneg
  have hl : h-d = h+c-(d+c) := by ring
  rw [← T.pull_K hh S, R.image_pull_incl hh hl, ← push_le_iff_le_pull,
    ← push_comp, Run.short, R.move_move, ← a.compl S]
  rw [← pull_bot, ← push_le_iff_le_pull] at hX
  refine (push_add_le ..).trans (sup_le (hX.trans bot_le) ((push_le_image ..).trans ?_))
  simpa using a.range Sᶜ h (d+c)

lemma sum_act (s : Finset I) (h d) :
    ∑ i ∈ s, a.act {i} h d = a.act ↑s h d := by
  classical
  induction s using Finset.induction with
  | empty => simp [a.empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, a.add h d (by simpa using hi),
      Set.singleton_union, Finset.coe_insert]

lemma modJet_image_le (j : R.Jet) (h) {s D x d}
    (hs : 0 < s) (hD : 0 < D) (le : x/s + d/D ≤ 1) :
    R.image d (j.modJet h s D) ≤ R.image d (j.van h x) := by
  have := R.image_mono d (j.mod_le h hs hD le)
  rwa [R.image_sup, R.image_tail, sup_bot_eq] at this

lemma kills_modif [Finite I] (pos : T.Pos) (h S) {f D d}
    (hf : 0 < f) (hD : 0 < D) (le : 1/f + d/D ≤ 1) :
    R.image d (T.modif h S f D) ≤ kernelSubobject (a.act S h d) := by
  apply a.kills_each
  intro i hi
  refine (R.image_mono _ (iInf₂_le i hi)).trans
    (modJet_image_le _ _ (mul_pos (pos i) hf) hD ?_)
  rwa [← div_div, div_self (pos i).ne']

/-- If the slot kernels of one selection lie in the slot kernels
killed by another, the product vanishes (collision test). -/
lemma collision [Finite I] {T' : Chart R J} {c'} (b : T'.Action c')
    (S : Set I) (V : Set J) (h d)
    (hit : ∀ i ∈ S, R.image d (T'.K (h+c') Vᶜ) ≤
      R.image d ((T.jet i).van (h+c') (T.dep i))) :
    b.act V h d ≫ a.act S (h+c') d = 0 := by
  have hk := (b.range V h d).trans (a.kills_each S hit)
  exact image_le_kernel_iff.mp hk

private lemma dir_van (j : R.Jet) (h d) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ j.width)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    dirDist (R.image d (j.van h (s*(1-η)))) (R.image d (j.van h s)) =
      s / j.width * (η * len (R.slot h d)) := by
  have le : s*(1-η) ≤ s := mul_le_of_le_one_right hs (by linarith)
  rw [dirDist, inf_eq_right.mpr (R.image_mono _ (j.van_anti h le)), j.size_van, j.size_van,
    max_eq_left (show s ≥ 0 from hs),
    max_eq_left (mul_nonneg hs (sub_nonneg.mpr hη')),
    max_eq_right (sub_nonneg.mpr ((div_le_one j.width_pos).mpr (le.trans hs'))),
    max_eq_right (sub_nonneg.mpr ((div_le_one j.width_pos).mpr hs'))]
  ring

include a in
/-- Quantitative ambiguity bound for local modified splitting. -/
lemma ambiguity [Fintype I] (pos : T.Pos)
    (dep : ∀ i, T.dep i ≤ (T.jet i).width)
    (total : ∑ i, T.dep i / (T.jet i).width = 1)
    (h) {d D : ℝ} (hD : 0 < D) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (le : (d+c)/D ≤ η) :
    size (R.image d (T.modif h Set.univ 1 D)) ≤ η * len (R.slot h (d+c)) := by
  have hh : h ≤ h+c := le_add_of_nonneg_right a.nonneg
  have hl : h-d = h+c-(d+c) := by ring
  have := R.mono_move hh hl
  rw [← size_push_of_mono (R.move hh hl.le),
    ← R.image_short (le_add_of_nonneg_right a.nonneg),
    ← push_comp, Run.short, R.move_move, ← a.univ,
    ← Finset.coe_univ, ← a.sum_act, size_push_eq_rk, Preadditive.comp_sum]
  refine (rk_sum_le ..).trans ?_
  conv_rhs => rw [← one_mul (η * _), ← total, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← size_push_eq_rk, size_push_eq_dirDist,
    ← dir_van (T.jet i) h (d+c) (pos i).le (dep i) hη hη']
  have hk := a.kills {i} h (d+c)
  rw [T.K_singleton] at hk
  refine dirDist_mono ?_ hk
  simp only [Finset.coe_univ, modif, mul_one]
  refine (R.image_mono _ (iInf₂_le i (Set.mem_univ i))).trans
    (modJet_image_le _ _ (pos i) hD ?_)
  rw [mul_div_cancel_left₀ _ (pos i).ne']
  linarith

variable {T' : Chart R J} (b : T'.Action c)

lemma rk_sub_le (S : Set I) (V : Set J) (h d)
    (X Y : Subobject (R.slot (h+c) (d+c)))
    (kill : X ⊔ Y ≤ kernelSubobject (a.act S (h+c) (d+c) - b.act V (h+c) (d+c))) :
    rk (a.act S h d - b.act V h d) ≤
      dirDist (R.image (d+c) (T.K (h+c) S)) X +
      dirDist (R.image (d+c) (T.K (h+c) Sᶜ)) Y := by
  have hh : h ≤ h+c := le_add_of_nonneg_right a.nonneg
  have hl : h-d = h+c-(d+c) := by ring
  have hh' : h+c ≤ h+c+c := le_add_of_nonneg_right a.nonneg
  have hl' : h+c-d = h+c+c-(d+c) := by ring
  have := R.mono_move hh' hl'
  rw [← rk_comp_mono _ (R.move hh' hl'.le), Preadditive.sub_comp,
    ← a.natural S hh hl.le, ← b.natural V hh hl.le,
    ← Preadditive.comp_sub,
    ← rk_epi_comp (R.short h (le_add_of_nonneg_right a.nonneg)),
    ← Category.assoc, Run.short, R.move_move,
    ← a.compl Sᶜ, compl_compl, rk_comp_eq_dirDist]
  refine (dirDist_mono ?_ kill).trans (dirDist_sup_le ..)
  rw [← push_top]
  refine (push_add_le ..).trans ?_
  rw [push_top, push_top]
  exact sup_le_sup (by simpa only [compl_compl] using a.range Sᶜ _ _) (a.range ..)

/-- Rank comparison via simultaneous suppression. Normalized sharp
error η times length, on enlarging duration from d to d+c. -/
lemma coupled [Finite I] [Finite J] (S : Set I) (V : Set J)
    (pos : T.Pos) (pos' : T'.Pos)
    (h d) {D f η : ℝ} (hf : 0 < f) (hD : 0 < D)
    (le : 1 / f + (d + 2*c) / D ≤ 1)
    (mass : size (R.image (d+c) (T.K (h+c) S)) + size (R.image (d+c) (T.K (h+c) Sᶜ)) =
      len (R.slot (h+c) (d+c)))
    (U : (1-η) * len (R.slot (h+c) (d+c)) ≤
      size (R.image (d+c) (T.modif (h+c) S f D ⊓ T'.modif (h+c) V f D)) +
      size (R.image (d+c) (T.modif (h+c) Sᶜ f D ⊓ T'.modif (h+c) Vᶜ f D))) :
    rk (a.act S h d - b.act V h d) ≤ η * len (R.slot (h+c) (d+c)) := by
  rw [two_mul, ← add_assoc] at le
  have lo : 1 / f + (d+c)/D ≤ 1 := le_trans (by gcongr; linarith [a.nonneg]) le
  let x S V := R.image (d+c) (T.modif (h+c) S f D ⊓ T'.modif (h+c) V f D)
  have low S V : x S V ≤ R.image (d+c) (T.K (h+c) S) := by
    unfold x
    rw [← R.image_short (le_add_of_nonneg_right a.nonneg)]
    apply a.shorter
    exact (R.image_mono _ inf_le_left).trans (a.kills_modif pos _ _ hf hD le)
  have kill S V : x S V ≤ kernelSubobject (a.act S (h+c) (d+c) - b.act V (h+c) (d+c)) := by
    have l := (low S V).trans (a.kills ..)
    have r : x S V ≤ _ :=
      (R.image_mono _ inf_le_right).trans (b.kills_modif pos' _ _ hf hD lo)
    rw [le_kernel_iff, Preadditive.comp_sub, le_kernel_iff.mp l, le_kernel_iff.mp r, sub_self]
  refine (a.rk_sub_le b S V _ _ _ (x Sᶜ Vᶜ) (sup_le (kill S V) ?_)).trans ?_
  swap
  · rw [dirDist, dirDist, inf_eq_right.mpr (low ..), inf_eq_right.mpr (low ..)]
    dsimp only [x]; linarith
  have e : a.act S (h+c) (d+c) - b.act V (h+c) (d+c) =
      -(a.act Sᶜ (h+c) (d+c) - b.act Vᶜ (h+c) (d+c)) := by
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, a.compl]
    simpa using (b.compl Vᶜ ..).symm
  rw [e, le_kernel_iff, Preadditive.comp_neg, le_kernel_iff.mp (kill ..), neg_zero]

/-- Commute if `a`'s selection is available with spectator. -/
lemma commute (S V) (h d)
    (can : ∀ j, T.tower.Can (T.spectator (T'.jet j) (T'.dep j)) S c) :
    b.act V h d ≫ a.act S (h+c) d = a.act S h d ≫ b.act V (h+c) d := by
  have det := detects_tower a.detects
  have l : h ≤ h+c := le_add_of_nonneg_right a.nonneg
  have l' : h+c ≤ h+c+c := le_add_of_nonneg_right a.nonneg
  have eq : R.incl l ≫ a.laur S (h+c) = a.laur S h ≫ R.incl l' :=
    ((a.solves _ _).pre (R.incl l)).unique det ((a.solves _ _).up l')
  have sq : b.laur V h ≫ a.laur S (h+c) = a.laur S h ≫ b.laur V (h+c) := by
    refine ((b.solves V h).post (a.laur S (h+c)) (fun j =>
      (can j).keeps det le_rfl (a.solves S _))).unique (detects_tower b.detects) ?_
    rw [eq]
    exact (b.solves _ _).pre _
  apply P.i.map_injective
  apply (cancel_epi (R.π h d)).mp
  rw [Functor.map_comp, ← Category.assoc, ← b.laur_π, Category.assoc, ← a.laur_π,
    ← Category.assoc, sq, Category.assoc, b.laur_π, ← Category.assoc, a.laur_π,
    Category.assoc, Functor.map_comp]

end Action

end BSD.P4.Masks.Chart

/-!
## Local transfer targets

Promises on jets in a cell. Each stated with a convenient transfer lemma,
so it can be proved directly in the literal model.
-/


namespace BSD.P4.Masks.Chart

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Jets

variable {C : Type*} [Category* C] [Abelian C] [Length C] {P : ProCompletion C} {R : Run P}
variable {I J : Type} (T : Chart R I) (U : Chart R J)

/-- Sharp budget for the mass of the two sides of a mask. -/
def Light : Prop :=
  ∀ S h d, size (R.image d (T.K h S)) + size (R.image d (T.K h Sᶜ)) = len (R.slot h d)

/-- Cell-level laws for a table at a given fee, including numerical data. -/
structure Sound [Fintype I] (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  pos : T.Pos
  dep (i) : T.dep i ≤ (T.jet i).width
  total : ∑ i, T.dep i / (T.jet i).width = 1
  light : T.Light

/-- Promise from collision. -/
def Hits (i : I) (j : J) (d : ℝ) : Prop :=
  ∃ s > 0, ∃ D > 0, T.dep i / s + d / D ≤ 1 ∧
    ∀ h, (U.jet j).van h (U.dep j) ≤ (T.jet i).modJet h s D

/-- Promise from coupling. -/
def Tracks (S : Set I) (A : Set J) (d c η : ℝ) : Prop :=
  ∃ f > 0, ∃ D > 0, 1 / f + (d + 2*c) / D ≤ 1 ∧ ∀ h D',
    (1 - η) * len (R.slot h D') ≤
    size (R.image D' (T.modif h S f D ⊓ U.modif h A f D)) +
    size (R.image D' (T.modif h Sᶜ f D ⊓ U.modif h Aᶜ f D))

variable {T U}

lemma Light.detects (lt : T.Light) : T.Detects := by
  intro h
  apply bot_unique
  rw [R.le_iff_image]
  intro d
  rw [R.image_bot]
  have le := (lt Set.univ h d).le
  rw [Set.compl_univ, T.K_empty, R.image_top, size_top, add_le_iff_nonpos_left] at le
  exact (eq_of_le_of_size_le bot_le (le.trans size_bot.ge)).ge

lemma Sound.detects [Fintype I] {c} (s : T.Sound c) : T.Detects := s.light.detects

lemma Hits.image_le {i j d} (h : T.Hits U i j d) (b) :
    R.image d ((U.jet j).van b (U.dep j)) ≤ R.image d ((T.jet i).van b (T.dep i)) := by
  obtain ⟨_, hs, _, hD, le, h⟩ := h
  exact (R.image_mono d (h b)).trans (Action.modJet_image_le _ b hs hD le)

variable {C' : Type*} [Category* C'] [Abelian C'] [Length C']
variable {P' : ProCompletion C'} {R' : Run P'}
variable {T' : Chart R' I} {U' : Chart R' J}

namespace Pair

lemma len_slot (W : Comparison R R') (h d) :
    len (R'.slot h d) = W.scale * len (R.slot h d) := by
  rw [R.len_slot, R'.len_slot, W.weight_eq, mul_left_comm]

variable {W : Comparison R R'} (p : Pair W T T') (q : Pair W U U')
include p

lemma light [Finite I] (lt : T.Light) : T'.Light := by
  intro S h d
  rw [W.size_image (p.pair_K h S), W.size_image (p.pair_K h Sᶜ), len_slot W, ← mul_add]
  rw [lt]

include q

lemma hits {i j d} (h : T.Hits U i j d) : T'.Hits U' i j d := by
  obtain ⟨s, hs, D, hD, le, h⟩ := h
  refine ⟨s,hs,D,hD, by rwa [← p.dep i], fun b => ?_⟩
  rw [← q.dep j]
  exact (W.cuts b).transfer ((q.jet j).pair b _) ((p.jet i).modJet b hs hD) (h b)

variable [Finite I] [Finite J] (ht : T.Pos) (hu : U.Pos)
include ht hu

lemma tracks {S A d c η} (h : T.Tracks U S A d c η) : T'.Tracks U' S A d c η := by
  obtain ⟨f,hf,D,hD,le,h⟩ := h
  refine ⟨f,hf,D,hD,le,fun b D' => ?_⟩
  have joint S A :=
    (W.cuts b).inf (p.pair_modif b S ht hf hD) (q.pair_modif b A hu hf hD)
  rw [W.size_image (joint S A), W.size_image (joint Sᶜ Aᶜ), len_slot W, ← mul_add,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h b D') W.scale_nonneg

end Pair
end BSD.P4.Masks.Chart

end OAI.NumberTheory.BirchSwinnertonDyer
