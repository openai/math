module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankApproxSum

/-!
# Parity products

Folding integer-laned Banach objects along parity.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound BSD.P3.Vol

namespace BSD.P4.Fold
noncomputable section

variable {P : Probe} {𝕜 : Type} [RCLike 𝕜]

section
variable (X : ℤ → Ban 𝕜 P)

/-- The bounded product along a parity. -/
abbrev parity (i : ZMod 2) : Ban 𝕜 P :=
  Ban.bpi (fun n : Slice i => X n)

/-- Coordinate projections of a parity product. -/
def pπ : Shuttle X (parity X) :=
  fun n i h => Ban.bπ (fun n : Slice i => X n) ⟨n,h⟩

/-- Coordinate injections of a parity product. -/
def pι (n : ℤ) (i : ZMod 2) (h : (n : ZMod 2) = i) :
    X n ⟶ parity X i :=
  Ban.bι (fun n : Slice i => X n) ⟨n,h⟩

variable (n m : ℤ) (i : ZMod 2) (h : (n : ZMod 2) = i) (h' : (m : ZMod 2) = i)

theorem joint_pπ : Joint (pπ X) :=
  fun _ _ _ _ e => Ban.bpi_ext fun n => e n n.2

@[reassoc (attr := simp)]
theorem pι_pπ_self : pι X n i h ≫ pπ X n i h = 𝟙 _ := Ban.bι_bπ_self ..

@[reassoc (attr := simp)]
theorem pι_pπ_ne (hne : n ≠ m) : pι X n i h ≫ pπ X m i h' = 0 :=
  Ban.bι_bπ_ne _ (fun e => hne (congrArg Subtype.val e))

section
variable [P.Saturated] {A : Ban 𝕜 P}

@[simp] theorem ocost_pπ : ocost (pπ X n i h) 0 = 0 := Ban.ocost_bπ ..
@[simp] theorem ocost_pι : ocost (pι X n i h) 0 = 0 := Ban.ocost_bι ..

@[simp] theorem ocost_pπ_comp (f : X n ⟶ A) (t : ℝ) :
    ocost (pπ X n i h ≫ f) t = ocost f t := Ban.ocost_bπ_comp ..

@[simp] theorem ocost_comp_pι (f : A ⟶ X n) (t : ℝ) :
    ocost (f ≫ pι X n i h) t = ocost f t := Ban.ocost_comp_bι ..

end

theorem Offset.l_injective (k : Offset) : Function.Injective k.l := by
  intro x y h
  rw [k.l_eq x, k.l_eq y] at h
  exact add_right_cancel h

variable {X} {Y Z : ℤ → Ban 𝕜 P} (k : Offset)
variable (f : ∀ n, X n ⟶ Y (k.l n))

/-- Folding relation for Banach objects. -/
abbrev Rolls := Step (pπ X) (pπ Y) k f

open Classical in
/-- Fold along parity when this exists, zero otherwise.
The target family may have to be provided as `roll (Y := Y) k f`. -/
def roll : ∀ i, parity X i ⟶ parity Y (k.p i) :=
  if h : ∃ g, Rolls (Y := Y) k f g then h.choose else fun _ => 0

/-- An arrow family admits a fold along parity. -/
abbrev CanRoll := Rolls (Y := Y) k f (roll (Y := Y) k f)

variable {k f} {g : ∀ i, parity X i ⟶ parity Y (k.p i)}

theorem Step.roll_eq (h : Rolls k f g) : roll (Y := Y) k f = g := by
  have h' : ∃ g, Rolls (Y := Y) k f g := ⟨g,h⟩
  rw [roll,_root_.dite_eq_left h']
  exact h'.choose_spec.unique h (joint_pπ Y)

theorem Step.canRoll (h : Rolls k f g) : CanRoll (Y := Y) k f := by
  rw [CanRoll,h.roll_eq]; exact h

theorem canRoll_iff : CanRoll (Y := Y) k f ↔ ∃ g, Rolls (Y := Y) k f g :=
  ⟨fun h => ⟨_,h⟩, fun ⟨_,h⟩ => h.canRoll⟩

@[reassoc]
theorem Step.pι_rolls (h : Rolls k f g) (e : (n : ZMod 2) = i) :
    pι X n i e ≫ g i = f n ≫ pι Y _ _ (k.follows e) := by
  refine (joint_pπ Y).reindex k i (fun m hm => ?_)
  simp only [Shuttle.reindex,Category.assoc,h.comm _ _ hm]
  by_cases he : n = m
  · subst m; simp
  · simp [he,k.l_injective.ne he]

variable [P.Saturated] {t : ℝ}

theorem Step.ocost_zero_iff (h : Rolls k f g) (t : ℝ) :
    ocost (g i) t = 0 ↔ ∀ n : Slice i, ocost (f n) t = 0 := by
  rw [Ban.ocost_bpi_eq_zero_iff, ← (k.slice i).forall_congr_right]
  refine forall_congr' (fun n => ?_)
  change ocost (g i ≫ pπ Y _ _ (k.follows n.2)) t = 0 ↔ _
  rw [h.comm _ _ n.2,ocost_pπ_comp]

theorem canRoll_of_ocost_zero (hf : ∀ n, ocost (f n) t = 0) :
    CanRoll k f := by
  let a i : ∀ m : Slice (k.p i), parity X i ⟶ Y m :=
    Equiv.piCongrLeft _ (k.slice i) (fun n => pπ X n i n.2 ≫ f n)
  have ha i (n : Slice i) : a i (k.slice i n) = pπ X n i n.2 ≫ f n :=
    Equiv.piCongrLeft_apply_apply ..
  have hb i : Ban.CanLiftPi (a i) := by
    refine Ban.canLiftPi_of_ocost_zero (t := t) ((k.slice i).forall_congr_right.mp (fun n => ?_))
    rw [ha]
    exact (ocost_pπ_comp X n i n.2 (f n) t).trans (hf n)
  exact Step.canRoll (g := fun i => Ban.bliftPi (a i) (hb i)) ⟨fun n i e => ha i ⟨n,e⟩⟩

theorem ocost_roll_zero (hf : ∀ n, ocost (f n) t = 0) :
    ocost (roll k f i) t = 0 :=
  ((canRoll_of_ocost_zero hf).ocost_zero_iff i t).mpr (fun n => hf n)

/-- Spread one lane arrow across parity products. -/
def fleck (k : Offset) (f : ∀ n, X n ⟶ Y (k.l n)) (i : ZMod 2) (n : Slice i) :
    parity X i ⟶ parity Y (k.p i) :=
  pπ X n i n.2 ≫ f n ≫ pι Y _ _ (k.follows n.2)

/-- The parity product map is the convergent sum over the lanes. -/
def RollSum (k : Offset) (f : ∀ n, X n ⟶ Y (k.l n)) : Prop :=
  ∀ i, HasSum (fleck k f i) (roll k f i)

theorem rolls_tsum (hf : ∀ i, Summable (fleck k f i)) :
    Rolls k f (fun i => ∑' n, fleck k f i n) := by
  constructor
  intro n i e
  rw [BSD.tsum_comp (hf i), tsum_eq_single (⟨n,e⟩ : Slice i)]
  · simp [fleck]
  · intro m hm
    have : k.l m ≠ k.l n := k.l_injective.ne (fun h => hm (Subtype.ext h))
    simp [fleck,this]

theorem RollSum.of_summable (hf : ∀ i, Summable (fleck k f i)) : RollSum k f := by
  intro i
  rw [(rolls_tsum hf).roll_eq]
  exact (hf i).hasSum

theorem RollSum.canRoll (hf : RollSum k f) : CanRoll k f :=
  (rolls_tsum (fun i => (hf i).summable)).canRoll

end

variable [P.Saturated] [ShrinkRank (Ban 𝕜 P)]
variable {ι : Type*} {u w : ι → ℝ}

/-- Output prefix family by lane; allows cutting across the whole fold. -/
structure DeckPile (Y : ℤ → Ban 𝕜 P) where
  deck : ∀ n, RankDeck (Y n)
  light : LightCuts (fun _ => 0) deck
  stop (n : ℤ) (t : ℝ) (h : |t|^4 ≤ |(n:ℝ)|) : (deck n).cut t = 0

variable {Y : ℤ → Ban 𝕜 P}

namespace DeckPile

variable (D : DeckPile Y) (i : ZMod 2) (t : ℝ)

theorem lane_light (j : ι → ℤ) : LightCuts u (fun a => D.deck (j a)) :=
  (D.light.reindex j).mono (.const _ _)

private lemma window :
    ∃ s : Finset (Slice i), s.card ≤ 2 * |t|^4 + (1:ℝ) ∧
    ∀ n : Slice i, n ∉ s → fleck .id (fun m => (D.deck m).cut t) i n = 0 := by
  obtain ⟨hf,hc⟩ := Grading.int_count (Subtype.val (p := fun n : ℤ => (n:ZMod 2) = i))
    Subtype.val_injective ⌊|t|^4⌋₊
  let r := {n : Slice i | n.val.natAbs ≤ ⌊|t|^4⌋₊}
  have hr : r.Finite := hf
  refine ⟨hr.toFinset, ?_, fun n hn => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card r hr, ← Nat.card_coe_set_eq]
    refine hc.trans ?_
    gcongr; exact Nat.floor_le (by positivity)
  · rw [fleck,D.stop]
    · simp
    · rw [Set.Finite.mem_toFinset] at hn
      change ¬n.val.natAbs ≤ _ at hn
      rw [Nat.le_floor_iff (by positivity)] at hn
      simpa using (not_le.mp hn).le

def folded : RankDeck (parity Y i) where
  cut t := ∑' n, fleck .id (fun m => (D.deck m).cut t) i n
  zero := by simp [fleck]

lemma rolls_cut : Rolls .id (fun n => (D.deck n).cut t) (fun i => (D.folded i).cut t) := by
  apply rolls_tsum
  intro i
  obtain ⟨_,_,hs⟩ := D.window i t
  exact (hasSum_sum_of_ne_finset_zero hs).summable

lemma folded_light_aux : LightCuts (fun _ => 0) D.folded := by
  obtain ⟨Q,hQ⟩ := D.light
  refine ⟨(2 * Growth.id ^ 4 + 1) * Q, fun i t => ?_⟩
  obtain ⟨s,hs,h⟩ := D.window i t
  change ShrinkRank.rk (∑' _, _) ≤ _
  rw [(hasSum_sum_of_ne_finset_zero h).tsum_eq,
    Growth.mul_apply,Growth.add_apply,Growth.mul_apply,Growth.pow_apply,Growth.id_apply]
  refine (ShrinkRank.sum_le ..).trans ?_
  calc
    _ ≤ ∑ _n ∈ s, ENNReal.ofReal (Q (|0| + |t|)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        exact (ShrinkRank.comp_right ..).trans ((ShrinkRank.comp_left ..).trans (hQ _ _))
    _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity)]
        gcongr
        simpa [max_eq_right (abs_nonneg t)] using hs

theorem folded_light (j : ι → ZMod 2) : LightCuts u (fun a => D.folded (j a)) :=
  (D.folded_light_aux.reindex j).mono (.const _ _)

theorem push {X : ι → Ban 𝕜 P} (m : ι → ℤ) (j : ι → ZMod 2)
    (e : ∀ a, (m a : ZMod 2) = j a) {f : ∀ a, X a ⟶ Y (m a)}
    (h : Strong u w (fun a => D.deck (m a)) f) :
    Strong u w (fun a => D.folded (j a)) (fun a => f a ≫ pι Y _ _ (e a)) :=
  h.push (D.folded_light _) (.of_ocost_zero (by simp))
    (fun a t => ((D.rolls_cut t).pι_rolls _ _ (e a)).symm)

end DeckPile

/-- Strong weight estimate uniform in the lane with an extra double
decay. -/
abbrev LaneStrong {A : ℤ × ι → Ban 𝕜 P}
    (u w : ι → ℝ) (D : DeckPile Y) (k : Offset) (f : ∀ p, A p ⟶ Y (k.l p.1)) :=
  Strong (fun p : ℤ × ι => u p.2) (fun p => w p.2 - 2 * |(p.1 : ℝ)|) (fun p => D.deck (k.l p.1)) f

namespace LaneStrong

variable {D : DeckPile Y} {k : Offset}

section
variable {A : ℤ × ι → Ban 𝕜 P} {f : ∀ p, A p ⟶ Y (k.l p.1)}

theorem no_decay (h : LaneStrong u w D k f) :
    Strong (fun p : ℤ × ι => u p.2) (fun p => w p.2) (fun p => D.deck (k.l p.1)) f :=
  h.of_le (fun _ => sub_le_self _ (by positivity))

theorem lane (h : LaneStrong u w D k f) (n : ℤ) :
    Strong u w (fun _ => D.deck (k.l n)) (fun p => f (n,p)) :=
  h.no_decay.reindex (Prod.mk n)

end

variable {X : ℤ → Ban 𝕜 P} (f : ι → ∀ n, X n ⟶ Y (k.l n))

theorem fleck_strong (h : LaneStrong u w D k (fun p => f p.2 p.1)) (i : ZMod 2) :
    Strong (fun x : Σ _ : ι, Slice i => u x.1)
      (fun x => w x.1 - 2 * |(x.2.val : ℝ)|)
      (fun _ => D.folded (k.p i))
      (fun x => fleck k (f x.1) i x.2) := by
  unfold fleck
  apply Strong.weight_zero_comp _ (ScaledWeight.of_ocost_zero (by simp))
  exact D.push _ _ _ (h.reindex (fun x : Σ _ : ι, Slice i => (x.2,x.1)))

private theorem sum (h : LaneStrong u w D k (fun p => f p.2 p.1)) (i : ZMod 2) :
    (∀ a, Summable (fleck k (f a) i)) ∧
    Strong u w (fun _ => D.folded (k.p i)) (fun a => ∑' n, fleck k (f a) i n) := by
  apply Strong.sumSeries
    (Grading.intEmbed u (fun _ => Subtype.val) (fun _ => Subtype.val_injective))
    (D.folded_light _)
  refine ((h.fleck_strong f i).mono (Grading.poly_base _)).of_le (fun x => ?_)
  simp [Grading.decay,two_mul]

theorem rollSum (h : LaneStrong u w D k (fun p => f p.2 p.1)) (a : ι) :
    RollSum k (f a) :=
  RollSum.of_summable (fun i => (sum f h i).1 a)

theorem canRoll (h : LaneStrong u w D k (fun p => f p.2 p.1)) (a : ι) :
    CanRoll k (f a) :=
  (h.rollSum f a).canRoll

theorem strong_roll (h : LaneStrong u w D k (fun p => f p.2 p.1)) (i : ZMod 2) :
    Strong u w (fun _ => D.folded (k.p i)) (fun a => roll k (f a) i) :=
  (sum f h i).2.congr (fun a => (h.rollSum f a i).tsum_eq)

theorem strong_fold (h : LaneStrong u w D k (fun p => f p.2 p.1))
    {g : ι → ∀ i, parity X i ⟶ parity Y (k.p i)}
    (hg : ∀ a, Rolls k (f a) (g a)) (i : ZMod 2) :
    Strong u w (fun _ => D.folded (k.p i)) (fun a => g a i) :=
  (h.strong_roll f i).congr (fun a => congrFun (hg a).roll_eq i)

end LaneStrong
end
end BSD.P4.Fold

end OAI.NumberTheory.BirchSwinnertonDyer
