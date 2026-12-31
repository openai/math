module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Trial
public import OAI.NumberTheory.Langlands.BlochKato.Price.Realizer
public import OAI.NumberTheory.Langlands.BlochKato.Price.Rack

/-!
# Thermal profile comparisons

Tagged matrix calculations for PairMap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Ac
open TwoPositions

namespace Deck
variable {O : Type} [CommRing O] {C : Ac} [Tensor C]

def rack {X : C} {l} (d : Deck X l) {D : Site O} {u : D.Frame}
    (F : TFun C (D.venue u)) :
    Corner.Rack (fun _ => F X) l where
  c i := stamp (F.map (d.ι i))
  r i := stamp (F.map (d.π i))
  hit _ := stamp_spot ..
  rc i j hi hj := by
    rw [← stamp_seq, ← AF.map_seq, d.leg j i hj hi]
    by_cases h : i = j
    · rw [ite_eq_left h.symm, ite_eq_left h, AF.map_aid]; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, AF.map_zero, stamp_zero]

end Deck

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {C : Venue (o k)} {s : Set I} {w : ℝ}

/-- Price comparison input for optimality and domination. -/
def TwoPositions.Estimate (R : Room k s) : Prop :=
  ∀ t : Test k I, t.On s →
    0 ≤ R.profile t ∧ ∀ z,
      R.h (R.toPre.eval t.P z) ≤ R.profile t * R.h (R.toPre.eval t.Q z)

namespace PairMap
variable {R : Room k s} {i j : s}
  {B : TFun C.ac.op (R.toPre.venue i)} {A : TFun C (R.toPre.venue j)}

structure Priced (m : PairMap R.toPre i j B A) (r : Rank C) (w : ℝ) : Prop where
  linear : VLinear A
  price : ∀ ⦃X Y⦄ (f : Mor X Y), R.h (m.val f) = (r.val f : ℝ)^w

/-- Coupon substitutions into a single test all match some arrow substitutions
in the price ratio. -/
def Covers (m : PairMap R.toPre i j B A) : Prop :=
  ∀ (t : Test k I) (z : ℕ → R.V),
    ∃ (X Y : C) (f : ℕ → Mor X Y), R.ratio t z = R.ratio t (fun a => m.val (f a))

namespace Priced

variable {m : PairMap R.toPre i j B A} {r : Rank C} (h : m.Priced r w)
include h

theorem width [DecidableEq I] :
    R.width {i.val, j.val} = w := by
  apply (Real.rpow_right_inj (x := 2) (by norm_num) (by norm_num)).mp
  rw [show (2:ℝ) ^ (R.width {i.val, j.val}) = R.h (m.val _) from (m.bin R.charge).symm]
  rw [h.price]
  have g := r.dim_bip (tUnit C) (tUnit C)
  unfold Rank.dim at g
  rw [g, r.unit]
  norm_num

lemma block {t : Test k I} (b : Trial C i.val j.val t)
    (P : Pencil k I) (hp : Test.clears b.d P) (onp : P.On {i.val, j.val})
    (hm : ∀ a ∈ P.support, ∀ n, a n ∈ t.marks n) :
    (r.val (b.block P hp) : ℝ) ^ w =
      ‖b.d‖ * R.h (R.toPre.eval P (fun a => m.val (b.f a))) := by
  let g a := ∑ k ∈ (P a).support, C.scale ⟨b.d * P a k, hp a k⟩ (b.f k)
  let x a := m.val (g a)
  let L := b.col.op.rack B
  let T := b.row.rack A
  rw [← h.price, Trial.block, map_sum]
  calc
    _ = R.h (∑ a ∈ P.support, R.toPre.gate i j (L.c (a i)) (T.c (a j)) (x a)) :=
      congrArg _ (Finset.sum_congr rfl fun a _ => m.around _ (g a) _)
    _ = R.h (∑ a ∈ P.support, R.toPre.label a (x a)) :=
      PairRack.rack_price m.ne R.h (R.charge.h_gate_le i j)
        P.support id x L T
        (fun a ha => ⟨hm a ha _, hm a ha _⟩)
        onp (fun a _ => m.lives _) (fun a _ => m.fit _)
    _ = _ := by
      unfold Room.h
      rw [← R.ground, Pre.eval]
      congr 1
      rw [Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_smul]
      congr 1
      unfold x g
      rw [map_sum, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [m.scale h.linear, ← mul_smul]
      rfl

lemma formula {t : Test k I} (ht : t.On {i.val, j.val})
    (b : Trial C i.val j.val t) :
    let z := fun a => m.val (b.f a)
    (r.val (b.block t.P b.scale.2.1) : ℝ) ^ w =
      ‖b.d‖ * R.h (R.toPre.eval t.P z) ∧
    (r.val (b.block t.Q b.scale.2.2) : ℝ) ^ w =
      ‖b.d‖ * R.h (R.toPre.eval t.Q z) := by
  classical
  exact ⟨h.block b _ _ ht.1 (fun _ ha _ =>
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ ha)),
    h.block b _ _ ht.2 (fun _ ha _ =>
      Finset.mem_image_of_mem _ (Finset.mem_union_right _ ha))⟩

lemma ratio {t : Test k I} (ht : t.On {i.val, j.val}) (b : Trial C i.val j.val t) :
    b.ratio r w = R.ratio t (fun a => m.val (b.f a)) := by
  rw [Trial.ratio, (h.formula ht b).1, (h.formula ht b).2]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr b.scale.1)

theorem profile (c : m.Covers) (hs : {i.val, j.val} = s) :
    R.profile = r.profile i.val j.val w := by
  funext t
  rw [Room.profile, Rank.profile]
  by_cases ht : t.On {i.val, j.val}
  · have hs' : t.On s := by rwa [hs] at ht
    rw [ite_eq_left ht, ite_eq_left hs']
    unfold iSup
    apply congrArg sSup
    apply Set.Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      obtain ⟨X, Y, f, e⟩ := c t z
      exact ⟨Trial.make _ _ _ f, (h.ratio ht _).trans e.symm⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨_, (h.ratio ht b).symm⟩
  · have hs' : ¬t.On s := by rwa [hs] at ht
    rw [ite_eq_right ht, ite_eq_right hs']

omit h [IsUltrametricDist k] in
private lemma supported {t : Test k I} (ht : t.On {i.val, j.val}) :
    t.On s := by
  have u : {i.val, j.val} ⊆ s := Set.insert_subset i.2 (Set.singleton_subset_iff.mpr j.2)
  exact ⟨fun a ha _ hx => u (ht.1 a ha hx), fun a ha _ hx => u (ht.2 a ha hx)⟩

theorem occurs (e : Estimate R) (hw : 0 < w) :
    r.Occurs i.val j.val w (R.profile.cut {i.val, j.val}) := by
  refine ⟨m.pays h.linear r hw h.price, ?_⟩
  intro t
  rw [Rank.profile, Profile.cut]
  split
  · rename_i ht
    obtain ⟨nonneg, bound⟩ := e t (supported ht)
    let : Nonempty (Trial C i.val j.val t) := Trial.nonempty
    apply ciSup_le
    intro b
    rw [h.ratio ht]
    exact div_le_of_le_mul₀ (R.charge.nn _) nonneg (bound _)
  · exact le_refl _

theorem optimal (e : Estimate R) (c : m.Covers) (hs : {i.val, j.val} = s) :
    Optimal r i.val j.val w := by
  intro t ht
  constructor
  · rw [← h.profile c hs]
    obtain ⟨nonneg, bound⟩ := e t (supported ht)
    refine ⟨nonneg, ?_⟩
    intro b
    rw [(h.formula ht b).1, (h.formula ht b).2, mul_left_comm (R.profile t)]
    exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
  · rintro z ⟨hz, bd⟩
    rw [Rank.profile, ite_eq_left ht]
    let : Nonempty (Trial C i.val j.val t) := Trial.nonempty
    apply ciSup_le
    intro b
    exact div_le_of_le_mul₀ (Real.rpow_nonneg (by positivity) _) hz (bd b)

end Priced
end PairMap
end OAI.NumberTheory.Langlands.BlochKato.Price
