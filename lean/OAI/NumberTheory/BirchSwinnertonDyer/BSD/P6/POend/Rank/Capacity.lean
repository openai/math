module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank.Pack
import Mathlib.GroupTheory.Index

/-!
# Packing and capacity

We turn a raw score (on finite labels, monotone and submodular, with
increments bounded by the change in normalized log-cardinality) into a
score on middle labels. The cycle-width bound uses that a cycle increment
comes from a single twin tail increment, whose normalized capacity loss
is just the width difference.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank

open Ad.Cal Filter
open scoped Topology

private lemma twin_card (b : ℕ) : Nat.card (Twin b) = (2 ^ b) ^ 2 := by
  rw [Twin,Nat.card_fun,Nat.card_zmod,Nat.card_fin]

private lemma tail_index {b a : ℕ} (le : a ≤ b) :
    (tail b a).index = (2 ^ a) ^ 2 := by
  let f : ZMod (2^b) →+* ZMod (2^a) := ZMod.castHom (pow_dvd_pow _ le) _
  have ker (x) : f x = 0 ↔ 2 ^ a ∣ x := by
    constructor
    · rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      rintro ⟨k,h⟩
      rw [h]; push_cast; exact dvd_mul_right ..
    · rintro ⟨y,rfl⟩
      have z : (2 ^ a : ZMod (2^a)) = 0 := by
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2 ^ a)
      rw [map_mul,map_pow,map_ofNat,z,zero_mul]
  let F : Twin b →+ Twin a :=
    ⟨⟨fun x i ↦ f (x i), funext fun _ ↦ map_zero _⟩,
      fun _ _ ↦ funext fun _ ↦ map_add ..⟩
  have range : F.range = ⊤ := by
    refine top_unique fun y _ ↦ ?_
    choose x hx using fun i ↦ ZMod.castHom_surjective (pow_dvd_pow 2 le) (y i)
    exact ⟨x,funext hx⟩
  have kernel : F.ker = tail b a := by
    ext t
    rw [mem_tail,AddMonoidHom.mem_ker,funext_iff]
    exact forall_congr' (fun _ ↦ ker _)
  rw [← kernel, AddSubgroup.index_ker, range, AddSubgroup.card_top, twin_card]

public lemma tail_card {b a : ℕ} (le : a ≤ b) :
    Nat.card (tail b a) = (2 ^ (b-a)) ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < (tail b a).index by
    rw [tail_index le]; positivity)
  rw [AddSubgroup.index_mul_card, twin_card, tail_index le, ← mul_pow, ← pow_add,
    Nat.add_sub_of_le le]

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

@[expose] public section

/-- Normalized capacity at one index. -/
def capacity (s : Schedule) (n : ℕ) (H : AddSubgroup A) :=
  Real.log (Nat.card H) / (2 * (s.m n * Real.log 2))

lemma tail_capacity (s : Schedule) (n) {b a : ℕ} (le : a ≤ b) :
    capacity s n (tail b a) = (b : ℝ)/s.m n - (a : ℝ)/s.m n := by
  rw [capacity,tail_card le]
  push_cast
  rw [Real.log_pow,Real.log_pow,Nat.cast_sub le]
  have m := s.m_pos n
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  push_cast
  field_simp

/-- Raw scores and the three bounds on them needed for packing. -/
structure RawLaw (s : Schedule) {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    (r : ((n : ℕ) → AddSubgroup (X n)) → ℝ) : Prop where
  mono {H K} : (∀ᶠ n in s.u, H n ≤ K n) → r H ≤ r K
  submod {H H'} (K) : (∀ᶠ n in s.u, H n ≤ H' n) →
    r (H' ⊔ K) - r H' ≤ r (H ⊔ K) - r H
  width {H K} {c : ℕ → ℝ} {v} : Tendsto c s.u (𝓝 v) →
    (∀ᶠ n in s.u, H n ≤ K n ∧ capacity s n (K n) - capacity s n (H n) ≤ c n) →
    r K - r H ≤ v

lemma RawLaw.congr {s : Schedule} {X : ℕ → Type} [∀ n, AddCommGroup (X n)]
    {r : ((n : ℕ) → AddSubgroup (X n)) → ℝ} (law : RawLaw s r)
    {H K} (eq : ∀ᶠ n in s.u, H n = K n) : r H = r K :=
  le_antisymm (law.mono (eq.mono fun _ ↦ Eq.le)) (law.mono (eq.mono fun _ ↦ Eq.ge))

variable {ι : Type} [DecidableEq ι] (p : Split ι) (b : ℕ → ℕ)

def packSeq (H : ℕ → Cell p.V) (n : ℕ) := pack p (b n) (H n)

/-- Score the middle block by packed tests; subtract the base score. -/
def middleScore (r : ((n : ℕ) → AddSubgroup (Mail (b n) ι)) → ℝ) : Score p.V :=
  fun H ↦ r (packSeq p b H) - r (packSeq p b ⊥)

lemma packSeq_sup (H K) :
    packSeq p b (H ⊔ K) = packSeq p b H ⊔ packSeq p b K :=
  funext fun _ ↦ pack_sup ..

lemma middle_diff (r) (K H) :
    middleScore p b r K - middleScore p b r H =
    r (packSeq p b K) - r (packSeq p b H) :=
  sub_sub_sub_cancel_right ..

end

private lemma rel_ne [Finite A] {H K : AddSubgroup A} : H.relIndex K ≠ 0 := by
  unfold AddSubgroup.relIndex AddSubgroup.index
  exact Nat.card_pos.ne'

private lemma cost_diff [Finite A] (s : Schedule) (n) {H K : AddSubgroup A} (le : H ≤ K) :
    capacity s n K - capacity s n H =
      Real.log (H.relIndex K) / (2 * (s.m n * Real.log 2)) := by
  have eq := AddSubgroup.relIndex_mul_relIndex ⊥ H K bot_le le
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left] at eq
  unfold capacity
  rw [← eq, Nat.cast_mul, Real.log_mul, ← sub_div, add_sub_cancel_left]
  · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  · exact Nat.cast_ne_zero.mpr rel_ne

private lemma cost_map [Finite A] [Finite B]
    (s : Schedule) (n) (J : AddSubgroup A) (f : B →+ A)
    {H K : AddSubgroup B} (le : H ≤ K) :
    capacity s n (J ⊔ K.map f) - capacity s n (J ⊔ H.map f) ≤
      capacity s n K - capacity s n H := by
  have ml : H.map f ≤ K.map f := AddSubgroup.map_mono le
  rw [cost_diff _ _ (sup_le_sup_left ml _), cost_diff _ _ le]
  have := s.m_pos n
  have := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine div_le_div_of_nonneg_right (Real.log_le_log
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero rel_ne))
    (Nat.cast_le.mpr ?_)) (by positivity)
  have eq : J ⊔ K.map f = (J ⊔ H.map f) ⊔ K.map f := by
    rw [sup_assoc,sup_eq_right.mpr ml]
  rw [eq,AddSubgroup.relIndex_sup_left, ← AddSubgroup.relIndex_comap]
  exact AddSubgroup.relIndex_le_of_le_left
    (AddSubgroup.map_le_iff_le_comap.mp le_sup_right) rel_ne

public section

variable {ι : Type} [Finite ι] [DecidableEq ι] (p : Split ι)

lemma pack_cycle_capacity (s : Schedule) (n) (e) {b x y : ℕ} (xy : x ≤ y) (yb : y ≤ b) :
    capacity s n (pack p b (cycle e x)) - capacity s n (pack p b (cycle e y)) ≤
      (y : ℝ)/s.m n - (x : ℝ)/s.m n := by
  rw [pack_cycle,pack_cycle]
  refine (cost_map s n _ _ (tail_anti b xy)).trans ?_
  rw [tail_capacity _ _ (xy.trans yb), tail_capacity _ _ yb]
  linarith

omit [Finite ι] in
lemma pack_cycle_last (b : ℕ) (e) :
    pack p b (cycle e b) = pack p b ⊥ := by
  rw [pack_cycle,tail_last]; simp

lemma RawLaw.middle {s : Schedule} {b : ℕ → ℕ} {D : ℕ}
    {r : ((n : ℕ) → AddSubgroup (Mail (b n) ι)) → ℝ}
    (law : RawLaw s r) (bits : ∀ᶠ n in s.u, step s D n = b n) :
    Law s D (middleScore p b r) where
  bot := sub_self _
  mono le :=
    sub_le_sub (law.mono <| le.mono fun _ h ↦ pack_mono p _ h) le_rfl
  submod K le := by
    rw [middle_diff,middle_diff,packSeq_sup,packSeq_sup]
    exact law.submod _ (le.mono fun _ h ↦ pack_mono p _ h)
  cutoff e := by
    refine sub_eq_zero.mpr (law.congr ?_)
    filter_upwards [bits] with n eq
    rw [packSeq, ray, eq, pack_cycle_last]; rfl
  width e := by
    intro _ _ _ _ rx ry ord
    rw [middle_diff]
    apply law.width (ry.tendsto.sub rx.tendsto)
    filter_upwards [ord, bits] with n h eq
    exact ⟨pack_mono p _ (cycle_anti _ h.1),
      pack_cycle_capacity _ _ _ _ h.1 (h.2.trans eq.le)⟩

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Rank
