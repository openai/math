module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Tactic.Abel

/-!
# Synchronization over dyadic bins

Part of the directed junction proof of Paper 1.
-/

@[expose] public section

noncomputable section

/-!
## A bounded-count binning of an integer axis
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-- Width K and half-count H of bins. -/
structure Axis where
  K : ℕ
  H : ℕ
  pos : 0 < K

namespace Axis

/-- Indexing bins independent of width. Also mark each bin shifted or not. -/
abbrev Index (H : ℕ) := ↥(Finset.Icc (-(H:ℤ)) H)
abbrev Bin (H : ℕ) := Bool × Index H

variable (s : Axis)

def reach : ℤ := s.H * (s.K:ℤ)
def radius : ℤ := s.reach + s.K + 1

lemma reach_nonneg : 0 ≤ s.reach := Int.mul_nonneg (by omega) (by omega)

def cut := Finset.Ico (-s.reach) s.reach

abbrev digit := Fin s.K

instance : Nonempty s.digit := ⟨⟨0,s.pos⟩⟩

def base (j : Index s.H) : ℤ := j.val * s.K

def pt (j : Index s.H) (e : s.digit) : ℤ := s.base j + e.val

lemma base_bound (j : Index s.H) :
    -s.reach ≤ s.base j ∧ s.base j ≤ s.reach := by
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp j.property
  unfold reach base
  rw [← Int.neg_mul]
  exact ⟨Int.mul_le_mul_of_nonneg_right a (by omega), Int.mul_le_mul_of_nonneg_right b (by omega)⟩

lemma pt_inj : Function.Injective (fun p : Index s.H × s.digit => s.pt p.1 p.2) := by
  have hs := s.pos
  have h (j e) : s.pt j e / s.K = j.val := by
    unfold pt base
    rw [Int.mul_add_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
      Int.add_zero]
  rintro ⟨j,e⟩ ⟨j',e'⟩ (h' : s.pt j e = s.pt j' e')
  have : j = j' := Subtype.ext (by rw [← h j e, ← h j' e', h'])
  subst j'
  unfold pt at h'
  exact Prod.ext rfl (Fin.ext (show e.val = e'.val by omega))

lemma pt_surj (c : ℤ) (lo : -s.reach ≤ c) (hi : c < s.reach + s.K) :
    ∃ j e, s.pt j e = c := by
  have hs : (0:ℤ) < s.K := by have := s.pos; omega
  have lj : -(s.H:ℤ) ≤ c / s.K := (Int.le_ediv_iff_mul_le hs).mpr (by rw [Int.neg_mul]; exact lo)
  have hj : c / s.K < (s.H:ℤ)+1 := (Int.ediv_lt_iff_lt_mul hs).mpr (by
    rw [Int.add_mul, Int.one_mul]; exact hi)
  have le := Int.emod_nonneg c (show (s.K:ℤ) ≠ 0 by omega)
  have he := Int.emod_lt_of_pos c hs
  refine ⟨⟨_, Finset.mem_Icc.mpr ⟨lj, by omega⟩⟩, ⟨(c % s.K).toNat, by omega⟩, ?_⟩
  change c / s.K * s.K + ((c % s.K).toNat:ℤ) = c
  rw [Int.toNat_of_nonneg le, Int.add_comm, Int.emod_add_ediv_mul]

/-- Weight of walk relative to an endpoint. -/
def rel (o : Bool) (b c : ℤ) := cond o (b-c) (c-b)

def absPt (o : Bool) (b u : ℤ) := cond o (b-u) (b+u)

lemma abs_rel (o b c) : absPt o b (rel o b c) = c := by
  cases o <;> simp [absPt, rel]

lemma rel_abs (o b u) : rel o b (absPt o b u) = u := by
  cases o <;> simp [absPt, rel]

lemma sum_cut {A : Type} [AddCommMonoid A] (o : Bool) (b : s.digit) (f : ℤ → A) :
    (∑ j, ∑ e, if rel o b.val (s.pt j e) ∈ s.cut then f (s.pt j e) else 0) =
    ∑ u ∈ s.cut, f (absPt o b.val u) := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => rel o b.val (s.pt p.1 p.2)) ?_ ?_ ?_ ?_
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro p _ q _ h
    exact s.pt_inj (show s.pt p.1 p.2 = s.pt q.1 q.2 by
      rw [← abs_rel o b.val (s.pt p.1 p.2), h, abs_rel])
  · intro u hu
    have hw : -s.reach ≤ absPt o b.val u ∧ absPt o b.val u < s.reach + s.K := by
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hu
      cases o <;> simp only [absPt, Bool.cond_false, Bool.cond_true] <;> omega
    obtain ⟨j,e,h⟩ := s.pt_surj _ hw.1 hw.2
    have g : rel o b.val (s.pt j e) = u := by rw [h, rel_abs]
    exact ⟨(j,e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.symm ▸ hu⟩, g⟩
  · exact fun _ _ => by rw [abs_rel]

end Axis

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Telescoping identity synchronizing opposite directed junctions
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

namespace Axis

/-- Reflection shift: if displaced, negative for x-first (o=false),
positive for y-first. -/
def shift (o t : Bool) : ℤ := cond t (cond o 1 (-1)) 0

/-- Sign for synchronized channels. -/
def sign {A : Type} [Neg A] (o t : Bool) (x : A) : A := if o=t then -x else x

variable (s : Axis) {A : Type} [AddCommGroup A]

/-- Signed truncated term for one displacement and first-wire middle weight.
d and a are the first-wire boundary weights. -/
def stamp (d a : s.digit) (o t : Bool) (c : ℤ) (x : A) : A :=
  if rel o (cond o a d).val c ∈ s.cut then sign o t x else 0

lemma stamp_sum (d a : s.digit) (o t : Bool) (c : ℤ) {ι : Type} [Fintype ι] (f : ι → A) :
    s.stamp d a o t c (∑ i, f i) = ∑ i, s.stamp d a o t c (f i) := by
  by_cases h : rel o (cond o a d).val c ∈ s.cut
  · by_cases p : o=t <;> simp only [stamp, ite_eq_left h, sign] <;>
      simp [p, Finset.sum_neg_distrib]
  · simp only [stamp, ite_eq_right h, Finset.sum_const_zero]

/-- Sum over order × bin and middle digits, marking the allowed signed terms. -/
def sync (d a : s.digit) (f : Bool → Bool → ℤ → A) : A :=
  ∑ i : Bool × Bin s.H, ∑ e, s.stamp d a i.1 i.2.1 (s.pt i.2.2 e)
    (f i.1 i.2.1 (s.pt i.2.2 e))

private lemma sync_unroll (d a : s.digit) (f : Bool → Bool → ℤ → A) :
    s.sync d a f = ∑ u ∈ s.cut, ∑ o, ∑ t,
      sign o t (f o t (absPt o (cond o a d).val u)) := by
  rw [Finset.sum_comm, sync, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact s.sum_cut o (cond o a d) (fun c => sign o t (f o t c))

private lemma cut_telescope (f : ℤ → A) :
    (∑ u ∈ s.cut, (f (u+1) - f u)) = f s.reach - f (-s.reach) := by
  simpa only [Axis.cut, Int.toNat_of_nonneg s.reach_nonneg, neg_sub_neg] using
    Finset.sum_Ico_int_sub s.reach.toNat (fun u => -f u)

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

private lemma row (T : X →+ Y →+ A) {q : X} {p : Y}
    {f r : X} (hx : f-r = q)
    {f₀ r₀ f₁ r₁ : Y} (h₀ : f₀-r₀ = p) (h₁ : f₁-r₁ = p) :
    (-T r f₁ + T r f₀) + (T f r₁ + -T f r₀) = T q f₁ - T q f₀ := by
  rw [← hx, sub_eq_iff_eq_add.mp h₀, sub_eq_iff_eq_add.mp h₁]
  simp only [map_sub, map_add, AddMonoidHom.sub_apply]
  abel

/-- Both terms of the error pass through very low bath weight. -/
def edge (d a : s.digit) (g : Bool → ℤ → Y) : Y :=
  g false (-(a.val:ℤ) + -s.reach) - g true (-(d.val:ℤ)-s.reach)

/-- Telescoping synchronization: combine the differences for each junction
into a sum of terms with the two junctions routed in *opposite* orientations.
Uses weight reflection for the reverse paths; the mixed finite difference
leaves only endpoints on the low side of the second junction. -/
theorem telescope (d a : s.digit) (T : X →+ Y →+ A)
    (f : Bool → ℤ → X) (g : Bool → ℤ → Y) {q : X} {p : Y}
    (hf : ∀ u ∈ s.cut, f false (d.val + u) - f true (a.val - u) = q)
    (hg : ∀ u, -s.reach ≤ u → u ≤ s.reach →
      g false (-(a.val:ℤ) + u) - g true (-(d.val:ℤ) - u) = p) :
    T q p =
      s.sync d a (fun o t c => T (f o c) (g (!o) (shift o t - c))) +
      T q (s.edge d a g) := by
  have h : s.sync d a (fun o t c => T (f o c) (g (!o) (shift o t - c))) =
      T q (g false (-(a.val:ℤ) + s.reach)) - T q (g false (-(a.val:ℤ) + -s.reach)) := by
    rw [sync_unroll, ← s.cut_telescope (fun u => T q (g false (-(a.val:ℤ) + u)))]
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hu
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [absPt, Bool.cond_true, Bool.cond_false, shift]
    rw [show 1 - (a.val - u) = -(a.val:ℤ) + (u+1) by omega,
      show 0 - (a.val - u) = -(a.val:ℤ) + u by omega,
      show -1 - (d.val + u) = -(d.val:ℤ) - (u+1) by omega,
      show 0 - (d.val + u) = -(d.val:ℤ) - u by omega]
    exact row T (hf u hu) (hg u lo hi.le) (hg (u+1) (by omega) (by omega))
  rw [h, edge, map_sub, sub_add_sub_cancel, ← map_sub,
    hg _ (by have := s.reach_nonneg; omega) le_rfl]

end Axis

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

/-!
## Dyadic marks on a synchronized pair of junctions

`l : Bool` selects first (false) or second (true) junction. `o` still
means x-first (false) or y-first (true).
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

namespace Axis

variable (s : Axis)

/-- Weight at the foot of the boundary bin. -/
def foot (l : Bool) : ℤ := cond l (-(s.K:ℤ)) 0

def weight (l : Bool) (d : s.digit) : ℤ := cond l (-(d.val:ℤ)) d.val

/-- Weight at the foot of a middle bin. -/
def floor (l o : Bool) (b : Bin s.H) : ℤ :=
  cond l (shift o b.1 - s.base b.2 - s.K) (s.base b.2)

def loc (l o : Bool) (b : Bin s.H) (d : s.digit) : ℤ :=
  cond l (shift o b.1 - s.pt b.2 d) (s.pt b.2 d)

/-- The junctions share one digit. Divide each weight into blocks the size
of that junction's foot; the pair of block labels has constant count. -/
def depth (l : Bool) (d : s.digit) : ℕ := cond l (s.K - d.val) d.val

lemma weight_inj (l : Bool) : Function.Injective (s.weight l) := by
  intro d e h
  apply Fin.ext
  cases l <;> simp only [weight, Bool.cond_true, Bool.cond_false] at h <;> omega

lemma depth_weight (l d) : s.foot l + s.depth l d = s.weight l d := by
  cases l <;> simp only [foot, depth, weight, Bool.cond_true, Bool.cond_false] <;> omega

lemma depth_loc (l o b d) : s.floor l o b + s.depth l d = s.loc l o b d := by
  cases l <;> simp only [floor, depth, loc, pt, Bool.cond_true, Bool.cond_false]
  omega

lemma shift_bound (o t) : -1 ≤ shift o t ∧ shift o t ≤ 1 := by
  cases o <;> cases t <;> decide

lemma foot_bound (l) : -s.radius ≤ s.foot l := by
  have := s.reach_nonneg
  cases l <;> simp only [foot, Bool.cond_true, Bool.cond_false, radius] <;> omega

lemma floor_bound (l o b) : -s.radius ≤ s.floor l o b := by
  have := s.base_bound b.2
  have := shift_bound o b.1
  cases l <;> simp only [floor, Bool.cond_true, Bool.cond_false, radius] <;> omega

abbrev Part (l : Bool) (d : s.digit) := Fin (2 ^ s.depth l d)
abbrev Mark (l : Bool) := Σ d, s.Part l d
abbrev Label := Σ d, s.Part false d × s.Part true d

/-- Read either junction's mark. -/
def mark : (l : Bool) → s.Label → s.Mark l
  | false, d => ⟨d.1, d.2.1⟩
  | true, d => ⟨d.1, d.2.2⟩

lemma mark_digit (l d) : (s.mark l d).1 = d.1 := by cases l <;> rfl

lemma mark_inj (d a) :
    s.mark false d = s.mark false a ∧ s.mark true d = s.mark true a ↔ d = a := by
  constructor
  · rcases d with ⟨d,p,q⟩
    rcases a with ⟨a,p',q'⟩
    rintro ⟨h,g⟩
    obtain rfl : d = a := congrArg Sigma.fst h
    simp [mark] at h g
    rw [h,g]
  · rintro rfl; exact ⟨rfl,rfl⟩

lemma card_Label : Fintype.card s.Label = s.K * 2 ^ s.K := by
  have h (d : s.digit) : s.depth false d + s.depth true d = s.K := by
    simp only [depth, Bool.cond_false, Bool.cond_true]
    omega
  simp [Label, Part, Fintype.card_sigma, ← pow_add, h, digit]

instance : Nonempty s.Label := by
  apply Fintype.card_pos_iff.mp
  rw [s.card_Label]
  exact Nat.mul_pos s.pos (Nat.pow_pos (by decide))

variable {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]

lemma test_sum_left (T : X →+ Y →+ A) {I : Type} [Fintype I] (f : I → X) (y : Y) :
    T (∑ i, f i) y = ∑ i, T (f i) y := map_sum (T.flip y) f Finset.univ

lemma sum_label (T : X →+ Y →+ A) (f : s.Mark false → X) (g : s.Mark true → Y) :
    (∑ e, T (f (s.mark false e)) (g (s.mark true e))) =
    ∑ d : s.digit, T (∑ p, f ⟨d,p⟩) (∑ q, g ⟨d,q⟩) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [test_sum_left, Fintype.sum_prod_type]
  simp only [mark, map_sum]

lemma test_zero_left (T : X →+ Y →+ A) (y : Y) : T 0 y = 0 := map_zero (T.flip y)

lemma test_stamp (T : X →+ Y →+ A) (d a o t c) (x : X) (y : Y) :
    T (s.stamp d a o t c x) y = s.stamp d a o t c (T x y) := by
  unfold stamp
  split
  · unfold sign
    split
    · exact map_neg (T.flip y) x
    · rfl
  · exact test_zero_left T y

lemma test_mark (T : X →+ Y →+ A) (d a : s.Label) [Decidable (d = a)] (x : X) (y : Y) :
    T (if s.mark false d = s.mark false a then x else 0)
      (if s.mark true d = s.mark true a then y else 0) =
    if d = a then T x y else 0 := by
  simp only [← s.mark_inj d a]
  by_cases h : s.mark false d = s.mark false a
  · by_cases g : s.mark true d = s.mark true a <;> simp [h,g]
  · simp [h]

end Axis

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction
