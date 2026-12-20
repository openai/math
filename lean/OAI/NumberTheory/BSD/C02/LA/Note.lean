module
public import OAI.NumberTheory.BSD.C02.Silk
public import OAI.NumberTheory.BSD.C02.Time
public import OAI.NumberTheory.BSD.C02.Wall

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02
open scoped Classical RankCircuits
open RankCircuits (Cp)
open Transcendence.Tensor

/-! ### Basic row tensors -/
namespace Silk
variable {S K A B : Type}
variable {I : Type} [Fintype I] [DecidableEq I] {L : I → Type}

/-- Full record of the row at site `s`. -/
abbrev record (K : Type) [Zero K] [One K] (A : Slot) (s : S) : Silk S (A → K) :=
  atom s (fun _ : A => 0) fun i a => if i = a then 1 else 0

/-- Two records at the endpoints of a vertical segment, minus a fee. -/
abbrev staff (K : Type) [MonoidWithZero K] (A : Slot) (t : ℝ) : Silk Arena2 (A → K) :=
  ((record K A 0).prod (record K A (vert t))).bonus
    (-(Real.log (Nat.card A) * t) / 2)

abbrev offset (H : ℝ) (x : Silk Arena2 A) : Silk Arena2 A :=
  x.send (· + wall H)

/-- Contract at horizontal separation H. -/
abbrev cross [Mul K] [AddCommMonoid K] [Fintype A] (H : ℝ)
    (x y : Silk Arena2 (A → K)) : Silk Arena2 K :=
  (x.offset H).join y fun u v => ∑ a, u a * v a

abbrev reindex (x : Silk S (A → K)) (e : A ≃ B) : Silk S (B → K) :=
  x.map fun u b => u (e.symm b)

abbrev kron [Mul K] (x : Silk S (A → K)) (y : Silk S (B → K)) :
    Silk S (A × B → K) :=
  x.join y fun u v a => u a.1 * v a.2

abbrev kronPi [CommMonoid K] (x : (i : I) → Silk S (L i → K)) :
    Silk S ((∀ i, L i) → K) :=
  pi fun i => (x i).map fun u a => u (a i)

lemma val_kronPi [CommMonoid K] (x : (i : I) → Silk S (L i → K))
    (j : ∀ i, (x i).slot) (a : ∀ i, L i) :
    (kronPi x).val j a = ∏ i, (x i).val (j i) (a i) :=
  Finset.prod_apply ..

lemma dilate_record [Zero K] [One K] (R : Slot) (s : S) (r : ℝ)
    [MulAction ℝ S] :
    (record K R s).dilate r = record K R (r • s) := by
  unfold record
  rw [dilate_atom]
  simp

lemma dilate_staff [MonoidWithZero K] (R : Slot) (t r : ℝ) :
    (staff K R t).dilate r = staff K R (r * t) := by
  unfold staff
  rw [dilate_bonus, dilate_prod, dilate_record, dilate_record, smul_zero, ← map_smul, smul_eq_mul]
  congr 1
  ring

lemma dilate_offset (x : Silk Arena2 A) (r H : ℝ) :
    (offset H x).dilate r = offset (r*H) (x.dilate r) := by
  unfold offset dilate
  rw [send_send, send_scale, send_send]
  have : (r • ·) ∘ (· + wall H) = (· + wall (r*H)) ∘ (r • ·) := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, smul_add, ← map_smul, smul_eq_mul]
  rw [this]

lemma dilate_cross [Mul K] [AddCommMonoid K] [Fintype A] (x y : Silk Arena2 (A → K))
    (r H : ℝ) :
    (cross H x y).dilate r = cross (r*H) (x.dilate r) (y.dilate r) := by
  unfold cross
  rw [dilate_join, dilate_offset]

lemma dilate_kron [MulAction ℝ S] [Mul K] (x : Silk S (A → K))
    (y : Silk S (B → K)) (r : ℝ) :
    (x.kron y).dilate r = (x.dilate r).kron (y.dilate r) :=
  dilate_join ..

lemma dilate_kronPi [MulAction ℝ S] [CommMonoid K]
    (x : (i : I) → Silk S (L i → K)) (r : ℝ) :
    (kronPi x).dilate r = kronPi fun i => (x i).dilate r :=
  dilate_pi ..

/-! Two useful rank hypotheses -/

/-- The row tensor has slots for each standard basis vector. -/
def Free [Zero K] [One K] (x : Silk S (A → K)) : Prop :=
  ∀ a, ∃ i, ∀ b, x.val i b = if a = b then 1 else 0

/-- The row tensor reveals the row at site s. -/
def Holds [Zero K] (x : Silk S (A → K)) (s : S) : Prop :=
  ∀ ⦃i j a b⦄, x.loc.rel s i j → x.val i a ≠ 0 → x.val j b ≠ 0 → a = b

lemma free_record [Zero K] [One K] (R : Slot) (s : S) :
    (record K R s).Free :=
  fun a => ⟨a, fun _ => rfl⟩

lemma holds_record [Zero K] [One K] (R : Slot) (s : S) :
    (record K R s).Holds s := by
  intro i j a b h hi hj
  have e : i = j := h rfl
  simp at hi hj
  grind

section
variable [Zero K] [One K] {x : Silk S (A → K)}

lemma Free.reindex (hx : x.Free) (e : A ≃ B) : (x.reindex e).Free := by
  intro b
  obtain ⟨i, hi⟩ := hx (e.symm b)
  refine ⟨i, fun c => ?_⟩
  change x.val i (e.symm c) = _
  rw [hi]
  simp

omit [One K] in
lemma Holds.reindex {s : S} (hx : x.Holds s) (e : A ≃ B) : (x.reindex e).Holds s :=
  fun _ _ _ _ h hi hj => e.symm.injective (hx h hi hj)

lemma Free.dilate [SMul ℝ S] (hx : x.Free) (r : ℝ) : (x.dilate r).Free := hx

omit [One K] in
lemma Holds.dilate [SMul ℝ S] {s : S} (hx : x.Holds s) (r : ℝ) :
    (x.dilate r).Holds (r • s) :=
  fun _ _ _ _ h hi hj => hx (h _ rfl) hi hj

end

section
variable [MonoidWithZero K] {x y : Silk S (A → K)}

lemma Free.prod_of (hx : x.Free) (hy : ∀ a, ∃ i, y.val i a = 1) :
    (x.prod y).Free := by
  intro a
  obtain ⟨i, hi⟩ := hx a
  obtain ⟨j, hj⟩ := hy a
  refine ⟨(i,j), fun b => ?_⟩
  change x.val i b * y.val j b = _
  rw [hi]
  split_ifs with h
  · subst b
    rw [hj, one_mul]
  · rw [zero_mul]

lemma Free.exists_one (hx : x.Free) (a : A) : ∃ i, x.val i a = 1 :=
  let ⟨i,h⟩ := hx a
  ⟨i, by rw [h, ite_eq_left rfl]⟩

lemma Free.prod (hx : x.Free) (hy : y.Free) : (x.prod y).Free :=
  hx.prod_of hy.exists_one

lemma Holds.prod_left {s : S} (hx : x.Holds s) (y : Silk S (A → K)) :
    (x.prod y).Holds s :=
  fun _ _ _ _ h hi hj => hx h.1 (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj)

lemma free_staff (R : Slot) (t : ℝ) : (staff K R t).Free :=
  (free_record _ _).prod (free_record _ _)

lemma holds_staff (R : Slot) (t : ℝ) : (staff K R t).Holds 0 :=
  (holds_record ..).prod_left _

lemma Free.kron (hx : x.Free) {y : Silk S (B → K)} (hy : y.Free) : (x.kron y).Free := by
  rintro ⟨a,b⟩
  obtain ⟨i, hi⟩ := hx a
  obtain ⟨j, hj⟩ := hy b
  refine ⟨(i,j), ?_⟩
  rintro ⟨a',b'⟩
  change x.val i a' * y.val j b' = _
  by_cases h : a = a' <;> simp [hi, hj, h]

lemma Holds.kron {s : S} (hx : x.Holds s) {y : Silk S (B → K)} (hy : y.Holds s) :
    (x.kron y).Holds s :=
  fun _ _ _ _ h hi hj => Prod.ext
    (hx h.1 (left_ne_zero_of_mul hi) (left_ne_zero_of_mul hj))
    (hy h.2 (right_ne_zero_of_mul hi) (right_ne_zero_of_mul hj))

end

lemma Free.kronPi [CommMonoidWithZero K] {x : (i : I) → Silk S (L i → K)}
    (hx : ∀ i, (x i).Free) : (kronPi x).Free := by
  intro a
  choose j hj using fun i => hx i (a i)
  refine ⟨j, fun b => ?_⟩
  rw [val_kronPi]
  simp [hj, Finset.prod_ite_zero, funext_iff]

lemma Holds.kronPi [CommMonoidWithZero K] {s : S} {x : (i : I) → Silk S (L i → K)}
    (hx : ∀ i, (x i).Holds s) : (kronPi x).Holds s := by
  intro j k a b h hj hk
  rw [val_kronPi] at hj hk
  funext i
  apply hx i (h i)
  · intro e; exact hj (Finset.prod_eq_zero (Finset.mem_univ i) e)
  · intro e; exact hk (Finset.prod_eq_zero (Finset.mem_univ i) e)

lemma Free.cross_ne_zero [Semiring K] [Nontrivial K] [Fintype A] [Nonempty A]
    {x y : Silk Arena2 (A → K)} (hx : x.Free) (hy : y.Free) (H : ℝ) :
    (cross H x y).val ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, hi⟩ := hx a
  obtain ⟨j, hj⟩ := hy.exists_one a
  intro h
  have h0 : ∑ b, x.val i b * y.val j b = 0 := congrFun h (i,j)
  simp [hi, hj] at h0

end Silk

abbrev Note (p : Nat.Primes) (A : Row ℕ+) :=
  (n : ℕ+) → ℕ+ → ℕ+ → Silk Arena2 (A n → Cp p)

namespace Note

open Filter
variable {p : Nat.Primes} {A B : Row ℕ+}

abbrev reindex (x : Note p A) (e : Row.Iso A B) : Note p B :=
  fun n d t => (x n d t).reindex (e n)

abbrev prod (x : Note p A) (y : Note p B) : Note p (A * B) :=
  fun n d t => (x n d t).kron (y n d t)

abbrev dilate (x : Note p A) (r : ℝ) : Note p A :=
  fun n d t => (x n d t).dilate r

section
variable (p A)

abbrev origin : Note p A :=
  fun n _ _ => Silk.record _ (A n) 0

abbrev staff (h : ℝ) : Note p A :=
  fun n d _ => Silk.staff _ (A n) (n * h / d)

lemma dilate_origin (r : ℝ) : (origin p A).dilate r = origin p A := by
  unfold dilate origin
  simp [Silk.dilate_record]

lemma dilate_staff (h r : ℝ) :
    (staff p A h).dilate r = staff p A (r*h) := by
  unfold dilate staff
  funext n d t
  rw [Silk.dilate_staff]
  congr 1
  ring

end

lemma dilate_prod (x : Note p A) (y : Note p B) (r : ℝ) :
    (x.prod y).dilate r = (x.dilate r).prod (y.dilate r) := by
  funext n d t
  exact Silk.dilate_kron ..

lemma dilate_one (x : Note p A) : x.dilate 1 = x := by
  funext n d t
  exact Silk.dilate_one ..

lemma dilate_dilate (x : Note p A) (r s : ℝ) :
    (x.dilate r).dilate s = x.dilate (s*r) := by
  funext n d t
  exact Silk.dilate_dilate ..

/-- Full rank, record, and placement bound. -/
structure Fits (x : Note p A) : Prop where
  free (n d t) : (x n d t).Free
  holds (n d t) : (x n d t).Holds 0
  small : ∃ C : ℝ, ∀ᶠ n in divF, ∀ d t s, s ∈ (x n d t).loc.supp →
    ‖s‖ ≤ C * (n : ℝ)^40

variable {x : Note p A}

lemma Fits.reindex (hx : x.Fits) (e : Row.Iso A B) : (x.reindex e).Fits where
  free n d t := (hx.free n d t).reindex _
  holds n d t := (hx.holds n d t).reindex _
  small := hx.small

lemma Fits.prod {y : Note p B} (hx : x.Fits) (hy : y.Fits) : (x.prod y).Fits where
  free n d t := (hx.free n d t).kron (hy.free n d t)
  holds n d t := (hx.holds n d t).kron (hy.holds n d t)
  small := by
    obtain ⟨C,hC⟩ := hx.small
    obtain ⟨D,hD⟩ := hy.small
    refine ⟨max C D, ?_⟩
    filter_upwards [hC,hD] with n hC hD d t s hs
    rcases (x n d t).loc.supp_prod (y n d t).loc hs with h | h
    · exact (hC _ _ _ h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (hD _ _ _ h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

lemma Fits.dilate (hx : x.Fits) (r : ℝ) : (x.dilate r).Fits where
  free n d t := (hx.free n d t).dilate r
  holds n d t := by simpa only [smul_zero] using (hx.holds n d t).dilate r
  small := by
    obtain ⟨C,hC⟩ := hx.small
    refine ⟨‖r‖*C, ?_⟩
    filter_upwards [hC] with n hn d t s hs
    change s ∈ ((x n d t).loc.map _).supp at hs
    rw [Layout.supp_map] at hs
    obtain ⟨s',hs',rfl⟩ := hs
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hn _ _ _ hs') (norm_nonneg r)

variable (p A)

lemma fits_origin : (origin p A).Fits where
  free _ _ _ := Silk.free_record _ _
  holds _ _ _ := Silk.holds_record ..
  small := by
    refine ⟨0, .of_forall fun n d t s hs => ?_⟩
    have : s = 0 := Layout.supp_atom _ _ hs
    simp [this]

lemma fits_staff (h : ℝ) : (staff p A h).Fits where
  free _ _ _ := Silk.free_staff _ _
  holds _ _ _ := Silk.holds_staff ..
  small := by
    refine ⟨|h|, .of_forall fun n d t s hs => ?_⟩
    rcases Layout.supp_prod (Layout.atom 0 (A n))
      (Layout.atom (vert (n*h/d)) (A n)) hs with h' | h'
    · rw [show s = 0 from Layout.supp_atom _ _ h', norm_zero]
      positivity
    rw [show s = vert (n*h/d) from Layout.supp_atom _ _ h',
      LinearIsometry.norm_map, Real.norm_eq_abs, abs_div, abs_mul]
    have hn : (1:ℝ) ≤ n := by exact_mod_cast n.pos
    have hd : (1:ℝ) ≤ d := by exact_mod_cast d.pos
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)), abs_of_pos (by positivity : 0 < (d:ℝ)),
      mul_comm (n:ℝ)]
    exact (div_le_self (by positivity) hd).trans <|
      mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (abs_nonneg _)

end Note
end OAI.NumberTheory.BSD.C02
