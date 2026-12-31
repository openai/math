module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Sample.Match
public import Mathlib.Algebra.Order.Round

/-!
# Framed grids

Templates for individual samples. Present a lattice (working in an ideal;
scaled coordinates chosen elsewhere), with axes given by a basis of the
sublattice over the sample prime w. Cut out those points whose coordinates
round to [0,N), giving a box indexed by the rounded coordinates and residue
mod w. Apply an integer system of linear forms to those coordinates, round
and reduce mod N to hash. We arrange that the system reduces mod N to
identity onto half the target. With two such samples for the two halves and
the same prime we have cross separation by construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField Function

variable {ι : Type} {N : ℕ}

def nearest (x : ι → ℝ) : ι → ℤ := fun i => round (x i)

def vec : (ι → ℤ) →+ ι → ℝ where
  toFun k i := k i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def residue (N : ℕ) : (ι → ℤ) →+ ι → ZMod N where
  toFun k i := k i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def liftVec (k : ι → ZMod N) : ι → ℤ := fun i => (k i).val

lemma vec_apply (k : ι → ℤ) (i) : vec k i = k i := rfl
lemma residue_apply (N : ℕ) (k : ι → ℤ) (i) : residue N k i = k i := rfl

lemma residue_liftVec [NeZero N] (k : ι → ZMod N) : residue N (liftVec k) = k := by
  ext; simp [residue_apply, liftVec]

lemma nearest_translate (x : ι → ℝ) (k : ι → ℤ) :
    nearest (x + vec k) = nearest x + k :=
  funext fun i => round_add_intCast (x i) (k i)

lemma eq_translate {x y : ι → ℝ} {k} (h : x - y = vec k) :
    nearest x - nearest y = k := by
  rw [sub_eq_iff_eq_add.mp h, add_comm, nearest_translate]
  abel

variable [Fintype ι]

lemma nearest_error (x : ι → ℝ) : ‖x - vec (nearest x)‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => abs_sub_round _

lemma norm_lift [NeZero N] (k : ι → ZMod N) : ‖vec (liftVec k)‖ ≤ N - 1 := by
  have h : (0 : ℝ) ≤ N - 1 := sub_nonneg.mpr (by exact_mod_cast NeZero.one_le)
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
  rw [vec_apply, liftVec, Int.cast_natCast, Real.norm_of_nonneg (by positivity)]
  exact le_sub_iff_add_le.mpr (by exact_mod_cast (k i).val_lt)

abbrev output (ι : Type) [Fintype ι] (N : ℕ) [NeZero N] : ALab finiteKit :=
  .ofFinite (Bool × ι → ZMod N)

/-- Integral matrix reducing mod N to identity onto the b slice. -/
structure Code (ι : Type) [Fintype ι] (N : ℕ) (b : Bool) where
  M : (ι → ℝ) →L[ℝ] (Bool × ι → ℝ)
  integral (k : ι → ℤ) :
    ∃ k' : Bool × ι → ℤ, M (vec k) = vec k' ∧
      ∀ c i, residue N k' (c,i) = if c = b then residue N k i else 0

variable {F : Type} [Field F] [NumberField F]

abbrev Q (w : FinPlace F) := 𝓞 F ⧸ w.asIdeal
abbrev red (w : FinPlace F) := Ideal.Quotient.mk w.asIdeal

lemma card_Q (w : FinPlace F) : Nat.card (Q w) = w.q := rfl

/-- A lattice framed at w. -/
structure Frame (ι : Type) (w : FinPlace F) where
  I : Ideal (𝓞 F)
  x : 𝓞 F →+ ι → ℝ
  inj : Injective x
  covers (r : Q w) : ∃ y ∈ I, red w y = r
  integer (y) : y ∈ I → red w y = 0 → ∃ k, x y = vec k
  lattice (k : ι → ℤ) : ∃ y ∈ I, red w y = 0 ∧ x y = vec k

namespace Frame

variable {w : FinPlace F} (T : Frame ι w)

omit [Fintype ι] in
lemma eq_of_keys {y z} (hy : y ∈ T.I) (hz : z ∈ T.I) (hr : red w y = red w z)
    (hx : nearest (T.x y) = nearest (T.x z)) : y = z := by
  obtain ⟨k,hk⟩ := T.integer _ (T.I.sub_mem hy hz) (by rw [map_sub, hr, sub_self])
  rw [map_sub] at hk
  rw [← eq_translate hk, hx, sub_self, map_zero] at hk
  exact T.inj (sub_eq_zero.mp hk)

omit [Fintype ι] in
lemma keys (r : Q w) (n : ι → ℤ) :
    ∃ y ∈ T.I, red w y = r ∧ nearest (T.x y) = n := by
  obtain ⟨z,hz,rfl⟩ := T.covers r
  obtain ⟨y,hy,hr,hx⟩ := T.lattice (n - nearest (T.x z))
  exact ⟨z + y,T.I.add_mem hz hy,by simp [hr],by rw [map_add, hx, nearest_translate]; abel⟩

abbrev Cells (ι : Type) (w : FinPlace F) (N : ℕ) := Q w × (ι → ZMod N)

def letter (a : Cells ι w N) := (T.keys a.1 (liftVec a.2)).choose

section
omit [Fintype ι]

variable (a : Cells ι w N)

lemma mem : T.letter a ∈ T.I :=
  (T.keys ..).choose_spec.1

lemma red_letter : red w (T.letter a) = a.1 :=
  (T.keys ..).choose_spec.2.1

lemma nearest_letter : nearest (T.x (T.letter a)) = liftVec a.2 :=
  (T.keys ..).choose_spec.2.2

lemma letter_injective [NeZero N] : Injective (T.letter (N := N)) := by
  intro x y e
  refine Prod.ext (by rw [← T.red_letter, ← T.red_letter, e]) ?_
  rw [← residue_liftVec x.2, ← residue_liftVec y.2, ← T.nearest_letter, ← T.nearest_letter, e]

lemma mem_print {y} {v : ι → ZMod N} (hy : y ∈ T.I) (hx : nearest (T.x y) = liftVec v) :
    ∃ a : Cells ι w N, T.letter a = y :=
  ⟨(red w y,v), T.eq_of_keys (T.mem _) hy (T.red_letter _) ((T.nearest_letter _).trans hx.symm)⟩

end

variable [NeZero N]

lemma bound_letter (a : Cells ι w N) : ‖T.x (T.letter a)‖ ≤ (N : ℝ) := by
  have h := nearest_error (T.x (T.letter a))
  rw [T.nearest_letter] at h
  linarith [norm_lift a.2, norm_le_norm_sub_add (T.x (T.letter a)) (vec (liftVec a.2))]

lemma card_cells :
    Nat.card (Cells ι w N) = w.q * N ^ Fintype.card ι := by
  rw [Nat.card_prod, card_Q, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card]

omit [NeZero N] [Fintype ι] in
lemma uniformMod :
    UniformMod (T.letter (N := N)) w 1 := by
  let P (J : Ideal (𝓞 F)) := Equip fun a => Ideal.Quotient.mk J (T.letter (N := N) a)
  change P (w.asIdeal ^ 1)
  rw [pow_one]
  change Equip fun a => red w (T.letter a)
  simp_rw [T.red_letter]
  exact Equip.prod_fst

variable {b : Bool} (c : Code ι N b)

/-- The sample determined by a frame and code. -/
abbrev grid : Sample F (output ι N) where
  A := .ofFinite (Cells ι w N)
  y := T.letter
  hash a := residue N (nearest (c.M (T.x (T.letter a))))

lemma amount : (T.grid c).amount = w.q * (N : ℝ) ^ Fintype.card ι := by
  unfold Sample.amount
  change (Nat.card (Cells ι w N) : ℝ) = _
  rw [card_cells]
  push_cast
  rfl

lemma ready {L : ℝ} (h : L ≤ Real.log w.q) : (T.grid c).Ready L w :=
  ⟨h, T.uniformMod⟩

lemma hash_sub (a d : Cells ι w N) (h : a.1 = d.1) (b' : Bool) (i : ι) :
    ((T.grid c).hash a - (T.grid c).hash d) (b',i) =
      if b' = b then a.2 i - d.2 i else 0 := by
  obtain ⟨k,hk⟩ := T.integer _
    (T.I.sub_mem (T.mem a) (T.mem d)) (by simp [T.red_letter, h])
  rw [map_sub] at hk
  obtain ⟨l,hl,he⟩ := c.integral k
  rw [← hk, map_sub] at hl
  change (residue N _ - residue N _ : Bool × ι → ZMod N) (b',i) = _
  rw [← map_sub, eq_translate hl, he, ← eq_translate hk, T.nearest_letter, T.nearest_letter,
    map_sub, residue_liftVec, residue_liftVec]
  rfl

lemma card_output : Nat.card (output ι N) = (N ^ Fintype.card ι)^2 := by
  change Nat.card (Bool × ι → ZMod N) = _
  rw [Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
    mul_comm, pow_mul]

lemma cross (T U : Frame ι w) (c : Code ι N false) (d : Code ι N true)
    {L : ℝ} (h : L ≤ Real.log w.q) : (T.grid c).Cross (U.grid d) L w := by
  refine ⟨T.ready c h, U.ready d h, ?_⟩
  let P (J : Ideal (𝓞 F)) :=
    Bijective fun p : Cells ι w N × Cells ι w N =>
      ((Ideal.Quotient.mk J (T.letter p.1), Ideal.Quotient.mk J (U.letter p.2)),
        (T.grid c).hash p.1 - (U.grid d).hash p.2)
  change P (w.asIdeal ^ 1)
  rw [pow_one]
  change Bijective fun p : Cells ι w N × Cells ι w N =>
    ((red w (T.letter p.1), red w (U.letter p.2)), _)
  simp_rw [T.red_letter,U.red_letter]
  classical
  let := Fintype.ofFinite (Q w)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    obtain ⟨⟨hab,hxy⟩,he⟩ := Prod.mk.inj he |>.imp Prod.mk.inj id
    have eq : (T.grid c).hash a - (T.grid c).hash b =
        (U.grid d).hash x - (U.grid d).hash y := by
      rw [sub_eq_iff_eq_add, ← sub_add_cancel ((T.grid c).hash a) ((U.grid d).hash x), he]
      abel
    refine Prod.ext (Prod.ext hab (funext fun i => ?_)) (Prod.ext hxy (funext fun i => ?_))
    · simpa [T.hash_sub c a b hab, U.hash_sub d x y hxy, sub_eq_zero] using congrFun eq (false,i)
    · simpa [T.hash_sub c a b hab, U.hash_sub d x y hxy, sub_eq_zero] using congrFun eq.symm (true,i)
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, card_cells,
      Nat.card_prod, Nat.card_prod, card_Q, card_output]
    ring

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
