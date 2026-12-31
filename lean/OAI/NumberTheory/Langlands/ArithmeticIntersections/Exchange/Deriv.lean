module

public import OAI.NumberTheory.Langlands.Length.LengthBasic
public import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.CategoryTheory.Langlands.SwapRight
public import OAI.NumberTheory.Langlands.AcReassociation
public import Mathlib.Tactic.LinearCombination

/-!
# Replication inequality for the swapped derivative

Key idea: in a matrix with constant diagonal rank and tiny off-diagonal ranks,
a factorization through a small object forces the diagonal rank to be small.
Here we replicate a preparation and test over fresh tensor positions of an
arbitrary object Y, sharing one battery. If the test after swapping with a
fresh position has tiny rank, then so does the ordinary test. We implement the
matrix argument iteratively (no finite matrix API needed).

Applied to the derivative of a power, testing from kernel to cokernel, this
controls second differences of ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac}

local notation "sw" x:arg y:arg z:arg => IsoA.hom (tSwapRight x y z)
local notation "α" x:arg y:arg z:arg => IsoA.hom (tAssoc x y z)
local notation "r" => Length.rk (len C)

/-!
## Rank bounds for block matrices
-/

section

open bip

variable [Abel C] [Measured C] {X Y A B P Q : C}

theorem frobenius (a : Mor A X) (f : Mor X Y) (p : Mor Y P) :
    r (a ≫ₐ f) + r (f ≫ₐ p) ≤ r f + r (a ≫ₐ f ≫ₐ p) := by
  have h := (len C).rk_seq_add (a ≫ₐ f) p
  rw [Mor.seq_assoc] at h
  have m : (a ≫ₐ f).range ⊓ p.ker ≤ f.range ⊓ p.ker :=
    inf_le_inf (a.range_seq_le _) le_rfl
  linarith only [h, (len C).rk_seq_add f p, (len C).sb_mono m]

theorem rk_desc_lower (a : Mor A X) (b : Mor B X) (p : Mor X P) :
    r a + r (b ≫ₐ p) ≤ r (desc a b) + r (a ≫ₐ p) := by
  have h := frobenius inl (desc a b) p
  have g := (len C).rk_seq_le_right inr (desc a b ≫ₐ p)
  rw [inl_desc, inl_desc_seq] at h
  rw [inr_desc_seq] at g
  exact (add_le_add le_rfl g).trans h

theorem rk_three (f : Mor X Y) (a : Mor A X) (b : Mor B X) (p : Mor Y P) (q : Mor Y Q)
    (h₁ : a ≫ₐ f ≫ₐ p = 0) (h₂ : b ≫ₐ f ≫ₐ p = 0) (h₃ : a ≫ₐ f ≫ₐ q = 0) :
    r (a ≫ₐ f) + r (f ≫ₐ p) + r (b ≫ₐ f ≫ₐ q) ≤ r f := by
  have z : desc a b ≫ₐ f ≫ₐ p = 0 := by apply ext_out <;> simp [h₁, h₂]
  have h := frobenius (desc a b) f p
  rw [z, Length.rk_zero, desc_seq] at h
  have g := rk_desc_lower (a ≫ₐ f) (b ≫ₐ f) q
  rw [Mor.seq_assoc, Mor.seq_assoc, h₃, Length.rk_zero] at g
  linarith only [h, g]

end

/-!
## Second difference of the ranks of powers
-/

section

variable {X : C}

theorem nsmul_seq {Y Z : C} (n : ℕ) (f : Mor X Y) (g : Mor Y Z) :
    (n • f) ≫ₐ g = n • (f ≫ₐ g) := map_nsmul g.postHom n f

theorem seq_nsmul {Y Z : C} (n : ℕ) (f : Mor X Y) (g : Mor Y Z) :
    f ≫ₐ (n • g) = n • (f ≫ₐ g) := map_nsmul f.preHom n g

theorem pow_step (x : Mor X X) (n : ℕ) : x ^ (n+1) = (x ^ n) ≫ₐ x := pow_succ' x n
theorem pow_step' (x : Mor X X) (n : ℕ) : x ^ (n+1) = x ≫ₐ (x ^ n) := pow_succ x n

variable [Abel C] [Measured C]

/-- Jordan block counter, without normal form. -/
theorem rk_primitive [QLinear C] (x : Mor X X) (k : ℕ) :
    r ((x ^ (k+1)).ker.incl ≫ₐ ((k+1) • x ^ k) ≫ₐ (x ^ (k+1)).range.proj) =
      r (x^k) - 2 * r (x^(k+1)) + r (x^(k+2)) := by
  let z := x ^ k
  let w := x ^ (k+1)
  have ew : w = z ≫ₐ x := pow_step ..
  have l : w.range ≤ z.range := by
    rw [show w = x ≫ₐ z from pow_step' ..]
    exact x.range_seq_le _
  have h : (w.ker.incl ≫ₐ z).range = z.range ⊓ x.ker := by
    rw [ew, Mor.range_seq, Sb.range_incl, Mor.ker_seq, Mor.push_pull, inf_comm]
  have e₀ := (len C).rk_seq_add z x
  have e₁ := (len C).rk_seq_add w x
  have e₂ := (len C).rk_seq_add (w.ker.incl ≫ₐ z) w.range.proj
  rw [← ew] at e₀
  conv_rhs at e₂ => rw [Length.rk, h]
  rw [Sb.ker_proj, h, inf_comm _ w.range, ← inf_assoc, inf_eq_left.mpr l] at e₂
  rw [nsmul_seq, seq_nsmul]
  have strip {A B : C} (f : Mor A B) : r ((k+1) • f) = r f := by
    simpa only [seq_nsmul, Mor.seq_aid] using
      (len C).rk_seq_monic f (QLinear.isIso_nsmul_aid B (k+1) (by omega)).monic
  rw [strip, ← Mor.seq_assoc, pow_step x (k+1)]
  change r ((w.ker.incl ≫ₐ z) ≫ₐ w.range.proj) = r z - 2 * r w + r (w ≫ₐ x)
  linarith only [e₀, e₁, e₂]

end

/-!
## Cross pairing on a battery
-/

section

variable [Tensor C] {B S T U V Y Z : C}

/-- Pair input preparation with a test on a fresh copy via swap. -/
def cross (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) :
    Mor (U ⊗ₒ Y) (V ⊗ₒ S) :=
  f ▷ₐ Y ≫ₐ sw B S Y ≫ₐ g ▷ₐ S

theorem pre_cross (a : Mor Z U) (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) :
    cross (a ≫ₐ f) g = a ▷ₐ Y ≫ₐ cross f g := by
  unfold cross
  rw [wr_seq, Mor.seq_assoc]

theorem cross_post (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) (a : Mor V Z) :
    cross f (g ≫ₐ a) = cross f g ≫ₐ a ▷ₐ S := by
  simp only [cross, wr_seq, Mor.seq_assoc]

theorem add_cross (f f' : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) :
    cross (f + f') g = cross f g + cross f' g := by
  rw [cross, add_tMap, Mor.add_seq]; rfl

theorem cross_adj {D : C}
    (f : Mor U (B ⊗ₒ S)) (d : Mor B D) (g : Mor (D ⊗ₒ Y) V) :
    cross (f ≫ₐ d ▷ₐ S) g = cross f (d ▷ₐ Y ≫ₐ g) := by
  unfold cross
  rw [wr_seq, Mor.seq_assoc, raₐ% tSwapRight_nat, wr_seq]

theorem cross_nat (f : Mor U (B ⊗ₒ S)) (d : Mor S T) (g : Mor (B ⊗ₒ Y) V) :
    cross (f ≫ₐ B ◁ₐ d) g = cross f g ≫ₐ V ◁ₐ d := by
  unfold cross
  rw [wr_seq, Mor.seq_assoc, raₐ% tSwapRight_nat, tMap_aid, wl_seq_wr,
    Mor.seq_assoc, Mor.seq_assoc, wr_seq_wl]

theorem sw_assoc (B S T Y : C) :
    α B S T ▷ₐ Y ≫ₐ sw B (S ⊗ₒ T) Y =
      sw (B ⊗ₒ S) T Y ≫ₐ sw B S Y ▷ₐ T ≫ₐ α _ _ _ := by
  -- cancel both swaps
  apply (tSwapRight (B ⊗ₒ S) Y T).hom_isIso.cancel_left.mp
  rw [raₐ% tSwapRight_invol]
  have h : (sw B Y S ▷ₐ T).IsIso :=
    ((tRight T).iso (tSwapRight B Y S)).hom_isIso
  apply h.cancel_left.mp
  rw [raₐ% tSwapRight_mul, tSwapRight_invol, Mor.seq_aid]
  rw [← Mor.seq_assoc, ← wr_seq, tSwapRight_invol, tMap_aid, Mor.aid_seq]

theorem cross_cyl (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) (T : C) :
    cross (f ▷ₐ T ≫ₐ α _ _ _) g =
      sw U T Y ≫ₐ cross f g ▷ₐ T ≫ₐ α _ _ _ := by
  unfold cross
  rw [wr_seq, Mor.seq_assoc, raₐ% sw_assoc, raₐ% tSwapRight_nat,
    wr_seq, wr_seq, Mor.seq_assoc, Mor.seq_assoc, tAssoc_nat, tMap_aid]

variable [Abel C] [Measured C]

omit [Tensor C] in
theorem rk_pre_iso (e : IsoA S T) (f : Mor T U) :
    r (e.hom ≫ₐ f) = r f := (len C).rk_epic_seq e.hom_isIso.epic _

omit [Tensor C] in
theorem rk_post_iso (f : Mor S T) (e : IsoA T U) :
    r (f ≫ₐ e.hom) = r f := (len C).rk_seq_monic _ e.hom_isIso.monic

theorem cross_desc_bd (f : Mor U (B ⊗ₒ S)) (f' : Mor Z (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) :
    r (cross (bip.desc f f') g) ≤ r (cross f g) + r (cross f' g) := by
  rw [bip.desc, add_cross, pre_cross, pre_cross]
  exact ((len C).rk_add_le _ _).trans
    (add_le_add ((len C).rk_seq_le_right _ _) ((len C).rk_seq_le_right _ _))

theorem rk_cross_nat (f : Mor U (B ⊗ₒ S)) (d : IsoA S T) (g : Mor (B ⊗ₒ Y) V) :
    r (cross (f ≫ₐ B ◁ₐ d.hom) g) = r (cross f g) := by
  rw [cross_nat]
  exact rk_post_iso _ ((tLeft V).iso d)

variable [TensorMeasured C]

theorem rk_wr (f : Mor S T) (Z : C) : r (f ▷ₐ Z) = len C Z * r f :=
  (tRight_scales Z).rk_mul _

theorem rk_cross_cyl (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) (T : C) :
    r (cross (f ▷ₐ T ≫ₐ α _ _ _) g) = len C T * r (cross f g) := by
  rw [cross_cyl, rk_pre_iso, rk_post_iso, rk_wr]

theorem rk_cross_cyl' (f : Mor U (B ⊗ₒ S)) (g : Mor (B ⊗ₒ Y) V) (T : C) :
    r (cross (f ▷ₐ T ≫ₐ sw B S T ≫ₐ α _ _ _) g) = len C T * r (cross f g) := by
  rw [tSwapRight_assoc, ← Mor.seq_assoc, rk_cross_nat, rk_cross_cyl]

end

/-!
## Diagonal replication by disjoint positions
-/

section

variable [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
variable {B S U V Y Z : C}

local notation "d" => len C

variable (f : Mor U (B ⊗ₒ Y)) (g : Mor (B ⊗ₒ Y) V)

private theorem join (h : Mor Z (B ⊗ₒ S)) :
    ∃ (W : C) (j : Mor W (B ⊗ₒ (Y ⊗ₒ S))),
      d Y * r h + d S * r (f ≫ₐ g) ≤ r j + r (cross h g) ∧
      r (cross j g) ≤ d Y * r (cross h g) + d S * r (cross f g) := by
  let a := h ▷ₐ Y ≫ₐ sw _ _ _ ≫ₐ α _ _ _
  let b := f ▷ₐ S ≫ₐ α _ _ _
  refine ⟨_, bip.desc a b, ?_, ?_⟩
  · let p := (tAssoc B Y S).inv ≫ₐ g ▷ₐ S
    have ha : a ≫ₐ p = cross h g := by simp [a, p, cross]
    have hb : b ≫ₐ p = (f ≫ₐ g) ▷ₐ S := by simp [b, p, wr_seq]
    have ra : r a = d Y * r h := by
      unfold a
      rw [← Mor.seq_assoc, rk_post_iso, rk_post_iso, rk_wr]
    simpa only [ra, hb, rk_wr, ha] using rk_desc_lower a b p
  · refine (cross_desc_bd a b g).trans ?_
    unfold a b
    rw [rk_cross_cyl', rk_cross_cyl]

/-- n-step bound with an existing column span represented by h. -/
private theorem potential (hy : 0 < d Y) (n : ℕ) (h : Mor Z (B ⊗ₒ S)) :
    d S * d Y * n * r (f ≫ₐ g) ≤
      (d Y)^2 * (d B * d S - r h) + d Y * n * r (cross h g) +
        d S * (n * ((n:ℝ)-1) / 2) * r (cross f g) := by
  induction n generalizing S Z with
  | zero =>
    have hb := (d).rk_le_tgt h
    rw [len_tObj] at hb
    simpa using mul_nonneg (sq_nonneg (d Y)) (sub_nonneg.mpr hb)
  | succ n ih =>
    obtain ⟨_, j, lo, hi⟩ := join f g h
    have hj := ih j
    rw [len_tObj] at hj
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hy
    linear_combination hj + (d Y)^2 * lo + d Y * n * hi

theorem replicate (hy : 0 < d Y) (n : ℕ) :
    d Y * n * r (f ≫ₐ g) ≤
      (d Y)^2 * d B + (n * ((n:ℝ)-1) / 2) * r (cross f g) := by
  simpa [cross] using potential f g hy n (0 : Mor U (B ⊗ₒ tUnit C))

end

/-!
## The swapped derivative
-/

section

variable [Tensor C] {B Y : C}

/-- Off-diagonal of the power `k+1` after inserting one fresh position.
The monomorphism into `X` is omitted here; `Y`-to-`Y` form. -/
def deriv (x : Mor (B ⊗ₒ Y) (B ⊗ₒ Y)) :
    ℕ → Mor ((B ⊗ₒ Y) ⊗ₒ Y) ((B ⊗ₒ Y) ⊗ₒ Y)
  | 0 => sw B Y Y
  | k+1 => deriv x k ≫ₐ x ▷ₐ Y + (x^(k+1)) ▷ₐ Y ≫ₐ sw B Y Y

open bip

variable [Abel C] [Measured C]

local notation "d" => len C

/-- Closure under sum of the paired factorizations in a common battery. -/
private theorem pack_add {A B U V : C}
    (f : Mor U (A ⊗ₒ Y)) (g : Mor (A ⊗ₒ Y) V)
    (h : Mor U (B ⊗ₒ Y)) (j : Mor (B ⊗ₒ Y) V) :
    ∃ (P : C) (a : Mor U (P ⊗ₒ Y)) (b : Mor (P ⊗ₒ Y) V),
      d P = d A + d B ∧
      a ≫ₐ b = f ≫ₐ g + h ≫ₐ j ∧ cross a b = cross f g + cross h j := by
  let b : Mor (bip A B ⊗ₒ Y) V := fst ▷ₐ Y ≫ₐ g + snd ▷ₐ Y ≫ₐ j
  have l : inl ▷ₐ Y ≫ₐ b = g := by
    simp [b, Mor.seq_add, ← raₐ% wr_seq]
  have rr : inr ▷ₐ Y ≫ₐ b = j := by
    simp [b, Mor.seq_add, ← raₐ% wr_seq]
  refine ⟨_, f ≫ₐ inl ▷ₐ Y + h ≫ₐ inr ▷ₐ Y, b, Length.bip _ _ _, ?_, ?_⟩
  · rw [Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc, l, rr]
  · rw [add_cross, cross_adj, cross_adj, l, rr]

private theorem pack (x : Mor (B ⊗ₒ Y) (B ⊗ₒ Y)) (k : ℕ) :
    ∃ (P : C) (a : Mor (B ⊗ₒ Y) (P ⊗ₒ Y)) (b : Mor (P ⊗ₒ Y) (B ⊗ₒ Y)),
      d P = (k+1:ℝ) * d B ∧
      a ≫ₐ b = (k+1) • x ^ k ∧ cross a b = deriv x k := by
  induction k with
  | zero => exact ⟨B, aid _, aid _, by simp, by simp [Mor.one_def], by simp [cross, deriv]⟩
  | succ k ih =>
    obtain ⟨P, a, b, h, e, g⟩ := ih
    obtain ⟨Q, u, v, len, diag, off⟩ := pack_add a (b ≫ₐ x) (x^(k+1)) (aid _)
    refine ⟨Q, u, v, ?_, ?_, ?_⟩
    · rw [len, h, Nat.cast_succ, add_mul (_+1), one_mul]
    · rw [diag, ← Mor.seq_assoc, e, nsmul_seq, ← pow_step, Mor.seq_aid, ← succ_nsmul]
    · rw [off, cross_post, g, deriv, cross, tMap_aid, Mor.seq_aid]

/-- Rank detected from kernel to cokernel. -/
def pulse (x : Mor (B ⊗ₒ Y) (B ⊗ₒ Y)) (k : ℕ) : ℝ :=
  r ((x^(k+1)).ker.incl ▷ₐ Y ≫ₐ deriv x k ≫ₐ (x^(k+1)).range.proj ▷ₐ Y)

theorem pulse_nonneg (x : Mor (B ⊗ₒ Y) (B ⊗ₒ Y)) (k : ℕ) :
    0 ≤ pulse x k := Length.rk_nonneg _ _

theorem pulse_bounds [TensorMeasured C] [QLinear C]
    (x : Mor (B ⊗ₒ Y) (B ⊗ₒ Y)) (k n : ℕ) (hy : 0 < d Y) :
    d Y * n * (r (x^k) - 2 * r (x^(k+1)) + r (x^(k+2))) ≤
      (d Y)^2 * ((k+1:ℝ) * d B) + (n * ((n:ℝ)-1) / 2) * pulse x k := by
  obtain ⟨P, a, b, h, e, g⟩ := pack x k
  have t := replicate ((x^(k+1)).ker.incl ≫ₐ a) (b ≫ₐ (x^(k+1)).range.proj) hy n
  rw [h, Mor.seq_assoc, ← Mor.seq_assoc a b, e, rk_primitive,
    pre_cross, cross_post, g] at t
  exact t

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange
