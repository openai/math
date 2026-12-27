module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.Hot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cube
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Frac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Rays

/-!
F.5. Arrange the simultaneous digit blocks in a common cut;
their ringing gives distance to step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World

open Info Labels

/-- Digit blocks with common end location (-d). -/
structure DigitCut (I : Type) where
  d : ℕ
  p : I → ℕ
  n : ℕ
  wide : ∀ i, d + p i ≤ n

namespace DigitCut

variable {I : Type} (D : DigitCut I)

abbrev band := window I D.n
def low (i : I) : Band := ⟨-D.n,-(D.d:ℤ)-D.p i,by have := D.wide i; omega⟩
def rest (i : I) : Band := ⟨-(D.d:ℤ)-D.p i,D.n,by omega⟩
def digit (i : I) : Band := ⟨-(D.d:ℤ)-D.p i,-D.d,by omega⟩
def high (_ : I) : Band := ⟨-D.d,D.n,by omega⟩


theorem below : Split D.band D.low D.rest := fun _ => ⟨rfl,rfl,rfl⟩
theorem above : Split D.rest D.digit D.high := fun _ => ⟨rfl,rfl,rfl⟩

def e : Labels D.band ≃ (Labels D.low × Labels D.high) × Labels D.digit :=
  (D.below.equiv.trans
    ((Equiv.refl _).prodCongr (D.above.equiv.trans (Equiv.prodComm ..)))).trans
      (Equiv.prodAssoc ..).symm

def left (a : Labels D.band) := (D.e a).1.1
def right (a : Labels D.band) := (D.e a).1.2
def key (a : Labels D.band) := (D.e a).2

def rem (a : Labels D.band) (i : I) :=
  frac D.low (D.left a) i + frac D.high (D.right a) i

theorem frac_eq (a) (i) :
    frac D.band a i = frac D.digit (D.key a) i + D.rem a i := by
  rw [D.below.frac_eq, D.above.frac_eq, Pi.add_apply, Pi.add_apply, add_left_comm]
  rfl

theorem rem_le (a i) : ‖(D.rem a i : ℂ)‖ ≤ 1 := by
  have hn : 0 ≤ D.rem a i := add_nonneg (frac_nonneg ..) (frac_nonneg ..)
  rw [Complex.norm_of_nonneg hn]
  exact (le_add_of_nonneg_left (frac_nonneg D.digit (D.key a) i)).trans
    ((D.frac_eq a i).symm.trans_le (frac_lt_one _ _ _).le)

theorem size (i) : (D.digit i).size = 2^D.p i := by
  simp [digit,Band.size,Band.width]

theorem bits_eq [Fintype I] : bits (Labels D.digit) = (∑ i, (D.p i:ℝ)) * Real.log 2 := by
  simp [bits,log_card,digit,lo,hi,finsum_eq_sum_of_fintype]

theorem frac_num (j : Labels D.digit) (i) :
    (frac D.digit j i : ℂ) = (2^D.d)⁻¹ * ((j i).val / ((D.digit i).size:ℂ)) := by
  rw [frac_apply, Band.frac_nonpos_band (by simp [digit]), Band.decode, congrArg (Nat.cast (R:=ℂ)) (D.size i),
    show (D.digit i).lo = -(D.d:ℤ)+ -(D.p i : ℤ) from rfl, zpow_add₀ (by norm_num)]
  simp only [zpow_neg,zpow_natCast]
  push_cast
  ring


theorem trivial_key (i) (h : D.p i = 0) : Subsingleton (D.digit i).Label :=
  Band.label_subsingleton _ (by simp [digit,h])

theorem frac_trivial (a i) (h : D.p i = 0) :
    frac D.band a i = D.rem a i := by
  have := D.trivial_key _ h
  rw [D.frac_eq, frac_apply, Subsingleton.elim (D.key a i) 0, Band.frac_zero, zero_add]

theorem determines_rem (i) :
    Determines (fun a => (D.e a).1) (fun a => (D.rem a i : ℂ)) := by
  intro a b h
  simp only [rem,left,right,h]

theorem left_rem (hd : D.d = 0) (i) :
    Determines D.left (fun a => (D.rem a i : ℂ)) := by
  intro a b h
  have z (j) : frac D.high j i = 0 := Band.frac_nonneg_band (by simp [high,hd]) _
  simp only [rem,h,z]

variable {S : World} [Fintype I]

theorem step :
    S.stepBand .unit D.band (-D.d) = S.read D.right 0 1 := by
  obtain ⟨b,h,_⟩ := D.below.assoc' D.above
  rw [Sky.stepBand_eq _ (-D.d) h rfl, Sky.stack]
  have er : D.right = fun a => (h.equiv a).2 :=
    funext (extract_comp D.above.right)
  rw [er, ← Sky.perm_symm_perm h.equiv (S.read _ _ _), S.perm_read_pre Prod.snd _ zero_le_one,
    S.read_snd _ _ zero_le_one]
  rfl


variable {x : S.Sky (Labels D.band)}

def weight (x : S.Sky (Labels D.band)) (i) :=
  8 * (x.test (fun a => frac D.band a i) + 9)

theorem left_rings_one (hx : x.Lower 0) (hd : D.d = 0)
    (i) (hp : 2^D.p i ≤ S.k) :
    x.Rings D.left (fun a => D.key a i) (D.weight x i) := by
  unfold weight
  rw [← mul_one (9:ℝ)]
  apply hx.rings_basic (z:=1) _ _ (D.left_rem hd i) le_rfl (fun a => D.rem_le ..)
  · rw [D.size, norm_one, mul_one]; exact_mod_cast hp
  · intro a
    rw [D.frac_eq, Complex.ofReal_add,D.frac_num,hd,pow_zero,inv_one]


theorem left_rings (hx : x.Lower 0) (hd : D.d = 0)
    (hp : ∀ i, 2^D.p i ≤ S.k) :
    x.Rings D.left D.key (2 * ∑ i, D.weight x i) :=
  .pi _ fun i => D.left_rings_one hx hd i (hp i)

theorem dist_left {c : ℝ} (h : x.Rings D.left D.key c) (hd : D.d = 0) :
    √(bits (Labels D.digit)) ≤ dist x (S.stepBand .unit D.band 0) + c := by
  rw [show (0:ℤ) = -(D.d:ℤ) by simp [hd], D.step]
  exact h.dist D.e Prod.snd Prod.fst

def toll (x : S.Sky (Labels D.band)) (N : ℕ) (i) :=
  N * (x.test (fun a => frac D.band a i) + 9 + 24)

theorem dist_amp (hx : x.Lower 0) (hs : Sky.HasSpecial S)
    {b N : ℕ} (hb : 0 < b) (hN : ∀ i, 2^D.p i ≤ b^N)
    (hd : ∀ i, 2^D.p i * (b:ℝ) * (D.d+1) ≤ S.k) :
    √(bits (Labels D.digit)) ≤ dist x (S.stepBand .unit D.band (-D.d)) + 2 * ∑ i, D.toll x N i := by
  rw [D.step]
  apply Sky.Rings.dist D.e Prod.snd id
  refine .pi _ fun i => ?_
  rw [toll, ← mul_one (9:ℝ)]
  apply hx.rings_amp (z:=(2^D.d)⁻¹) (d:=D.d) hs hb _ _ _ _
    (D.determines_rem i) le_rfl (fun a => D.rem_le ..)
  · rw [D.size]; exact hN i
  · rw [D.size]; push_cast; exact hd i
  · simp
  · intro a
    rw [D.frac_eq,Complex.ofReal_add,D.frac_num]
    rfl

end DigitCut

namespace DigitCut

variable {S : World} (D : DigitCut (Fin 2)) {x : S.Sky (Labels D.band)}

theorem dist_ell (hx : x.Lower 0) (hd : D.d = 0)
    (hp : 2^D.p 0 ≤ S.k) (ht : D.p 1 = 0) (τ : ℂ) :
    let q := fun a => (frac D.band a 0:ℂ) + τ * (frac D.band a 1:ℂ)
    √(bits (Labels D.digit)) ≤ dist x (S.stepBand .unit D.band 0) +
      16 * (x.test q + 9 * (1 + ‖τ‖)) := by
  intro q
  let c := 8 * (x.test q + 9 * (1 + ‖τ‖))
  let costs (i : Fin 2) := if i = 0 then c else 0
  rw [show 16 * _ = 2 * ∑ i, costs i from show 16 * (x.test q + 9*(1+‖τ‖)) = _ by
    simp [costs,c]; ring]
  refine D.dist_left (.pi _ ?_) hd
  intro i
  fin_cases i
  · change x.Rings _ (fun a => D.key a 0) c
    let r (a) := (D.rem a 0 : ℂ) + τ * D.rem a 1
    refine hx.rings_basic (z:=1) (r:=r) ?_ ?_ ?_ (by simp) ?_
    · rw [D.size, norm_one, mul_one]; exact_mod_cast hp
    · intro a
      unfold q r
      rw [D.frac_trivial a _ ht, D.frac_eq, Complex.ofReal_add,D.frac_num,hd]
      simp only [pow_zero,inv_one,add_assoc]
    · intro a b e
      exact congrArg₂ (·+·) (D.left_rem hd 0 e) (congrArg (τ * ·) (D.left_rem hd 1 e))
    · intro a
      refine (norm_add_le ..).trans (add_le_add (D.rem_le ..) ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (D.rem_le ..)
  · have := D.trivial_key _ ht
    change x.Rings _ (fun a => D.key a 1) 0
    exact Sky.rings_triv

end DigitCut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World
