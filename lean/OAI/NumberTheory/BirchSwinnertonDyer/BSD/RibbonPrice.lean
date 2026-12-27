module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Skin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.Seam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place.Size

/-! The price of clearing a leaf pin.

The price below is an explicit choice, **not** optimal. It is
homogeneous, and depends only on the spoke (and on the place).
It will be used as a root guard against leaf pin contact in
integral slot calculations.

We do not enforce zero price for a zero pin: to omit a guard in
that case use `Spoke.toll`, useful for leaf width changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace Place

/-- Log-size of a rational place. -/
def logSize (v : Place ℚ) : ℝ := Real.log v.size

def two : Place ℚ := .finite (⟨2, Nat.prime_two⟩ : Nat.Primes)

def three : Place ℚ := .finite (⟨3, Nat.prime_three⟩ : Nat.Primes)

@[simp] lemma size_two : size two = 2 := rfl

@[simp] lemma size_three : size three = 3 := rfl

lemma two_ne_three : two ≠ three := by intro h; simpa using congrArg size h

@[simp] lemma infinite_ne_two (v) : Place.infinite v ≠ two := nofun

@[simp] lemma infinite_ne_three (v) : Place.infinite v ≠ three := nofun

lemma logSize_nonneg (v) : 0 ≤ logSize v := by
  apply Real.log_nonneg
  exact_mod_cast v.size_pos

lemma two_or_three (v) : ∃ a, (a = two ∨ a = three) ∧ a ≠ v := by
  by_cases h : two = v
  · exact ⟨_,.inr rfl,h ▸ two_ne_three.symm⟩
  exact ⟨_,.inl rfl,h⟩

open Classical in
/-- A standard small prime different from v. -/
def spare (v : Place ℚ) : Place ℚ := if v = two then three else two

lemma spare_eq (v) : spare v = two ∨ spare v = three := by unfold spare; split <;> simp

lemma size_spare (v) : (spare v).size ≤ 3 := by rcases spare_eq v with h|h <;> simp [h]

@[simp] lemma spare_ne (v) : spare v ≠ v := by
  unfold spare
  split
  · subst v; exact two_ne_three.symm
  exact Ne.symm ‹_›

@[simp] lemma spare_two : spare two = three := by simp [spare]

lemma spare_of_ne {v} (h : v ≠ two) : spare v = two := by simp [spare,h]

lemma two_spares (v) : ∃ p q : Place ℚ, p.size ≤ 3 ∧ q.size ≤ 3 ∧ p ≠ q ∧ p ≠ v ∧ q ≠ v := by
  rcases v with v|v
  · exact ⟨spare (.finite v),.infinite ratInf,size_spare _,by simp,
      by rcases spare_eq (.finite v) with h|h <;> rw [h] <;> exact nofun,spare_ne _,nofun⟩
  · exact ⟨two,three, by simp, by simp,two_ne_three,nofun,nofun⟩

end Place

namespace P2.Seam

/-- Price for a guard against a leaf pin of duration s. Need time support ≤ b. -/
def price (p : Seam) (b : ℝ) (v : Place ℚ) (s : ℝ) : ℝ :=
  Real.exp b * (s + 2 * p.skin * (1 + v.logSize))

variable (p : Seam) (b : ℝ) (v : Place ℚ) {s : ℝ}

lemma price_nonneg (h : 0 ≤ s) : 0 ≤ p.price b v s := by
  unfold price
  have := p.skin_nonneg
  have := v.logSize_nonneg
  positivity

lemma price_mono {v v' : Place ℚ} {s s' : ℝ} (hv : v.size ≤ v'.size) (hs : s ≤ s') :
    p.price b v s ≤ p.price b v' s' := by
  have := p.skin_nonneg
  have hp : 0 < (v.size : ℝ) := by exact_mod_cast v.size_pos
  unfold price Place.logSize
  gcongr

lemma price_smul {z : ℝ} (hz : 0 < z) (s) :
    (z • p).price b v (z * s) = z * p.price b v s := by
  rw [price, price, skin_smul _ hz]
  ring

end P2.Seam

namespace P4.Spoke

variable (w : Spoke)

/-- Price for a leaf pin on this spoke. -/
def price (v : Place ℚ) (s : ℝ) : ℝ := w.seam.price w.hi v s

/-- Reverse price for a root pin on this spoke. -/
def revPrice (v : Place ℚ) (s : ℝ) : ℝ :=
  w.seam.transpose.price (-w.lo) v s

/-- Leaf price for signed duration; zero for zero. -/
def toll (v : Place ℚ) (s : ℝ) : ℝ :=
  if s = 0 then 0 else w.price v |s|

lemma price_nonneg (v) {s} (h : 0 ≤ s) : 0 ≤ w.price v s := w.seam.price_nonneg _ _ h

lemma revPrice_nonneg (v) {s} (h : 0 ≤ s) : 0 ≤ w.revPrice v s :=
  w.seam.transpose.price_nonneg _ _ h

lemma price_mono {v v' : Place ℚ} {s s' : ℝ} (hv : v.size ≤ v'.size) (hs : s ≤ s') :
    w.price v s ≤ w.price v' s' := w.seam.price_mono _ hv hs

@[simp] lemma toll_zero (v) : w.toll v 0 = 0 := by simp [toll]

lemma toll_nonneg (v s) : 0 ≤ w.toll v s := by
  by_cases h : s = 0
  · simp [h]
  · rw [toll, _root_.ite_eq_right h]
    exact w.price_nonneg v (abs_nonneg s)

@[simp] lemma toll_neg (v s) : w.toll v (-s) = w.toll v s := by simp [toll]

lemma toll_sub (v) (a b) : w.toll v (a-b) = w.toll v (b-a) := by
  rw [←toll_neg _ _ (b-a), neg_sub]

lemma toll_mono {v v' : Place ℚ} {s s' : ℝ} (hv : v.size ≤ v'.size) (hs : |s| ≤ |s'|) :
    w.toll v s ≤ w.toll v' s' := by
  by_cases h : s = 0
  · simpa [h] using w.toll_nonneg v' s'
  rw [toll, toll, _root_.ite_eq_right h, _root_.ite_eq_right (abs_pos.mp ((abs_pos.mpr h).trans_le hs))]
  exact w.price_mono hv hs

namespace Zoom

variable {w w' : Spoke} {z : ℝ}

lemma price (h : Zoom z w w') (v s) : w'.price v (z*s) = z * w.price v s := by
  rw [Spoke.price, h.seam, h.hi]
  exact w.seam.price_smul _ _ h.pos _

lemma revPrice (h : Zoom z w w') (v s) : w'.revPrice v (z*s) = z * w.revPrice v s := by
  have : w'.seam.transpose = z • w.seam.transpose := by
    ext; simp [h.seam,P2.Profile.transpose_apply]; ring
  rw [Spoke.revPrice, this, h.lo]
  exact w.seam.transpose.price_smul _ _ h.pos _

lemma toll (h : Zoom z w w') (v s) : w'.toll v (z*s) = z * w.toll v s := by
  simp [Spoke.toll,h.pos.ne',abs_of_pos h.pos,h.price]
end Zoom
end P4.Spoke
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
