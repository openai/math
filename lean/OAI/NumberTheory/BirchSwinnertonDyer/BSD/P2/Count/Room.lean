module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Rule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Localize

/-!
# Global room literal lists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

namespace Count

abbrev BasisIdx (F : Level) :=
  Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers F)

/-- The chosen integral basis, with the ambient ℚ-algebra instance. -/
def basis (F : Level) : Module.Basis (BasisIdx F) ℚ F :=
  NumberField.integralBasis F

theorem card_basisIdx (F : Level) : Fintype.card (BasisIdx F) = F.degree :=
  (Module.finrank_eq_card_basis (basis F)).symm

abbrev Word (F : Level) (k : ℕ) (w : ℝ) :=
  BasisIdx F → Digit k w

/-- Floor the basis coordinates and reduce. Used on integral inputs. -/
def encode (F : Level) (k : ℕ) (w : ℝ) (x : Qbar) : Word F k w :=
  fun i => (⌊(basis F).repr (toLevel F x) i⌋ : ℤ)

/-- The representative in the fundamental parallelepiped. -/
def decode (F : Level) (k : ℕ) (w : ℝ) (z : Word F k w) : Qbar :=
  ((basis F).equivFun.symm (fun i => ((z i).val : ℚ)) : F)

theorem encode_decode (F : Level) (k : ℕ) (w : ℝ) (z : Word F k w) :
    encode F k w (decode F k w z) = z := by
  funext i
  unfold encode decode
  rw [toLevel_coe, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [Int.floor_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Dirichlet balance, including sign preservation at finite places
(on either side if the target there is zero). -/
structure Balance (p : Pole) (F : Level) (a : ℕ → Qbar) : Prop where
  nonzero (k : ℕ) : a k ≠ 0
  mem (k : ℕ) : a k ∈ F.toIntermediateField
  error : ∃ b : Pole, b.Valid F ∧ 0 ≤ b ∧
    ∀ k : ℕ, |Pole.growth (a k) - (k : ℝ) • p| ≤ b
  finite (k : ℕ) (v : AbsPlace) (hv : v.base ≠ .infinite ratInf) :
    (p (.inl v) ≤ 0 → v.abs (a k) ≤ 1) ∧
    (0 ≤ p (.inl v) → 1 ≤ v.abs (a k))

open Classical in
def balance (F : Level) (p : Pole) : ℕ → Qbar :=
  if p = 0 then 1 else if h : ∃ a, Balance p F a then h.choose else 1

@[simp] theorem balance_zero (F : Level) : balance F 0 = 1 := by simp [balance]

theorem balance_ne_zero (F : Level) (p : Pole) (k) : balance F p k ≠ 0 := by
  unfold balance
  split
  · exact one_ne_zero
  split
  · rename_i h; exact h.choose_spec.nonzero k
  · exact one_ne_zero

variable {σ : Scale}

def tape (c : Coords σ) (F : Level) (w : ℝ) : CountCat σ :=
  (digitPacket σ (BasisIdx F) w).tape c

variable (c : Coords σ) (F : Level) (p : Pole)

def room : CountCat σ := tape c F p.width

theorem weight_room : (room c F p).weight =
    ENNReal.ofReal (c.volume * F.degree * p.width⁺) := by
  rw [← card_basisIdx]; exact (digitPacket σ (BasisIdx F) p.width).weight_tape c

/-- Decode and apply the balance. -/
def roomLift (n : ℕ) (z : room c F p n) : c n → Qbar :=
  fun j => balance F (p - p.width • Pole.H) (σ.k n) *
    decode F _ p.width (z j)

theorem roomLift_uniform (hp : p = p.width • Pole.H) (n) (z : room c F p n) :
    roomLift c F p n z = fun j => decode F (σ.k n) p.width (z j) := by
  funext j
  simp [roomLift, sub_eq_zero.mpr hp]

theorem roomLift_injective (n : ℕ) : Function.Injective (roomLift c F p n) := by
  intro x y h
  funext j
  have e := congrFun h j
  simp only [roomLift, mul_right_inj' (balance_ne_zero _ _ _)] at e
  exact Function.LeftInverse.injective (encode_decode _ _ _) e

variable (I : Index)

def roomDecode (z : ∀ n, I n → room c F p n) : Lists I c :=
  fun n i => roomLift c F p n (z n i)

open Classical in
/-- Read a literal list as a test. Use under BB. -/
def roomRead (x : Lists I c) : (room c F p).Test I :=
  if h : ∃ z, cost σ (x - roomDecode c F p I z) = 0 then
    (room c F p).test I h.choose
  else 0

/-- The boundedness, carry and exhaustion calculations needed to identify
room tests with literal lists modulo negligible range. -/
structure RoomRealization : Prop where
  bound (z) : BB σ F p (roomDecode c F p I z)
  carry (z z') : cost σ (roomDecode c F p I (z+z') -
    (roomDecode c F p I z + roomDecode c F p I z')) = 0
  cover {x : Lists I c} (hx : BB σ F p x) :
    ∃ z, cost σ (x - roomDecode c F p I z) = 0
  uniform (hp : p = p.width • Pole.H) {x : Lists I c} (hx : BB σ F p x)
      (he : ∀ᶠ n in σ.f, ∀ i j, IsIntegral ℤ (x n i j)) :
    cost σ (x - roomDecode c F p I
      (fun n i j => encode F (σ.k n) p.width (x n i j))) = 0


open CategoryTheory

/-- Matrix action from p to q. Requires entries bounded by q−p. -/
def roomMap (c c' : Coords σ) (F : Level) (p q : Pole) (M : Mat c c') :
    room c F p ⟶ room c' F q :=
  CountCat.byRule fun I u v =>
    ∃ x, BB σ F p x ∧ roomRead c F p I x = u ∧ roomRead c' F q I (run M x) = v

open Classical in
/-- Inclusion from p to q. Requires p ≤ q. -/
def roomIncl (q : Pole) : room c F p ⟶ room c F q :=
  roomMap c c F p q 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
