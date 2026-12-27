module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Layer.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MatcherAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Trop.Trop

/-!
### Assembly arithmetic

Assumptions of the catalytic construction for one size. At each step
we merge blocks and reduce the tag height.
Here `F` abstracts `hpow n a`. The universal factor `Z`
controls growth of the total volume in each step. `B` is a structural
constant. `D` is how much to decrease the number of blocks per step;
in our application we'll take it doubly dominant over the linkage factor
(e.g. `2^(n^2)`).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble

@[expose] public noncomputable section

abbrev Dy (n : ℕ) := ∃ b : ℕ, n = 2^b

lemma dy_iff {n : ℕ} : Dy n ↔ n.isPowerOfTwo := by
  rw [← Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
  constructor
  · rintro ⟨b,rfl⟩
    simp
  · rintro ⟨h,m⟩
    refine ⟨n.log2, ?_⟩
    by_contra ne
    have := (Nat.log2_eq_iff h).mp (rfl : n.log2 = _)
    have t : (n-1).testBit n.log2 := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
      (by omega) (by omega)
    have := congr_arg (fun k => k.testBit n.log2) m
    simp [Nat.testBit_log2 h,t] at this

namespace Dy
variable {m n : ℕ}

lemma bit (n : ℕ) : Dy (2^n) := ⟨n,rfl⟩

lemma pos (h : Dy m) : 0 < m := by obtain ⟨_,rfl⟩ := h; exact Nat.two_pow_pos _

lemma mul (h : Dy m) (k : Dy n) : Dy (m*n) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j,(Nat.pow_add ..).symm⟩

lemma pow (h : Dy m) (n : ℕ) : Dy (m^n) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i*n,(Nat.pow_mul ..).symm⟩

lemma dvd (h : Dy m) (k : Dy n) (l : m ≤ n) : m ∣ n := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide)).mp l)

lemma div (h : Dy m) (k : Dy n) (d : n ∣ m) : Dy (m/n) := by
  have l := Nat.le_of_dvd h.pos d
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i-j,Nat.pow_div ((Nat.pow_le_pow_iff_right (by decide)).mp l) (by decide)⟩

end Dy

/-- Abstract sizes satisfying sufficient separation. -/
structure Size where
  k : ℕ
  C : ℕ
  M : ℕ
  B : ℕ
  Z : ℕ
  b : ℕ
  δ : ℝ
  n : ℕ
  D : ℕ
  T : ℕ
  P : ℕ
  F : ℕ
  basic :
    ((0 < k ∧ k ≤ B) ∧ (0 < C ∧ C ≤ B)) ∧
    ((2^100 ≤ Z ∧ Z ≤ B) ∧ B ≤ n) ∧
    n^4000 ≤ F ∧ F ≤ T ∧ T^4000 ≤ P
  high : P^8 < 2^((2^n)^2)
  mid : (2^n)^2 ≤ T
  initial : 2^(2^n) * (2^n * F) ≤ P * F^3
  dyT : Dy T
  dyP : Dy P
  dyF : Dy F
  dyD : Dy D
  dyC : Dy C
  dyZ : Dy Z
  linkage : 16 * B^100 * (C * F^5)^k ≤ D
  room : D^n ∣ T
  pos : 0 < b
  aligned : b ∣ n
  rate : Z^n ≤ F^b
  layer : Layer.Available k C M B n F (2^b)
  splice : ∀ ℓ ≥ F, ∃ γ : ℝ, 0 ≤ γ ∧ Splice.Ready k M C ℓ δ γ
  matcher : matchConst ≤ n

namespace Size

variable (s : Size) (i : ℕ)

/-! ### Shift and parameters -/

/-- In the iteration range. -/
def OK : Prop := s.b * i ≤ s.n

def g := 2^(s.n - s.b * i)

def v := s.g i * s.F

/-- Tape unit volume. -/
def R := 2^(s.g i) * s.v i

def x := s.F^4 * s.Z^i

/-- Total volume. -/
def W := s.x i * s.T * s.P

/-- Workers per block. -/
def j := s.D^i
/-- Block count. -/
def r := s.T / s.j i

/-- Block volume. -/
def w := s.x i * s.j i * s.P

/-- Splice side length. -/
def ℓ := s.C * s.x i
/-- Cells per (new) block. -/
def L := s.ℓ i ^ s.k
/-- Old blocks per cell. -/
def d := s.D / s.L i
/-- Parent tags per cell. -/
def cap := s.d i * s.w i / s.R i

/-- Going to the next level. -/
structure Going : Prop where
  ok : s.OK i
  tall : s.n^3 < s.g i

lemma dy_g : Dy (s.g i) := .bit _
lemma dy_x : Dy (s.x i) := (s.dyF.pow _).mul (s.dyZ.pow _)
lemma dy_j : Dy (s.j i) := s.dyD.pow _
lemma dyL : Dy (s.L i) := (s.dyC.mul (s.dy_x i)).pow _
lemma dyrVol : Dy (s.R i) := (Dy.bit _).mul ((s.dy_g i).mul s.dyF)

lemma nbig : 2^100 ≤ s.n := by trop [s.basic]
lemma Tbig : 2^100 ≤ s.T := by trop [s.basic]
lemma highT : s.P^8 < 2^s.T :=
  s.high.trans_le (Nat.pow_le_pow_right (by decide) s.mid)

lemma g_pos : 0 < s.g i := (s.dy_g i).pos
lemma g_le_v : s.g i ≤ s.v i := Nat.le_mul_of_pos_right _ s.dyF.pos
lemma g_le : s.g i ≤ 2^s.n := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

lemma ok_zero : s.OK 0 := by simp [OK]

variable {s i}

lemma OK.bound (h : s.OK i) : i ≤ s.n := (Nat.le_mul_of_pos_left _ s.pos).trans h

lemma Going.next (h : s.Going i) : s.OK (i+1) := by
  have hi : s.b*i ≤ s.n := h.ok
  have gt : 1 < s.g i := lt_of_le_of_lt (by trop [s.nbig]) h.tall
  have lt : 0 < s.n - s.b*i := Nat.pos_of_ne_zero fun hz => by simp [g,hz] at gt
  have := Nat.le_of_dvd lt (Nat.dvd_sub s.aligned (dvd_mul_right ..))
  rw [OK, Nat.mul_succ]
  omega

lemma Going.height (h : s.Going i) : s.g i = 2^s.b * s.g (i+1) := by
  have hi : s.b*(i+1) ≤ s.n := h.next
  unfold g
  rw [← pow_add]
  congr 1
  rw [Nat.mul_succ] at hi ⊢
  omega

lemma Going.r_bits (h : s.Going i) : (2^s.n)^2 ≤ s.R i := by
  have tall : s.n*2 ≤ s.g i := by trop [s.nbig,h.tall]
  have := Nat.pow_le_pow_right (n := 2) (by decide) tall
  rw [← pow_mul]
  exact this.trans (Nat.le_mul_of_pos_right _ ((s.g_pos i).trans_le (s.g_le_v i)))

lemma OK.x_le (h : s.OK i) : s.x i ≤ s.F^5 := by
  have hZ : s.Z^i ≤ s.F := by
    rw [← Nat.pow_le_pow_iff_left s.pos.ne', ← pow_mul, Nat.mul_comm]
    exact (Nat.pow_le_pow_right s.dyZ.pos h).trans s.rate
  exact Nat.mul_le_mul_left _ hZ

variable (s i)

lemma x_lb : s.F^4 ≤ s.x i := Nat.le_mul_of_pos_right _ (s.dyZ.pow _).pos
lemma j_next : s.j (i+1) = s.D * s.j i := pow_succ' ..
lemma x_next : s.x (i+1) = s.Z * s.x i := by
  rw [x,x,pow_succ' _ i,mul_left_comm]
lemma W_next : s.W (i+1) = s.Z * s.W i := by rw [W,W,x_next]; ac_rfl
lemma w_next : s.w (i+1) = s.Z * s.D * s.w i := by rw [w,w,x_next,j_next]; ac_rfl

lemma R_bound : s.R i ≤ s.P * s.F^3 :=
  (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (s.g_le i))
    (Nat.mul_le_mul_right _ (s.g_le i))).trans s.initial

lemma R_load : 4 * s.R i ≤ s.w i := by
  unfold w; trop [s.R_bound i, s.x_lb i, (s.dy_j i).pos, s.basic]

lemma allocated : s.R i ∣ s.w i :=
  (s.dyrVol i).dvd (((s.dy_x i).mul (s.dy_j i)).mul s.dyP)
    (le_trans (Nat.le_mul_of_pos_left _ (by decide)) (s.R_load i))

lemma cap_volume : s.cap i * s.R i = s.d i * s.w i :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right (s.allocated i) _)

lemma ℓ_big : s.F ≤ s.ℓ i := by unfold ℓ; trop [s.dyC.pos,s.x_lb i]

variable {s i}
namespace OK
variable (h : s.OK i)
include h

lemma j_dvd : s.j i ∣ s.D^s.n := Nat.pow_dvd_pow _ h.bound
lemma shape : s.r i * s.j i = s.T := Nat.div_mul_cancel (h.j_dvd.trans s.room)

lemma dy_r : Dy (s.r i) := s.dyT.div (s.dy_j i) (h.j_dvd.trans s.room)

lemma total : s.r i * s.w i = s.W i := by
  rw [w,W,← h.shape]
  ac_rfl

/-- Package of facts for cost estimates at one level. -/
lemma vol :
    (s.r i * s.w i = s.W i ∧ s.r i * s.j i = s.T) ∧
    0 < s.R i ∧ 4 * s.R i ≤ s.w i ∧
    s.F^4 * s.T * s.P ≤ s.W i ∧ s.W i ≤ s.F^5 * s.T * s.P :=
  ⟨⟨h.total,h.shape⟩,(s.dyrVol i).pos,s.R_load i,
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (s.x_lb i)),
   Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.x_le)⟩

lemma depth : 16 * s.B^100 * s.L i ≤ s.D :=
  (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h.x_le) _)).trans s.linkage

lemma d_size : s.d i * s.L i = s.D := by
  have le : s.L i ≤ s.D := by trop [h.depth,s.basic]
  exact Nat.div_mul_cancel ((s.dyL i).dvd s.dyD le)

lemma d_big : 16 * s.B^100 ≤ s.d i :=
  (Nat.le_div_iff_mul_le (s.dyL i).pos).mpr h.depth

end OK

lemma Going.shape (h : s.Going i) : s.r (i+1) * s.D = s.r i := by
  have next := h.next.shape
  rw [s.j_next, ← mul_assoc] at next
  exact Nat.eq_of_mul_eq_mul_right (s.dy_j i).pos (next.trans h.ok.shape.symm)

/-! ### Cell indexing -/

variable (s i)

/-- Block index. -/
abbrev Blk := Fin (s.r i)
/-- Cell in a new block. -/
abbrev Grid := Fin (s.L i)
/-- Old block in a cell. -/
abbrev Row := Fin (s.d i)

/-- All cells. -/
abbrev Cell := s.Blk (i+1) × s.Grid i

lemma card_Blk : Fintype.card (s.Blk i) = s.r i := Fintype.card_fin _
lemma card_Grid : Fintype.card (s.Grid i) = s.L i := Fintype.card_fin _
lemma card_Row : Fintype.card (s.Row i) = s.d i := Fintype.card_fin _
lemma card_Cell : Fintype.card (s.Cell i) = s.r (i+1) * s.L i := by
  rw [Fintype.card_prod,card_Blk,card_Grid]

/-- Configuration of one layer box. -/
def cfg : Layer.Config :=
  ⟨s.k,s.C,s.M,s.B,s.n,s.F,s.g i,s.g (i+1),s.cap i⟩

lemma cfg_w : (s.cfg i).w = s.d i * s.w i := s.cap_volume i

lemma cfg_R : (s.cfg i).R = s.R i := rfl
lemma cfg_R' : (s.cfg i).R' = s.R (i+1) := rfl

lemma cfg_n : (s.cfg i).n = s.n := rfl
lemma cfg_B : (s.cfg i).B = s.B := rfl

variable {s i}

namespace Going
variable (h : s.Going i)
include h

lemma cells : Fintype.card (s.Cell i) * s.d i = s.r i := by
  rw [s.card_Cell, mul_assoc, mul_comm (s.L i), h.ok.d_size, h.shape]

lemma cfg_W : (s.cfg i).W (s.Cell i) = s.W i := by
  rw [Layer.Config.W,s.cfg_w, ← mul_assoc,h.cells,h.ok.total]

lemma w_next : s.w (i+1) = s.Z * s.L i * (s.cfg i).w := by
  rw [s.w_next,←h.ok.d_size,s.cfg_w]
  ac_rfl

lemma w_total : s.r (i+1) * s.L i * (s.cfg i).w = s.W i := by
  rw [← s.card_Cell]
  exact h.cfg_W

lemma cells_small : Fintype.card (s.Cell i) ≤ s.T := by
  trop [h.cells,h.ok.shape,s.dyT.pos]

lemma cap_pos : 0 < s.cap i := by
  trop [s.cap_volume i,h.ok.vol,h.cells,s.dyT.pos]

lemma space : s.n * (s.cfg i).w < 2^((2^s.n)^2) := by
  trop [s.high,s.basic,h.w_total,h.ok.vol]

lemma report_space : (s.cfg i).n * (s.cfg i).w < 2^s.T :=
  lt_of_lt_of_le h.space (Nat.pow_le_pow_right (by decide) s.mid)

end Going

/-! ### Error budgets

Count operations for adding errors. One unit of loss means a price
increment of `2k` and a precision loss of one digit. -/

variable (s)

def priceBase : ℝ := (2-s.δ)*s.k*((s.T*s.P : ℕ) : ℝ)

def prec := s.T * s.P * s.F^2

def denom := s.T * s.P * s.F^6

variable {Slot : Type} [Finite Slot]

def Err (loss : ℕ) (x y : Rail s.k Slot → ℚ) : Prop :=
  Approx (s.priceBase + loss*(2*(s.k : ℝ))) s.denom ((s.prec : ℤ)-loss) x y

variable {s} {m n : ℕ}

lemma OK.prec_le (h : s.OK i) : s.prec ≤ s.W i := by
  unfold prec; trop [s.basic,h.vol]

lemma OK.denom (h : s.OK i) : s.n * s.W i ≤ s.denom := by
  unfold Size.denom; trop [s.basic,h.vol]

namespace Err
variable {x y z : Rail s.k Slot → ℚ}

lemma mono (h : s.Err m x y) (l : m ≤ n) : s.Err n x y := by
  refine Approx.mono h (add_le_add le_rfl ?_) le_rfl (by omega)
  trop

lemma refl (x : Rail s.k Slot → ℚ) : s.Err m x x := Approx.refl _

lemma exactBase (h : Approx s.priceBase s.denom s.prec x y) : s.Err 0 x y := by simpa [Err]

lemma ofThrough (h : ∀ a, Through (s.prec : ℤ) (x a) (y a)) : s.Err 0 x y :=
  exactBase (.of_through h)

lemma ofCheap (c : RailCheap s.priceBase x) (d : ∀ a, High (-(s.denom : ℤ)) (x a)) :
    s.Err 0 x (fun _ => 0) := exactBase (.of_cheap c d)

lemma trans (h : s.Err m x y) (k : s.Err n y z) : s.Err (max m n + 1) x z := by
  refine (Approx.trans (h.mono (le_max_left _ n)) (k.mono (le_max_right _ _))).mono ?_
    le_rfl (by omega)
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]

lemma sum {ι : Type} [Fintype ι] {x y : ι → Rail s.k Slot → ℚ}
    (hc : Fintype.card ι ≤ 2^n) (h : ∀ i, s.Err m (x i) (y i)) :
    s.Err (m+n) (fun a => ∑ i, x i a) (fun a => ∑ i, y i a) := by
  refine (Approx.sum hc h).mono ?_ le_rfl (by omega)
  rw [Nat.cast_add,add_mul,add_assoc]

end Err
end Size
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Cataly.Assemble
