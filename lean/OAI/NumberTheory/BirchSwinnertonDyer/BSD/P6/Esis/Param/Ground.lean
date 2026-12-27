module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Kite

/-!
# Tiles in a yard and along a tower
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param

open Common Modular Modular.Auto
open Filter _root_.Matrix Matrix
open Nat (Primes)
open scoped Topology UpperHalfPlane Real ComplexConjugate OnePoint

open Spray Polar

variable {N R D D' : ℕ}

def trim (p : R ∣ D) := ZMod.castHom p (ZMod R)

theorem trim_trim (q : N ∣ R) (p : R ∣ D) (x : ZMod D) :
    trim q (trim p x) = trim (q.trans p) x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  simp

theorem trim_self (x : ZMod D) : trim (dvd_refl D) x = x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  simp

theorem trim_entry (p : R ∣ D) (M : Label D) (i j) :
    trim p (M.val i j) = (redLabel p M).val i j := rfl

namespace Split
variable {B H D : ℕ} (s : Split B H D)

include s
def pair : ZMod D ≃+* ZMod B × ZMod H := by
  rw [s.level]
  exact ZMod.chineseRemainder s.coprime

theorem pair_eq (x) : s.pair x = (trim s.left x, trim s.right x) := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  simp
  rfl

theorem eq_iff (x y) :
    x = y ↔ trim s.left x = trim s.left y ∧ trim s.right x = trim s.right y := by
  rw [←s.pair.injective.eq_iff, pair_eq, pair_eq, Prod.mk.injEq]

theorem eq {x y} (l : trim s.left x = trim s.left y)
    (r : trim s.right x = trim s.right y) : x = y := (s.eq_iff ..).mpr ⟨l, r⟩

theorem unit (x) :
    IsUnit x ↔ IsUnit (trim s.left x) ∧ IsUnit (trim s.right x) := by
  rw [←isUnit_map_iff s.pair, pair_eq, Prod.isUnit_iff]

def zip (x : ZMod B) (y : ZMod H) : ZMod D := s.pair.symm (x, y)

@[simp] theorem zip_left (x y) : trim s.left (s.zip x y) = x :=
  congrArg Prod.fst ((s.pair_eq _).symm.trans (s.pair.apply_symm_apply (x, y)))

@[simp] theorem zip_right (x y) : trim s.right (s.zip x y) = y :=
  congrArg Prod.snd ((s.pair_eq _).symm.trans (s.pair.apply_symm_apply (x, y)))

theorem tile_eq (v w : Tile D) :
    v = w ↔ redTile s.left v = redTile s.left w ∧ redTile s.right v = redTile s.right w :=
  ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨l, r⟩ => funext fun i => s.eq (congrFun l i) (congrFun r i)⟩

def seed (i : Tile B) : Tile D := ![s.zip (i 0) 1, s.zip (i 1) 0]

theorem seed_left (i) : redTile s.left (s.seed i) = i := by
  funext j
  change trim s.left _ = _
  fin_cases j <;> simp [seed]

theorem seed_right (i) : redTile s.right (s.seed i) = ![1, 0] := by
  funext j
  change trim s.right _ = _
  fin_cases j <;> simp [seed]

theorem seed_red {H' D'} (s' : Split B H' D') (r : D ∣ D') (h : H ∣ H') (i) :
    redTile r (s'.seed i) = s.seed i := by
  rw [s.tile_eq, redTile_redTile, redTile_redTile,
    ← redTile_redTile h s'.right, s'.seed_left, s'.seed_right, seed_left, seed_right]
  rw [redTile_pair, map_one, map_zero]
  exact ⟨rfl, rfl⟩

theorem seed_one (hb : B = 1) (i : Tile B) : s.seed i = ![1, 0] := by
  subst B
  rw [s.tile_eq, seed_right, redTile_pair, redTile_pair]
  exact ⟨Subsingleton.elim .., by rw [map_one, map_zero]⟩

end Split

variable {p : Primes}

/-- Definitional equality at the bottom level. -/
@[instance_reducible] def rise (p : Primes) (n : ℕ) : ℕ → ℕ
| 0 => n
| j + 1 => rise p n j * p.val

theorem rises (p : Primes) (n j) : rise p n j = n * p.val ^ j := by
  induction j with
  | zero => simp [rise]
  | succ j h => rw [rise, h, pow_succ, mul_assoc]

instance (n j) [NeZero n] : NeZero (rise p n j) :=
  ⟨by rw [rises]; exact mul_ne_zero (NeZero.ne n) (pow_ne_zero _ p.prop.ne_zero)⟩

theorem step {n i j} (h : i ≤ j) : rise p n i ∣ rise p n j := by
  rw [rises, rises]
  exact mul_dvd_mul_left _ (pow_dvd_pow _ h)

theorem base (j) : D ∣ rise p D j := step (Nat.zero_le j)

theorem extra (hp : p.val ∣ D) (j) : p.val ^ (j + 1) ∣ rise p D j := by
  rw [rises, pow_succ']
  exact mul_dvd_mul_right hp _

namespace Yard
variable {E : EC ℚ} {t : Style} {B M : ℕ} (s : Yard E.conductor t B M D)

include s in
theorem rising (hp : p.val ∣ M) (j) :
    Yard E.conductor t B (rise p M j) (rise p D j) := by
  rw [rises, rises]
  exact s.mul _ (pow_pos p.prop.pos _) ((s.coprime.of_dvd_right hp).pow_right _)

variable [NeZero D] (hp : p.val ∣ M)

abbrev stair : Stair p where
  D := rise p D
  succ _ := rfl
  large j := (s.rising hp j).band.wide
  dvd := hp.trans s.right

def kite (g : Tail (s.stair hp)) (i : Tile B) : Kite g where
  P j := (s.rising hp j).seed i
  P_down l := (s.rising hp _).seed_red (s.rising hp _).toSplit _ (step l) _
  P_extra j := by
    rw [←redTile_redTile (extra hp j) (s.rising hp j).right, Split.seed_right,
      redTile_pair, map_one, map_zero]

end Yard

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Param
