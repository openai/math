module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Dial
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Patch coefficient rings and twist factors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD Common

namespace BSD.P6.Patch

open Nat (Primes)
open Topology Filter Brand
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable {p : Primes} {S : Finset Primes} {m n : Finset Tape} {q r : Tape}

open MvPowerSeries Function

abbrev Board (p : Primes) (m : Finset Tape) := MvPowerSeries m (Λ p)

/-- Coordinate variable on tape q, zero when absent. -/
def key (p : Primes) (m : Finset Tape) (q : Tape) : Board p m :=
  if h : q ∈ m then X ⟨q,h⟩ else 0

theorem key_eq (p) (hq : q ∈ m) : key p m q = X ⟨q,hq⟩ := _root_.dite_eq_left hq

theorem key_zero (p) (hq : q ∉ m) : key p m q = 0 := _root_.dite_eq_right hq

def crewEmb (h : n ⊆ m) : n ↪ m :=
  ⟨fun q => ⟨q, h q.prop⟩, fun _ _ he => Subtype.ext (congrArg (Subtype.val : m → Tape) he)⟩

def dropTo (p : Primes) (h : n ⊆ m) : Board p m →+* Board p n :=
  (killCompl (crewEmb h)).toRingHom

def trimTo (p : Primes) (m : Finset Tape) : Board p m →+* Λ p := constantCoeff

section
variable (p)

@[simp] theorem trimTo_C (m) (a) : trimTo p m (C a) = a := constantCoeff_C _

@[simp] theorem dropTo_C (h : n ⊆ m) (a) :
    dropTo p h (C a) = C a := killCompl_C (e := crewEmb h) a

theorem board_alg (m) (a) : algebraMap ℤ_[p] (Board p m) a = C (PowerSeries.C a) := by
  rw [MvPowerSeries.algebraMap_apply, PowerSeries.algebraMap_eq]

@[simp] theorem trimTo_algebraMap (m) (a) :
    trimTo p m (algebraMap ℤ_[p] _ a) = algebraMap _ _ a := by
  rw [board_alg, trimTo_C, PowerSeries.algebraMap_eq]

@[simp] theorem dropTo_algebraMap (h : n ⊆ m) (a) :
    dropTo p h (algebraMap ℤ_[p] _ a) = algebraMap _ _ a := by
  rw [board_alg, dropTo_C, board_alg]

@[simp] theorem trimTo_key (m q) :
    trimTo p m (key p m q) = 0 := by
  unfold key
  split
  · exact constantCoeff_X _
  exact map_zero _

@[simp] theorem dropTo_key (h : n ⊆ m) (q) :
    dropTo p h (key p m q) = key p n q := by
  by_cases hn : q ∈ n
  · rw [key_eq p hn, key_eq p (h hn)]
    exact killCompl_X (e := crewEmb h) ⟨q,hn⟩
  rw [key_zero p hn]
  by_cases hm : q ∈ m
  · rw [key_eq p hm]
    apply killCompl_X_eq_zero
    rintro ⟨x,hx⟩
    have e : x.val = q := congrArg (Subtype.val : m → Tape) hx
    exact hn (e ▸ x.prop)
  rw [key_zero p hm, map_zero]

theorem coeff_dropTo (h : n ⊆ m) (a) (d) :
    coeff d (dropTo p h a) = coeff (d.embDomain (crewEmb h)) a := coeff_killCompl _ _

@[simp] theorem trimTo_dropTo (h : n ⊆ m) (a) :
    trimTo p n (dropTo p h a) = trimTo p m a := by
  simp only [trimTo, ← coeff_zero_eq_constantCoeff_apply, coeff_dropTo, Finsupp.embDomain_zero]

@[simp] theorem dropTo_dropTo {l} (h : n ⊆ m) (h' : l ⊆ n) (a) :
    dropTo p h' (dropTo p h a) = dropTo p (h'.trans h) a := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_dropTo, coeff_dropTo, coeff_dropTo, ← Finsupp.embDomain_trans_apply]
  rfl

@[simp] theorem dropTo_refl (a : Board p m) : dropTo p (n := m) (by rfl) a = a := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_dropTo, show crewEmb _ = Embedding.refl m from rfl, Finsupp.embDomain_refl]
  rfl

theorem trimTo_surjective (m) : Surjective (trimTo p m) := fun _ => ⟨_, trimTo_C ..⟩

theorem dropTo_surjective (h : n ⊆ m) : Surjective (dropTo p h) :=
  fun a => ⟨rename (crewEmb h) a, killCompl_rename_app _⟩

instance (m) : IsLocalHom (trimTo p m) :=
  IsLocalHom.of_surjective _ (trimTo_surjective p m)

instance (h : n ⊆ m) : IsLocalHom (dropTo p h) :=
  IsLocalHom.of_surjective _ (dropTo_surjective p h)

theorem key_ne_zero (hq : q ∈ m) : key p m q ≠ 0 := by
  rw [key_eq _ hq]
  exact nonZeroDivisors.ne_zero X_mem_nonzeroDivisors

theorem trimTo_empty_bijective : Bijective (trimTo p ∅) := by
  refine ⟨fun a b h => ?_, trimTo_surjective _ _⟩
  apply MvPowerSeries.ext
  intro d
  rw [Subsingleton.elim d 0, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
  exact h

open MvPowerSeries.WithPiTopology

theorem continuous_trimTo (m) : Continuous (trimTo p m) :=
  continuous_constantCoeff _

private theorem continuous_mps {σ R T : Type*} [Semiring R]
    [TopologicalSpace R] [TopologicalSpace T] {f : T → MvPowerSeries σ R}
    (h : ∀ d, Continuous fun x => coeff d (f x)) : Continuous f :=
  continuous_pi h

theorem continuous_dropTo (h : n ⊆ m) : Continuous (dropTo p h) :=
  continuous_mps (fun _ => by simp only [coeff_dropTo]; exact continuous_coeff _ _)

theorem continuous_board_alg (m) :
    Continuous (algebraMap ℤ_[p] (Board p m)) := by
  have e : ⇑(algebraMap ℤ_[p] (Board p m)) = C ∘ PowerSeries.C :=
    funext (board_alg p m)
  rw [e]
  exact continuous_C.comp PowerSeries.WithPiTopology.continuous_C

end

/-! ## Horizontal copy, variable injections and helix -/

abbrev FloorRing (p : Primes) (m : Finset Tape) := MvPowerSeries m ℤ_[p]

def boardFloor (p : Primes) (m : Finset Tape) : FloorRing p m →+* Board p m :=
  MvPowerSeries.map PowerSeries.C

@[simp] theorem boardFloor_C (p m a) :
    boardFloor p m (C a) = algebraMap ℤ_[p] _ a := by
  rw [board_alg]
  exact map_C _ _

theorem continuous_boardFloor (p m) : Continuous (boardFloor p m) := by
  apply continuous_mps
  intro d
  simp only [boardFloor, coeff_map]
  exact PowerSeries.WithPiTopology.continuous_C.comp (WithPiTopology.continuous_coeff _ _)

def floorSpin (p : Primes) (m : Finset Tape) (q : Tape) : Λ p →+* FloorRing p m :=
  if h : q ∈ m then
    (rename (fun _ : Unit => (⟨q,h⟩ : m))).toRingHom
  else C.comp PowerSeries.constantCoeff

def spin (p : Primes) (m : Finset Tape) (q : Tape) : Λ p →+* Board p m :=
  (boardFloor p m).comp (floorSpin p m q)

open MvPowerSeries.WithPiTopology

theorem continuous_floorSpin (p m q) : Continuous (floorSpin p m q) := by
  unfold floorSpin
  split
  · rename_i h
    change Continuous (rename (R := ℤ_[p]) fun _ : Unit => (⟨q,h⟩ : m))
    apply continuous_mps
    intro d
    simp only [coeff_rename]
    exact continuous_finsetSum _ (fun _ _ => continuous_coeff _ _)
  exact continuous_C.comp (PowerSeries.WithPiTopology.continuous_constantCoeff _)

theorem continuous_spin (p m q) : Continuous (spin p m q) :=
  (continuous_boardFloor p m).comp (continuous_floorSpin p m q)

@[simp] theorem floorSpin_C (p m q a) : floorSpin p m q (PowerSeries.C a) = C a := by
  unfold floorSpin
  split
  · exact rename_C _ _
  simp

@[simp] theorem spin_C (p m q a) :
    spin p m q (PowerSeries.C a) = algebraMap ℤ_[p] _ a := by
  rw [spin, RingHom.comp_apply, floorSpin_C, boardFloor_C]

theorem floorSpin_X (p) (hq : q ∈ m) :
    floorSpin p m q PowerSeries.X = X ⟨q,hq⟩ := by
  rw [floorSpin, _root_.dite_eq_left hq]
  exact rename_X (fun _ => _) ()

@[simp] theorem spin_X (p m q) : spin p m q PowerSeries.X = key p m q := by
  rw [spin, RingHom.comp_apply]
  by_cases hq : q ∈ m
  · rw [floorSpin_X p hq, key_eq p hq]
    exact map_X _ _
  simp [key_zero p hq, floorSpin, hq]

open Multiplicative

def helix (p m) (q : Tape) (x : ℤ_[p.val]) : Board p m :=
  spin p m q (groupLike p (ofAdd x)).val

section
variable (p)

theorem continuous_helix (m q) : Continuous (helix p m q) :=
  (continuous_spin p m q).comp (Units.continuous_val.comp (continuous_groupLike p))

@[simp] theorem helix_zero (m q) : helix p m q 0 = 1 := by simp [helix]

@[simp] theorem helix_one (m q) : helix p m q 1 = 1 + key p m q := by simp [helix]

theorem helix_nat (m q) (n : ℕ) : helix p m q n = (1 + key p m q) ^ n := by
  rw [helix, groupLike_nat, map_pow, map_add, map_one, spin_X]

theorem helix_add (m q x y) :
    helix p m q (x+y) = helix p m q x * helix p m q y := by simp [helix]

theorem helix_off (hq : q ∉ m) (x) : helix p m q x = 1 := by
  simp [helix, spin, floorSpin, hq]

theorem key_dvd_helix (m q x) : key p m q ∣ helix p m q x - 1 := by
  simpa [helix] using map_dvd (spin p m q) (groupLike_dvd p 1 x)

theorem helix_unit (m q x) : IsUnit (helix p m q x) := (Units.isUnit _).map _

theorem helix_kill {R : Type*} [CommRing R] {φ : Board p m →+* R}
    (h : φ (key p m q) = 0) (x) : φ (helix p m q x) = 1 := by
  simpa [h, sub_eq_zero] using map_dvd φ (key_dvd_helix p m q x)

@[simp] theorem trimTo_helix (m q x) :
    trimTo p m (helix p m q x) = 1 := helix_kill _ (trimTo_key ..) _

@[simp] theorem dropTo_helix (h : n ⊆ m) (q x) :
    dropTo p h (helix p m q x) = helix p n q x := by
  induction x using PadicInt.denseRange_natCast.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_dropTo ..).comp (continuous_helix ..)) (continuous_helix ..)
  | ih i => simp [helix_nat]

end

/-! ## Restricting to one auxiliary variable -/

def loneQ (hq : q ∈ m) : Unit ↪ m := ⟨fun _ => ⟨q,hq⟩, fun _ _ _ => Subsingleton.elim ..⟩

def lone (p : Primes) (hq : q ∈ m) : Board p m →+* Λ p :=
  (killCompl (loneQ hq)).toRingHom.comp (MvPowerSeries.map PowerSeries.constantCoeff)

section
variable (p)

@[simp] theorem lone_C (hq : q ∈ m) (a) :
    lone p hq (C a) = PowerSeries.C (PowerSeries.constantCoeff a) := by
  rw [lone, RingHom.comp_apply, map_C]
  exact killCompl_C _

@[simp] theorem lone_algebraMap (hq : q ∈ m) (a) :
    lone p hq (algebraMap ℤ_[p] _ a) = PowerSeries.C a := by simp [board_alg]

theorem lone_spin (hq : q ∈ m) (f) : lone p hq (spin p m q f) = f := by
  rw [lone, RingHom.comp_apply, spin, RingHom.comp_apply, floorSpin, _root_.dite_eq_left hq]
  have H (a) :
      MvPowerSeries.map PowerSeries.constantCoeff (boardFloor p m a) = a := by
    apply MvPowerSeries.ext
    intro d
    simp [boardFloor]
  rw [H]
  exact killCompl_rename_app (e := loneQ hq) f

theorem lone_surjective (hq : q ∈ m) : Surjective (lone p hq) :=
  fun f => ⟨_, lone_spin p hq f⟩

instance (hq : q ∈ m) : IsLocalHom (lone p hq) :=
  IsLocalHom.of_surjective _ (lone_surjective p hq)

theorem lone_key (hq : q ∈ m) :
    lone p hq (key p m q) = PowerSeries.X := by
  rw [← spin_X, lone_spin]

theorem lone_key_ne (hq : q ∈ m) (h : r ≠ q) :
    lone p hq (key p m r) = 0 := by
  by_cases hr : r ∈ m
  · rw [key_eq p hr, lone, RingHom.comp_apply, map_X]
    apply killCompl_X_eq_zero
    rintro ⟨_,he⟩
    exact h (congrArg (Subtype.val : m → Tape) he.symm)
  rw [key_zero p hr, map_zero]

theorem lone_helix (hq : q ∈ m) (x) :
    lone p hq (helix p m q x) = (groupLike p (ofAdd x)).val :=
  lone_spin ..

theorem lone_helix_ne (hq : q ∈ m) (h : r ≠ q) (x) :
    lone p hq (helix p m r x) = 1 :=
  helix_kill p (lone_key_ne p hq h) _

end

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
