module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor

/-!
# Transfer

Branches, deck labels and action matrices.

The columns constructed branch-by-branch over the primitive order
are *the same* as transfers from the deck tower cocycle: a literal
cochain formula in matrix coordinates (one row per tensor block,
one column per input lattice basis vector). In particular we can read
every column locally, simultaneously, by its dual exponential.

Here T is the index set for doubling (two copies of the parity branches),
D the deck tower.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 64000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Patch _root_.Matrix Matrix Comparator.Kato
open Module hiding Finite
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {e : ℤ} {y : E.cofShape → ℤ}
variable {T O I : Type} [CommRing O] [Algebra ℤ_[p] O] [Fintype I] [DecidableEq I]

local notation "Z" => ℤ_[p]

namespace Ferry

open BirchSwinnertonDyer.BSDSpec.Kato (Deck Tower)
open Compass
open Brand (Λ)

variable {n : ℕ} (D : Split p)
variable (τ : T → Lane p e) (f : T → Λ p →ₐ[ℤ_[p]] O)
  (B : Basis I ℤ_[p] (T → O))

/-- Multiplication matrix, via branch projections. -/
def action : D.Ω →ₐ[Z] Matrix I I Z :=
  (Algebra.leftMulMatrix B).comp
    (AlgHom.pi (fun t => (f t).comp (D.cut (τ t).val)))

variable {τ f B} {r : Deck p n →* Matrix I I ℤ}
variable (reed : Reed (fieldChar τ f) B (onGal r))
include reed

lemma action_twist (g) :
    action D τ f B (twist D.toTower g) = (onGal r g).castInt Z := by
  rw [reed]
  refine congrArg (Algebra.leftMulMatrix B) (funext fun t => ?_)
  change f t (D.cut (τ t).val (D.ψ (cyc ℚ p g)).val) = _
  rw [D.cut_ψ]
  rfl

variable [Finite T] [TopologicalSpace O] [IsModuleTopology ℤ_[p] O]
variable (cont : ∀ t, Continuous (f t))
include cont

lemma action_eq (x : D.Ω) :
    action D τ f B x =
      ∑ a, (D.evalLabel n x).coeff a • (r a).castInt Z := by
  let rhs : D.Ω →ₗ[Z] Matrix I I Z := {
    toFun := fun x => ∑ a, (D.evalLabel n x).coeff a • (r a).castInt Z
    map_add' := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by simp [Finset.smul_sum,smul_smul] }
  refine tower_ψ_induction D.toTower ((action D τ f B).toLinearMap.eqLocus rhs) ?_ ?_ x
  · intro u
    obtain ⟨g,_,rfl⟩ := Brand.cyc_full p u
    change action D τ f B (twist D.toTower g) =
      ∑ a, (D.evalLabel n (D.ψ (cyc ℚ p g)).val).coeff a • (r a).castInt Z
    rw [action_twist D reed,D.evalLabel_ψ]
    simp [Finsupp.single_apply,onGal,index]
  · apply isClosed_eq
    · exact (IsModuleTopology.continuous_of_linearMap
        (Algebra.leftMulMatrix B).toLinearMap).comp
          (continuous_pi fun t => (cont t).comp (D.continuous_cut _))
    · exact continuous_finsetSum _ fun a _ =>
        (D.continuous_evalLabel n a).smul continuous_const

local notation "K" => ℚ_[p]

lemma deck_matrix (x : D.Ω) :
    (action D τ f B x).map (algebraMap Z K) =
      ∑ a, pick D.toTower a x • (r a).castInt K := by
  rw [action_eq D reed cont]
  ext
  simp [Matrix.sum_apply,castInt_apply,pick]

lemma cargo_matrix :
    (action D τ f B (E.fare p (twist D.toTower) S)).map (algebraMap Z K) =
      cargo E S r K := by
  rw [deck_matrix D reed cont,cargo]
  simp_rw [factor_label D.toTower]
  rfl

omit reed cont

/-- Corrected branches, with scaling c for clearing denominators. -/
def ticket (E : EC ℚ) (S : Finset Primes) (D : Split p) (z : Γ → E.cofShape → D.Ω)
    (c : Z) (τ : Lane p e) : Γ → E.cofShape → Λ p :=
  E.fare p (wind τ.val) S • (algebraMap Z (Λ p) c • rinse (D.cut τ.val) z)

variable (E S) (z : Γ → E.cofShape → D.Ω) (c : ℤ_[p])

lemma ticket_eq (t : Lane p e) (g k) :
    ticket E S D z c t g k = D.cut t.val (c • (z g k * E.fare p (twist D.toTower) S)) := by
  rw [map_smul,map_mul]
  have fee := E.map_fare (p := p) (twist D.toTower) S (D.cut t.val).toRingHom (wind t.val)
    (fun x => D.cut_ψ _ _)
  change D.cut _ _ = _ at fee
  rw [fee,← smul_mul_assoc,mul_comm,Algebra.smul_def]
  rfl

variable {u : T → Γ → E.cofShape → O}
variable (spec : ∀ t, u t = rinse (f t) (ticket E S D z c (τ t)))
include reed cont spec

/-- The lattice columns, spelled out as transfer from the tower.
The inner sum is the raw matrix before support correction.
No group-order divisor. -/
lemma transfer (g i k j) :
    (col E B u j g (i,k) : K) =
      c * ((∑ a, pick D.toTower a (z g k) • (r a).castInt K) *
        cargo E S r K) i j := by
  rw [col_entry]
  have entries : Algebra.leftMulMatrix B (fun t => u t g k) =
      action D τ f B (c • (z g k * E.fare p (twist D.toTower) S)) := by
    refine congrArg (Algebra.leftMulMatrix B) (funext fun t => ?_)
    rw [spec]
    change f t (ticket E S D z c (τ t) g k) = _
    rw [ticket_eq]
    rfl
  rw [entries,map_smul,Matrix.smul_apply,smul_eq_mul,PadicInt.coe_mul,
    ← deck_matrix D reed cont,← cargo_matrix D reed cont,
    ← Matrix.map_mul, map_mul]
  rfl

local notation "L" => tide p n
local notation "Kb" => AlgebraicClosure K

variable {w : Deck p n → E.wire (tide p n)}

lemma transfer_wire (h : Compass.Chart D.toTower z w)
    (i j : I) (x : E.wire L)
    (hx : ∀ g k, x g k = col E B u j ((L).res g) (i,k)) :
    x = (c : K) • ∑ a, ((r a).castInt K * cargo E S r K) i j • w a := by
  refine CRep.Z1.ext fun g => funext fun k => ?_
  refine (hx g k).trans ((transfer E S D reed cont z c spec ..).trans ?_)
  rewrite [CRep.Z1.smul_apply,CRep.Z1.sum_apply,Finset.sum_mul,Matrix.sum_apply]
  rewrite [Pi.smul_apply,Finset.sum_apply]
  refine congrArg ((c : K) * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rewrite [smul_mul_assoc,Matrix.smul_apply,CRep.Z1.smul_apply,Pi.smul_apply,h]
  exact mul_comm ..

open Hodge in
private def readingBase (J : Base p) :
    (E.Hull J).Z1 →ₗ[K] J :=
  ((E.measureD J).restrictScalars K).comp ((bkDual J _).comp CRep.H1.mk)

private def measure (F : Port p) : E.wire F →ₗ[K] Kb :=
  F.toIntermediateField.val.toLinearMap.comp (readingBase E F.cove)

open BirchSwinnertonDyer.BSDSpec.Kato (Qbar)

/-- Column dual exponentials are given by the algebraic matrix. -/
lemma transfer_read (h : Compass.Chart D.toTower z w)
    {b : Z} {d : Deck p n → Qbar} (hw : readings w = target b d)
    (i j : I) (x : E.wire L)
    (hx : ∀ g k, x g k = col E B u j ((L).res g) (i,k)) :
    (E.bdReading L x : Kb) =
      algebraMap K Kb (c * (2 * b) : Z) * placesQ.ι p (manifest E S r d i j) := by
  change measure E L x = _ * ((manifest E S r d).map (placesQ.ι p)) i j
  rewrite [transfer_wire E S D reed cont z c spec h i j x hx,
    map_smul,map_sum,Algebra.smul_def,
    manifest_map, Finset.sum_mul,Matrix.sum_apply,
    Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rewrite [map_smul,Algebra.smul_def,show measure E L (w a) = _ from congrFun hw a,
    target,smul_mul_assoc,Matrix.smul_apply,smul_eq_mul]
  have rc : ((r a).castInt K * cargo E S r K).map (algebraMap K Kb) =
      (r a).castInt Kb * cargo E S r Kb := by
    rewrite [Matrix.map_mul,cargo_map]
    exact congrArg (· * _) (Matrix.ext fun _ _ => map_intCast (algebraMap K Kb) _)
  rewrite [← rc,map_apply]
  rewrite [PadicInt.coe_mul,PadicInt.coe_mul,
    show ((2 : Z) : K) = 2 from map_ofNat (algebraMap Z K) 2,map_mul,map_mul,map_ofNat]
  ring

end Ferry
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
