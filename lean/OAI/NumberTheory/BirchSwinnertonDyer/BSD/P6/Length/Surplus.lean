module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Endgame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Afford
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vigour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.ModelThm

/-!
# Paying by lengths

Two uses of the excess calculation for Kato columns:

* The length condition `Safe` implies payment. Conversely payment with
  no denominator implies `Safe`. Here we're away from two; see
  `safe_of_pay` and `Safe.pay`. The way to transport `Safe` is by
  aligning the entries and burdens at the same prime.
* Alignment (including above two) makes the determinant coordinates agree
  up to a unit. See `linked`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Patch Brand Function PowerSeries
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

namespace Receipt

variable {R : Type} [CommRing R] {S : Finset Primes} {M : CRep R (GalS ℚ S)}
    {U : Type} {D : Screen R U} {cols : Fin 2 → U → R}
    {Y W : M.Pr} (r : Receipt D cols Y W)
    (T : Submonoid R)

include r

theorem accepts (i) : D.Accepts (cols i) := by
  obtain ⟨e,rfl⟩ := r.space
  exact (e _).2

theorem afford :
    D.Afford T cols ↔
      gauge T (M.plusH 2) ≤ pairIndex T Y W ∧ pairIndex T Y W ≠ ⊤ := by
  obtain ⟨z,hz,hp,hd⟩ := r.account T
  rw [hp, hd]
  exact D.afford_iff_gauge T z hz

variable [IsDomain (Localization T)] [IsDiscreteValuationRing (Localization T)]

theorem quote (hinj : Injective (algebraMap R (Localization T)))
    (hne : ∃ u, wedge cols u ≠ 0)
    {k c : R} (hw : ∀ u, c * wedge cols u = k * D.psi u) :
    Quote (pairIndex T Y W) (gauge T (M.plusH 2)) (toll T k) (toll T c) := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨z,hz,hp,hd⟩ := r.account T
  rw [hp, hd]
  refine (D.bill_local T r.size z hz u).quote ((toll_short T hinj).mpr hu) ?_
  rw [← toll_mul, ← toll_mul, hw]

end Receipt

variable {p : Primes} {τ : Branch p}
    {E : EC ℚ} {S : Finset Primes} {y : E.cofShape → ℤ} {b : ℤ_[p]}
    {z : Γ → E.cofShape → Λ p} (h : E.Kato S τ y b z)

local notation "R" => Λ p

section
variable (v : Ideal (Λ p)) [v.IsPrime]

local notation "M" => Crew h.eligible τ
local notation "T" => v.primeCompl
local notation "O" => Localization T

/-- Ordinary class, before Euler factors and division by b. -/
abbrev holding := entry T (pilot h)

abbrev stock := colIndex O (holding h v)

abbrev burden := gauge T (minimal p M)

/-- Cost of b itself. -/
abbrev divisor (_ : E.Kato S τ y b z) (v : Ideal R) [v.IsPrime] :=
  toll v.primeCompl (C b)

/-- Nonnegative excess in the absolute lengths after accounting
for the denominator. -/
def Safe : Prop := burden h v + divisor h v ≤ stock h v ∧ stock h v ≠ ⊤

local notation "fee" => E.fare p (wind τ) S
local notation "cols" => E.columns S τ y z

variable (hv : v.height = 1)
include hv

theorem cleared : Clearance p T (post h) (pilot h) fee := by
  obtain ⟨D,m⟩ := exists_model h.eligible.mem (h.eligible.ready_wind τ)
  exact clearance_kato h ((receipt h m).independent h.wedge_early) v hv

theorem holding_firm : Firm O (holding h v) :=
  (cleared h v hv).1

theorem divisor_short : divisor h v ≠ ⊤ := by
  have := dvr_slot v hv
  exact (toll_short T (slot_inj v)).mpr ((map_ne_zero_iff C C_injective).mpr h.ne)

variable {D : Screen (Λ p) (Γ × E.cofShape)} (m : Model S (E.gear p (wind τ)) D)
include m

include h in
theorem columns_pay :
    D.Afford T cols ↔ Pay T (wedge cols) D.psi := by
  have := dvr_slot v hv
  exact D.afford_iff_pay T (slot_inj v) (receipt h m).size (receipt h m).accepts h.wedge_early

/- Used also above 2: accounting for determinant coordinate k : c. -/
theorem quoted {k c : R} (w : ∀ u, c * wedge cols u = k * D.psi u) :
    Quote (stock h v + dusk T M 2) ((burden h v + divisor h v) + dusk T M 1)
      (toll T k) (toll T (C b * c)) := by
  have := dvr_slot v hv
  rw [add_right_comm (burden h v), toll_mul]
  exact (((receipt h m).quote T (slot_inj v) h.wedge_early w).convert
    (cleared h v hv).2).tax _

theorem columns_afford (two : (2:R) ∉ v) :
    D.Afford T cols ↔ burden h v ≤ stock h v ∧ stock h v ≠ ⊤ := by
  have e := ((cleared h v hv).away two).2
  exact ((receipt h m).afford T).trans (and_congr e.le e.credit)

theorem safe_of_afford (two : (2:R) ∉ v)
    (hb : C b ∉ v) (ha : D.Afford T cols) : Safe h v := by
  rw [Safe, divisor, (slot_free v hv _).mpr hb, add_zero]
  exact (columns_afford h v hv m two).mp ha

theorem safe_of_pay (two : (2:R) ∉ v)
    (hb : C b ∉ v) (hp : Pay T (wedge cols) D.psi) : Safe h v :=
  safe_of_afford h v hv m two hb ((columns_pay h v hv m).mpr hp)

variable {h v}

theorem Safe.pay (two : (2:R) ∉ v) (a : Safe h v) :
    Pay T (wedge cols) D.psi := by
  rw [← columns_pay h v hv m, columns_afford h v hv m two]
  exact ⟨le_self_add.trans a.1, a.2⟩

end

section
variable {E' : EC ℚ} {S' : Finset Primes} {y' : E'.cofShape → ℤ} {b' : ℤ_[p]}
    {z' : Γ → E'.cofShape → Λ p} (h' : E'.Kato S' τ y' b' z')

variable (v : Ideal (Λ p)) [v.IsPrime]

local notation "M" => Crew h.eligible τ
local notation "T" => v.primeCompl
local notation "O" => Localization T

local notation "N" => Crew h'.eligible τ
local notation "j" => algebraMap R O

/-- Common absolute burden and common stock net of denominator. -/
def Aligned : Prop :=
  burden h v = burden h' v ∧ stock h v + divisor h' v = stock h' v + divisor h v

variable (hv : v.height = 1)
include hv

/-- Alignment from comparison of Kato columns in ordinary H¹. Scalar k
as in an isogeny comparison; c accounts for further denominators. -/
theorem aligned_of (hb : burden h v = burden h' v)
    (e : LocalizedModule T (M).H1 ≃ₗ[O] LocalizedModule T (N).H1)
    (k : R) (hk : k ∈ T) (c : R) (hc : c ≠ 0)
    (hs : j (c * C b') • e (holding h v) = j (c * k * C b) • holding h' v) :
    Aligned h h' v := by
  have := dvr_slot v hv
  rw [← map_smul] at hs
  have val := congrArg (colIndex O) hs
  rw [colIndex_equiv, colIndex_smul (holding_firm h v hv), colIndex_smul (holding_firm h' v hv),
    ← toll_eq, ← toll_eq, toll_mul, toll_mul, toll_mul, toll_free T hk, add_zero,
    add_comm (toll T c), add_comm (toll T c), ← add_assoc, ← add_assoc] at val
  exact ⟨hb, WithTop.add_right_cancel ((toll_short T (slot_inj v)).mpr hc) val⟩

variable {h h' v}

theorem Aligned.converts (a : Aligned h h' v) :
    Converts (stock h v) (burden h v + divisor h v)
      (stock h' v) (burden h' v + divisor h' v) := by
  refine .via (divisor_short h' v hv) (divisor_short h v hv) a.2 ?_
  rw [a.1, add_right_comm]

theorem Aligned.safe_iff (a : Aligned h h' v) : Safe h v ↔ Safe h' v :=
  and_congr (a.converts hv).le (a.converts hv).credit

end

variable {S' : Finset Primes} {y' : E.cofShape → ℤ} {b' : ℤ_[p]}
    {z' : Γ → E.cofShape → Λ p} (h' : E.Kato S' τ y' b' z')

theorem dusk_same (T : Submonoid R) (i : ℤ) :
    dusk T (Crew h.eligible τ) i = dusk T (Crew h'.eligible τ) i := rfl

/-- Independence of the ratio attached to Kato columns: on aligned
supports of the same curve, k/(b c) and k'/(b' c') agree up to a unit,
asserted crosswise. -/
theorem linked
    {D D' : Screen R (Γ × E.cofShape)}
    (m : Model S (E.gear p (wind τ)) D)
    (m' : Model S' (E.gear p (wind τ)) D')
    (a : ∀ (v : Ideal R) [v.IsPrime], v.height = 1 → Aligned h h' v)
    {c k c' k' : R}
    (w : ∀ u, c * wedge (E.columns S τ y z) u = k * D.psi u)
    (w' : ∀ u, c' * wedge (E.columns S' τ y' z') u = k' * D'.psi u) :
    Associated (k * (C b' * c')) (k' * (C b * c)) := by
  refine associated_of_toll ⟨_,vertical_prime p⟩ _ _ ?_
  intro v _ hv
  have := dvr_slot v hv
  rw [toll_mul _ k, toll_mul _ k']
  refine (quoted h v hv m w).cross (quoted h' v hv m' w') ?_
  rw [dusk_same h h', dusk_same h h']
  exact ((a v hv).converts hv).add _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
