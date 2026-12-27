module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Job
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Cris.PhiEquiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Bounds

/-!
# Precision and condition for period-vector transport

To use the period-column comparison on the x truncation of a compact
edge, we choose an order of z-truncation at the endpoints. A crude
uniform choice suffices, by power-divisibility on the roof profile of
the *entire* edge. No dependence on the representation, sensor,
etc.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.Seam

open P3 Filter

/-- To read through order D, it suffices to input representatives
through order N. -/
structure Horizon (E : Seam) (p : Nat.Primes) (D N : ℕ) : Prop where
  le : D ≤ N
  compact : E.Compact
  bound :
    let h := E.roof compact (Set.univ : Set (PhasePair p))
    h.X ^ D ∣ h.Y ^ N

variable {p : Nat.Primes} {E F : Seam} {D D' N N' : ℕ}

lemma Horizon.dvd (h : E.Horizon p D N) {k : EdgeProfile p}
    (le : k ≤ E.roof h.compact Set.univ) :
    k.X ^ D ∣ k.Y ^ N := by
  simpa using map_dvd (EdgeProfile.res _ _ le) h.bound

lemma Horizon.dvd' (h : E.Horizon p D N) (s : Set (PhasePair p)) :
    (E.roof h.compact s).X ^ D ∣ (E.roof h.compact s).Y ^ N :=
  h.dvd (E.roof_mono_event _ (Set.subset_univ _))

lemma Horizon.restrict (h : E.Horizon p D N) (hc : F.Compact) (le : F ≤ E) :
    F.Horizon p D N :=
  ⟨h.le,hc,h.dvd (F.roof_mono _ _ le Set.Subset.rfl)⟩

lemma Horizon.mono (h : E.Horizon p D N) (d : D' ≤ D) (n : N ≤ N') :
    E.Horizon p D' N' :=
  ⟨(d.trans h.le).trans n,h.compact,(pow_dvd_pow _ d).trans
    (h.bound.trans (pow_dvd_pow _ n))⟩

lemma Horizon.scale (h : E.Horizon p D N) (k : ℕ) :
    E.Horizon p (D*k) (N*k) := by
  refine ⟨Nat.mul_le_mul_right k h.le,h.compact,?_⟩
  dsimp only
  rw [pow_mul, pow_mul]
  exact pow_dvd_pow_of_dvd h.bound _

lemma exists_horizon (hc : E.Compact) (p : Nat.Primes) (D : ℕ) :
    ∃ N, E.Horizon p D N := by
  obtain ⟨k,h⟩ := (E.roof hc (Set.univ : Set (PhasePair p))).X_dvd_pow_Y
  have a : E.Horizon p 1 (k+1) :=
    ⟨by omega,hc, by dsimp only; rw [pow_one]; exact h.trans (pow_dvd_pow _ (Nat.le_succ k))⟩
  exact ⟨(k+1)*D, by simpa using a.scale D⟩

lemma eventually_horizon (hc : E.Compact) (p : Nat.Primes) (D : ℕ) :
    ∀ᶠ N in atTop, E.Horizon p D N := by
  obtain ⟨k,h⟩ := exists_horizon hc p D
  filter_upwards [eventually_ge_atTop k] with _ n
  exact h.mono le_rfl n

end BSD.P2.Seam

namespace BSD.P4.MatRep

open P2 P3 Common.Hodge

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Winding action y → x in this phase convention. -/
abbrev shiftPhi (X : LocalRep p ι) (d : ℤ) :=
  Cris.phiEquiv (base p) X.V ^ (-d)

/-- Phases where two period vectors should match. -/
def sync (X : LocalRep p ι) (E : Seam) (vx vy : X.DC) : Set (PhasePair p) :=
  {z | ∀ d, E.Matches z d → vx = X.shiftPhi d vy}

lemma measurableSet_sync (X : LocalRep p ι) (E) (vx vy) :
    MeasurableSet (X.sync E vx vy) := by
  rw [sync, _root_.Set.ofPred_forall]
  refine MeasurableSet.iInter fun d => MeasurableSet.imp (E.measurableSet_matches p d) ?_
  by_cases h : vx = X.shiftPhi d vy <;> simp [h]

variable {X : LocalRep p ι} {E F : Seam} {vx vy : X.DC}

lemma sync_restrict (le : F ≤ E) : X.sync E vx vy ⊆ X.sync F vx vy :=
  fun _ h d m => h d (m.mono le)

lemma sync_smul (a : ℚ_[p]) :
    X.sync E vx vy ⊆ X.sync E (a • vx) (a • vy) := by
  intro _ h d m
  rw [h d m,map_smul]

lemma sync_swap {z : PhasePair p} (h : z ∈ X.sync E vx vy) :
    z.swap ∈ X.sync E.transpose vy vx := by
  intro d m
  rw [h (-d) (Seam.transpose_matches_swap.mp m), ← LinearEquiv.mul_apply,
    shiftPhi, shiftPhi, ← zpow_add]
  simp

lemma sync_of_fixed {v : X.DC} (h : Cris.phiEquiv (base p) X.V v = v) :
    X.sync E v v = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z d _ => ?_
  symm
  rw [shiftPhi]
  generalize -d = k
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add,LinearEquiv.mul_apply,zpow_one,h,ih]
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add,LinearEquiv.mul_apply,zpow_neg,zpow_one,ih]
    let e := Cris.phiEquiv (base p) X.V
    change e.symm v = v
    exact (congrArg e.symm h.symm).trans (e.symm_apply_apply v)

lemma sync_roof (hc : E.Compact) {s : Set (PhasePair p)}
    (h : s ⊆ X.sync E vx vy) {d} (hd : d ∈ (E.roof hc s).degrees) :
    vx = X.shiftPhi d vy :=
  let ⟨_,m,e⟩ := (E.mem_roof_degrees hc).mp hd
  h m d e

end BSD.P4.MatRep

end OAI.NumberTheory.BirchSwinnertonDyer
