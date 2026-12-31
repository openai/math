module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.District
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hushing
public import OAI.NumberTheory.Langlands.Absorption
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Winder
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Kernel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-! Lifting a retained horizon step, with Picard pinned if split. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool

open ArithmeticIntersections FundamentalCurve Tower GlobalLanglandsGroup Pulse
variable [HaveRestoration]
variable {B : Base} [B.Valid] [B.R.GroupingKit]
variable {T : Tower B} [T.Valid]


omit [B.R.GroupingKit] in
private theorem piDonor (q : LieQuotient T.K) (d : Donor T.K)
    (h : d.p ∈ (T.motion q).retained) :
    TimeGroup.map q.proj d.F = (T.motion q).alpha d.p d.eval := by
  have mem : d.F ∈ (T.primePt d.p d.eval).D := by
    have hm := d.mem
    let : Nonempty (Level.full (T := T)).CompactPt := ⟨T.primePt d.p d.eval⟩
    rw [MotionEval.stab_eq] at hm
    exact hm
  rw [PrimeMotion.alpha, T.motion_h_eq q h]
  refine Prod.ext (Multiplicative.toAdd.injective d.time) ?_
  have hg := (T.mem_restored q _).mp (T.motion_retained_subset q h)
  refine (goodPrime.displacement_eq hg (T.rational_primePt d.p d.eval) (k := d.F.2) ?_).symm
  simpa [← d.time] using mem

variable [Absorption T.K] [HasPicard T.K] [Picard T.K] [ScopeAPI T] [Hushing T]
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {S : Finset Nat.Primes}

local notation "ι" => ZF.subtype T.K g.i
local notation "V" => veil g.E S
local notation "π" => picard T.K g.i

theorem lift_hit (P : PlaceTower) (hs : g.S₀ ⊆ S)
    (q : LieQuotient T.K) (i : Cell g.split) (hi : i.1 ∉ S)
    (hp : i.1 ∈ (T.motion q).retained)
    (e : B.P.Eval i.1) (pick : e.Picks (posts B i)) :
    ∃ z, TimeGroup.map q.proj z = (T.motion q).alpha i.1 e ∧
      ((∃ x, ι x = z) ↔ i.2.val.arFrob ℚ = 1) ∧
      ∀ x, ι x = z → π x / pin i ∈ V := by
  let d := MotionEval.donor (K := T.K) (p := i.1) e
  have h : d.p ∉ g.S₀ := fun h => hi (hs h)
  have hv : (g.scope P d h).v = i.2 :=
    Subtype.ext (B.sector_eq_iff.mpr pick)
  have iff : (∃ x, ι x = d.F) ↔ (g.scope P d h).v.val.arFrob ℚ = 1 := by
    rw [← Config.frob_one_iff, ← g.scope_theta P d h]; rfl
  refine ⟨d.F,piDonor q d hp,?_,?_⟩
  · rw [hv] at iff
    exact iff
  · intro x hx
    have th := iff.mp ⟨x,hx⟩
    have hu := (g.scope P d h).unram
    have stage : Bandstand.stage g P d h 1 = 1 := by
      rw [Bandstand.stage, ← (g.scope P d h).v.order_arFrob hu, th]
      simp
    have good := Bandstand.stage_veiled g P d h hu (S := S) hi 1
      (z := x) (by rw [stage,zpow_one,hx])
    rw [zpow_one,hv] at good
    exact good

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool
