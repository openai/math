module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Unramified
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Local conditions from point primitives

If Tamagawa is one, an unramified class with values in elliptic curve
points is trivial. Thus to be Kummer it's enough to have a point primitive
on inertia, even in residue characteristic `p`.

For this we pass from profinite cocycles to the unramified cyclic
calculation in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Local.Unramified`. A cocycle trivial
on inertia vanishes on the kernel of degree modulo some `n`. Its value
at Frobenius is then a point over the unramified degree-`n` extension
with trace zero; solve against Frobenius minus identity (`solves_d`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
open Common CRep
section

open P8.Quintic.Fiber.Local

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

private lemma get_n {M : CRep ℤ (GalAbs K)} [DiscreteTopology M]
    (z : M.Z1) (hi : ∀ g ∈ localInertia K, z g = 0) :
    ∃ n : ℕ+, ∀ g, residueStep n g = 0 → z g = 0 := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((isOpen_discrete ({0} : Set M)).preimage z.continuous) z.one
  refine ⟨⟨N.toSubgroup.index, Nat.card_pos⟩, fun g hg ↦ ?_⟩
  obtain ⟨x, i, h, rfl⟩ := factor_step_zero _ g hg
  rw [z.mul, hi _ h, map_zero, add_zero]
  exact hN (N.toSubgroup.pow_index_mem x)

private lemma invariant {M : CRep ℤ (GalAbs K)} (z : M.Z1)
    (n : ℕ+) (hz : ∀ g, residueStep n g = 0 → z g = 0) (g : GalAbs K)
    (h : GalAbs K) (hh : residueStep n h = 0) :
    M.ρ h (z g) = z g := by
  have h' : residueStep n (g⁻¹ * (h * g)) = 0 := by
    rw [step_mul, step_mul, hh, step_inv, zero_add, neg_add_cancel]
  have hc := z.mul g (g⁻¹ * (h * g))
  rwa [mul_inv_cancel_left, z.mul, hz h hh, zero_add, hz _ h', map_zero, add_zero] at hc

omit [LocalFld K] in
private lemma coc_trace {M : CRep ℤ (GalAbs K)} (z : M.Z1)
    (g : GalAbs K) (n : ℕ) :
    d n (M.ρ g).toAddMonoidHom false (z g) = z (g ^ n) := by
  let f : AddMonoid.End M := (M.ρ g).toAddMonoidHom
  have hf (k : ℕ) : (f ^ k) (z g) = M.ρ (g ^ k) (z g) := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ', pow_succ', map_mul, Module.End.mul_apply, ← hk]; rfl
  change d n f false _ = _
  rw [tr_apply]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ, z.mul, hf]

lemma unramified_trivial (A : AV K) (ht : A.localTamagawa = 1)
    (z : A.galPts.Z1) (hi : ∀ g ∈ localInertia K, z g = 0) :
    H1.mk z = 0 := by
  obtain ⟨n, hn⟩ := get_n z hi
  have hc := (coc_trace z (localFrob K) n.val).trans
    (hn _ (by rw [step_pow, ZMod.natCast_self]))
  obtain ⟨y, hy, he⟩ := solves_d n A ht true _ (invariant z n hn (localFrob K)) hc
  let c := A.galPts.coboundary y
  refine (H1.mk_eq_zero_iff z).mpr ⟨y, sub_eq_zero.mp
    (local_cocycle_zero (c-z) ?_ (sub_eq_zero.mpr he))⟩
  intro g hg
  rw [Z1.sub_apply, hi g hg, sub_zero]
  exact sub_eq_zero.mpr (hy g (by simp [residueStep, localDegreeMap_eq_one_iff.mpr hg]))

end

variable {E : EC ℚ} {p r : Nat.Primes}

/-- Global Kummer witness of nonzero class. -/
lemma seed {c : (V E p).Z1} (x : E.pts Ω) (P : E.pts ℚ)
    (hx : p.val • x = E.extend ℚ Ω P)
    (hP : ¬∃ y, p.val • y = P)
    (hc : ∀ g, valV (c g) = g • x - x) :
    obs c = 0 ∧ H1.mk c ≠ 0 := by
  have h := (E.kummerMod_eq_mk_iff p P c).mpr ⟨x, hx, hc⟩
  exact ⟨(E.kummerMod_exact p _).mpr ⟨P, h⟩,
    fun he ↦ hP ((E.kummerMod_eq_zero_iff p P).mp (h.trans he))⟩

lemma primitive {c : (V E p).Z1} (x : E.pts Ω)
    (h : ∀ g ∈ (ratPlace r).decomp,
      (E.tamagawa (ratPlace r) = 1 → g ∈ (ratPlace r).inertia) →
      valV (c g) = g • x - x) :
    loc (pl r) c ∈ Kummer E p (pl r) := by
  let b : E.galPts.Z1 :=
    (E.galPts.ctorsIncl p).Z1 c - E.galPts.coboundary (E.galPtsEquiv.symm x)
  have he : H1.mk b = obs c := by
    unfold b; rw [map_sub, H1.mk_coboundary, sub_zero]; rfl
  let z := mapZ1 (ratPlace r).loc (E.galPtsRes (ratPlace r).prolong) b
  apply kummer_of_obs
  rw [← he]
  change H1.mk z = 0
  have hz (g : GalAbs (ratPlace r).Completion)
      (hg : E.tamagawa (ratPlace r) = 1 → g ∈ localInertia (ratPlace r).Completion) :
      z g = 0 := by
    have hb : b ((ratPlace r).loc g) = 0 :=
      sub_eq_zero.mpr (h _ ⟨g, rfl⟩ (fun ht ↦ ⟨g, hg ht, rfl⟩))
    unfold z
    rw [mapZ1_apply, hb, map_zero]
  by_cases ht : E.tamagawa (ratPlace r) = 1
  · exact unramified_trivial (E.locAV (ratPlace r)) ht z fun g hg ↦ hz g (fun _ ↦ hg)
  · have : z = 0 := Z1.ext fun g ↦ hz g (fun he ↦ (ht he).elim)
    rw [this, map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Kol
