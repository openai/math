module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Eye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Anchor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.ArtinAPI
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldWeights
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Local nontriviality at p
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

open CategoryTheory AlgebraicGeometry
open Common.Cubic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
open IsLocalRing

variable {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra ℚ K]

local notation "O" => LocalInt K
local notation "ι" => algebraMap (LocalInt K) K

variable {p : Primes}

open Special
open scoped BSD.LocalNorm

private theorem few {R : Type} [Field R] (x : Fin p.val → R)
    (hne : ∀ n, x n ≠ 0) (hx : ∀ n, x n ^ p.val = x n) (hi : Function.Injective x) : False := by
  classical
  have hp := p.prop.one_lt
  have sub : Finset.univ.image x ⊆ Polynomial.nthRootsFinset (p.val-1) 1 := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Polynomial.mem_nthRootsFinset (by omega)]
    apply mul_right_cancel₀ (hne n)
    rw [← pow_succ, Nat.sub_add_cancel hp.le, hx, one_mul]
  have h := (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..))
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin] at h
  omega

private theorem split_block (e : Qa →ₐ[ℚ] K) [Fact (IsUnit (2:LocalInt K))]
    (hp : Odd p.val) (hs : IsSquare (-1 : ZMod p))
    {g : GalAbs ℚ} (hg : g ∈ gSub)
    (hf : ∀ z, ‖e z‖ ≤ 1 → ‖e (g z) - (e z)^p.val‖ < 1) :
    betaMod p g ≠ 1 := by
  intro hb
  obtain ⟨u, hu⟩ := visible e p hs
  let A := p.val • tip
  let T := tor p u
  let r := red.comp (refE.mapPts e)
  have ha : p.val • A = tip := by
    unfold A
    have t : (4:ℕ) • tip = 0 := smul_tor _
    obtain ⟨k,hk⟩ := hp
    rw [←mul_smul,hk,show (2*k+1)*(2*k+1)=(k*k+k)*4+1 by ring,
      add_smul,mul_smul,t,smul_zero,zero_add,one_smul]
  have ht : p.val • T = 0 := smul_tor _
  have hord : addOrderOf (r T) = p.val := addOrderOf_eq_prime (by rw [←map_nsmul, ht, map_zero]) hu
  let P (n : Fin p.val) := A + n.val • T
  have fixed (n) : g • P n = P n := by
    unfold P
    rw [smul_add, smul_comm g]
    dsimp only [A,T]
    rw [smul_comm g,gal_tip hg]
    simp [ gal_tor hp.pos.ne', hb, skew_pos hg]
  have pt (n) : p.val • P n = tip := by
    unfold P
    rw [smul_add, ha, smul_comm, ht, smul_zero, add_zero]
  have tne : r tip ≠ -r tip := red_neq _ 1 (by rw [mul_one, two_smul, ←map_add, dup_tip, map_D])

  have neq (n m) : r (P n) ≠ -r (P m) := by
    intro h
    apply tne
    nth_rw 1 [←pt n]
    rw [map_nsmul, h, smul_neg, ←map_nsmul, pt m]
  have ne (n) : r (P n) ≠ 0 := red_nonzero (neq n n)
  refine few (p:=p) (fun n => x (r (P n))) (fun n => x_nonzero (neq n n)) ?_ ?_
  · intro n
    obtain ⟨t, hx, hr⟩ := x_value (ne n)
    rw [x_mapPts] at hx
    have h := hf (x (P n)) (by rw [←hx];exact t.norm_le_one)
    rw [←x_smul, fixed, ←hx] at h
    change _ = x (r (P n)) at hr
    symm
    rw [←hr, ← map_pow, LocalInt.residue_eq]
    rw [←LocalInt.norm_coe]
    change ‖ι (t - t^p.val)‖ < 1
    rw [map_sub, map_pow]; exact h
  · intro n m hx
    have h := ((x_eq_iff (ne n) (ne m)).mp hx).resolve_right (neq n m)
    dsimp only [P] at h
    rw [map_add, map_add, map_nsmul, map_nsmul,map_nsmul] at h
    exact Fin.ext (nsmul_injOn_Iio_addOrderOf (by rw [hord];exact n.isLt)
      (by rw [hord]; exact m.isLt) (add_left_cancel h))

private theorem full (v : FPlace ℚ) (a : ℤ_[v.p]ˣ) :
    ∃ g ∈ v.inertia, cyc ℚ v.p g = a := by
  obtain ⟨g, hg, h⟩ := cyc_pow_localInertia v.Completion v.p a
  exact ⟨v.loc g, ⟨_, hg, rfl⟩, by rw [cyc_loc, h]; change a^v.localDegree=a; rw [v.localDegree_rat, pow_one]⟩

private theorem tuned (p : Primes) :
    ∃ g, g * (ratPlace p).arithFrob⁻¹ ∈ (ratPlace p).inertia ∧ cyc ℚ p g = 1 := by
  obtain ⟨g, hg, h⟩ := full (ratPlace p) (cyc ℚ p (ratPlace p).arithFrob)⁻¹
  change cyc ℚ p g = _ at h
  exact ⟨g * (ratPlace p).arithFrob, by simpa, by rw [map_mul, h, inv_mul_cancel]⟩

private theorem norm_one {g} (hg : g ∈ gSub) (h : cyc ℚ p g = 1) :
    gN (betaMod p g) = 1 := by
  rw [← redLabelOne_beta]
  change gN (gUnits PadicInt.toZMod (beta p g)) = _
  rw [gN_gUnits, gN_beta p hg, h, map_one]

private theorem witness (hp : p.val ≠ 2) (hx : ¬ IsInert p) :
    ∃ g ∈ (ratPlace p).decomp, g ∈ gSub ∧ gN (betaMod p g)=1 ∧ betaMod p g ≠ 1 := by
  obtain ⟨g, hi, hc⟩ := tuned p
  obtain ⟨hd, hf⟩ := ((ratPlace p).mul_arithFrob_pow_inv_mem_iff g 1).mp (by simpa)
  have hfrob : (ratPlace p).arithFrob ∈ gSub := by
    by_contra hn; exact hx ⟨sound_ref _ hp,hn⟩
  have hg : g ∈ gSub := by
    simpa using gSub.mul_mem (inertia_mem (sound_ref _ hp) hi) hfrob
  · refine ⟨g, hd, hg, norm_one hg hc, ?_⟩
    have hs : IsSquare (-1 : ZMod p) := by
      rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
      intro e
      have h := ((gaussChar_eq_one _).mpr hfrob)
      rw [← Units.val_inj, Units.val_one, gaussChar_arithFrob (ratPlace p) hp] at h
      change ZMod.χ₄ (p.val : ZMod 4)=1 at h
      rw [← ZMod.natCast_mod p.val 4,e] at h
      revert h; decide
    have : Fact (IsUnit (2:LocalInt (AlgebraicClosure (ratPlace p).Completion))) :=
      ⟨unit_two hp⟩
    refine split_block (ratPlace p).prolong (p.prop.odd_of_ne_two hp) hs hg (fun z hz => ?_)
    have h := hf z hz
    rw [FPlace.absClosure_apply, map_sub, map_pow, pow_one] at h
    exact h

theorem exists_split_blocker (hp : p.val ≠ 2) (hx : ¬ IsInert p) :
    ∃ b : GLabel p, b ≠ 1 ∧ gN b = 1 ∧
      ∀ w : FPlace gField, w.p = p → ∃ g ∈ w.decomp, ray p g = b := by
  obtain ⟨g, hd, hg, hn, h⟩ := witness hp hx
  exact ⟨_, h, hn, fun _ => ray_norm_one hg hd hn⟩

theorem anchors_exists (hp : p.val ≠ 2) : ∃ b, Anchors p b := by
  by_cases hi : IsInert p
  · refine ⟨gIU,gIU_ne_one,gN_gIU,fun w hw => ?_,fun _ => rfl⟩
    obtain ⟨g,hg,h⟩ := ray_i_inert hi hw
    exact ⟨g,w.inertia_le_decomp hg,h⟩
  obtain ⟨b,hb,hn,h⟩ := exists_split_blocker hp hi
  exact ⟨b,hb,hn,h,fun hh => (hi hh).elim⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
