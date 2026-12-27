module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song.RodImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.First
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLimit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# First local variation along CM shifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

namespace Song

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star Filter Topology Cubic
open scoped LocalNorm Analytic

variable [Palette] (p : Primes) {K : Type} [NontriviallyNormedField K] [LocalFld K]

local notation "Ka" => AlgebraicClosure K
local notation "Eb" => GS.bc refE.toGS (algebraMap ℚ K)
local notation "extPts" => refE.extend K Ka
local notation "a" => algebraMap K Ka

variable (K) in
def breath : (Eb).bounded →+ K :=
  (dtOver eqn K).toLinearMap.toAddMonoidHom.comp (Eb).padicLog

variable [NormedAlgebra ℚ_[p] K]

private lemma pulse :
    ∃ b : ℕ, 0 < b ∧ ∀ P : (Eb).bounded,
      let q (n : ℕ) : refE.pts K := (p.val ^ n) • b • P.val
      Tendsto q atTop (𝓝 0) ∧
        Tendsto (fun n => t (q n) / (p.val : K)^n) atTop (𝓝 (b • breath K P)) := by
  have hp : ‖(p.val : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨b,hb,hlim⟩ := (Eb).exists_tendsto_padicLog p hp
  refine ⟨b,hb, fun P => ⟨(hlim P).1,?_⟩⟩
  let V := eqn.map (algebraMap ℚ K)
  let q (n : ℕ) : (grp V).pt (.id K) := (p.val ^ n) • b • P.val
  have hq : Tendsto q atTop (𝓝 0) := (hlim P).1
  let v : (grp V).Lie := (Eb).padicLog P
  have hd : (atInf V).dlie (inf_zero V) (ct V) v = breath K P :=
    (dlie_inf V (f := .id K) v).1
  rw [← hd]
  refine ((hlim P).2 (atInf V) (inf_zero V) (ct V)).congr' ?_
  filter_upwards [hq.eventually ((atInf V).eventually_contains (inf_zero V))] with n hn
  change _ * ((atInf V).coord _ (q n) - (atInf V).coord _ (0 : (grp V).pt (.id K))) = t (q n) / _
  rw [(inf_coord V hn).1, (inf_coord V (inf_zero V)).1, t_zero, sub_zero, inv_mul_eq_div]

variable {i : gField →ₐ[ℚ] K} {e : Qa →+* AlgebraicClosure K}

def Stirs (e : Qa →+* Ka) (P : refE.pts K) (v : K) :=
  ∀ (w : Gauss ℤ) (X : refE.pts Ka), X ≠ 0 →
    Tendsto (fun n : ℕ =>
      (x (X + (p.val^n) • cmEt e.toRatAlgHom w (extPts P)) - x X) / (p.val : Ka)^n)
      atTop (𝓝 (2*y X * (e (gEmbed w) * a v)))

omit [NormedAlgebra ℚ_[p] K] in
private lemma first_large (L : Type) [NormedField L] [NormedAlgebra K L]
    [Algebra ℚ L] [IsScalarTower ℚ K L]
    (q : ℕ → refE.pts K) {v : K}
    (hq : Tendsto q atTop (𝓝 0))
    (ht : Tendsto (fun n => t (q n) / (p.val:K)^n) atTop (𝓝 v))
    (X : refE.pts L) (hX : X ≠ 0) :
    Tendsto (fun n => (x (X + refE.extend K L (q n)) - x X) / (p.val:L)^n)
      atTop (𝓝 (2*y X * algebraMap K L v)) := by
  let : NontriviallyNormedField L := {
    toNormedField := inferInstance
    non_trivial := by
      obtain ⟨z,hz⟩ := NormedField.exists_lt_norm K 1
      exact ⟨algebraMap K L z,by rwa [norm_algebraMap']⟩ }
  apply x_first hX
  · have : Continuous (refE.extend K L) := refE.continuous_extend
    have h := this.continuousAt.tendsto.comp hq
    rw [map_zero] at h
    exact h
  · refine (((continuous_algebraMap K L).tendsto _).comp ht).congr (fun n => ?_)
    rw [Function.comp_apply,map_div₀,map_pow,map_natCast,t_extend]

lemma stirs_multiple (hi : Sits e i) :
    ∃ b : ℕ, 0 < b ∧ ∀ P : (Eb).bounded, Stirs p e (b • P.val) (b • breath K P) := by
  obtain ⟨b,hb,h⟩ := pulse p (K:=K)
  refine ⟨b,hb,fun P w X hX => ?_⟩
  let Q := (cmHom i w).bounded P
  let q (n : ℕ) : refE.pts K := (p.val ^ n) • b • Q.val
  have hq : Tendsto q atTop (𝓝 0) := (h Q).1
  have hv : breath K Q = i (gVal w) * breath K P := by
    change dtOver eqn K ((Eb).padicLog ((cmHom i w).bounded P)) = _
    rw [GS.NatHom.padicLog_bounded,cmHom_lie,LinearMap.smul_apply,map_smul]
    rfl
  have ht := (h Q).2
  rw [hv,nsmul_eq_mul,mul_left_comm,← nsmul_eq_mul] at ht
  have ew : a (i (gVal w)) = e (gEmbed w) := DFunLike.congr_fun hi (gVal w)
  simp_rw [hi.cm,map_nsmul (cmLoc i w)]
  have eq (n : ℕ) :
      (p.val ^ n) • extPts (b • cmLoc i w P.val) = extPts (q n) :=
    (map_nsmul ..).symm
  simp_rw [eq]
  rw [← ew,← map_mul]
  exact first_large p Ka q hq ht X hX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Song
