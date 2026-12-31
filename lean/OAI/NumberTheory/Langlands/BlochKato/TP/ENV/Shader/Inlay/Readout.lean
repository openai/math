module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Tag
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat

/-!
# Integer approximation at tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


open Filter TopologicalSpace

structure Readout (S : Shader p ι) (n : ℕ) where
  F : GField
  σ : F.G
  r : F.G
  s : F.G
  L : Matrix ι ι ℤ
  ok : ∀ z, label p F r s z = σ →
        CongMat ((p : ℤ_[p]) ^ n) (S.ρ z) (L.map (Int.castRingHom _))

namespace Readout

variable {n : ℕ} (o : Readout S n)

def zone : Clopens (Gp p) := ico p o.F {o.r⁻¹ * o.σ * o.s}

lemma mem_zone {z} : z ∈ o.zone ↔ label p o.F o.r o.s z = o.σ :=
  label_eq_iff.symm

private lemma residue_continuous (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[p] →+* _) := by
  refine continuous_iff_continuousAt.mpr (fun x =>
    (continuous_const (y:=PadicInt.toZModPow n x)).continuousAt.congr ?_)
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Fact.out : p.Prime).pos
  filter_upwards [Metric.ball_mem_nhds x (show 0 < (p:ℝ)^(-(n:ℤ)) by positivity)] with y hy
  rw [Metric.mem_ball, dist_comm, dist_eq_norm_sub] at hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hy.le


lemma encode (g : S.Good) (n : ℕ) :
    ∃ F : GField, ∀ (σ r s : F.G),
    ∃ L : Matrix ι ι ℤ, ∀ z, label p F r s z = σ →
      CongMat ((p : ℤ_[p]) ^ n) (S.ρ z) (L.map (Int.castRingHom _)) := by
  let R (i j : ι) (z : Gp p) := PadicInt.toZModPow n (S.ρ z i j)
  have cont i j : Continuous (R i j) :=
    (residue_continuous n).comp (g.continuous.matrix_elem i j)
  let U i j u : Clopens (Gp p) :=
    ⟨_,(isClopen_discrete {u}).preimage (cont i j)⟩
  obtain ⟨F,hF⟩ := (eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
    eventually_all.mpr (fun u => eventually_ico (U i j u))))).exists
  refine ⟨F,fun σ r s => ?_⟩
  by_cases h : ∃ z, label p F r s z = σ
  swap; · exact ⟨0,fun z hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨z,hz⟩ := h
  refine ⟨.of fun i j => (R i j z).val, fun z' hz' => CongMat.of_entry (fun i j => ?_)⟩
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero, Matrix.map_apply, Matrix.of_apply, Int.coe_castRingHom,map_intCast,
    Int.cast_natCast,ZMod.natCast_zmod_val]
  obtain ⟨v,hv⟩ := hF i j (R i j z)
  have hu : z ∈ U i j (R i j z) := rfl
  change z' ∈ U i j (R i j z)
  rw [← hv, mem_ico] at hu ⊢
  rwa [label_eq_iff.mp hz', ← label_eq_iff.mp hz]

end Readout

end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
