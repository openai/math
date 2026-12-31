module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Obscure
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Stagehand
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Certificate

/-!
# Collecting the bill

The comparison estimate even after haze.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

open Set Filter
open scoped Topology ENNReal Classical
open TP
open Studio Scale
open scoped DC
open Twist
open Local Fabric

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc

open ENV Gazette

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

variable {s : Theater K p}
  {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}
  {x y z : ℕ}

open FIN CMP

variable (b : Band s S) (J : Finset ℕ) (B : Board) (D : NNReal)

local notation "Q" => b.bench J B D

def bill : s.g.Issue s.T I →ₗ[s.T.target.R] s.T.Obj (fun n => (Q).Warm (height p n)) :=
  (merge s.T).comp (LinearMap.pi (guests b J B D))

variable {b J B D}

namespace Concert
variable {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {v : s.g.Medium I} {t : s.g.Medium MonoT}
  (h : Concert b ρ v t)
  {M : Set ℕ}
include h

private theorem late_mem (i : ↥J) (hi : i.val ∈ M) {σ}
    (hz : ((detect s.T (Q) M).comp (bill b J B D)) σ = 0) :
    late b J B D i σ ∈ haze s.T (Q) i := by
  have z := congrFun hz ⟨i,hi⟩
  let g := s.T.lin fun n => (Q).shave (height p n)
  have pul : s.T.lin (fun _ => LinearMap.proj i) (g (bill b J B D σ)) = late b J B D i σ :=
    trimmed s.T (x := fun j => guests b J B D j σ)
      (fun n j => ((screen b J B D j).slot.f (height p n)).H 1)
      (h.exiting i σ)
  rw [← pul]
  exact (Submodule.Quotient.mk_eq_zero _).mp z

private theorem hears (i : ↥J) (hi : i.val ∈ M) (k) (u)
    (small : s.T.target.length ((haze s.T (Q) i).map (glint s.T (Q) i k)) ≤ u) :
    Offers s.T.target (s.g.Valid s.T J z v t)
      (s.g.postDesk s.T (b.hall i B.C B.C) (s.g.line i D 0) k)
      ((detect s.T (Q) M).comp (bill b J B D)) u := by
  have le : -drip K i (Q).day = s.g.line i D 0 := drip_day _ _ h.arch _
  rw [← le]
  intro _ _ _ f _ hf
  refine (s.T.target.length_mono ?_).trans small
  rintro _ ⟨a,rfl⟩
  exact ⟨_, h.late_mem i hi (hf a), rfl⟩


theorem receipts [ForestTheorem] (j : Aisle s J x y z) (hyM : y ∈ M)
    (hC : 1024 ≤ B.C) :
    s.g.Supplies s.T J x z v t
      (fun D => (detect s.T (b.bench J B D) M).comp (bill b J B D)) := by
  refine h.supply j hC ?_
  intro u u_pos
  obtain ⟨c,cuts⟩ := (h.loaf.pow I).leaf j.ne
  let hall := b.hall y 0 B.C
  let r := ENNReal.ofReal (hall.rent 1 * Real.log p)
  have fin : kilo * (ENNReal.ofReal c * r) ≠ ∞ :=
    ENNReal.mul_ne_top kilo_finite (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  obtain ⟨m,pos,_,le⟩ := loss_choice fin u_pos
  refine ⟨m,pos,?_⟩
  intro a ha tiny
  have slice := cuts a ha.nonneg ha.compact
  have hy : y ∈ ({x,y} : Finset ℕ) := by simp
  have step : S.Step 0 B.C 0 0 := ⟨fun _ => le_rfl, fun _ => by linarith⟩
  have tap := (h.toPlays.fall_view y step).rate s.T
    (h.toPlays.lit ..) h.pin (tree_edge j.ne ha) hy (h.climate I _) ENNReal.ofReal_ne_top
    slice (e := id) (eventually_ge_atTop 0)
  filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually tap] with D meter
  refine h.hears (B := B) (D := D) ⟨y,j.leaf⟩ hyM _ _ ?_
  refine (length_crop_haze ..).trans (meter.le.trans (le_trans ?_ le))

  change kilo * (ENNReal.ofReal (c * a.mass) * r) ≤ _
  rw [ENNReal.ofReal_mul' (Seam.mass_nonneg ha.nonneg), mul_right_comm _ _ r, ← mul_assoc]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal tiny)

end Concert

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc
