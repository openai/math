module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.RayWire
public import OAI.NumberTheory.Langlands.Digit.CatalystAPI

/-!
# Coupling physical readings to catalytic rails
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Measurements Digit

variable {p : ℕ} [Fact p.Prime] {D X : Type} [Finite X] [AddCommGroup D] [Finite D]

def HasPlate {t : ℝ} (d : D →+ DepthRing p t) (rs : List (Row p D)) :=
  ∀ k, k ≤ t → imageAt rs k = readLat d k

omit [Fact p.Prime] in
lemma Sweep.band (w : Sweep p) : Band p w.a w.b w.h := ⟨w.pos,w.lt,w.fits,w.nonneg⟩


variable [PPower p D]

lemma plate [CatalystAPI] {t : ℝ} (d : D →+ DepthRing p t) :
    ∃ rs, HasPlate d rs := by
  obtain ⟨k,hk⟩ := exists_k_mul_logP p t
  obtain ⟨f,h⟩ := ReadFacts.conversion d k hk
  refine ⟨[⟨k,f,0⟩],fun s hs => ?_⟩
  rw [h.lat _ hs,imageAt,Sweep.field_eq]
  simp [Row.lat, Sweep.focus]
  rfl

variable {w : Sweep p} {rs : List (Row p D)}

lemma HasPlate.target {d : D →+ DepthRing p (w.b*w.h)} (h : HasPlate d rs) :
    w.target rs = catalyst w.a w.b w.h d := by
  have e : Sweep.field rs w.sharp = catalystBand w.a w.b w.h d := by
    funext u
    rw [field_at,h _ (w.bound _),Sweep.sharp,catalystBand]
    split
    · rw [Set.piecewise_eq_of_mem _ _ _ (by assumption)]
    rw [readLat_nonpos _ le_rfl, Set.piecewise_eq_of_notMem _ _ _ (by assumption)]
  exact congrArg (periodize w.lo) e

variable [ProfileAPI]
open Measurements.Reading

def cell (y : X → unitBall (Cp p)) :=
  Battery.one (Measurements.Reading.physical y) (valid_physical y)

lemma HasPlate.coupled {t : ℝ} {d : D →+ DepthRing p t} (h : HasPlate d rs)
    (y : X → unitBall (Cp p)) (z : X → D)
    (hm : ∀ i, d (z i) = depthMk p t (y i)) :
    (cell y).Coupled z rs t := by
  intro v k _ hk
  have e : DA.extend p d (combine p (DA.ι p ∘ z) v) =
      depthMk p t (∑ᶠ i, Ainf.theta p (Cp p) (v i) * y i) := by
    let := Fintype.ofFinite X
    rw [combine_apply,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Function.comp_apply,DA.extend_ι,hm,Algebra.smul_def,
      depthRing_algebraMap,map_mul]
  rw [cell,Battery.holds_one,mem_physical,h k hk,spanned,LinearMap.comp_apply,
    inc_mem_readLat,e,depthMap_depthMk,depthMk_eq_zero,min_eq_left hk]
  rfl

lemma HasPlate.joint {t : ℝ} {d : D →+ DepthRing p t} (h : HasPlate d rs)
    (z : X → D) (F : X × D → unitBall (Cp p))
    (hm : ∀ i, d (i.2 + z i.1) = depthMk p t (F i)) :
    (Battery.joint z rs).Same (cell F) t := by
  intro v k hk hkt
  rw [Battery.joint_iff]
  exact (h.coupled F _ hm v k hk hkt).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
