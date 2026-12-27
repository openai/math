module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Cuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.AssembleSky
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.DurationTransfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kernel

/-!
# Exact durations for the coefficient sensor

Vertical durations transfer directly by strictness of the fixed-leg display.
Horizontally we compare neighboring legs by the tensor theorem: the smaller-leg
sensor is a simultaneous modification by the leg equation, with étale map
at clearance zero precisely promotion. Thus along this one axis completion,
the image of promotion is exactly equation-times-completed-module.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

open _root_.MeasureTheory MeasureTheory Common.Hodge Filter Limits LegTwist
variable (x : Wrd I) (i : I)

theorem equal_ae {a b : SimpleFunc (Phase p) (WInt p S.n)} (h : a =ᵐ[volume] b) :
    (S.sky x).op i a = (S.sky x).op i b :=
  towerPull_ext _ [S.unet.c i] fun l =>
    (S.fixed x l).op_eq i (S.phaseActs.act_ae i h)


theorem exact_teich (b : SimpleFunc (Phase p) (TiltInt p)) (hb : ∀ q, b q ≠ 0) :
    LevelDuration ((S.sky x).op i (b.map (WInt.teich p S.n)))
      (STw.dur i (Duration.valuationCut b)) := by
  let c := durationPin (S := Seam) i (Duration.valuationCut b)
  let z := b.map (WInt.teich p S.n)
  have hc : ∃ n : ℕ, c ≤ n • S.unet.c i := S.durationPin_bounded _ _
  have hu : IsUnit (S.per.incl z) := by
    refine (SimpleFunc.isUnit_iff _).mpr fun q => ?_
    change IsUnit (WLoc.ι (WInt.map p S.n (AInf.teich (b q))))
    rw [WLoc.ι_map]
    exact WLoc.isUnit_map (by simpa using hb q)
  have hz : ∃ k : ℕ, z ∣ S.per.z ^ k := by
    obtain ⟨u,e⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨k,v,hv⟩ := S.per.clear u
    exact ⟨k,v, phasePeriod_injective (by rw [map_pow,map_mul, ← hv, mul_left_comm,e,mul_one])⟩
  exact duration_of_sheet _ _ _ _ (fun l => (S.sliceSky x l).reg i) hc
    (fun l => (S.fixed x l).levelDuration i hz hc
      (S.phaseActs.duration i b (Eventually.of_forall hb)))


open Space Function

/- Test restricted to each leg is modification by one equation. -/
section

variable (l : Cut Leg)
variable (r : Obj S.P ⥤ AddCommGrpCat) [PreservesFiniteLimits r]
  [PreservesFiniteColimits r] [r.Additive]

local notation "λₗ" => (legCut i l : Cut (STw p I))
local notation "δ" => leg (Subtype.val λₗ)
local notation "ξ" => Leg.xiA p S.n l
local notation "τ" => LegTwist.slice

private theorem sliced (m : I → Leg) :
    WindowIdeal ((S.sliceSky x (m+δ)).test r) i ξ
      (testNat (promote (S.X x) (show m ≤ m+δ from le_add_of_nonneg_right (λₗ).2.2)) r) := by
  have e : m ≤ m+δ := le_add_of_nonneg_right (λₗ).2.2
  let c := S.legScale (-δ)
  have hi (j) (hj : j ≠ i) : c j = 1 :=
    S.legScale_of_zero _ _ (by simp [hj])
  have hr : (c i).val = S.per.incl ξ := by
    simp [c, S.legScale_def, Leg.incl_xiA p S.n l.property]
  obtain ⟨k,hk⟩ := (S.grid x (m+δ)).clear
  refine ((S.fixed x (m+δ)).test_patch hk r).windowIdeal_scale
    ((S.fixed x (m+δ)).respects_testOut k hk r) hi hr (degree_testNat _ r) ?_
  unfold c
  rw [← S.grid_add, add_neg_cancel_right]

  have h := S.clears_grid x e hk
  convert (S.fixed x m).test_patch h r using 1
  exact Map.ext fun y => pi_ext fun t => by
    rw [Map.comp_apply, Splice.testOut, Splice.testOut, proj_testCol, proj_testCol,
      ← Map.comp_apply, ← testMap_prepend, S.promote_fixed x e k h]

omit [PreservesFiniteLimits r] [PreservesFiniteColimits r] [r.Additive] in
private theorem zoom_leg (m : I → Leg) (h : m ≤ m+δ) (y) :
    zoom (S.X x) r (τ (m+δ)) ((test (S.X x) r).shift λₗ y) =
      testNat (promote (S.X x) h) r (zoom _ r (τ m) y) := by
  refine test_ext (fun t j => ?_)
  have e : τ m t + (λₗ).val = τ (m+δ) t :=
    LegTwist.ext (add_zero _) rfl
  rw [testRead_zoom, testRead_shift _ _ e, testRead_nat, testRead_zoom, promote_app]

  rfl

section
variable {X J : Type*} {Y : J → Type*}
variable (u : ∀ j, X → Y j) (hu : Bijective (fun y j => u j y))
  {m : J → J} (hm : Surjective m)
  {f : X → X} {g : ∀ j, Y j → Y (m j)} (h : ∀ j y, u (m j) (f y) = g j (u j y))
include hu h

private theorem inj_pi (hi : ∀ j, Injective (g j)) : Injective f :=
  fun _ _ e => hu.1 (funext fun j => hi j (by rw [← h, ← h, e]))

include hm

private theorem range_pi (y) :
    y ∈ Set.range f ↔ ∀ j, u (m j) y ∈ Set.range (g j) := by
  constructor
  · rintro ⟨z,rfl⟩ j
    exact ⟨_,(h j z).symm⟩
  · intro hy
    choose z hz using hy
    obtain ⟨w,rfl⟩ := hu.2 z
    exact ⟨w,hu.1 (funext (fun j => (hm j).elim fun k e =>
      e ▸ (h k w).trans (hz k)))⟩
end

/-- Reassemble the neighboring-slice comparisons. -/
private theorem ideal_leg :
    WindowIdeal ((S.sky x).test r) i ξ ((test (S.X x) r).shift λₗ) := by
  let X := test (S.X x) r
  let Y m := test (S.slice x m) r
  let u (m) : X → Y m := zoom _ _ (τ m)
  have hu : Bijective (fun y m => u m y) :=
    zoom_bijective _ _ _ ⟨fun _ _ e => Prod.ext (congrArg leg e) (congrArg twist e),
      fun t => ⟨(t.leg,t.twist),rfl⟩⟩


  let v (m) : X.compAt (S.net.c i) → (Y m).compAt (S.unet.c i) :=
    zoomComp _ _ (τ m) rfl
  have hv : Bijective (fun y m => v m y) := zoomComp_sheet_bijective ..
  let t : (I → Leg) → (I → Leg) := (· + δ)
  have ht : Surjective t := (Equiv.addRight δ).surjective
  let g m := testNat (promote (S.X x)
    (show m ≤ t m from le_add_of_nonneg_right (λₗ).2.2)) r
  have h (m y) : u (t m) (X.shift λₗ y) = g m (u m y) :=
    S.zoom_leg x i l r m _ _
  have hc (m y) : v (t m) ((X.shift λₗ).compAt _ y) = (g m).compAt _ (v m y) :=
    zoomComp_natural _ (τ m) rfl (τ (t m)) rfl _ _ (h m) y
  let b m := ((((S.sliceSky x m).test r).w i).act ξ)
  have hb y : y ∈ Set.range ((((S.sky x).test r).w i).act ξ) ↔
      ∀ m, v (t m) y ∈ Set.range (b (t m)) :=
    (range_pi v hv surjective_id (g := fun m => b m)
      (fun m => zoomComp_act _ (τ m) S.unet (S.sky x) i ξ) y).trans ht.forall
  have ih m : WindowIdeal ((S.sliceSky x (t m)).test r) i ξ (g m) :=
    S.sliced x i l r m
  refine ⟨inj_pi u hu h (fun m => (ih m).inj), fun y => (range_pi u hu ht h y).trans ?_,
    inj_pi v hv hc (fun m => (ih m).inj_comp), ?_⟩

  · rw [hb]
    refine forall_congr' fun m => ((ih m).range _).trans ?_
    unfold v
    erw [zoomComp_toComp]
    rfl
  · ext y
    refine (range_pi v hv ht hc y).trans ((forall_congr' fun m => ?_).trans (hb y).symm)
    exact Set.ext_iff.mp (ih m).range_comp _


theorem horizontal_reg : QSlot.Reg (S.X x) λₗ :=
  (reg_iff_test ..).mpr (fun t => (S.ideal_leg x i l (Obj.eval t)).inj)

theorem horizontal_killed {k : ℕ} (hk : ξ ∣ S.per.z ^ k) :
    QSlot.Killed (QSlot (S.X x) [λₗ]) (k • S.net.c i) := by
  refine (killed_iff_test ..).mpr fun t => Map.ext fun y => ?_
  have h := test_isSlot (S.X x) (Obj.eval t) [λₗ]
  obtain ⟨z,rfl⟩ := h.surjective y
  rw [← Map.map_shift]
  exact (h.ker_singleton _).mpr ((S.ideal_leg x i l _).range_dvd hk ⟨_, rfl⟩)

theorem horizontal_inj :
    Injective (((test (S.X x) r).compAt (S.net.c i)).shift λₗ) := by
  rw [← Map.compAt_shift]
  exact (S.ideal_leg x i l r).inj_comp

theorem horizontal_duration :
    (((S.sky x).test r).w i).Duration ξ λₗ := by
  obtain ⟨_,hk⟩ := Leg.xiA_cofinal p S.n l.property
  refine Map.hasDuration_of_image ((((S.sky x).test r).w i).degree _)
    (S.horizontal_inj x i l r) ((((S.sky x).test r).desk i).injective_dvd hk) ?_
  rw [← Map.compAt_shift]
  exact (S.ideal_leg x i l r).range_comp.symm

theorem horizontal_slot {ps} (h : QSlot.Live (S.X x) [S.net.c i] ps) :
    NatDuration (TowerEnd.slot ps h ((S.sky x).op i ξ)) λₗ :=
  slot_duration_of_regular (fun _ => S.horizontal_inj x i l _)
    (fun _ => S.horizontal_duration x i l _) h

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
