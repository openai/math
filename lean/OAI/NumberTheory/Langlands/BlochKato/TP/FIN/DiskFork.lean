module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Fork
import Mathlib.Tactic.Abel

/-!
Near-case solution on disks. FIN local.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Gauge Function

variable {R : Type} [Ring R] {p : ℕ}

namespace Tail

variable {X Y Z : Tail R p}

abbrev map (X Y : Tail R p) := X.weight.map Y.weight

structure Sync (X Y : Tail R p) (f : X →ₗ[R] Y) (g : X.Disk →ₗ[R] Y.Disk) : Prop where
  gain : X.disk.Gain Y.disk 0 g
  inc (x) : g (X.inc x) = Y.inc (f x)

variable {f : X →ₗ[R] Y} {g : X.Disk →ₗ[R] Y.Disk}

lemma sync (h : X.weight.Gain Y.weight 0 f) : X.Sync Y f (X.map Y f) :=
  ⟨h.map, map_inc h.bound⟩

lemma Sync.comp (h : X.Sync Y f g) {f' g'} (j : Y.Sync Z f' g') :
    X.Sync Z (f' ∘ₗ f) (g' ∘ₗ g) where
  gain := by simpa only [add_zero] using j.gain.comp h.gain
  inc _ := by rw [LinearMap.comp_apply,LinearMap.comp_apply,h.inc,j.inc]

lemma Sync.sub (h : X.Sync Y f g) {f' g'} (j : X.Sync Y f' g') :
    X.Sync Y (f-f') (g-g') :=
  ⟨h.gain.sub j.gain, fun _ => by rw [LinearMap.sub_apply,LinearMap.sub_apply,
    h.inc,j.inc,map_sub]⟩

lemma Sync.congr (h : X.Sync Y f g) {f' g'} (j : X.Sync Y f' g')
    (e : ∀ x, f x = f' x) : ∀ x, g x = g' x :=
  hat_ext Y.weight.hat_sep h.gain.bound j.gain.bound fun _ => by rw [h.inc,j.inc,e]

lemma Sync.deep (h : X.Sync Y f g) (j : X.Step Y f) {n x}
    (hx : x ∈ X.weight.adhere (X.deep n)) :
    g x ∈ Y.weight.adhere (Y.deep n) :=
  adhere_map h.gain.bound (fun y hy => ⟨_,j.2 _ y hy, h.inc _⟩) hx

variable (X)

lemma sync_turn : X.Sync X X.z X.turn :=
  sync ((X.g.z_gain X.z).mono (by decide))

lemma high_inv (l : List ℕ) (hl : ∀ k ∈ l, 2 ≤ k) :
    Bijective (high p X.turn l) ∧
    ∀ x i, high p X.turn l x ∈ X.disk.ball i ↔ x ∈ X.disk.ball (i-l.length) :=
  Gauge.high_inv (X.g.turn_gain X.z) X.weight.hat_sep X.weight.hat_complete _ hl



lemma sync_high (l : List ℕ) (hl : ∀ k ∈ l, 2 ≤ k) :
    X.Sync X (high p X.z l) (high p X.turn l) where
  gain := by
    intro x hx
    rw [(X.high_inv l hl).2]
    exact X.disk.ball_mono (show _ ≤ 0 by omega) (by simpa only [ball_zero])
  inc x := (high_comm p X.inc (X.g.inc_turn X.z) _ _).symm

end Tail

namespace Fork

variable (F : Fork R p)

abbrev πD := F.Y.map F.C F.π
abbrev tD := F.X.map F.Y F.t
abbrev rD := F.X.map F.Y F.r
def diff := F.tD - F.rD
def legD := F.πD ∘ₗ F.rD

variable {F} (B : F.Beat)

abbrev Beat.σD := F.C.map F.X B.σ
abbrev Beat.w := F.Y.map F.Y B.z'

namespace Near

variable {B} (H : Near B)
include H

lemma sync_π : F.Y.Sync F.C F.π F.πD := Tail.sync (H.proj.1.weight H.comm_π)

lemma sync_r : F.X.Sync F.Y F.r F.rD := Tail.sync (H.restriction.1.weight H.comm_r)

lemma sync_σ : F.C.Sync F.X B.σ B.σD := Tail.sync (H.dual.weight H.comm_σ)

lemma sync_w : F.Y.Sync F.Y B.z' B.w := Tail.sync (H.gain_z.weight H.comm_z)

/-- Map of the nth weighting summand gains a fixed gap by speed. -/
lemma gain_t : F.X.weight.Gain F.Y.weight B.gap F.t := by
  apply Gain.weight_left
  intro n x hx
  obtain ⟨y,hy⟩ := H.speed n x
  have int : y ∈ F.Y.g.unit := (H.edge.iso.pow _ y).mp
    (hy.symm ▸ H.transmission.1.unit ((H.vertex.iso.pow n x).mpr hx))
  rw [← hy,add_comm, ← Nat.cast_add]
  exact (F.Y.g.z_gain F.Y.z).pow_one _ (F.Y.g.weight_le _ int)

lemma sync_t : F.X.Sync F.Y F.t F.tD := Tail.sync (H.gain_t.mono (by omega))

lemma sync_d : F.X.Sync F.Y F.d F.diff := H.sync_t.sub H.sync_r

lemma sync_leg : F.X.Sync F.C F.leg F.legD := H.sync_r.comp H.sync_π

/-- Ordinary leg reflects integrality via dual. -/
lemma leg_iso : F.X.g.IsoBall F.C.g F.leg := fun x =>
  ⟨fun hx => (high_iso H.vertex.iso B.h _).mp (H.dual_left x ▸ H.dual.unit hx),
    fun hx => H.proj.1.unit (H.restriction.1.unit hx)⟩


lemma dual_left_disk (x) : B.σD (F.legD x) = high p F.X.turn B.h x :=
  (H.sync_leg.comp H.sync_σ).congr (F.X.sync_high _ H.high_ok) H.dual_left _

lemma dual_right_disk (x) : F.legD (B.σD x) = high p F.C.turn B.h x :=
  (H.sync_σ.comp H.sync_leg).congr (F.C.sync_high _ H.high_ok) H.dual_right _

lemma leg_bij : Bijective F.legD := by
  constructor
  · intro x y h
    exact (F.X.high_inv _ H.high_ok).1.1 (by rw [← H.dual_left_disk, ← H.dual_left_disk,h])
  · intro c
    obtain ⟨x,rfl⟩ := (F.C.high_inv _ H.high_ok).1.2 c
    exact ⟨_,H.dual_right_disk _⟩

/-- Recurrence operator gain. -/
lemma advance {x y i} (h : F.legD y = F.πD (F.tD x))
    (hx : x ∈ F.X.disk.ball i) :
    y ∈ F.X.disk.ball (i+1+B.l.length) := by
  have he : i+1+B.l.length =
      0+(0+(B.gap+i))-B.h.length := by unfold Beat.gap; omega
  rw [he, ← (F.X.high_inv _ H.high_ok).2, ← H.dual_left_disk,h]
  exact H.sync_σ.gain.ball (H.sync_π.gain.ball (H.gain_t.map.ball hx))

/-- Solve on designated criticals by recurrence. -/
lemma designated : Bijective (⇑(F.πD ∘ₗ F.diff)) := by
  let e := LinearEquiv.ofBijective F.legD H.leg_bij
  let f := e.symm.toLinearMap ∘ₗ F.πD ∘ₗ F.tD
  have ef x : F.legD (f x) = F.πD (F.tD x) := e.apply_symm_apply _
  have gain : F.X.disk.Gain F.X.disk 1 f := by
    intro x hx
    rw [← ball_zero] at hx
    exact F.X.disk.ball_mono (by omega) (H.advance (ef _) hx)
  have fac : ⇑(F.πD ∘ₗ F.diff) = Neg.neg ∘ F.legD ∘ (LinearMap.id - f : _ →ₗ[R] _) := by
    ext x
    change F.πD (F.tD x - F.rD x) = -F.legD (x - f x)
    rw [map_sub,map_sub,ef,neg_sub]
    rfl
  rw [fac]
  exact neg_bijective.comp (H.leg_bij.comp
    (neumann F.X.weight.hat_sep F.X.weight.hat_complete f gain).1)

lemma diff_injective : Injective F.diff :=
  fun _ _ h => H.designated.1 (congrArg F.πD h)

lemma injective : Injective F.d := fun _ _ h =>
  H.vertex.inc_injective <| H.diff_injective <| by rw [H.sync_d.inc,H.sync_d.inc,h]


lemma solve_disk {y} (hy : y ∈ F.valid) : ∃ x, F.diff x = F.Y.inc y := by
  obtain ⟨x,hx⟩ := H.designated.2 (F.πD (F.Y.inc y))
  rw [LinearMap.comp_apply] at hx
  refine ⟨x, sub_eq_zero.mp <| H.edge.sep_disk _ fun n => ?_⟩
  obtain ⟨m,hm⟩ := H.detect n
  -- Realize x by ordinary read-zero u through enough depth.
  obtain ⟨v,hv⟩ := H.vertex.lift_low _ H.low_ok x (max n m)
  let u := low p F.X.z B.l v
  have u0 : F.d u ∈ F.valid := H.valid _ (H.low_mem v)
  have err := H.sync_d.deep H.toRules.step_d hv
  rw [map_sub,H.sync_d.inc] at err
  -- Detector applied to y-d u.
  have test := H.sync_π.deep H.proj err
  rw [map_sub,hx,← map_sub,← map_sub,H.sync_π.inc] at test
  have deep := hm _ (F.valid.sub_mem hy u0)
    (H.crit.anti (le_max_right _ _) ((H.crit.inc_deep _ _).mp test))
  have en := F.Y.weight.adhere_mono (H.edge.anti (le_max_left _ _)) err
  have t := Submodule.sub_mem _ en (F.Y.weight.inc_adhere deep)
  rwa [map_sub,sub_sub_sub_cancel_right] at t


lemma adhere_reflect (x) : F.X.inc x ∈ F.X.weight.adhere B.N ↔ x ∈ B.N :=
  (H.shut.weight H.vertex.iso H.low_mem).inc

/-- One recurrence step in the boundedness argument.
Crossing means we can take it inside the ordinary caps. -/
lemma recurrence {x y}
    (eq : F.diff x = F.Y.inc y) (yc : y ∈ F.crossed)
    (yi : y ∈ F.Y.g.unit)
    {u n} (un : u ∈ B.N) (ui : u ∈ F.X.g.unit)
    (h : x - F.X.inc u ∈ F.X.disk.ball n) :
    ∃ v ∈ F.X.g.unit, x - F.X.inc v ∈ F.X.disk.ball (n+1+B.l.length) := by
  have tu : F.t u ∈ F.crossed := by
    have ru : F.r u ∈ F.crossed := ⟨u,rfl⟩
    simpa only [d_apply,sub_add_cancel] using
      F.crossed.add_mem (H.crossed (H.valid _ un)) ru
  obtain ⟨v,hv⟩ := F.crossed.sub_mem tu yc
  refine ⟨v,(H.leg_iso v).mp ?_, H.advance ?_ h⟩
  · rw [hv]
    exact H.proj.1.unit (F.Y.g.unit.sub_mem (H.transmission.1.unit ui) yi)
  · rw [map_sub,map_sub,H.sync_leg.inc,hv,← H.sync_π.inc,map_sub,
      ← H.sync_t.inc,← eq]
    change F.πD (F.rD x) - F.πD (F.tD (F.X.inc u) - (F.tD x - F.rD x)) = _
    rw [← map_sub]
    congr 1
    abel


lemma bounded_integral {x y} (eq : F.diff x = F.Y.inc y) (yc : y ∈ F.crossed)
    (hz : x ∈ F.X.weight.adhere B.N) (yi : y ∈ F.Y.g.unit) (xi : x ∈ F.X.disk.unit) :
    ∃ u ∈ F.X.g.unit, F.X.inc u = x := by
  have aux (n : ℕ) : ∃ u ∈ B.N, u ∈ F.X.g.unit ∧ x - F.X.inc u ∈ F.X.disk.ball n := by
    induction n with
    | zero => exact ⟨0,B.N.zero_mem,F.X.g.unit.zero_mem,by simpa [ball_zero] using xi⟩
    | succ n ih =>
      obtain ⟨u,un,ui,hu⟩ := ih
      obtain ⟨v,vi,hv⟩ := H.recurrence eq yc yi un ui hu
      -- Correct reading of v with a small ordinary w.
      obtain ⟨w,wi,hw⟩ := low_lift H.vertex.iso H.vertex.complete H.low_mem hv
      refine ⟨v+w,(H.adhere_reflect _).mp ?_, F.X.g.unit.add_mem vi ?_, ?_⟩
      · rw [map_add]
        rw [sub_sub] at hw
        simpa only [sub_sub_cancel] using (F.X.weight.adhere B.N).sub_mem hz hw
      · rw [← ball_zero]
        exact F.X.g.ball_mono (by omega) wi
      · rw [map_add,← sub_sub,Nat.cast_succ]
        apply Submodule.sub_mem _ (F.X.disk.ball_mono (by omega) hv)
        apply (F.X.weight.iso_inc.ball _).mpr
        have h := ((iso_id F.X.g).gain.weight_right F.X.z).ball wi
        rwa [zero_add] at h
  apply H.vertex.integral_disk
  intro k
  obtain ⟨u,-,ui,hu⟩ := aux k.toNat
  exact ⟨u,ui,F.X.disk.ball_mono (by omega) hu⟩


/-- Disk solution with ordinary crossed differential and zero reading is ordinary. -/
lemma bounded {x y} (eq : F.diff x = F.Y.inc y) (yc : y ∈ F.crossed)
    (hz : x ∈ F.X.weight.adhere B.N) :
    ∃ u ∈ B.N, F.X.inc u = x := by
  obtain ⟨k,hk⟩ := F.X.disk.some_ball x
  obtain ⟨l,hl⟩ := F.Y.g.some_ball y
  let n := (-min k l).toNat
  have xi : p^n • x ∈ F.X.disk.unit := by
    rw [← F.X.disk.scale_nat,scale_mem_unit_iff]
    exact F.X.disk.ball_mono (by unfold n; omega) hk
  have yi : p^n • y ∈ F.Y.g.unit := by
    rw [← F.Y.g.scale_nat,scale_mem_unit_iff]
    exact F.Y.g.ball_mono (by unfold n; omega) hl
  obtain ⟨u,-,hu⟩ := H.bounded_integral (by rw [map_nsmul,map_nsmul,eq])
    (F.crossed.toAddSubmonoid.nsmul_mem yc _)
    ((F.X.weight.adhere B.N).toAddSubmonoid.nsmul_mem hz _) yi xi
  have hv : F.X.inc (F.X.g.scale (-n) u) = x := by
    rw [F.X.g.map_scale F.X.disk,hu,← F.X.disk.scale_nat,scale_left]
  exact ⟨_,(H.adhere_reflect _).mp (hv.symm ▸ hz),hv⟩

end Near

end Fork

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
