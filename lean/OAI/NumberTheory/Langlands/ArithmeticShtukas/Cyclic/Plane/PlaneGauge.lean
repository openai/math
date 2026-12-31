module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlaneLat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane.PlanePerp
public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge

/-!
# Returning to standard along a balanced matrix
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane

open Matrix AG LatticeModifications Lat _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} {R : Type} [CommRing R]
  [ZeroCast R p] [PerfectRing R p]

local notation "W" => WittVector p R
local notation "G" => Ghost p R
local notation "res" => (WittVector.constantCoeff : W →+* R)

private def ins (v : Fin n → W) := (stdEquiv p n R v).val

private lemma std_ins (v : Vec p n R) :
    v ∈ (std p n R).sub ↔ ∃ w, ins w = v := by
  constructor
  · intro h
    obtain ⟨w,e⟩ := (stdEquiv p n R).surjective ⟨v,h⟩
    exact ⟨w,congrArg Subtype.val e⟩
  · rintro ⟨w,rfl⟩; exact (stdEquiv p n R w).property

private lemma scale_ins (w : Fin n → W) :
    scale 1 (ins w) = ins ((p : W) • w) := by
  rw [scale_one, ins, ins, map_smul]; rfl

private lemma shrink_up_le (x : Plane n r R) : shrinkBy 1 (upward p x) ≤ std p n R := by
  rw [shrink_upward]
  exact (Lat.down_modify _).le

theorem gauge_upward (x : Plane n r R) (g : MatUnit n G)
    (B C : Matrix (Fin n) (Fin n) W)
    (hg : B.map (algebraMap W G) = g.val) (h : B * C = p)
    (hb : Balanced x (B.map res) (C.map res)) :
    gauge g (upward p x) = std p n R := by

  have act (w) : MatUnit.aut g (ins w) = ins (B *ᵥ w) := by
    rw [MatUnit.aut_apply, ← hg]
    exact extend_mulVec _ _ _
  suffices shrinkBy 1 (gauge g (upward p x)) = shrinkBy 1 (std p n R) by
    simpa [← shrinkBy_add] using congrArg (shrinkBy (-1)) this
  rw [Lat.gauge, ← transport_shrink]
  refine Lat.ext (Submodule.ext fun v => ?_)
  rw [mem_transport, shrink_def 1 (std ..), mem_transport]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := (std_ins _).mp (shrink_up_le x hv)
    have hk := hb.kills _ ((upward_mem p x w).mp hv)
    have hd : extend n res (B *ᵥ w) = 0 := (extend_mulVec ..).symm.trans hk
    choose z hz using fun i => ((leg_p p R).kernel ((B *ᵥ w) i)).mp (congrFun hd i)
    refine ⟨ins z,(std_ins _).mpr ⟨_,rfl⟩,?_⟩
    rw [scale_ins,act]
    exact congrArg ins (funext hz).symm
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,rfl⟩ := (std_ins _).mp hv
    refine ⟨ins (C *ᵥ w),(upward_mem p x _).mpr ?_,?_⟩
    · change extend n res (C *ᵥ w) ∈ _
      rw [← extend_mulVec]
      exact hb.lands _
    · rw [act, scale_ins, mulVec_mulVec, h, ← nsmul_one, smul_mulVec, one_mulVec,
        Nat.cast_smul_eq_nsmul]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Plane
