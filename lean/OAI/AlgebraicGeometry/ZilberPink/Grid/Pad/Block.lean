module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Arrows

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice
variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}
section
variable {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J]

open Matrix OAI.NumberTheory.Transcendence.Groups

local notation "φ" => algebraMap (★ ℤ) (★ ℂ)

theorem maps_inl [DecidableEq I] (X : b.Orb I) (Y : b.Orb J) :
    Maps (matInl I J _) X (tensor X Y) := by
  rw [← map_matInl φ, maps_integral]
  intro K
  rw [band_tensor,Band.zMap_matInl]
  exact arr_inl_pair ..

theorem maps_inr [DecidableEq J] (X : b.Orb I) (Y : b.Orb J) :
    Maps (matInr I J _) Y (tensor X Y) := by
  rw [← map_matInr φ, maps_integral]
  intro K
  rw [band_tensor,Band.zMap_matInr]
  exact arr_inr_pair ..

theorem maps_fst [DecidableEq I] (X : b.Orb I) (Y : b.Orb J) :
    Maps (matFst I J _) (tensor X Y) X := by
  rw [← map_matFst φ, maps_integral]
  intro K
  rw [band_tensor,Band.zMap_matFst]
  exact arr_fst_pair ..

theorem maps_snd [DecidableEq J] (X : b.Orb I) (Y : b.Orb J) :
    Maps (matSnd I J _) (tensor X Y) Y := by
  rw [← map_matSnd φ, maps_integral]
  intro K
  rw [band_tensor,Band.zMap_matSnd]
  exact arr_snd_pair ..

variable {L N : Type} [FrameIx L] [FrameIx N] [Finite L] [Finite N]

theorem tensor_maps (f : Matrix L (I ⊕ J) (★ ℂ)) (X : b.Orb I) (Y : b.Orb J) (Z : b.Orb L) :
    Maps f (tensor X Y) Z ↔ Maps f.toCols₁ X Z ∧ Maps f.toCols₂ Y Z := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← mul_matInl, ← mul_matInr]
  refine ⟨fun h => ⟨h.comp (maps_inl ..),h.comp (maps_inr ..)⟩,fun ⟨h,g⟩ => ?_⟩
  have p := (h.comp (maps_fst X Y)).add (g.comp (maps_snd X Y))
  rwa [Matrix.mul_assoc,Matrix.mul_assoc, ← Matrix.mul_add, matInl_mul_matFst_add,
    Matrix.mul_one] at p

theorem maps_tensor (f : Matrix (I ⊕ J) L (★ ℂ)) (Z : b.Orb L) (X : b.Orb I) (Y : b.Orb J) :
    Maps f Z (tensor X Y) ↔ Maps f.toRows₁ Z X ∧ Maps f.toRows₂ Z Y := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← matFst_mul, ← matSnd_mul]
  refine ⟨fun h => ⟨(maps_fst ..).comp h,(maps_snd ..).comp h⟩,fun ⟨h,g⟩ => ?_⟩
  have p := ((maps_inl X Y).comp h).add ((maps_inr X Y).comp g)
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, matInl_mul_matFst_add,
    Matrix.one_mul] at p

theorem tensor_le [DecidableEq I] [DecidableEq J]
    (X : b.Orb I) (Y : b.Orb J) (Z : b.Orb (I ⊕ J)) :
    tensor X Y ≤ Z ↔ Maps (matInl I J _) X Z ∧ Maps (matInr I J _) Y Z := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← maps_one,tensor_maps, ← mul_matInl, ← mul_matInr, Matrix.one_mul, Matrix.one_mul]

theorem le_tensor [DecidableEq I] [DecidableEq J]
    (Z : b.Orb (I ⊕ J)) (X : b.Orb I) (Y : b.Orb J) :
    Z ≤ tensor X Y ↔ Maps (matFst I J _) Z X ∧ Maps (matSnd I J _) Z Y := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [← maps_one,maps_tensor, ← matFst_mul, ← matSnd_mul, Matrix.mul_one, Matrix.mul_one]

theorem maps_blocks (a : Matrix L I (★ ℂ)) (u : Matrix L J (★ ℂ))
    (v : Matrix N I (★ ℂ)) (d : Matrix N J (★ ℂ))
    (X : b.Orb I) (Y : b.Orb J) (U : b.Orb L) (V : b.Orb N) :
    Maps (fromBlocks a u v d) (tensor X Y) (tensor U V) ↔
      (Maps a X U ∧ Maps u Y U) ∧ Maps v X V ∧ Maps d Y V := by
  rw [maps_tensor,tensor_maps,tensor_maps]
  rfl

end

open Matrix

theorem play_upper {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    {p : Matrix I I (★ ℂ)} {q : Matrix J J (★ ℂ)} {f : Matrix I J (★ ℂ)}
    {X : b.Orb I} {Y : b.Orb J}
    (hp : p.det ≠ 0) (hq : q.det ≠ 0) (h : Maps f Y (play p X)) :
    play (fromBlocks p f 0 q) (tensor X Y) = tensor (play p X) (play q Y) := by
  have d (g : Matrix I J (★ ℂ)) : (fromBlocks p g 0 q).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hp hq
  apply eq_of_ht_le
  · rw [← maps_gl (d f), maps_blocks]
    exact ⟨⟨maps_play_self hp X,h⟩,maps_zero ..,maps_play_self hq Y⟩
  · rw [← play_tensor hp hq, ht_play (d 0), ht_play (d f),det_fromBlocks_zero₂₁,
      det_fromBlocks_zero₂₁]

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadCalculus
