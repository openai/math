module
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ArrFlag
import OAI.NumberTheory.HeckeWeil.AR.Polar

/-!
# Flag displacement algebra
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet.Arr
open Ob
variable [C.Length] [C.Complete]
variable {A B : C.Ob} {x y : C.Arr}

def motion (x : C.Arr) (F : A.Flag) : ℝ := dist F (x.pushFlag A F)

theorem Iso.pushFlag_dist (ix : x.Iso) (hx : x :ₒ A ⟶ B) (F G : A.Flag) :
    dist (x.pushFlag B F) (x.pushFlag B G) = dist F G := by
  have h := congrArg Real.sqrt ((ix.via hx).dist_map_sq F G)
  rwa [one_mul, Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem motion_transport (hx : x :ₒ A ⟶ A) (ix : x.Iso)
    {f} (hf : f :ₒ A ⟶ B) (hi : f.Iso) (he : y ⊚ f = f ⊚ x)
    {F : A.Flag} {G : B.Flag} (hg : f.pushFlag B F = G) :
    y.motion G = x.motion F := by
  rw [motion, motion, ← hg, ← pushFlag_comp hf hi.epi, he, pushFlag_comp hx ix.epi, hi.pushFlag_dist hf]

theorem motion_triangle (hx : x :ₒ A ⟶ A) (hy : y :ₒ A ⟶ A)
    (ix : x.Iso) (iy : y.Iso) (F : A.Flag) :
    (x ⊚ y).motion F ≤ x.motion F + y.motion F := by
  unfold motion
  rw [pushFlag_comp hy iy.epi]
  exact (dist_triangle _ (x.pushFlag A F) _).trans (by rw [ix.pushFlag_dist hx])

theorem motion_quadr (hx : x :ₒ A ⟶ A) (hy : y :ₒ A ⟶ A)
    {z} (hz : z :ₒ A ⟶ A) (ix : x.Iso) (iy : y.Iso) (iz : z.Iso)
    (he : y ⊚ x = x ⊚ y) (h : z ⊚ y = A.id) (F : A.Flag) :
    (x ⊚ y).motion F ^ 2 + (x ⊚ z).motion F ^ 2 ≤
      2 * (x.motion F ^ 2 + y.motion F ^ 2) := by
  unfold motion
  have h' : y ⊚ z = A.id := by
    apply iy.epi.cancel (by wt) (by wt)
    rwₒ [comp_assoc, h, comp_id, id_comp]
  have hb : dist F ((x ⊚ z).pushFlag A F) = dist (y.pushFlag A F) (x.pushFlag A F) := by
    have hbot : x ⊚ z :ₒ A ⟶ A := by wt
    rw [← iy.pushFlag_dist hy, ← pushFlag_comp hbot (by wt), ← comp_assoc, he,
      comp_assoc, h', comp_id hx.src]
  have hc : dist (x.pushFlag A F) ((x ⊚ y).pushFlag A F) = dist F (y.pushFlag A F) := by
    rw [pushFlag_comp hy iy.epi, ix.pushFlag_dist hx]
  have hd : dist (y.pushFlag A F) ((x ⊚ y).pushFlag A F) = dist F (x.pushFlag A F) := by
    rw [← he, pushFlag_comp hx ix.epi, iy.pushFlag_dist hy]
  have k := cross_le F (y.pushFlag A F) (x.pushFlag A F) ((x ⊚ y).pushFlag A F)
  rw [hb]
  rw [cross, hc, hd] at k
  linarith only [k]

variable [C.Tensor] [C.Rectangle] [C.ProductLength]

theorem push_rFlag (Z : C.Ob) (hx : x :ₒ A ⟶ B) (ix : x.Iso) (F : A.Flag) :
    (Z.id * x).pushFlag (Z*B) (Z.rFlag A F) = Z.rFlag B (x.pushFlag B F) :=
  ofCuts_eq fun a => by
    have := F.atCut_le a
    rwₒ [atCut_rFlag, atCut_rFlag, (ix.via hx).cut, map_id_mul]

theorem push_left_rFlag (Z : C.Ob) (hx : x :ₒ A ⟶ B) (ix : x.Iso) (F : Z.Flag) :
    (x * Z.id).pushFlag (B*Z) (A.rFlag Z F) = B.rFlag Z F :=
  ofCuts_eq fun a => by
    have := F.atCut_le a
    rwₒ [atCut_rFlag, atCut_rFlag, map_mul_id, map_full hx.src, ix.epi.im, hx.tgt]

theorem motion_rFlag (Z : C.Ob) (hx : x :ₒ A ⟶ A) (ix : x.Iso) (F : A.Flag) :
    (Z.id * x).motion (Z.rFlag A F) ^ 2 = Z.rk * x.motion F ^ 2 := by
  rw [motion, push_rFlag Z hx ix]
  exact (Z.via_rFlag A).dist_map_sq ..

end Sheet.Arr
end OAI.NumberTheory.BSD.RADCOM
