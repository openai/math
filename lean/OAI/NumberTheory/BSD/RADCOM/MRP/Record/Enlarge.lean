module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.PairZip
public import OAI.NumberTheory.BSD.RADCOM.MRP.Amp
import OAI.NumberTheory.BSD.RADCOM.MRP.PackAPI
import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Tensor
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Site

/-!
# Amplification of record tests

Enlarge each site, hence each pair (via link), hence each wing.
Track zips as well as rectangles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


open Arr
variable [C.Tensor]

namespace Sheet.Weave
variable (V W : C.Weave (J × Bool))

theorem mul_paired (π : Equiv.Perm J) :
    (V*W).paired π = V.paired π * W.paired π := rfl

@[wt] theorem mul_pack : (V*W).pack = V.pack * W.pack := rfl

namespace Good
variable {V W} (hv : V.Good) (hw : W.Good)
include hv hw

theorem pairMul_link (i j : J) :
    (V*W).pairMul i j ⊚ V.pack.link W.pack i j = V.pairMul i j * W.pairMul i j := by
  change (_ * _ ⊚ V.pack.unlink W.pack i j) ⊚ _ = _
  rw [comp_assoc, MRP.Pack.unlink_link, comp_id]
  · rfl
  · exact ((hv.pairMul_on i j).mul (hw.pairMul_on i j)).src

variable [Fintype J]

theorem pairZip_amp {x y} (hx : V.PairOn V x) (hy : (V*W).PairOn (V*W) y)
    (he : ∀ i j, y i j ⊚ V.pack.link W.pack i j =
      V.pack.link W.pack i j ⊚ x i j * (W.pack.obj i j).id)
    (π : Equiv.Perm J) :
    (V*W).pairZip (V*W) π y = V.pairZip V π x * (W.obj univ).id := by
  rw [← paired_obj_univ W π]
  have hom := (hv.pairZipOn hv π x).tensor (hv.paired π) (hw.paired π)
    (hv.paired π) (hw.paired π) (hw.paired π).hom_id
  apply (hv.mul hw).pairZip_eq (hv.mul hw) hom
  intro i
  have := hx i (π i)
  have := hy i (π i)
  have := (hv.pairZipOn hv π x).typed {i}
  apply (V.pack.iso_link W.pack i (π i)).epi.cancel (by wt) (by wt)
  rwₒ [comp_assoc, hv.pairMul_link hw, comp_assoc, he, ← comp_assoc, hv.pairMul_link hw,
    ← comp_mul_comp, ← comp_mul_comp, hv.pairZipOn_square hv hx, id_comp, comp_id]

theorem pairRect_amp [C.Rectangle] {π : Equiv.Perm J} {U U' : J → C.Cut}
    (hu : ∀ i, U i ≤ V.pack.full i (π i))
    (he : ∀ i, U' i = (V.pack.link W.pack i (π i)).map (U i * W.pack.full i (π i))) :
    (V*W).pairRect π U' = V.pairRect π U * (W.obj univ).full := by
  rw [pairRect_eq, pairRect_eq, ← paired_obj_univ W π]
  symm
  apply (((hv.paired π).isRect _).tensor (hw.paired π).isRect_full
    (hv.paired π) (hw.paired π)).eq_rect ((hv.paired π).mul (hw.paired π))
  intro i _
  have h : U i ≤ (V.pack.obj i (π i)).full := hu i
  rwₒ [(hv.paired π).rect_singleton, pairCuts, pairCuts, he, ← map_comp,
    hv.pairMul_link hw, MRP.Pack.full, map_mul_cut,
    map_full (hw.src_pairMul ..), (hw.pairMul_iso ..).epi.im,
    (hw.pairMul_on_paired π i).tgt]

end Good
end Sheet.Weave

namespace MRP.Test
variable [C.Rectangle] (t : Test C J) (W : C.Weave (J × Bool))

def enlarge : Test C J where
  V := t.V * W
  K := t.pack.amp W.pack t.K
  T := t.pack.amp W.pack t.T

@[wt] theorem V_enlarge : (t.enlarge W).V = t.V * W := rfl

theorem hi_enlarge (i j b) :
    (t.enlarge W).hi i j b = (t.pack.link W.pack i j).map (t.hi i j b * W.pack.full i j) := by
  unfold hi
  split
  · rfl
  split
  · rfl
  · exact congrFun (congrFun (t.pack.amp_full W.pack).symm i) j

theorem lo_enlarge (i j b) :
    (t.enlarge W).lo i j b = (t.pack.link W.pack i j).map (t.lo i j b * W.pack.full i j) := by
  unfold lo
  split
  · simp
  · split <;> rfl

theorem Z_enlarge [Fintype J] : (t.enlarge W).Z = t.Z * W.obj univ := rfl

namespace Valid
variable {t W} (ht : t.Valid) (hw : W.Good)
include ht hw

theorem enlarge : (t.enlarge W).Valid where
  good := ht.good.mul hw
  K_le := t.pack.amp_mono W.pack ht.K_le
  T_le := t.pack.amp_le_full W.pack t.T

variable [Fintype J]

theorem wingHi_enlarge (π l) :
    (t.enlarge W).wingHi π l = t.wingHi π l * (W.obj univ).full :=
  ht.good.pairRect_amp hw (fun _ => ht.hi_le ..) (fun _ => hi_enlarge ..)

theorem wingLo_enlarge (π l) :
    (t.enlarge W).wingLo π l = t.wingLo π l * (W.obj univ).full := by
  rw [wingLo, wingLo, V_enlarge, Cut.finset_sup_mul]
  apply sup_congr rfl
  intro j _
  apply ht.good.pairRect_amp hw
  · intro i
    split
    · exact (ht.lo_le_hi ..).trans (ht.hi_le ..)
    · exact ht.hi_le ..
  · intro i
    split
    · exact lo_enlarge ..
    · exact hi_enlarge ..

theorem siteHi_enlarge (π r) :
    (t.enlarge W).siteHi π r = t.siteHi π r * (W.obj univ).full := by
  unfold siteHi
  split
  · exact ht.wingHi_enlarge hw ..
  · simp

theorem siteLo_enlarge (π r) :
    (t.enlarge W).siteLo π r = t.siteLo π r * (W.obj univ).full := by
  unfold siteLo
  split
  · exact ht.wingLo_enlarge hw ..
  · simp

end Valid
end MRP.Test
end OAI.NumberTheory.BSD.RADCOM
