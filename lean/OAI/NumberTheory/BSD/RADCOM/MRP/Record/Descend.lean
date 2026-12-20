module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Middle
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Close
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.CylinderFlag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Changing
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Grid
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.TensorStack
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Descending the estimate under positive enlargement

The whole display enlarges, including the slices. Grade flags tensor up,
so we can cancel the enlargement rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


private theorem post_over {S : C.Slice} {a b a' f : C.Arr}
    (h : S.Over S a b) (hf : f.src = S.host) (hm : f.Mono)
    (ha : a' :ₒ f.tgt ⟶ f.tgt) (he : a' ⊚ f = f ⊚ a) :
    (S.postHost f).Over (S.postHost f) a' b := by
  obtain ⟨k, hk, hi, hp⟩ := h.sq
  have v := h.src.postHost hf hm
  refine ⟨v,v,ha,h.obj,k,hk,?_,hp⟩
  rw [Slice.i_postHost, ← Arr.comp_assoc, he, Arr.comp_assoc, hi, Arr.comp_assoc]

namespace MRP
open Arr
variable [C.Tensor] [C.Rectangle] [Fintype J] {Λ : Type} [Fintype Λ]
variable {t : Test C J} {X : C.Stack Λ} {π : Λ → Equiv.Perm J} {d : Display t X π}
open Slice Ob
variable {W : C.Weave (J × Bool)}

namespace Test.Valid
variable (ht : t.Valid) (hw : W.Good) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
include ht hw

theorem recHi_enlarge (r) :
    (t.enlarge W).recHi X π r = ((W.obj univ).middle t.Z X.total).map
      ((W.obj univ).full * t.recHi X π r) := by
  rw [recHi, recHi, Cut.mul_finset_sup, map_finset_sup]
  refine sup_congr rfl (fun s _ => ?_)
  rwₒ [ht.siteHi_enlarge hw, map_middle]

theorem recLo_enlarge (r) :
    (t.enlarge W).recLo X π r = ((W.obj univ).middle t.Z X.total).map
      ((W.obj univ).full * t.recLo X π r) := by
  rw [recLo, recLo, Cut.mul_finset_sup, map_finset_sup]
  refine sup_congr rfl (fun s _ => ?_)
  rw [ht.siteLo_enlarge hw, map_middle _ ((ht.siteLo_le ..).trans (ht.siteHi_le ..)) (by wt)]

theorem prev_enlarge (r) :
    (t.enlarge W).prev X π r = ((W.obj univ).middle t.Z X.total).map
      ((W.obj univ).full * t.prev X π r) := by
  rw [prev, prev, Cut.mul_finset_sup, map_finset_sup]
  exact sup_congr rfl (fun _ _ => ht.recHi_enlarge hw ..)

end Test.Valid

namespace Display

def enlarge (d : Display t X π) (W : C.Weave (J × Bool)) : Display (t.enlarge W) X π where
  Y r := (d.Y r).tensorLeft (W.obj univ)
  slice r := ((W.obj univ).whole * d.slice r).postHost ((W.obj univ).middle t.Z X.total)

namespace Valid
variable [C.Biexact] (hd : d.Valid) (hw : W.Good)
include hd hw

omit hw [C.Biexact] in
private theorem middle_host (A : C.Ob) (r) :
    (A.middle t.Z X.total).src = (A.whole * d.slice r).host := by
  rw [src_middle, host_mul, (hd.shows_at r).host]
  rfl

theorem enlarge [C.Reg] : (d.enlarge W).Valid where
  test := hd.test.enlarge hw
  shows_at r := by
    unfold Display.enlarge
    dsimp only
    have h := hd.shows_at r
    have v := (W.obj univ).valid_whole
    refine ⟨(v.mul h.valid).postHost (hd.middle_host _ r) (iso_middle ..).mono,
      tgt_middle .., ?_, ?_, ?_, ?_⟩
    · rw [obj_postHost, obj_mul, h.obj]
      rfl
    · rw [hi_postHost, hi_mul, h.hi, hi_whole, hd.test.recHi_enlarge hw]
    · rw [lo_postHost, h.valid.lo_whole_mul, h.lo, hd.test.recLo_enlarge hw]
    · intro s
      rwₒ [Stack.tensorLeft_inc, Stack.tensorLeft_pr, ← id_mul_comp, Test.Z_enlarge]
      exact post_over (v.over_id.mul (h.over s)) (hd.middle_host _ r)
        (iso_middle ..).mono (by wt) (middle_nat _ _ (by wt))

variable [C.PureRects]

theorem gradeCut_enlarge (r) {U} (hu : U ≤ X.total.full) :
    (d.enlarge W).gradeCut r U = (W.obj univ).full * d.gradeCut r U := by
  have h := hd.shows_at r
  have hcut : t.prev X π r ⊔ t.Z.full * U ≤ (t.Z * X.total).full :=
    sup_le (hd.test.prev_le ..) (Cut.mul_le_full le_rfl hu)
  have v := (W.obj univ).valid_whole
  rw [gradeCut, gradeCut, Test.Z_enlarge, hd.test.prev_enlarge hw,
    ← map_middle_full _ _ hu, ← map_sup, ← Cut.mul_sup_cut]
  unfold Display.enlarge
  dsimp only
  rw [(v.mul h.valid).push_postHost (hd.middle_host _ r), (iso_middle ..).mono.comap_map,
    v.push_mul_any h.valid (by exact le_rfl) (by rw [h.host]; exact hcut), push_whole, inf_idem]
  rw [src_middle]
  exact Cut.mul_le_full le_rfl hcut

variable [C.Length] [C.Complete] [C.ProductLength]

theorem grade_enlarge (r F) :
    (d.enlarge W).grade r F = (W.obj univ).rFlag (d.Y r).total (d.grade r F) :=
  ofCuts_eq fun a => by
    rw [hd.gradeCut_enlarge hw r (F.atCut_le _), ← hd.atCut_grade]
    exact (atCut_rFlag ..).symm

private theorem width_enlarge (r F c) :
    ((d.enlarge W).Y r).width ((d.enlarge W).grade r F) c =
      (W.obj univ).rk * (d.Y r).width (d.grade r F) c := by
  rw [hd.grade_enlarge hw]
  exact width_rFlag ..

private theorem regrade_enlarge [LinearOrder Λ] (r F G) :
    dist (((d.enlarge W).Y r).gradedFlag ((d.enlarge W).grade r F)) ((d.enlarge W).grade r G) ^ 2 =
      (W.obj univ).rk * dist ((d.Y r).gradedFlag (d.grade r F)) (d.grade r G) ^ 2 := by
  have e : ((d.enlarge W).Y r).gradedFlag ((d.enlarge W).grade r F) =
      (W.obj univ).rFlag (d.Y r).total ((d.Y r).gradedFlag (d.grade r F)) := by
    rw [hd.grade_enlarge hw]
    exact Stack.tensorLeft_graded_rFlag ..
  rw [e, hd.grade_enlarge hw]
  exact ((W.obj univ).via_rFlag (d.Y r).total).dist_map_sq ..

theorem descend (hl : W.pack.Live) {F δ} (h : (d.enlarge W).Close F δ) : d.Close F δ where
  width c := by
    apply le_of_mul_le_mul_left _ (hw.rk_total_pos hl)
    have h' := h.width c
    simp_rw [hd.width_enlarge hw, ← mul_sum, Test.Z_enlarge, rk_mul] at h'
    rw [mul_comm t.Z.rk, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (hw.rk_total_pos hl)] at h'
    exact h'.trans (by apply le_of_eq; ac_rfl)
  regrade := by
    intro
    apply le_of_mul_le_mul_left _ (hw.rk_total_pos hl)
    have h' := h.regrade
    simp_rw [hd.regrade_enlarge hw, ← mul_sum, Test.Z_enlarge, rk_mul] at h'
    exact h'.trans (by apply le_of_eq; ac_rfl)

end Valid
end Display
end MRP
end OAI.NumberTheory.BSD.RADCOM
