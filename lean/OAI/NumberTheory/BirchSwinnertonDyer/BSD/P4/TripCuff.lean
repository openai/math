module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.ReaderTransport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Coherence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SquarePt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack.StackHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SquareHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps

/-!
# Arch slot on a sensor square: unit padding
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix Kronecker

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I J K : Type}
variable {x y : Wrd I}

namespace WOp

/-- Weave operation. -/
abbrev cuff (w : WW.Weave x y) :=
  (WAtom.coeff x y w.mat).op

@[simp] lemma keys_cuff (w : WW.Weave x y) : (cuff w).keys = [.glob] := rfl
@[simp] lemma cost_cuff (w : WW.Weave x y) : (cuff w).cost = 0 := rfl
@[simp] lemma mat_cuff (w : WW.Weave x y) (p g) : (cuff w).mat p g = w.mat.castInt _ := rfl

lemma cuff_avail (w : WW.Weave x y) : (cuff w).Avail :=
  uniform_avail w.uniform

variable {x₀ y₀ : Wrd I}

/-- Conjugate operation by weaves. -/
def dart (a : WW.Weave x₀ x) (b : WW.Weave y₀ y) (f : WOp x y) : WOp x₀ y₀ :=
  (cuff a).comp (f.comp (cuff b.symm))

variable (a : WW.Weave x₀ x) (b : WW.Weave y₀ y) (f : WOp x y)

lemma dart_avail (hf : f.Avail) : (dart a b f).Avail :=
  (cuff_avail a).comp (hf.comp (cuff_avail _))

@[simp] lemma cost_dart : (dart a b f).cost = f.cost := by simp [dart]

lemma mat_dart (p g) :
    (dart a b f).mat p g = (f.mat p g).submatrix b.e a.e := by
  have ca : a.mat.castInt (PadicInt p) = _ := a.map_mat _
  have cb : b.symm.mat.castInt (PadicInt p) = _ := b.symm.map_mat _
  rw [dart,mat_comp,mat_comp,mat_cuff,mat_cuff,cb,MIso.val_perm_mul,ca,← MIso.symm_perm,
    MIso.val_symm, MIso.mul_inv_perm]
  rfl

lemma testMat_dart (p n g) :
    (dart a b f).testMat p n g = (f.testMat p n g).submatrix b.e a.e := by
  rw [testMat,mat_dart]; rfl

end WOp

variable [Finite I] [LinearOrder I]

namespace Sense
variable (S : Sense R p I) (ps : List (Cut (STw p I))) (w : WW.Weave x y)

lemma heard_cuff : (WOp.cuff w).Heard S ps :=
  (WOp.heard_iff ..).mpr ⟨(WOp.cuff_avail w).ready S,by simp⟩

abbrev ribbon : S.slot x ps ⟶ S.slot y ps :=
  (WOp.cuff w).still S ps le_rfl

lemma writes_ribbon (j : Set I) :
    S.Writes (WKey.InArch j) (S.ribbon ps w) ((WOp.cuff w).mat p) :=
  (S.heard_cuff ps w).writes _ (by simp)

lemma ribbon_symm : S.ribbon ps w ≫ S.ribbon ps w.symm = 𝟙 _ :=
  ((S.writes_ribbon ps w ∅).comp (S.writes_ribbon ps w.symm ∅)).eq .id
    (S.accurate_arch (fun _ h => h.elim))
    (fun _ _ => by simp [← Matrix.castInt_mul])

def ribbonIso : S.slot x ps ≅ S.slot y ps where
  hom := S.ribbon ps w
  inv := S.ribbon ps w.symm
  hom_inv_id := S.ribbon_symm ps w
  inv_hom_id := S.ribbon_symm ps w.symm

lemma ribbon_mirror (v : Pt (S.X x)) :
    S.Mirror v (v.ap (S.ribbon [] w)) w.e := by
  erw [ribbon,WOp.still,Sat.ap_nat]
  have e : ((WOp.cuff w).evalX S).pt v =
      (((WOp.cuff w).eval S []).relax (map_nonpos (STw.ofTT p) le_rfl)).pt v :=
    Pt.eq_of_le (Sat.pt_relax ..) (by simp)
  erw [← e]
  exact WOp.mirror_coeff _ ((WOp.cuff_avail w).ready S) _ w.mat_apply v

@[reassoc] lemma π_ribbon :
    S.π x ps ≫ S.ribbon ps w = S.ribbon [] w ≫ S.π y ps := by
  simpa only [res_nil] using! (S.heard_cuff [] w).res_hom le_rfl (S.restr_nil ps)
end Sense

namespace WOp
variable {z : Wrd I} (S : Sense R p I) (ps : List (Cut (STw p I)))

lemma still_comp (f : WOp x y) (g : WOp y z)
    (hf : f.cost ≤ 0) (hg : g.cost ≤ 0) (h : (f.comp g).cost ≤ 0) :
    (f.comp g).still S ps h = f.still S ps hf ≫ g.still S ps hg := by
  rw [still,still,still,eval_comp]
  rw [← Sat.nat_ofNat (_ ≫ _), Sat.ofNat_comp, Sat.ofNat_nat,Sat.ofNat_nat]
  simp [Sat.relax_comp]

lemma dart_ribbon {x₀ y₀ : Wrd I}
    (a : WW.Weave x₀ x) (b : WW.Weave y₀ y) (f : WOp x y)
    (hf : f.cost ≤ 0) (h : (dart a b f).cost ≤ 0) :
    (dart a b f).still S ps h ≫ S.ribbon ps b = S.ribbon ps a ≫ f.still S ps hf := by
  have hp : (f.comp (cuff b.symm)).cost ≤ 0 := by simpa
  erw [still_comp S ps (cuff a) _ le_rfl hp h, still_comp S ps f (cuff b.symm) hf le_rfl hp,
    Category.assoc,Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (S.ribbon_symm ps b.symm)).trans (Category.comp_id _))

end WOp

variable [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]
namespace Sense
variable (S : Sense R p I) {B : AxBlock (Refinement.Axis 0) J}
    {C : AxBlock (Refinement.Axis 0) K}
    (e : I ↪ K) (l : J ↪ K) (h : S.B.Sub e C) (k : B.Sub l C)
    (d : Disjoint S.B.s B.s)

lemma ribbon_square (u : WW.Weave (1 * 1 : Wrd K) 1) :
    (S.stack e l h k d 1 1).NatRel (S.square e l h k d)
      (𝟙 _) (𝟙 _) ((S.withB C).ribbon [] u) := by
  have x := (S.isPMat 1).spannedHigh
  have y := ((S.withB B).isPMat 1).spannedHigh
  refine Stack.natRel_pt ?_ ?_ ((S.withB C).isPMat 1).toIsWeak x y x y ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  intro v w
  rw [Pt.ap_id,Pt.ap_id]
  apply ((S.withB C).ribbon_mirror u _).unique
  rw [show u.e = Equiv.prodPUnit _ by ext; rfl]
  exact S.stack_square h k d v w

open Filter

lemma ribbon_square_slot (u : WW.Weave (1 * 1 : Wrd K) 1)
    {ps qs rs}
    (rx : QSlot.Regular (S.X 1) ps)
    (ry : QSlot.Regular ((S.withB B).X 1) qs)
    (rz : QSlot.Regular ((S.withB C).X 1) rs)
    (ds : (S.stack e l h k d 1 1).Descends ps qs rs)
    (dq : (S.square e l h k d).Descends ps qs rs) :
    ((S.stack e l h k d 1 1).qslot ds).NatRel ((S.square e l h k d).qslot dq)
      (𝟙 _) (𝟙 _) ((S.withB C).ribbon rs u) := by
  refine Stack.natRel_high (r := S.rays) (s := (S.withB B).rays) ?_ ?_
    (((S.withB C).isPMat 1).qslot rz).toIsWeak ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  filter_upwards [(S.isPMat 1).splitEpi_high rx] with a ha
  filter_upwards [((S.withB B).isPMat 1).splitEpi_high ry] with b hb
  have n := S.ribbon_square e l h k d u a b
  simp only [Γmap,CategoryTheory.Functor.map_id,NatTrans.id_app] at n ⊢
  erw [BiAdd.map_id,Category.id_comp] at n ⊢
  have := (S.tensor h k d).day.map_isSplitEpi ((Γmap (QSlot.π (S.X 1) ps)).app a)
    ((Γmap (QSlot.π ((S.withB B).X 1) qs)).app b)
  erw [← cancel_epi ((S.tensor h k d).day.map ((Γmap (QSlot.π (S.X 1) ps)).app a)
    ((Γmap (QSlot.π ((S.withB B).X 1) qs)).app b)), (S.square ..).natRel_π dq a b,
    ← Category.assoc ((S.tensor h k d).day.map _ _), (S.stack ..).natRel_π ds a b, n,
    Category.assoc, Category.assoc]
  apply congrArg (_ ≫ ·)
  exact ((sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj _).map_comp _ _).symm.trans
    ((congrArg _ ((S.withB C).π_ribbon rs u).symm).trans
      ((sectionsFunctor _ _ _ ⋙ (evaluation _ _).obj _).map_comp _ _))

private lemma through_square
    {ps qs rs} {y : Wrd J} {z : Wrd K}
    (rx : QSlot.Regular (S.X 1) ps)
    (ry : QSlot.Regular ((S.withB B).X 1) qs)
    (rz : QSlot.Regular ((S.withB C).X 1) rs)
    (dx : (S.stack e l h k d x y).Descends ps qs rs)
    (ds : (S.stack e l h k d 1 1).Descends ps qs rs)
    (dq : (S.square e l h k d).Descends ps qs rs)
    (a : WW.Weave (x.reaxis e * y.reaxis l) z)
    (u : WW.Weave (1 * 1 : Wrd K) 1)
    {g : WOp z 1} (hg : g.cost ≤ 0) (hd : (WOp.dart a u g).cost ≤ 0)
    {fx : S.slot x ps ⟶ S.slot 1 ps}
    {fy : (S.withB B).slot y qs ⟶ (S.withB B).slot 1 qs}
    (w : ∀ v w,
      ((S.stack e l h k d 1 1).qslot ds).pt (v.ap fx) (w.ap fy) =
        (((S.stack e l h k d x y).qslot dx).pt v w).ap
          ((WOp.dart a u g).still (S.withB C) rs hd)) :
    (S.stack e l h k d x y).NatRel ((S.square e l h k d).qslot dq)
      (S.π x ps ≫ fx) ((S.withB B).π y qs ≫ fy)
      ((S.withB C).ribbon [] a ≫ (S.withB C).π z rs ≫ g.still _ rs hg) := by
  refine Stack.natRel_pt ?_ ?_ (((S.withB C).isPMat 1).qslot rz).toIsWeak
    (S.isPMat x).spannedHigh ((S.withB B).isPMat y).spannedHigh
    ((S.isPMat 1).qslot rx).spannedHigh (((S.withB B).isPMat 1).qslot ry).spannedHigh ?_
  · exact LegTwist.joinMap_left_rays _ _ _ _
  · exact LegTwist.joinMap_right_rays _ _ _ _
  intro i j
  have r := (S.ribbon_square_slot e l h k d u rx ry rz ds dq).pt
    ((i.ap (S.π _ _)).ap fx) ((j.ap ((S.withB B).π _ _)).ap fy)
  erw [Pt.ap_id, Pt.ap_id,w,
    ← ((S.stack ..).natRel_π dx).pt, ← Pt.ap_comp, WOp.dart_ribbon _ _ a u g hg hd,
    ← Pt.ap_comp, π_ribbon_assoc] at r
  erw [Pt.ap_comp _ fx,Pt.ap_comp _ fy, ← r]

/-- The key naturality. -/
lemma prism_square_left
    {j : I} {x : Wrd I} (ax : x.axes ⊆ {j}) (i : x.ι)
    {P Q} {c}
    (src : S.ArchBound [P] j c)
    (tgt : (S.withB C).ArchBound [Q] (e j) c)
    (dx : (S.stack e l h k d x 1).Descends [P] [] [Q])
    (ds : (S.stack e l h k d 1 1).Descends [P] [] [Q])
    (dq : (S.square e l h k d).Descends [P] [] [Q]) :
    (S.stack e l h k d x 1).NatRel ((S.square e l h k d).qslot dq)
      (S.π x [P] ≫ S.prismR [P] x j i)
      ((S.withB B).π 1 [] ≫ 𝟙 _)
      ((S.withB C).ribbon [] (.rUnit (x.reaxis e)) ≫
        (S.withB C).π (x.reaxis e) [Q] ≫ (S.withB C).prismR [Q] (x.reaxis e) (e j) i) := by
  let a := WW.Weave.rUnit (x.reaxis e)
  let u := WW.Weave.rUnit (1 : Wrd K)
  let f := WOp.rowAt x j i 0
  let g := WOp.rowAt (x.reaxis e) (e j) i 0
  refine S.through_square e l h k d (regular_one _ _ _) (QSlot.regular_nil _)
    (regular_one _ _ _) dx ds dq a u (g := g) (by simp [g]) (by simp [g]) ?_
  have ag : (x.reaxis e).axes ⊆ {e j} := by
    rw [WW.axes_reaxis, ← Set.image_singleton]
    exact Set.image_mono ax
  have wf : (archZone j c).WFAt p := ⟨by simp,c,le_rfl⟩
  have sg : (WOp.dart a u g).Single (.pin (e j) (.infinite ()) 0) := by
    unfold WOp.dart
    exact WOp.Single.comp (by simp) ((WOp.single_rowAt _ _ _ _).comp (by simp))
  intro v w
  simp only [Pt.ap_id,prismR,WOp.still,Sat.ap_nat]
  refine Pt.eq_of_le ?_ (by simp)
  refine S.pt_eval_stack_left_le e l h k d
    (regular_one _ _ _) (QSlot.regular_nil _) dx ds wf src tgt
    ((WOp.rowAt_avail ax i 0).ready _)
    ((WOp.dart_avail a u g (WOp.rowAt_avail ag i 0)).ready _)
    ((WOp.single_rowAt _ _ _ _).fits ⟨c,le_rfl⟩)
    (sg.fits ⟨c,le_rfl⟩)
    ?_ _ _ (by simp) v w
  intro t _
  erw [WOp.testMat_dart, show g = f.reaxis e from (WOp.rowAt_reaxis ..).symm,
    WOp.testMat_reaxis]
  ext ⟨⟨⟩,⟨⟩⟩ ⟨i,⟨⟩⟩
  rw [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,mul_one]
  rfl

lemma prism_square_right
    {j : J} {x : Wrd J} (ax : x.axes ⊆ {j}) (i : x.ι)
    {P Q} {c}
    (src : (S.withB B).ArchBound [P] j c)
    (tgt : (S.withB C).ArchBound [Q] (l j) c)
    (dx : (S.stack e l h k d 1 x).Descends [] [P] [Q])
    (ds : (S.stack e l h k d 1 1).Descends [] [P] [Q])
    (dq : (S.square e l h k d).Descends [] [P] [Q]) :
    (S.stack e l h k d 1 x).NatRel ((S.square e l h k d).qslot dq)
      (S.π 1 [] ≫ 𝟙 _)
      ((S.withB B).π x [P] ≫ (S.withB B).prismR [P] x j i)
      ((S.withB C).ribbon [] (.lUnit (x.reaxis l)) ≫
        (S.withB C).π (x.reaxis l) [Q] ≫ (S.withB C).prismR [Q] (x.reaxis l) (l j) i) := by
  let a := WW.Weave.lUnit (x.reaxis l)
  let u := WW.Weave.lUnit (1 : Wrd K)
  let f := WOp.rowAt x j i 0
  let g := WOp.rowAt (x.reaxis l) (l j) i 0
  refine S.through_square e l h k d (QSlot.regular_nil _) (regular_one _ _ _)
    (regular_one _ _ _) dx ds dq a u (g := g) (by simp [g]) (by simp [g]) ?_
  have ag : (x.reaxis l).axes ⊆ {l j} := by
    rw [WW.axes_reaxis, ← Set.image_singleton]
    exact Set.image_mono ax
  have wf : (archZone j c).WFAt p := ⟨by simp,c,le_rfl⟩
  have sg : (WOp.dart a u g).Single (.pin (l j) (.infinite ()) 0) := by
    unfold WOp.dart
    exact WOp.Single.comp (by simp) ((WOp.single_rowAt _ _ _ _).comp (by simp))
  intro v w
  simp only [Pt.ap_id,prismR,WOp.still,Sat.ap_nat]
  refine Pt.eq_of_le ?_ (by simp)
  refine S.pt_eval_stack_right_le e l h k d
    (regular_one _ _ _) (QSlot.regular_nil _) dx ds wf src tgt
    ((WOp.rowAt_avail ax i 0).ready _)
    ((WOp.dart_avail a u g (WOp.rowAt_avail ag i 0)).ready _)
    ((WOp.single_rowAt _ _ _ _).fits ⟨c,le_rfl⟩)
    (sg.fits ⟨c,le_rfl⟩)
    ?_ _ _ (by simp) w v
  intro t _
  erw [WOp.testMat_dart, show g = f.reaxis l from (WOp.rowAt_reaxis ..).symm,
    WOp.testMat_reaxis]
  ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,i⟩
  rw [Matrix.kroneckerMap_apply,Matrix.one_apply_eq,one_mul]
  rfl

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
