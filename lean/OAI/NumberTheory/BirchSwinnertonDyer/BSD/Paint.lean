module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BeadWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.PaneSector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchWeight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TidyMask
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Descend

/-!
# Sector weights in pane gauge

Decompose the **sensed** operation by the level sets of its label.
Restriction to pieces is detected both by accuracy (on the inserts side)
and the projected pane (via the arch-scalar gauge).
Thus `paneSector` describes archWeight in the sensed gauge. Apply to
the integral operation by testing on all probes.

Uniform mask estimates (including varying weights) are a separate matter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 P3 Log SharedCat _root_.CategoryTheory CategoryTheory TopologicalSpace
open P4.Bead

local notation "Zeta" => LocallyConstant ArchSector ℤ


namespace P3

variable {C : Type*} [Category* C] [Preadditive C] {W : Pole ⥤ C}

abbrev Pane.paintMask (A : Pane infinity) (W : Pole ⥤ C) (U : Clopens ArchSector) :=
  A.mask W (paneClopen U)

def Pane.paint (A : Pane infinity) (W : Pole ⥤ C) (φ : Zeta) : A.obj W ⟶ A.obj W :=
  ∑ z ∈ LC.values φ, z • A.paintMask W (LC.fiber φ z)

def Pane.paintMeasure (A : Pane infinity) (hw : Rect.Binary 0 W) :
    LC.Measure ArchSector (A.obj W ⟶ A.obj W) where
  val := A.paintMask W
  bot := Pane.mask_zero hw (U := paneClopen ⊥) (fun _ _ => id)
  sup {U V} hd := by
    have hd' : Disjoint (paneClopen U) (paneClopen V) := by
      rw [← Clopens.coe_disjoint] at hd ⊢
      exact hd.preimage _
    unfold Pane.paintMask
    rw [show paneClopen (U ⊔ V) = paneClopen U ⊔ paneClopen V from rfl, Pane.mask_sup hw _ hd']

theorem Pane.sum_paintMask (A : Pane infinity) (hw : Rect.Binary 0 W) (φ : Zeta) :
    ∑ z ∈ LC.values φ, A.paintMask W (LC.fiber φ z) = 𝟙 _ := by
  let μ := A.paintMeasure hw
  have he : μ.integrate ℤ (.const _ 1) = 𝟙 _ := by
    rw [μ.integrate_const, one_smul]
    exact A.mask_id hw (U := paneClopen ⊤) (fun _ _ => trivial)
  rw [← he]
  exact (show μ.integral (.const _ (1 : ℤ)) = ∑ z ∈ LC.values φ, μ.val (LC.fiber φ z) from by
    simpa only [one_smul] using
      (μ.integral_refine (.const _ (1 : ℤ)) φ (fun _ => 1) (fun _ => rfl))).symm

namespace Through

variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D] [Abelian D]

variable {X : Sh I T D} {F : C ⥤ D} {τ : TMap Pole T}
variable (H : Through F τ W X) [F.Additive]
variable {A : Pane infinity} {p : Pole} {c : Cut T}

open Preadditive

theorem paint_flash (h : A.Filed τ p c) (φ : Zeta)
    (f : (Γ (QSlot X [c])).obj (τ p) ⟶ (Γ (QSlot X [c])).obj (τ p))
    (hf : ∀ z, ∃ w : Cut T, ∃ le : w ≤ c,
      (A.trim (paneClopen (LC.fiber φ z))).Filed τ p w ∧
      f ≫ (Γmap (QSlot.shrink X le)).app (τ p) =
        z • (Γmap (QSlot.shrink X le)).app (τ p)) :
    F.map (A.paint W φ) ≫ H.flash A p c = H.flash A p c ≫ f := by
  let e := H.flashIso h
  have hm (z) :
      e.hom ≫ f ≫ e.inv ≫ F.map (A.paintMask W (LC.fiber φ z)) =
        F.map (z • A.paintMask W (LC.fiber φ z)) := by
    let U := paneClopen (LC.fiber φ z)
    obtain ⟨w, le, hw, he⟩ := hf z
    have he' : F.map (A.proj W U) ≫ (H.flashIso hw).hom =
        e.hom ≫ (Γmap (QSlot.shrink X le)).app (τ p) :=
      H.move_flash_shrink h hw le (by simp)
    have hh : e.hom ≫ f ≫ e.inv ≫ F.map (A.proj W U) = z • F.map (A.proj W U) := by
      rw [← cancel_mono (H.flashIso hw).hom]
      simp only [Category.assoc, zsmul_comp, he', Iso.inv_hom_id_assoc, he, comp_zsmul]

    change _ = F.map (z • (A.proj W U ≫ A.incl W U))
    rw [F.map_zsmul]
    change _ ≫ f ≫ e.inv ≫ F.map (A.proj W U ≫ A.incl W U) = _
    rw [F.map_comp, ← zsmul_comp, ← hh]
    simp only [Category.assoc]
  have eq : e.hom ≫ f ≫ e.inv = F.map (A.paint W φ) := by
    calc
      _ = e.hom ≫ f ≫ e.inv ≫ F.map (∑ z ∈ LC.values φ, A.paintMask W (LC.fiber φ z)) := by
        rw [A.sum_paintMask H.binary, F.map_id, Category.comp_id]
      _ = _ := by simp only [Pane.paint, F.map_sum, comp_sum, hm]
  change F.map _ ≫ e.hom = e.hom ≫ f
  simp [← eq]

end Through
end P3


namespace SharedCat.Sat

variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D] [Abelian D]
variable {X : Sh I T D} {ps qs : List (Cut T)}

theorem after_paint (f : Sat (QSlot X ps) (QSlot X ps) 0) {z : ℤ}
    (hr : QSlot.Restr X ps qs)
    (he : f.descend hr hr = z • Sat.id _) (t : T) :
    (Γmap f.nat).app t ≫ (Γmap (QSlot.res X ps qs hr)).app t =
      z • (Γmap (QSlot.res X ps qs hr)).app t := by
  rw [← NatTrans.comp_app, ← Γmap_comp, ← res_descend_nat hr,
    Γmap_comp, NatTrans.comp_app, he]
  change _ ≫ (z • Sat.id _).Γ.app t t (add_zero _).le = _
  rw [Γ_zsmul, Γ_id, zsmul_app]
  simp

end SharedCat.Sat

namespace P4.Sense

variable {R : Realization} [R.World] {p : Nat.Primes}
variable (T : Sense R p Unit)


abbrev canvasOn (A : Pane infinity) : WZone Unit := .pin () infinity A.cut

lemma canvas_le (A : Pane infinity) (U : Clopens ArchSector) :
    canvasOn (A.trim (paneClopen U)) ≤ canvasOn A :=
  WZone.Under.pin (A.trim_depth_le _)

lemma canvas_labels (A : Pane infinity) (U : Clopens ArchSector)
    {g} (hg : (canvasOn (A.trim (paneClopen U))).Labels g) :
    ArchSector.ofRep (g ()) ∈ U := by
  change 0 < (A.trim (paneClopen U)).depth (g () • PlaceOver.origin infinity).lab at hg
  rw [Pane.trim_depth_lab, ← ArchSector.toPlace_ofRep] at hg
  split at hg
  · rename_i h
    simpa [mem_paneClopen] using h
  · exact lt_irrefl _ hg |>.elim

abbrev path' (p : Nat.Primes) := TMap.ofHom (STw.path p)

lemma path_cut (p : Nat.Primes) (q : Cut Pole) :
    (path' p).cut q = STw.ordPin p () q :=
  STw.ofTT_cut_pinCut ..

variable {A : Pane infinity} {c : Cut (STw p Unit)} {P : Pole}

lemma paint_flash {f : Sat (T.slot 1 [c]) (T.slot 1 [c]) 0}
    (hf : A.Filed (path' p) P c) (wf : (canvasOn A).WFAt p)
    (φ : Zeta) {M : T.TestMat 1 1} (hs : T.Shows (canvasOn A).Fits f M)
    (hm : ∀ g, (canvasOn A).Labels g → M g = φ (ArchSector.ofRep (g ())) • 1) :
    (Obj.toReps T.breezeOver).map (A.paint (R.sWire T.dir) φ) ≫ T.breeze.flash A P c =
      T.breeze.flash A P c ≫ (Γmap f.nat).app (path' p P) := by
  refine T.breeze.paint_flash hf φ _ ?_
  intro z
  let U := paneClopen (LC.fiber φ z)
  let D := A.trim U
  have le : canvasOn D ≤ canvasOn A := canvas_le ..
  let w := STw.ordPin p () D.cut
  have hw : w ≤ c := by
    rw [hf.eq, path_cut]
    exact (STw.ordPin p ()).monotone' (show D.cut ≤ A.cut from A.trim_depth_le _)
  have hd : D.Filed (path' p) P w :=
    ⟨by
      unfold D
      rw [Pane.trim_region, Pane.trim_hi]
      exact fun x hx => hf.aligned x hx.1, (path_cut ..).symm⟩
  refine ⟨w, hw, hd, ?_⟩
  have hr : T.Restr [c] [w] := T.restr_of_le (by simpa using hw)
  refine Sat.after_paint f (hr 1) ?_ _
  have ha : T.Accurate (canvasOn D).Fits [w] (canvasOn D).Labels :=
    T.accurate_self (wf.of_le le (by simp [canvasOn]))
  refine ha.eq (((hs.descend hr).mono fun _ h => h.of_le le)) (Shows.id.zsmul z) ?_
  intro g hg
  rw [hm g (hg.mono le), LC.mem_fiber.mp (canvas_labels A (LC.fiber φ z) hg)]
  rfl

lemma paint_fp {f : Sat (T.slot 1 [c]) (T.slot 1 [c]) 0}
    (hf : A.Filed (path' p) P c) (wf : (canvasOn A).WFAt p)
    (φ : Zeta) {M : T.TestMat 1 1} (hs : T.Shows (canvasOn A).Fits f M)
    (hm : ∀ g, (canvasOn A).Labels g → M g = φ (ArchSector.ofRep (g ())) • 1) (x) :
    (T.breeze.fp A P c x).ap f.nat =
      T.breeze.fp A P c (x.ap (A.paint (R.sWire T.dir) φ)) := by
  unfold Pt.ap Through.fp
  apply Pt.mk_eq_mk.mpr
  rw [← Vec.push_ap, ← Vec.ap_comp, ← Vec.ap_comp, T.paint_flash hf wf φ hs hm]

end P4.Sense


namespace P4.Station.Has

variable {α I : Type}
variable {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}
variable {S : Station R B D} {ps : List (Cut T)}
variable {x y : α → Wrd I} {f : ∀ i, WOp (x i) (y i)}

variable (hf : S.Has ps 0 f) (s : Sonde R b B)

include hf

lemma listenedCost : STw.ofTT s.p (f s.i).cost ≤ 0 := by
  have h := hf.cost s.i
  rw [map_zero] at h
  exact ((STw.ofTT s.p).monotone' h).trans_eq (map_zero (STw.ofTT s.p (I := I)))

abbrev listened := ((f s.i).eval s.sense (s.cuts D ps)).relax (hf.listenedCost s)

lemma listenedRel :
    (hf.src.test s).NatRel (hf.tgt.test s) (S.eval ps 0 f).nat (hf.listened s).nat :=
  ((hf.rel s).relax le_rfl (hf.listenedCost s) (Txn.Fee.zero _)).nat

lemma listenedShows {K : WKey I → Prop} (h : ∀ k ∈ (f s.i).keys, K k) :
    s.sense.Shows K (hf.listened s) ((f s.i).testMat s.p s.sense.n) :=
  ((hf.admits s).shows h).relax _

end P4.Station.Has

namespace P4.Bead.Scroll.Run

variable {C : Context} {S : Scroll C}
variable (n : S.Run) (h : ℝ)

abbrev key (i) := WKey.pin () infinity (n.t.atIndex i)

lemma key_canvas (i) :
    Sense.canvasOn (pane h (n.j i)) = (n.key i).zone := by
  simp [key, Sense.canvasOn]
  apply Subtype.ext
  rw [Pane.coe_cut, pane, Pane.band_depth, add_sub_cancel_left, posPart_eq_self.mpr (Nat.cast_nonneg _)]
  rfl

lemma canvas_wf (k : S.W.Probe) :
    (Sense.canvasOn (pane h (n.j k.i))).WFAt k.p := by
  rw [n.key_canvas, WKey.wfAt_zone]
  simp [key, infinity]

variable (φ : Zeta)

abbrev paintOp (i : S.α) : WOp (I := Unit) 1 1 :=
  (WAtom.archWeight 1 () (n.t.atIndex i) φ).op

theorem paintHas : S.W.station.Has [n.z] 0 (n.paintOp φ) := by
  have := S.W.basic
  exact (Station.Basic.archWeight (S := S.W.station)
    (S.valid 1) () n.t φ φ.isLocallyConstant).has

abbrev paintX : (n.paneTray 1).slot ⟶ (n.paneTray 1).slot :=
  (S.W.station.eval [n.z] 0 (n.paintOp φ)).nat

theorem paintKeys (i) :
    ∀ k ∈ (n.paintOp φ i).keys, (Sense.canvasOn (pane h (n.j i))).Fits k := by
  rw [n.key_canvas]
  simp [paintOp, key]
  exact WZone.fits_zone (n.key i)

theorem paintMatrix (i) (p : Nat.Primes) (d) (g) :
    (n.paintOp φ i).testMat p d g = φ (ArchSector.ofRep (g ())) • 1 := by
  simp only [paintOp, WOp.testMat, WAtom.op_eq, WOp.mat_atom, WAtom.archWeight_mat,
    WAtom.archWeight_key, WKey.label_pin]
  ext k l
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, map_zsmul]
  split <;> simp

def smallMask (U : Clopens ArchSector) : n.smallPane h ⟶ n.smallPane h :=
  S.pack (n.smallPane_concrete h) (n.smallPane_concrete h)
    (fun i => (pane h (n.j i)).paintMask (S.wire i) U)
    ((C.R.tidy_sWire S.b S.axis).pane_mask (n.ok h))


def smallPaint : n.smallPane h ⟶ n.smallPane h :=
  ∑ z ∈ LC.values φ, z • n.smallMask h (LC.fiber φ z)

def paint : n.paneVP h ⟶ n.paneVP h :=
  S.enlarge.map (n.smallPaint h φ)

theorem paint_raw (s : Spec) (i) :
    (n.paint h φ).raw i = (S.bead s i).paneSector h (n.j i) φ := by
  change (VP.eval i).map (n.smallPaint h φ) = _
  simp only [smallPaint, Functor.map_sum, Functor.map_zsmul]
  rfl

theorem paint_eval (i) :
    (VP.evalOver i).map (n.smallPaint h φ) = (pane h (n.j i)).paint (S.wire i) φ := by
  simp only [smallPaint, Functor.map_sum, Functor.map_zsmul]
  rfl

theorem paint_sample (k : S.W.Probe) (v : Vec (n.smallPane h)) :
    n.sample (h := h) k (v.ap (n.smallPaint h φ)) =
      (n.sample (h := h) k v).ap
        ((pane h (n.j k.i)).paint (C.R.sWire k.sense.dir) φ) :=
  show _ = _ from
    (Vec.push_ap (VP.evalOver k.i) v (n.smallPaint h φ)).symm.trans
      (congrArg _ (n.paint_eval h φ k.i))


abbrev listened (k : S.W.Probe) :
    Sat (k.sense.slot 1 [n.cut k]) (k.sense.slot 1 [n.cut k]) 0 :=
  (n.paintHas φ).listened k

theorem test_paint (k : S.W.Probe) (a : Pt (n.paneTray 1).slot) :
    n.testPane k (a.ap (n.paintX φ)) = (n.testPane k a).ap (n.listened φ k).nat :=
  (((n.paintHas φ).listenedRel k).pt a).symm

variable {h} {P : Width}

theorem pt_paint (he : P infinity = h) (v : Vec (n.smallPane h)) :
    (n.pt he v).ap (n.paintX φ) = n.pt he (v.ap (n.smallPaint h φ)) := by
  refine n.eq_testPane ?_ ?_
  · rfl
  intro k
  rewrite [n.test_paint, n.paneTest, n.paneTest, n.paint_sample]
  exact k.sense.paint_fp (n.filed he k) (n.canvas_wf h k) φ
    ((n.paintHas φ).listenedShows k (n.paintKeys h φ k.i))
    (fun g _ => n.paintMatrix φ k.i _ _ g) (n.sample (h := h) k v)

theorem paneRep_paint (he : P infinity = h) :
    (n.paneRep he).Rel (n.paneRep he)
      ((Γmap (n.paintX φ)).app (S.twist P)) (n.paint h φ) :=
  S.rel_section (n.paneRep he) (n.paneRep he) (n.smallPaint h φ)
    (n.paintX φ) (n.pt_paint φ he)

end P4.Bead.Scroll.Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
