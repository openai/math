module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.Returns
public import OAI.NumberTheory.BirchSwinnertonDyer.TollHigh

/-!
# Comparing by conjugation

From renderings we get compatibility as entire sheaf maps,
and thus transfer exactness and the scaled pin inverse theorem.
See `ses_reprint` for exactness and `reprintReturns` for the scaled inverse.
-/

@[expose] public section
noncomputable section

/-! ## Square tools -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2.PullSheet

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I : Type*}
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C : Type*} [Category* C]
variable {X X' : Sh I T C} {Y Y' : Sh I U C} {τ : TMap T U}
variable {s : PullSheet τ X Y} {t : PullSheet τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma NatRel.comp {X'' : Sh I T C} {Y'' : Sh I U C} {u : PullSheet τ X'' Y''}
    {f' : X' ⟶ X''} {g' : Y' ⟶ Y''}
    (h : s.NatRel t f g) (h' : t.NatRel u f' g') :
    s.NatRel u (f ≫ f') (g ≫ g') := by
  rw [NatRel, Category.assoc, h', ← Category.assoc, h, Category.assoc,
    Functor.whiskerLeft_comp]

variable [Abelian C]

lemma NatRel.qslot (h : s.NatRel t f g) (ps : List (Cut T)) :
    (s.qslot ps).NatRel (t.qslot ps) (QSlot.map ps f) (QSlot.map _ g) := by
  have hh := h.comp (t.rel_π ps)
  rw [NatRel, ← QSlot.π_map, ← QSlot.π_map,
    Functor.whiskerLeft_comp, ← Category.assoc s.iso.hom, ← s.rel_π,
    Category.assoc, Category.assoc, cancel_epi] at hh
  exact hh

variable [Finite I] [LinearOrder I] [HasVectors C]

lemma of_pt (ext : ∀ f' : X ⟶ X', (∀ x, Pt.ap f x = Pt.ap f' x) → f = f')
    (comm : ∀ x : Pt X, (s.pt x).ap g = t.pt (x.ap f)) :
    s.NatRel t f g := by
  let f' := s.iso.hom ≫ Functor.whiskerLeft τ.functor g ≫ t.iso.inv
  have h : s.NatRel t f' g := by simp [NatRel, f']
  suffices f = f' from this.symm ▸ h
  refine ext _ (fun x => Pt.eq_of_le (t.le_of_pt_le ?_ le_rfl) rfl)
  rw [← comm, h.pt]

end BSD.P2.PullSheet

namespace BSD.P2.PullSheet.NatRel

open _root_.CategoryTheory CategoryTheory SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C : Type*} [Category* C] [Abelian C]
variable {X X' : Sh I T C} {Y Y' : Sh I U C} {τ : TMap T U}
variable {s : PullSheet τ X Y} {t : PullSheet τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

lemma invertible_Γ (h : s.NatRel t f g) {z : CatCenter C}
    (hf : z.onSh.Invertible f) (a : T) :
    z.Invertible ((Γmap g).app (τ a)) := by
  have eq : (Γmap f).app a ≫ (t.app a).hom =
      (s.app a).hom ≫ (Γmap g).app (τ a) :=
    h.txn a
  rw [← (s.app a).inv_hom_id_assoc ((Γmap g).app _), ← eq]
  apply CatCenter.Invertible.iso_comp
  apply CatCenter.Invertible.comp_iso
  obtain ⟨b, m, n⟩ := hf
  exact ⟨(Γmap b).app a,
    by simpa using NatTrans.congr_app (congrArg Γmap m) a,
    by simpa using NatTrans.congr_app (congrArg Γmap n) a⟩

end BSD.P2.PullSheet.NatRel

/-! ## Basic operation comparison -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

/-- Sheet for a covered slice. -/
def page (r : Cover W.b x y) (hx : W.Valid x) (hy : W.Valid y) :
    PullSheet (LegTwist.slice r.legs) (W.old.X y) (W.station.X x) :=
  overlay r (.gate .glob) (W.station.slotNil hx) (W.old.slotNil hy)

variable {r : Cover W.b x y} {s : Cover W.b u v}
variable {f : ∀ i, WOp (x i) (u i)} {g : ∀ i, WOp (y i) (v i)}

lemma Render.global (h : Render .glob 0 f r s 0 g) (p : Pt (W.old.X y)) :
    ((page r h.leg.src.valid h.old.src).pt p).ap (W.station.evalX0 f) =
      (page s h.leg.tgt.valid h.old.tgt).pt (p.ap (W.old.evalX0 g)) := by
  rw [← Sat.pt_ofNat, ← Sat.pt_ofNat]
  unfold Station.evalX0 Station.eval0
  erw [Sat.ofNat_nat, Sat.ofNat_nat]
  exact h.hit h.works.has p

lemma render_basic (h : W.old.Works .glob 0 f) (c : Coat W.b W.I) :
    Render .glob 0 f (.basic c x) (.basic c u) 0
      (fun i => (f i).right (c.satin i).word) := by
  simpa only [map_zero] using reprintRender h c

/-- The operation on the slice for c is conjugate
to the ordinary operation with this coat appended. -/
lemma page_basic (h : W.old.Works .glob 0 f) (c : Coat W.b W.I) :
    (page (.basic c x) h.src (c.valid h.src)).NatRel
      (page (.basic c u) h.tgt (c.valid h.tgt))
      (W.old.evalX0 (fun i => (f i).right (c.satin i).word)) (W.station.evalX0 f) :=
  PullSheet.of_pt (fun _ => (W.old.scan (c.valid h.src)).nat_ext (W.old.scan (c.valid h.tgt)))
    ((render_basic h c).global)

lemma render_left (h : W.old.Works .glob 0 f)
    (t : Cover W.b y v) (hy : W.Valid y) (hv : W.Valid v) :
    Render .glob 0 (fun i => (f i).right (y i)) (t.left x) (t.left u) 0
      (fun i => (f i).right (v i)) where
  leg := (reprintZero (h.right hy)).permit
  old := h.right hv
  fee := by simp
  mat i p l := by
    rw [WOp.mat_right, WOp.mat_right]
    ext
    simp [Matrix.one_apply]
    exact if_congr ((t.e i).injective.eq_iff).symm rfl rfl

lemma page_left (h : W.old.Works .glob 0 f)
    (t : Cover W.b y v) (hy : W.Valid y) (hv : W.Valid v) :
    (page (t.left x) (h.right hy).src (h.right hv).src).NatRel
      (page (t.left u) (h.right hy).tgt (h.right hv).tgt)
      (W.old.evalX0 (fun i => (f i).right (v i)))
      (W.station.evalX0 (fun i => (f i).right (y i))) :=
  PullSheet.of_pt
    (fun _ => (W.old.scan (h.right hv).src).nat_ext (W.old.scan (h.right hv).tgt))
    (render_left h t hy hv).global

end BSD.P4.WX

/-! ## Designated sequences -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (u i)}

lemma ses_reprint (hf : W.old.Works .glob 0 f) (hg : W.old.Works .glob 0 g)
    (h : ∀ v, W.Valid v →
      IsSES (W.old.evalX0 (fun i => (f i).right (v i)))
        (W.old.evalX0 (fun i => (g i).right (v i)))) :
    IsSES (W.station.evalX0 f) (W.station.evalX0 g) := by
  let := Fintype.ofFinite W.I
  refine IsSES.of_app (fun a => ?_)
  let c := Coat.ofLegs a.leg
  have t := h _ (Coat.valid_satin W.allows c.good)
  exact (t.of_iso _ _ _ (page_basic hf c).symm (page_basic hg c).symm).app a.twist

variable (W)

theorem straight (A B E : Primary) {f : A.obj ⟶ B.obj} {g : B.obj ⟶ E.obj}
    (h : Coeff.Designated f g)
    (x : W.I) {c : W.α → ℝ} (hc : Bound.Lin W.b.u c) (hb : W.b.Light) :
    IsSES (W.station.evalX0 (fun i => WOp.mapPlus A B f x (c i)))
      (W.station.evalX0 (fun i => WOp.mapPlus B E g x (c i))) := by
  have ok (V : Primary) : W.Valid (fun i => Wrd.ins (.plus V) x (c i)) :=
    .ins hb W.allows (C.model.mem_alphabet _) _ hc
  have s := C.model.shortWorks W.b W.B
  refine ses_reprint (s.mapPlus _ _ f x hc (ok A) (ok B)) (s.mapPlus _ _ g x hc (ok B) (ok E)) ?_
  exact fun v hv => (C.model.exactWorks W.b W.B).plus A B E h x c v
    ((ok A).mul hv) ((ok B).mul hv) ((ok E).mul hv)

end BSD.P4.WX

/-! ## Returns -/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg
variable {C : Context} {W : WX C}
variable {x y u v : W.α → Wrd W.I}

lemma reprintRepays {f : ∀ i, WOp (x i) (y i)} (hf : W.old.Works .glob 0 f)
    (p : Cut W.oldT) (z : Toll W.b) (hz : ∀ i, z.val i ≠ 0)
    (h : ∀ v, W.Valid v → W.old.Repays [p] z (fun i => (f i).right (v i)))
    (hu : W.Valid u) :
    W.station.Repays [LegTwist.plainCut p] z (fun i => (f i).right (u i)) := by
  refine ⟨(reprintZero (hf.right hu)).has, ?_⟩
  have pm {x} (hx : W.Valid x) :
      IsPMat W.dial.rays (W.station.slot x [LegTwist.plainCut p]) :=
    (W.scan hx).pm_qslot (QSlot.regular_singleton.mpr
      ((W.frameG (.clear _) hx).reg_plain (W.isPMatG _ hx).toIsSheaf p))
  apply z.invertible_high hz (pm (hf.right hu).src) (pm (hf.right hu).tgt)
  refine Filter.Eventually.of_forall fun a => ?_
  let := Fintype.ofFinite W.I
  let c := Coat.ofLegs a.leg
  exact ((page_left hf (.basic c u) hu (c.valid hu)).qslot [p]).invertible_Γ
    (h _ (c.valid hu)).inv a.twist

lemma reprintReturns (W : WX C) : W.station.Returns where
  repays_right P a j _ _ _ hs hh hc hd _ hw :=
    reprintRepays (Station.Ports.cutoff a j _ _ hh hc hd) _ _
      (fun i => show ((hs.toll P).val i) ^ a.height ≠ 0 from pow_ne_zero _ (hs.toll_pos P i).ne')
      (fun _ => Station.Returns.repays_right (S := W.old) P a j hs hh hc hd) hw

end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
