module
public import OAI.NumberTheory.BSD.C04.RF.Map
public import OAI.NumberTheory.BSD.C04.RF.Scalars
public import OAI.NumberTheory.BSD.Central.Point.Basic
import OAI.NumberTheory.BSD.Cat.ExactCriteria
import OAI.NumberTheory.BSD.C03.Sat
import OAI.NumberTheory.BSD.Central.Point.Exact

/-!
# Actions of arithmetic functors on restriction families

Use `s : F.RFAction V V'` (`F : AC.Map A A'`); then:
* `s.rf : AddFun (rfStage V) (rfStage V')` (exact), with squares on both
  types of vertex functor.
* `s.droot X` diagram link over `F` for each object.
* `s.link` turns a diagram link into a link over `s.rf`; `s.dlink` goes
  the other way, and the hom relations correspond.
* Any two such actions are canonically isomorphic (`s.change t`).

To build: `RFAction.ofObj` takes an object action with DLinks. Or use
the standard `hp.action` for `hp : F.RFProps V V' k`.

Also `rfPoint V P i` (vertex functor to a point).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Map

variable {A A' A'' : AC} [A.Tensor] [A'.Tensor] [A''.Tensor]
variable [A.RFExact] [A'.RFExact] [A''.RFExact]
variable {pr : Set Nat.Primes}

structure RFAction (F : Map A A') (V : PlaceEnv A pr) (V' : PlaceEnv A' pr) where
  rf : AddFun (rfStage V) (rfStage V')
  droot (X) : F.DLink X.rf (rf.obj X).rf
  rel_map {X Y} (f : X ⟶ₒ Y) : (droot X).relHom (droot Y) f.rf (rf.map f).rf

variable {V : PlaceEnv A pr} {V' : PlaceEnv A' pr} {V'' : PlaceEnv A'' pr}
variable {F : Map A A'} {H : Map A' A''}
variable {X Y : (rfStage V).Obj} {X' Y' : (rfStage V').Obj}
variable {k : ℝ}

namespace RFAction

@[implicit_reducible]
def ofObj (obj : (rfStage V).Obj → (rfStage V').Obj)
    (l : ∀ X, F.DLink X.rf (obj X).rf) : F.RFAction V V' where
  rf := {
    obj
    map {X Y} f := ofRFHom (obj X) (obj Y) ((l X).map (l Y) f.rf)
    map_id _ := Hom.rf_injective (by simp)
    map_comp {X Y Z} g f := Hom.rf_injective (by
      simp only [rf_ofRFHom, Hom.rf_comp]
      exact (l X).map_comp (l Y) (l Z) g.rf f.rf)
    map_add _ _ := Hom.rf_injective (by simp)
  }
  droot := l
  rel_map {X Y} f := by
    change (l X).relHom (l Y) f.rf (ofRFHom _ _ _).rf
    rw [rf_ofRFHom]
    exact (l X).rel_map (l Y) _

@[implicit_reducible]
def id (V : PlaceEnv A pr) : (Map.id A).RFAction V V where
  rf := AddFun.id _
  droot X := .id X.rf
  rel_map _ _ := AddFun.Link.id_map _

@[implicit_reducible]
def comp (t : H.RFAction V' V'') (s : F.RFAction V V') :
    (H.comp F).RFAction V V'' where
  rf := t.rf.comp s.rf
  droot X := (t.droot _).comp (s.droot X)
  rel_map f := (s.rel_map f).trans (t.rel_map _)

variable (s t : F.RFAction V V')

theorem rf_map (f : X ⟶ₒ Y) :
    (s.rf.map f).rf = (s.droot X).map (s.droot Y) f.rf :=
  (s.rel_map f).eq.symm

theorem rel_mapIso (e : X ≅ₒ Y) :
    (s.droot X).relIso (s.droot Y) e.rf (s.rf.mapIso e).rf :=
  s.rel_map e.hom

theorem rf_mapIso (e : X ≅ₒ Y) :
    (s.rf.mapIso e).rf = (s.droot X).mapIso (s.droot Y) e.rf :=
  (s.rel_mapIso e).eq.symm

/-- Canonical isomorphism between two such actions. -/
def change : s.rf.NatIso t.rf where
  app X := ofRFIso _ _ ((s.droot X).change (t.droot X))
  naturality {X Y} f := by
    apply Hom.rf_injective
    rw [Hom.rf_comp, Hom.rf_comp, s.rf_map, t.rf_map, ← Iso.rf_hom, ← Iso.rf_hom,
      rf_ofRFIso, rf_ofRFIso]
    exact (s.droot X).change_map _ _ _ _

@[simp] theorem change_app_rf (X) :
    ((s.change t).app X).rf = (s.droot X).change (t.droot X) :=
  rf_ofRFIso _ _ _

def sqC (i) : AddFun.Square s.rf F.C (rfC V i) (rfC V' i) where
  app X := ((s.droot X).app i).obj.iso
  naturality f := (s.rel_map f i).obj.comm

def sqG (i) : AddFun.Square s.rf F.G (rfG V i) (rfG V' i) where
  app X := ((s.droot X).app i).fiber.iso
  naturality f := (s.rel_map f i).fiber.comm

instance : s.rf.Exact :=
  AddFun.Exact.of_comp (rfC V' (.tape 1)) (s.sqC (.tape 1)).toNatIso.exact

theorem scales (h : F.G.Scales k) : s.rf.Scales k where
  nonneg := h.nonneg
  vol_obj X := by simpa using (s.droot X).rho_of_scales h

instance [F.G.Vol] : s.rf.Vol := ⟨fun X => by simpa using (s.droot X).rho_eq⟩

theorem linear {K : Type*} [Semiring K] {a : A.KLin K} {a' : A'.KLin K}
    (h : F.C.Linear a.C.toScalars a'.C.toScalars) :
    s.rf.Linear (a.rf V) (a'.rf V') := by
  intro X r
  apply Hom.rf_injective
  rw [s.rf_map, KLin.rf_map_rf, KLin.rf_map_rf]
  exact DLink.relHom.eq (fun i => h.rel_scalar ((s.droot X).app i).obj r)

/-! ## Diagram links -/

/-- A diagram link gives a link for any action. Use `s.link (X := ...) (X' := ...) l`
if the stage objects don't infer. -/
def link (l : F.DLink X.rf X'.rf) : s.rf.Link X X' where
  iso := ofRFIso _ _ ((s.droot X).change l)

@[simp] theorem link_iso_rf (l : F.DLink X.rf X'.rf) :
    (s.link l).iso.rf = (s.droot X).change l :=
  rf_ofRFIso _ _ _

@[implicit_reducible]
def dlink (l : s.rf.Link X X') : F.DLink X.rf X'.rf :=
  (s.droot X).relink l.iso.rf

@[simp] theorem dlink_link (l : F.DLink X.rf X'.rf) : s.dlink (s.link l) = l := by
  rw [dlink, link_iso_rf, DLink.relink_change]

@[simp] theorem link_dlink (l : s.rf.Link X X') : s.link (s.dlink l) = l := by
  apply AddFun.Link.ext
  apply Iso.rf_injective
  rw [link_iso_rf, dlink, DLink.change_relink]

@[simp] theorem link_droot : s.link (s.droot X) = s.rf.root X := by
  apply AddFun.Link.ext
  apply Iso.rf_injective
  simp

@[simp] theorem dlink_root : s.dlink (s.rf.root X) = s.droot X := by
  rw [← link_droot, dlink_link]

@[simp] theorem rf_map_link (l : F.DLink X.rf X'.rf) (m : F.DLink Y.rf Y'.rf)
    (f : X ⟶ₒ Y) :
    ((s.link l).map (s.link m) f).rf = l.map m f.rf := by
  apply BDiag.Iso.cancel_right (s.link l).iso.rf _ _ |>.mp
  rw [Iso.rf_hom, ← Hom.rf_comp, ← ((s.link l).rel_map (s.link m) f).comm, Hom.rf_comp,
    ← Iso.rf_hom, ← Iso.rf_hom, s.rf_map, link_iso_rf, link_iso_rf]
  exact (s.droot X).change_map _ _ _ _

theorem rf_map_dlink (l : s.rf.Link X X') (m : s.rf.Link Y Y') (f : X ⟶ₒ Y) :
    (l.map m f).rf = (s.dlink l).map (s.dlink m) f.rf := by
  rw [← s.rf_map_link, link_dlink, link_dlink]

@[simp] theorem link_relHom (l : F.DLink X.rf X'.rf) (m : F.DLink Y.rf Y'.rf)
    (f : X ⟶ₒ Y) (f' : X' ⟶ₒ Y') :
    (s.link l).relHom (s.link m) f f' ↔ l.relHom m f.rf f'.rf := by
  change (s.link l).map (s.link m) f = f' ↔ _
  rw [← Hom.rf_injective.eq_iff, s.rf_map_link]
  exact ⟨fun h => h ▸ l.rel_map m f.rf, DLink.relHom.eq⟩

theorem dlink_relHom (l : s.rf.Link X X') (m : s.rf.Link Y Y')
    (f : X ⟶ₒ Y) (f' : X' ⟶ₒ Y') :
    l.relHom m f f' ↔ (s.dlink l).relHom (s.dlink m) f.rf f'.rf := by
  rw [← s.link_relHom, link_dlink, link_dlink]

@[simp] theorem link_relIso (l : F.DLink X.rf X'.rf) (m : F.DLink Y.rf Y'.rf)
    (e : X ≅ₒ Y) (e' : X' ≅ₒ Y') :
    (s.link l).relIso (s.link m) e e' ↔ l.relIso m e.rf e'.rf :=
  s.link_relHom l m e.hom e'.hom

theorem dlink_relIso (l : s.rf.Link X X') (m : s.rf.Link Y Y')
    (e : X ≅ₒ Y) (e' : X' ≅ₒ Y') :
    l.relIso m e e' ↔ (s.dlink l).relIso (s.dlink m) e.rf e'.rf :=
  s.dlink_relHom l m e.hom e'.hom

theorem compatC (l : s.rf.Link X X') (i) :
    (s.sqC i).Compat l ((s.dlink l).app i).obj
      ((rfC V i).root X) ((rfC V' i).root X') := by
  apply (s.sqC i).compat_iff.mpr
  rw [AddFun.root_iso, AddFun.root_iso, Iso.refl_hom, F.C.map_id]
  rfl

theorem compatG (l : s.rf.Link X X') (i) :
    (s.sqG i).Compat l ((s.dlink l).app i).fiber
      ((rfG V i).root X) ((rfG V' i).root X') := by
  apply (s.sqG i).compat_iff.mpr
  rw [AddFun.root_iso, AddFun.root_iso, Iso.refl_hom, F.G.map_id]
  rfl

theorem link_compatC (l : F.DLink X.rf X'.rf) (i) :
    (s.sqC i).Compat (s.link l) (l.app i).obj
      ((rfC V i).root X) ((rfC V' i).root X') := by
  simpa using s.compatC (s.link l) i

theorem link_compatG (l : F.DLink X.rf X'.rf) (i) :
    (s.sqG i).Compat (s.link l) (l.app i).fiber
      ((rfG V i).root X) ((rfG V' i).root X') := by
  simpa using s.compatG (s.link l) i

section Comp
variable (r : H.RFAction V' V'') {X'' : (rfStage V'').Obj}

theorem sqC_comp (i) :
    (r.comp s).sqC i = (s.sqC i).vert (r.sqC i) := rfl

theorem dlink_comp (m : r.rf.Link X' X'') (l : s.rf.Link X X') :
    (r.comp s).dlink (m.comp l) = (r.dlink m).comp (s.dlink l) :=
  DLink.ext fun i => Link.ext <|
    ((r.comp s).compatC (m.comp l) i).right_unique
      ((s.compatC l i).vert (r.compatC m i))

theorem link_comp (m : H.DLink X'.rf X''.rf) (l : F.DLink X.rf X'.rf) :
    (r.comp s).link (m.comp l) = (r.link m).comp (s.link l) := by
  have h := (r.comp s).link_dlink ((r.link m).comp (s.link l))
  rwa [dlink_comp, dlink_link, dlink_link] at h

end Comp

theorem link_change (l : F.DLink X.rf X'.rf) :
    (t.link l).pull (s.change t) = s.link l := by
  apply AddFun.Link.ext
  apply Iso.rf_injective
  change (((s.change t).app X).trans (t.link l).iso).rf = _
  rw [Iso.rf_trans, change_app_rf, link_iso_rf, link_iso_rf, DLink.change_trans]

theorem dlink_change (l : t.rf.Link X X') :
    s.dlink (l.pull (s.change t)) = t.dlink l := by
  rw [← s.dlink_link (t.dlink l), ← link_change s t, link_dlink]

theorem dlink_relink (l : s.rf.Link X X') (e : X' ≅ₒ Y') :
    s.dlink (l.relink e) = (s.dlink l).relink e.rf := by
  unfold dlink
  change (s.droot _).relink (l.iso.trans e).rf = _
  rw [Iso.rf_trans]
  exact DLink.ext fun _ => Link.ext (AddFun.Link.ext (Iso.trans_assoc _ _ _).symm)

theorem link_relink (l : F.DLink X.rf X'.rf) (e : X' ≅ₒ Y') :
    s.link (l.relink e.rf) = (s.link l).relink e := by
  have h := s.link_dlink ((s.link l).relink e)
  rwa [dlink_relink, dlink_link] at h

end RFAction

namespace RFProps

variable (hp : F.RFProps V V' k)

@[implicit_reducible]
def action : F.RFAction V V' :=
  .ofObj (fun X => (F.diag X.rf).rfObj (X.rfFull.map (F.droot _) hp))
    (fun X => F.droot X.rf)

abbrev rf : AddFun (rfStage V) (rfStage V') := hp.action.rf

@[acproj] theorem rf_obj_rf (X : (rfStage V).Obj) :
    (hp.rf.obj X).rf = F.diag X.rf := rfl

theorem rf_map_rf (f : X ⟶ₒ Y) :
    (hp.rf.map f).rf = (F.droot X.rf).map (F.droot Y.rf) f.rf :=
  hp.action.rf_map f

theorem rf_scales : hp.rf.Scales k := hp.action.scales hp.scales

theorem rf_faithful (hk : k ≠ 0) : hp.rf.Faithful := hp.rf_scales.faithful hk

end RFProps
end OAI.NumberTheory.BSD.AC.Map

/-! ## Vertex cuts and point functors -/

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] [A.RFExact] {pr : Set Nat.Primes}

theorem RV.mass_nonneg (i : RV) : 0 ≤ i.mass := by
  rcases i with ⟨_ | B, _⟩
  · exact le_max_right _ _
  · exact B.m_pos.le

variable (V : PlaceEnv A pr)

theorem rfG_scales (i : RV) : (rfG V i).Scales i.mass :=
  ⟨i.mass_nonneg, fun X => (X.rf_rank i).trans (mul_comm _ _)⟩

theorem rfC_scales (i : RV) : (rfC V i).Scales i.mass :=
  ⟨i.mass_nonneg, fun X => (X.rf.obj i).vol_obj.trans ((rfG_scales V i).vol_obj X)⟩

variable {V} {X Y : (rfStage V).Obj}

theorem generic_rfC_cut (i : RV) (U : X.Cut) :
    (X.rf.obj i).generic ((rfC V i).cut U) = (rfG V i).cut U :=
  (U.incl.rf.app i).generic_range

theorem rfC_range_tf (i) (f : X ⟶ₒ Y) : TF ((rfC V i).map f).range.quot :=
  (f.range.quot.rf.obj i).free.quot_range
    ((rfC V i).map_exact f.rexact_range.exact)

theorem good_rfG_cut (i) (U : X.Cut) : (X.rf.obj i).Good ((rfG V i).cut U) :=
  ⟨_, rfC_range_tf i U.incl, generic_rfC_cut i U⟩

theorem sat_rfG_cut (i) (U : X.Cut) :
    (X.rf.obj i).sat ((rfG V i).cut U) = (rfC V i).cut U :=
  (X.rf.obj i).sat_eq (rfC_range_tf i U.incl) (generic_rfC_cut i U)

theorem price_rfG_cut (i) (U : X.Cut) :
    (X.rf.obj i).price ((rfG V i).cut U) = (U.sub.rf.obj i).mass := by
  rw [AC.Bundle.price_def, sat_rfG_cut]
  exact A.dlen_range ((rfC V i).map_injective U.incl_injective)

theorem deg_rfG_cut (i) (U : X.Cut) :
    (X.rf.obj i).deg ((rfG V i).cut U) = ↑(U.sub.rf.obj i).mass := by
  rw [(good_rfG_cut i U).deg_eq, price_rfG_cut]

variable (V) (P : A.Point) (i : RV)

/-- Pointwise reduction of restriction families. -/
@[implicit_reducible]
def rfPoint : AddFun (rfStage V) P.D where
  obj X := P.obj (X.rf.obj i)
  map f := P.map (f.rf.app i)
  map_id _ := by simp
  map_add _ _ := by simp
  map_comp _ _ := by simp

example : rfPoint V A.genPoint i = rfG V i := rfl

@[acproj] theorem rfPoint_obj (X) : (rfPoint V P i).obj X = P.obj (X.rf.obj i) := rfl

instance : (rfPoint V P i).Exact := by
  apply AddFun.Exact.of_short
  intro a b c f g h
  exact P.map_short (f := f.rf.app i) (g := g.rf.app i) ((rfC V i).map_short h)

theorem rfPoint_scales : (rfPoint V P i).Scales i.mass :=
  ⟨i.mass_nonneg, fun X => (P.vol_obj _).trans ((rfG_scales V i).vol_obj X)⟩

theorem rfPoint_faithful (h : 0 < i.mass) : (rfPoint V P i).Faithful :=
  (rfPoint_scales V P i).faithful h.ne'

instance : (rfPoint V P (.tape 1)).Faithful :=
  rfPoint_faithful V P _ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

instance (B : Box) (w : ℝ) : (rfPoint V P (.slot B w)).Faithful :=
  rfPoint_faithful V P _ B.m_pos

def rfPointIso : (P.F.comp (rfC V i)).NatIso (rfPoint V P i) where
  app X := (P.link (X.rf.obj i)).iso
  naturality f := (P.rel_map (f.rf.app i)).comm

theorem rfPoint_linear {K : Type*} [Semiring K] {a : A.KLin K} {k : P.D.Scalars K}
    (h : P.F.Linear a.C.toScalars k) : (rfPoint V P i).Linear (a.rf V) k := by
  intro X r
  change P.map (((a.rf V).map X r).rf.app i) = _
  rw [AC.KLin.rf_map_rf, AC.KLin.diag_app]
  exact (P.rel_map _).unique (h.rel_scalar (P.link _) r)

variable {V}

theorem rfPoint_map (f : X ⟶ₒ Y) : (rfPoint V P i).map f = P.map (f.rf.app i) := rfl

theorem spec_rfG_cut (U : X.Cut) :
    P.spec (X.rf.obj i) ((rfG V i).cut U) = (rfPoint V P i).cut U := by
  have h := P.map_spec_of_injective (f := U.incl.rf.app i)
    ((rfPoint V P i).map_injective U.incl_injective) ⊤
  rw [P.spec_top, Hom.map_top, Hom.map_top] at h
  exact h.symm

end OAI.NumberTheory.BSD
