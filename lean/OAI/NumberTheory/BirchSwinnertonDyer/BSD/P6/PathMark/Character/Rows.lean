module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rooms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Joist.DualStep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells

/-!
Direct sum decomposition criterion by cellular induction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

open Dia Function

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private structure Loop (f : A →+ B) (g : B →+ C) (h : C →+ A) : Prop where
  left : Exact h f
  middle : Exact f g
  right : Exact g h

variable {A' B' C' : Type} [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
variable {f : A →+ B} {g : B →+ C} {h : C →+ A}
variable {f' : A' →+ B'} {g' : B' →+ C'} {h' : C' →+ A'}

private theorem Loop.les (p : Loop f g h) :
    DG.LES (DG.singleMap 0 f) (DG.singleMap 0 g) (DG.singleMap 0 h) :=
  ⟨p.left,p.middle,p.right⟩

private theorem Loop.bij (p : Loop f g h) (q : Loop f' g' h')
    (u : A →+ A') (v : B →+ B') (w : C →+ C')
    (ef : ∀ x, f' (u x) = v (f x))
    (eg : ∀ x, g' (v x) = w (g x))
    (eh : ∀ x, h' (w x) = u (h x))
    (a : Bijective u) (c : Bijective w) : Bijective v :=
  p.les.bijective_middle q.les (DG.singleMap _ u) (DG.singleMap _ v)
    (DG.singleMap _ w) ef eg eh a c

private def copies (I : Type) (f : A →+ B) : (I → A) →+ (I → B) :=
  AddMonoidHom.mk' (fun x i => f (x i)) (fun _ _ => funext fun _ => map_add ..)

private theorem copies_exact (I : Type) (h : Exact f g) : Exact (copies I f) (copies I g) := by
  intro x
  constructor
  · intro hx
    choose y hy using fun i => (h (x i)).mp (congrFun hx i)
    exact ⟨y,funext hy⟩
  · rintro ⟨y,rfl⟩
    exact funext fun i => (h _).mpr ⟨y i,rfl⟩

private theorem Loop.copies (p : Loop f g h) (I : Type) :
    Loop (copies I f) (copies I g) (copies I h) :=
  ⟨copies_exact I p.left,copies_exact I p.middle,copies_exact I p.right⟩

end


universe u v u' v'
variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]
variable {X Y Z : C ⥤ QP ℚ}
variable {I : Type} [Fintype I]

private abbrev tQ (X : C ⥤ QP ℚ) :=
  (Sing ℚ).pre (X ⋙ QP.ptFunctor archQ)

variable {D E F : Dia C}

private abbrev lower (X : C ⥤ QP ℚ) {k} (f : D.Hom E k) :
    (E.map X).BQ →+ (D.map X).BQ :=
  (f.map X).BQ.toAddMonoidHom

private theorem lower_les (X : C ⥤ QP ℚ) {f : D ⟶ᵈ E} {g : E ⟶ᵈ F} (s : Dia.SES f g) :
    Loop (lower X g) (lower X f) (lower X s.connecting) := by
  obtain ⟨a,b,c⟩ := s.les (tQ X)
  exact ⟨a,b,c⟩

section

variable (p : ∀ D : Dia C, I → M (D.map X) (D.map Y))
variable (pure : ∀ D i, ∃ a b, (p D i).Pure a b)
variable (nat : ∀ {D E k} (f : Dia.Hom D E k) i,
    (f.map X).m.Moves (f.map Y).m (p D i) (p E i))

private def row (D : Dia C) : (I → (D.map Y).BQ) →+ (D.map X).BQ :=
  AddMonoidHom.mk' (fun x => ∑ i, (p D i).pull (x i)) (by simp [Finset.sum_add_distrib])


include pure in
private theorem decomp_row (D : Dia C) :
    M.Decomp (p D) ↔ Bijective (row p D) := by
  refine ⟨fun h => h.choose_spec.pull_bijective,fun h => ?_⟩
  choose a b hb using pure D
  obtain ⟨q,h,_⟩ := M.pb (p D) a b hb h
  exact ⟨q,h⟩

include nat

private theorem row_nat {k} (f : D.Hom E k) (x) :
    lower X f (row p E x) = row p D (copies I (lower Y f) x) := by
  change (f.map X).BQ (∑ i, _) = ∑ i, (p D i).pull ((f.map Y).BQ (x i))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← M.pull_m,← M.pull_m,← M.pull_comp,← M.pull_comp,(nat f i).eq]

include pure

private theorem decomp_ses {f : D ⟶ᵈ E} {g : E ⟶ᵈ F} (s : Dia.SES f g)
    (hd : M.Decomp (p D)) (hf : M.Decomp (p F)) : M.Decomp (p E) := by
  rw [decomp_row p pure] at *
  exact ((lower_les Y s).copies I).bij (lower_les X s) (row p F) (row p E) (row p D)
    (row_nat p nat _) (row_nat p nat _) (row_nat p nat _) hf hd


theorem decomp_cell (D : Dia C) (vtx : ∀ j, M.Decomp (p (of (D.X j)))) :
    M.Decomp (p D) := by
  refine D.cell_induction ?_ ?_ ?_
  · intro E _
    have : Subsingleton (E.map X).BQ := E.ev_subsingleton (tQ X)
    have : Subsingleton (E.map Y).BQ := E.ev_subsingleton (tQ Y)
    rw [decomp_row p pure]
    exact ⟨fun _ _ _ => Subsingleton.elim ..,fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · intro j
    let E := of (D.X j)
    let u := E.down (D.deg j)
    have iso (Z : C ⥤ QP ℚ) : (u.map Z).m.IsIso :=
      (M.iso_m_iff _).mpr (E.ev_down_bijective _ (tQ Z))
    exact (vtx j).transport (iso X) (fun _ => iso Y) (nat u)
  · exact decomp_ses p pure nat

end


namespace Roof
open BSD.Common Sch Joist

variable {r : ℕ} (A : VR r)

abbrev pull {S : QP ℚ} (u : S ⟶ A.base) : VR r :=
  ⟨S,A.bundle.pull u,A.rank.pull u⟩

def arrow {S : QP ℚ} (u : S ⟶ A.base) : pull A u ⟶ A :=
  VR.ofMap u (𝟙 (A.bundle.pull u))

theorem comp {S T : QP ℚ} (u : T ⟶ A.base) (v : S ⟶ T) :
    arrow (pull A u) v ≫ arrow A u = arrow A (v ≫ u) := by
  exact VR.hom_ext rfl rfl

abbrev door (V : A.base.space.OpenSub) :=
  A.base.incl V (by infer_instance)

abbrev restrict (V : A.base.space.OpenSub) :=
  pull A (door A V)

variable (p : VR r → Prop)

def Gluable : Prop :=
  ∀ (A : VR r) (V W : A.base.space.OpenSub),
    (∀ x : A.base.space.pt archQ, V.contains x ∨ W.contains x) →
    p (restrict A V) → p (restrict A W) → p (restrict A (V ⊓ W)) → p A

private def Holds (V : A.base.space.OpenSub) : Prop :=
  ∀ {S : QP ℚ} (u : S ⟶ A.base),
    (∀ {R : Type} [CommRing R] (a : ℚ →+* R) x, V.contains (u.hom.app a x)) →
    p (pull A u)

private theorem holds_sup (glue : Gluable p) {V W}
    (hv : Holds A p V) (hw : Holds A p W) : Holds A p (V ⊔ W) := by
  intro S u e
  let V' := V.pull u.hom
  let W' := W.pull u.hom
  refine glue _ V' W' (fun x => (V.contains_sup W _).mp (e archQ x))
    (hv (S.incl V' _ ≫ u) (fun _ x => x.property))
    (hw (S.incl W' _ ≫ u) (fun _ x => x.property))
    (hv (S.incl (V' ⊓ W') _ ≫ u) (fun _ x =>
      ((V'.contains_inf W' _).mp x.property).1))


variable (free : ∀ A : VR r, (A.bundle ≅ VB.free _ (Fin r)) → p A)
include free

private theorem holds_bot : Holds A p ⊥ := by
  intro S u e
  let f : (pull A u).bundle ⟶ VB.free _ (Fin r) := 0
  have : IsIso f := VB.isIso_of_bijective fun x => by
    have h := e _ x.pt
    rw [OpenSub.contains_local,OpenSub.opens_bot] at h
    exact h.elim
  exact free _ (asIso f)

private theorem holds_at (x : A.base.space.pt archQ) :
    ∃ V, Holds A p V ∧ V.contains x := by
  let x' : A.base.space.All := ⟨archQ,x⟩
  obtain ⟨c,hx,⟨e⟩⟩ := A.bundle.local_free x' (A.rank x')
  let i := A.base.chartι c
  let V := OpenSub.ofHom i.hom
  let t := OpenSub.isoOfHom i.hom
  refine ⟨V,?_,(c.hom.range_app_of_open x).mpr (by
    rw [c.range_hom]; exact (c.mem_region x').mp hx)⟩
  intro S u hu
  let v := V.lift u.hom (hu _)
  let f : S ⟶ A.base.chart c := ⟨v ≫ t.inv⟩
  have fac : f ≫ i = u := by
    apply QP.hom_ext
    change (v ≫ t.inv) ≫ t.hom ≫ V.ι = _
    rw [Category.assoc,Iso.inv_hom_id_assoc]
    rfl
  rw [← fac]
  exact free _ (VB.pullIso e f)


theorem glued (h : Gluable p) : p A := by
  obtain ⟨V,hV,m⟩ := (InvImage.wf OpenSub.opens wellFounded_gt).has_min
    {V | Holds A p V} ⟨⊥,holds_bot A p free⟩
  change Holds A p V at hV
  have k : p (restrict A V) := hV _ (fun _ x => x.property)
  refine h A V V (fun x => .inl ?_) k k (by rwa [inf_idem])
  obtain ⟨W,hW,hx⟩ := holds_at A p free x
  have e : V = V ⊔ W := Eq.symm <| by
    apply OpenSub.opens_injective
    exact (show V.opens ≤ (V ⊔ W).opens by simp).eq_or_lt.resolve_right
      (m _ (holds_sup A p h hV hW)) |>.symm
  rw [e]
  exact (V.contains_sup W _).mpr (.inr hx)


end Roof

@[instance_reducible]
def overMap {L : Type*} [Category* L]
    {K : C ⥤ J} {j : J} (η : K ⟶ (Functor.const C).obj j) (F : J ⥤ L) :
    K ⋙ F ⟶ (Functor.const C).obj (F.obj j) where
  app i := F.map (η.app i)
  naturality i i' f := by
    change F.map _ ≫ F.map _ = _ ≫ 𝟙 _
    rw [← F.map_comp,η.naturality]
    change F.map (_ ≫ 𝟙 j) = _
    rw [Category.comp_id,Category.comp_id]

theorem send_map {L : Type*} [Category* L] {d}
    (b : D.Coda d) {K : C ⥤ J} {j : J}
    (η : K ⟶ (Functor.const C).obj j) (F : J ⥤ L) :
    (b.send η).map F = b.send (overMap η F) := by
  apply Hom.ext
  funext i
  rw [Coda.send_mat,Hom.mat_map,DMat.map,Coda.send_mat,Word.map_zsmul]
  rfl


namespace Roof
open BSD.Common Sch Joist

theorem send_iso {F : fork.Obj ⥤ C} {A : C} {η : F ⟶ fork.cst A}
    (h : Cover (overMap η X)) : ((send η).map X).m.IsIso := by
  rw [send,send_map,M.iso_m_iff]
  exact h.mv.send_bijective

variable {r : ℕ} (A : VR r)

abbrev sub {V W : A.base.space.OpenSub} (h : V ≤ W) :
    restrict A V ⟶ restrict A W :=
  arrow (restrict A W)
    (show (restrict A V).base ⟶ _ from ⟨OpenSub.inclusion h⟩)

abbrev inc (V : A.base.space.OpenSub) : restrict A V ⟶ A :=
  arrow A (door A V)

theorem sub_inc {V W : A.base.space.OpenSub} (h : V ≤ W) :
    sub A h ≫ inc A W = inc A V :=
  comp A (door A W) _

variable (V W : A.base.space.OpenSub)

abbrev span := Joist.span
  (sub A (inf_le_left (a:=V) (b:=W)))
  (sub A (inf_le_right (a:=V) (b:=W)))

abbrev roof : span A V W ⟶ fork.cst A :=
  whole (inc A V) (inc A W)
    ((sub_inc A _).trans (sub_inc A _).symm)

open AlgebraicGeometry

theorem cover (h : ∀ x : A.base.space.pt archQ, V.contains x ∨ W.contains x) :
    Cover (overMap (roof A V W) (VR.U r)) where
  opens i := by
    have d (U) : IsOpenImmersion (door A U).hom.scheme.left := by infer_instance
    cases i with
    | src => exact d (V ⊓ W)
    | tgt i =>
      cases i
      · exact d W
      · exact d V
  meet := by
    rintro x ⟨hv,hw⟩
    exact ⟨⟨x,(V.contains_inf W x).mpr
      ⟨(V.range_ι_app x).mp hv,(W.range_ι_app x).mp hw⟩⟩,rfl⟩
  join := Set.eq_univ_of_forall fun x => (h x).elim
    (fun hv => .inl ⟨⟨x,hv⟩,rfl⟩) (fun hw => .inr ⟨⟨x,hw⟩,rfl⟩)

end Roof

open Roof Joist

theorem decomp_bundle {r : ℕ} {B : VR r ⥤ QP ℚ}
    (π : B ⟶ VR.U r)
    (cart : ∀ {i j} (f : i ⟶ j),
      QP.PB (π.app i) (B.map f) ((VR.U r).map f) (π.app j))
    (p : ∀ D : Dia (VR r), I → M (D.map B) (D.map (VR.U r)))
    (pure : ∀ D i, ∃ a b, (p D i).Pure a b)
    (nat : ∀ {D E k} (f : Dia.Hom D E k) i,
      (f.map B).m.Moves (f.map (VR.U r)).m (p D i) (p E i))
    (free : ∀ A : VR r, (A.bundle ≅ VB.free _ (Fin r)) →
      M.Decomp (p (of A)))
    (D : Dia (VR r)) : M.Decomp (p D) := by
  refine decomp_cell p pure nat D fun j =>
    glued (D.X j) (fun A => M.Decomp (p (of A))) free ?_
  intro A V W h hv hw hi
  have c := cover A V W h
  have c' : Cover (overMap (roof A V W) B) :=
    c.pb (π.app A) fun i => ⟨_,cart ((roof A V W).app i)⟩
  have d : M.Decomp (p (run (Roof.span A V W))) := by
    apply decomp_cell p pure nat
    rintro (_ | i)
    · exact hi
    · cases i
      · exact hw
      · exact hv
  exact d.transport (send_iso c') (fun _ => send_iso c) (nat (send _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
