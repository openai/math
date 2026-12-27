module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Glint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Actor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Coin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Flat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cech
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# A salon of viewers

Rooms for observed coefficients, based on an arbitrary
collection of viewers. In such a room:

* a chart-level label gives a chain-level one;
* for a coefficient stamp, we can ask that the label seen
 on the coefficient match the one induced on cohomology;
* a seal provides a stamp that matches any seen label.

Also how to check labels on decorations induced by stamps.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace BSD.P4.Dawn

universe u k l
/-!
Use the Actor category abstractly as an exact faithful lift
with an observation. Its two key properties:

* can track any diagram of complexes with labels respecting the maps;
* can lift arrows when they respect labels.
-/

section
universe v t
variable {H : Type u} [Category.{v} H] [Abelian H] {ι : Type t}
    (T : ι → Spectator.{u,v,k,l} H)

structure Booth where
  A : Type (max l t u)
  [cat : Category.{v} A]
  [ab : Abelian A]
  O : A ⥤ H
  [add : O.Additive]
  [lim : PreservesFiniteLimits O]
  [colim : PreservesFiniteColimits O]
  [faith : O.Faithful]
  [reflects : O.ReflectsIsomorphisms]
  obs (i) : O ⋙ (T i).L ⟶ O ⋙ (T i).R
  lifts {X Y} (f : (cc O).obj X ⟶ (cc O).obj Y) :
    (∀ i, (T i).ch.Keeps (((T i).follow (obs i)).app X)
      (((T i).follow (obs i)).app Y) f) →
      ∃ g, (cc O).map g = f
  tracks {J : Type} [SmallCategory J] (X : J ⥤ CochainComplex H ℤ)
    (a : ∀ j i, (T i).ch.Label (X.obj j)) :
    (∀ {j k} (f : j ⟶ k) i, (T i).ch.Keeps (a j i) (a k i) (X.map f)) →
    ∃ Y, ∃ e : Y ⋙ cc O ≅ X, ∀ i j, (T i).ch.Keeps
      (((T i).follow (obs i)).app (Y.obj j)) (a j i) (e.app j).hom

namespace Booth
attribute [instance] cat ab add lim colim faith reflects

lemma exists_booth : Nonempty (Booth T) := by
  refine ⟨{ A := Actor T
            O := Actor.drop T
            obs := Actor.observation T
            lifts := fun f h => ⟨Actor.lift f h, rfl⟩
            tracks := ?_ }⟩
  intro J _ X a h
  let Y : J ⥤ CochainComplex (Actor T) ℤ :=
    { obj := fun j => Actor.enact (a j)
      map := fun f => Actor.lift (X.map f) (h f)
      map_id := by
        intro j
        apply (cc (Actor.drop T)).map_injective
        rw [(cc _).map_id]
        exact X.map_id _
      map_comp := by
        intro _ _ _ f g
        apply (cc (Actor.drop T)).map_injective
        rw [(cc _).map_comp]
        exact X.map_comp f g }
  exact ⟨Y, Iso.refl _, fun i _ => (T i).ch.keeps_id _⟩

end Booth
end


variable {I : Type*} [Finite I] [LinearOrder I]
    {P : Type*} [Category.{0} P] [Preadditive P]

namespace Viewer

variable (v : Viewer P)

abbrev guard : Spectator (Obj P) where
  D := Obj v.Q
  L := v.l
  R := v.r

/-- Image of a label on a coefficient. -/
abbrev image {x} (a : v.Label x) : v.guard.Label ((reps P).obj x) :=
  (reps v.Q).map a

lemma respects_iff {x y} (a : v.Label x) (b : v.Label y) (f : x ⟶ y) :
    v.Respects a b f ↔
      v.guard.Keeps (v.image a) (v.image b) ((reps P).map f) := by
  rw [Respects, ← (reps v.Q).map_injective.eq_iff,
      (reps v.Q).map_comp, (reps v.Q).map_comp]
  rfl

variable {X Y : Chart I ⥤ Obj P}

/-- Label on the Čech complex. -/
def mark (a : v.Look X) : v.guard.ch.Label ((cech I).cochain X) :=
  ((cech I).cochainIso v.l X).hom ≫
    (cech I).cochainMap a ≫ ((cech I).cochainIso v.r X).inv

@[reassoc]
lemma mark_π (a : v.Look X) (n i) :
    (v.mark a).f n ≫ v.r.map ((cech I).π X n i) =
    v.l.map ((cech I).π X n i) ≫ a.app i := by
  simp only [mark,comp_f,assoc,Cell.cochainIso_inv_π,
    Cell.cochainMap_π,Cell.cochainIso_hom_π_assoc]

variable {v} in
lemma Follows.keeps {a : v.Look X} {b : v.Look Y} {f : X ⟶ Y}
    (h : v.Follows a b f) :
    v.guard.ch.Keeps (v.mark a) (v.mark b) ((cech I).cochainMap f) := by
  unfold Spectator.Keeps
  ext n : 1
  change v.l.map (((cech I).cochainMap f).f n) ≫ (v.mark b).f n =
    (v.mark a).f n ≫ v.r.map (((cech I).cochainMap f).f n)
  refine (cech I).map_π_ext v.r Y (fun i _ => ?_)
  have w : v.l.map (f.app i) ≫ b.app i = a.app i ≫ v.r.map (f.app i) :=
    NatTrans.congr_app h i
  rw [assoc,mark_π,← v.l.map_comp_assoc,assoc,← v.r.map_comp,
    Cell.cochainMap_π,v.l.map_comp,v.r.map_comp,mark_π_assoc,assoc,w]

omit [LinearOrder I] in
@[reassoc]
lemma sectionsLabel_π (a : v.Look X) (i) :
    v.sectionsLabel a ≫ v.r.map (limit.π X i) =
      v.l.map (limit.π X i) ≫ a.app i := by
  change ((preservesLimitIso v.l X).hom ≫ limMap a ≫ (preservesLimitIso v.r X).inv) ≫ _ = _
  rw [assoc,assoc,preservesLimitIso_inv_π,
    limMap_π a,preservesLimitIso_hom_π_assoc]

end Viewer

lemma class_entry {C : Type*} [Category* C] [Abelian C] (X : Chart I ⥤ C) :
    IsClass (Cech.entry X) (Cech.zeroIso X).inv := by
  constructor
  rw [Cech.entry,assoc,CochainComplex.lowerι_pOpcycles]

lemma Viewer.keeps_section (v : Viewer P) {X : Chart I ⥤ Obj P} (a : v.Look X) :
    v.guard.Keeps (v.sectionsLabel a) (v.guard.H (v.mark a) 0) (Cech.zeroIso X).inv := by
  obtain ⟨z,hz,e⟩ := (class_entry X).cycles
  rw [← e]
  refine v.guard.keeps_class _ _ ?_
  rw [hz]
  change v.l.map (Cech.entry X) ≫ (v.mark a).f 0 =
    v.sectionsLabel a ≫ v.r.map (Cech.entry X)
  refine (cech I).map_π_ext v.r X (fun i hi => ?_)
  rw [assoc,v.mark_π,assoc,← v.l.map_comp_assoc,← v.r.map_comp,Cech.entry_π X i hi,
    v.sectionsLabel_π]


variable (P) in
/-- A collection of viewers. -/
structure Salon where
  ι : Type l
  v : ι → Viewer.{k} P

namespace Salon
variable (s : Salon P)

abbrev tests (i) := (s.v i).guard

def booth : Booth s.tests := (Booth.exists_booth s.tests).some

abbrev spot (i) := (s.tests i).follow (s.booth.obs i)

abbrev room : Room where
  P := P
  H := Obj P
  rep := reps P
  C := s.booth.A
  O := s.booth.O
  soft := Obj.Flat
  soft_rep := Obj.Flat.of_rep
  Mild := Obj.Mild
  lower h := h.lower
  soft_term h := h.flat
  mild_rep := Obj.Mild.of_rep
  mild_zero := Obj.Mild.zero
  mild_middle := Obj.Mild.middle
  mild_right := Obj.Mild.right

abbrev plate (i : s.ι) (X : s.room.Ch) : (s.tests i).ch.Label (s.room.see.obj X) :=
  (s.spot i).app X

variable (i : s.ι)

lemma keeps_plate {X Y} (f : X ⟶ Y) :
    (s.tests i).ch.Keeps (s.plate i X) (s.plate i Y) (s.room.see.map f) :=
  (s.spot i).naturality f

lemma read_plate (X) :
    (s.tests i).ch.read (s.spot i) (.given s.room.see X) =
      s.plate i X := by
  change (s.tests i).ch.L.map (𝟙 _) ≫ s.plate i X ≫ (s.tests i).ch.R.map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,id_comp,comp_id]

abbrev reading {x} (a : Decor s.room.O x) :=
  (s.tests i).read (s.booth.obs i) a

/-- Displayed translation of a label at the reading. -/
def Displays {x} (c : Decor s.room.O ((reps P).obj x)) (a : (s.v i).Label x) : Prop :=
  s.reading i c = (s.v i).image a

variable {s i} {x y : P}

lemma Displays.respects {c d} {a b} (h : s.Displays i c a) (k : s.Displays i d b)
    {f : x ⟶ y} (w : c.Fits d ((reps P).map f)) :
    (s.v i).Respects a b f := by
  rw [(s.v i).respects_iff, ← h, ← k]
  exact (s.tests i).read_fits (s.booth.obs i) w

variable {n : ℤ}

lemma keeps_native (s : Salon P) (i) {X}
    (a : Stamp s.room x (s.room.see.obj X) n) :
    (s.tests i).Keeps (s.reading i a.native)
      ((s.tests i).H (s.plate i X) n) a.iso.hom := by
  rw [← read_plate]
  have h := (s.tests i).H_read (s.booth.obs i) (.given s.room.see X) n
  change _ = (s.tests i).H ((s.tests i).ch.read (s.spot i) _) _ at h
  rw [← h]
  exact (s.tests i).read_fits _ (a.decorate_fits _)

end Salon


variable {s : Salon P} {X : Chart I ⥤ Obj P} {n : ℤ} {x : P}

/-- The label seen on the coefficient matches the one on cohomology. -/
def Viewer.Honors (v : Viewer P) (a : Stamp s.room x ((cech I).cochain X) n)
    (k : v.Look X) (b : v.Label x) : Prop :=
  v.guard.Keeps (v.image b) (v.guard.H (v.mark k) n) a.iso.hom

lemma Viewer.Honors.displays {i : s.ι} {a : Stamp s.room x ((cech I).cochain X) n}
    {k b} (h : (s.v i).Honors a k b) {Y} {e : s.room.see.obj Y ≅ (cech I).cochain X}
    (w : (s.tests i).ch.Keeps (s.plate i Y) ((s.v i).mark k) e.hom) :
    s.Displays i (a.move e.symm).native b := by
  refine (s.keeps_native i (a.move e.symm)).inv.unique ?_
  exact Spectator.Keeps.inv (show (s.tests i).Keeps .. from h.comp (w.inv.H n))

variable {T U : Type*} [Preorder T] [Preorder U]
    {A : Sh I T (Obj P)} {B : Sh I U (Obj P)} {t u} {y}

/-- Čech complex as the physical realization at a single pitch. -/
@[instance_reducible] def film {I : Type*} [Finite I] [LinearOrder I]
    {C : Type*} [Category* C] [Abelian C] (X : Sh I T C) (t) :=
  (cech I).cochain (X.obj t)

namespace Seal

/-- A stamp from the seal. -/
def stamp (r : Seal A t x) (s : Salon P) :
    Stamp s.room x (film A t) 0 where
  iso := r.rep.iso.symm ≪≫ (Cech.zeroIso (A.obj t)).symm
  thin j h := by
    obtain ⟨_,_⟩ := r.conc
    rcases lt_or_gt_of_ne h with h|h
    · exact ((RΓ A).obj t).isZero_of_isGE 0 j h
    · exact ((RΓ A).obj t).isZero_of_isLE 0 j h

def admitter (r : Seal A t x) : (reps P).obj x ⟶ (film A t).X 0 :=
  r.rep.iso.inv ≫ Cech.entry _

lemma class_stamp (r : Seal A t x) (s : Salon P) :
    IsClass r.admitter (r.stamp s).iso.hom :=
  (class_entry _).pre _

@[reassoc]
lemma stamp_comm {r : Seal A t x} {b : Seal B u y}
    {f : A.obj t ⟶ B.obj u} {a : x ⟶ y}
    (h : r.rep.Rel b.rep ((sections I _).map f) a) (s : Salon P) :
    (reps P).map a ≫ (b.stamp s).iso.hom =
      (r.stamp s).iso.hom ≫ homologyMap ((cech I).cochainMap f) 0 := by
  simp only [stamp, Iso.trans_hom, Iso.symm_hom, assoc]
  rw [← cancel_mono (Cech.zeroIso (B.obj u)).hom]
  simp only [assoc, Iso.inv_hom_id, comp_id, Cech.zeroIso_naturality,
    Iso.inv_hom_id_assoc]
  exact h.inv

end Seal

lemma Viewer.Sees.honors {v : Viewer P} {r : Seal A t x} {a b}
    (h : v.Sees r a b) (s : Salon P) :
    v.Honors (r.stamp s) a b := by
  have k : v.guard.Keeps (v.sectionsLabel a) (v.image b) r.rep.iso.hom :=
    Eq.symm h
  exact k.inv.comp (v.keeps_section a)

end BSD.P4.Dawn
end
end

/-!
# Aligning the glint

We use square corners such that the two arms give a split presentation
with cokernel the coefficient of interest. The connecting map identifies
that coefficient with cohomology naturally; we verify label compatibility.

The relation `Glint.Aligned` can also be verified after stacking with
a frozen factor, without further use of explicit arm presentations.
-/

@[expose] public section
noncomputable section

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P2 BSD.P4.Maneuver

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace BSD.P4.Dawn

section
variable {C D : Type*} [Category* C] [Category* D]
    {X Y X' Y' : C} {t : Facet X Y} {s : Facet X' Y'}
    {x : X ⟶ X'} {y : Y ⟶ Y'}

def Facet.Compare.map (c : t.Compare s x y) (F : C ⥤ D) :
    (t.map F).Compare (s.map F) (F.map x) (F.map y) where
  a := F.map c.a
  b := F.map c.b
  pa := by simp only [Facet.map, ← F.map_comp, c.pa]
  qb := by simp only [Facet.map, ← F.map_comp, c.qb]
  ry := by simp only [Facet.map, ← F.map_comp, c.ry]
  sy := by simp only [Facet.map, ← F.map_comp, c.sy]

end

lemma Facet.Tight.keeps {C : Type*} [Category* C] [Abelian C]
    {X Y : CochainComplex C ℤ} {t : Facet X Y} (h : t.Tight)
    (v : Spectator C) {a : v.ch.Label X} {b : v.ch.Label Y}
    (c : (t.map (cc v.L)).Compare (t.map (cc v.R)) a b)
    (i j : ℤ) (eq : i+1=j) :
    v.Keeps (v.H b i) (v.H a j) (h.δ i j eq) := by
  rw [Spectator.Keeps, ← cancel_epi (mapHomologyIso Y v.L i).hom,
    ← h.map_δ_assoc v.L]
  simp only [Spectator.H, assoc, Iso.hom_inv_id_assoc]
  rw [← h.map_δ v.R, natural_assoc _ _ c]


variable {I : Type*} [Finite I] [LinearOrder I]
    {P : Type*} [Category.{0} P] [Preadditive P]
    {T U : Type*} [Preorder T] [Preorder U]
    {X : Sh I T (Obj P)} {Y : Sh I U (Obj P)} {t : T} {u : U} {x y : P}
    {s : Salon P}

namespace Glint
variable (g : Glint X t x)

abbrev board := g.facet.map (cech I).cochainFunctor

/-- Alignment of pin and connector via the two stamps. -/
structure Aligned (a : Stamp s.room x (film X t) 1) : Prop where
  tight : g.board.Tight
  eq :
    (reps P).map g.pin ≫ a.iso.hom =
      (g.hat.stamp s).iso.hom ≫ tight.δ 0 1 rfl

attribute [reassoc] Aligned.eq

instance epi_pin : Epi ((reps P).map g.pin) :=
  have : IsSplitEpi ((reps P).map g.pin) :=
    IsSplitEpi.mk' (g.split.exists_splitEpi.some.map _)
  inferInstance

variable {g} {k : Glint Y u y}
  {a : Stamp s.room x (film X t) 1}
  {b : Stamp s.room y (film Y u) 1}

lemma Aligned.unique (h : g.Aligned a) {a'} (h' : g.Aligned a') : a = a' :=
  Stamp.ext _ _ ((cancel_epi _).mp (h.eq.trans h'.eq.symm))

lemma Aligned.comm (h : g.Aligned a) (h' : k.Aligned b)
    {f r} (m : g.Map k f r) :
    (reps P).map r ≫ b.iso.hom =
      a.iso.hom ≫ homologyMap ((cech I).cochainMap f) 1 := by
  obtain ⟨_,_,⟨c⟩,tall,p⟩ := m
  rw [← cancel_epi ((reps P).map g.pin), h.eq_assoc,
    ← (reps P).map_comp_assoc, ← p, (reps P).map_comp, assoc, h'.eq,
    Seal.stamp_comm_assoc tall]
  exact _ ≫= (h.tight.natural h'.tight (c.map (cech I).cochainFunctor) 0 1 rfl)


lemma Aligned.honors (h : g.Aligned a) {v : Viewer P}
    {k l} (r : v.Reads g k l) :
    v.Honors a k l := by
  obtain ⟨b,c,⟨w⟩,hat,read⟩ := r
  suffices t : v.guard.Keeps (v.image c) (v.guard.H (v.mark k) 1)
      ((reps P).map g.pin ≫ a.iso.hom) from
    ((v.respects_iff ..).mp read).epi t
  rw [h.eq]
  refine Spectator.Keeps.comp (hat.honors s) (h.tight.keeps v.guard ?_ 0 1 rfl)
  refine { a := v.mark w.a, b := v.mark w.b
           pa := ?_, qb := ?_, ry := ?_, sy := ?_ }
  · exact Viewer.Follows.keeps w.pa
  · exact Viewer.Follows.keeps w.qb
  · exact Viewer.Follows.keeps w.ry
  · exact Viewer.Follows.keeps w.sy

end Glint


section
variable {C : Type*} [Category* C] [Abelian C]

lemma Present.ses {A B D E : C} {i : A ⟶ D} {j : B ⟶ D} {q : D ⟶ E}
    (h : Present i j q) : IsSES (biprod.desc i j) q := by
  obtain ⟨iq,jq,r,t,u,ir,jr,it,jt,uq,all⟩ := h
  have z : biprod.desc i j ≫ q = 0 := by ext <;> simp [iq,jq]
  refine ShortComplex.ShortExact.ses (S := .mk _ _ z)
    (ShortComplex.Splitting.shortExact ⟨biprod.lift r t,u,?_,uq,?_⟩)
  · change biprod.desc i j ≫ _ = 𝟙 (A ⊞ B)
    ext <;> simp [ir,jr,it,jt]
  · change biprod.lift r t ≫ biprod.desc i j + _ = _
    rw [biprod.lift_desc]
    exact all

variable {L K : CochainComplex C ℤ} {f : Facet L K} {A B D E : C}
    {i : A ⟶ D} {j : B ⟶ D} {q : D ⟶ E}

/-- Presentation after cohomology. -/
lemma Present.ses_H (p : Present i j q)
    (a : A ≅ f.A.homology 0) (b : B ≅ f.B.homology 0)
    (d : D ≅ K.homology 0)
    (hi : i ≫ d.hom = a.hom ≫ homologyMap f.r 0)
    (hj : j ≫ d.hom = b.hom ≫ homologyMap f.s 0) :
    IsSES (homologyMap f.g 0) (d.inv ≫ q) := by
  let H := homologyFunctor C (ComplexShape.up ℤ) 0
  refine p.ses.of_iso (biprod.mapIso a b ≪≫ (f.mapM H).symm) d (.refl _) ?_ (by simp)
  change (biprod.map a.hom b.hom ≫ (f.mapM H).inv) ≫ H.map f.g = _
  rw [assoc, ← Facet.map_g, Iso.inv_hom_id_assoc]
  change biprod.map a.hom b.hom ≫ biprod.desc (homologyMap f.r 0) (homologyMap f.s 0) = _
  ext <;> simp [hi,hj]


lemma Facet.Tight.align (h : f.Tight)
    (a : ThinH f.A 0) (b : ThinH f.B 0) (k : ThinH K 0)
    (q' : K.homology 0 ⟶ E) (p : IsSES (homologyMap f.g 0) q') :
    ThinH L 1 ∧ ∃ i : E ≅ L.homology 1, q' ≫ i.hom = h.δ 0 1 rfl := by
  constructor
  · intro n hn
    have w := h.ses.exact₁' (n-1) n (by omega)
    have z := k (n-1) (by omega)
    by_cases h0 : n = 0
    · subst n
      exact w.isZero_iff.mpr ⟨z.eq_of_src ..,(h.ses.exact₂ 0).mono_iff.mp p.mono⟩
    exact w.isZero z (zero_mid (a n h0) (b n h0))
  · have := h.epi 0 1 rfl (a _ (by decide)) (b _ (by decide))
    let d := (h.ses.exact₃' 0 1 rfl).isCokernel
    exact ⟨_,p.isCokernel.comp_coconePointUniqueUpToIso_hom d .one⟩

end

namespace Glint.Lit
variable {g : Glint X t x}

lemma aligned (l : g.Lit) (s : Salon P) :
    ∃ a : Stamp s.room x (film X t) 1, g.Aligned a := by
  obtain ⟨tight,_,_,a,b,_,_,hi,hj,p⟩ := l
  have h : g.board.Tight := tight.map (cech I).cochainFunctor
  obtain ⟨thin,i,w⟩ := h.align (a.stamp s).thin (b.stamp s).thin (g.hat.stamp s).thin _
    ((p.map (reps P)).ses_H (f := g.board) (a.stamp s).iso (b.stamp s).iso (g.hat.stamp s).iso
      (Seal.stamp_comm hi s) (Seal.stamp_comm hj s))
  refine ⟨⟨i,thin⟩,h,?_⟩
  rw [← w, assoc, Iso.hom_inv_id_assoc]

/-- Stamp at low obtained by alignment. -/
def stamp (l : g.Lit) (s : Salon P) := (l.aligned s).choose

lemma aligned_stamp (l : g.Lit) (s : Salon P) : g.Aligned (l.stamp s) :=
  (l.aligned s).choose_spec

end Glint.Lit
end BSD.P4.Dawn

end
end
end OAI.NumberTheory.BirchSwinnertonDyer
