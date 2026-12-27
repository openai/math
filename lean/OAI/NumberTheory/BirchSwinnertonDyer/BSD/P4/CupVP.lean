module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CupLES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox.Records.Lifted
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Degree-one coordinates in a wire window

For a low cap the only Čech cohomology of the slot is in degree one.
It is represented by an object in the supported projective category
of the window. Here we choose concrete coordinates and express the
single-marker boundary in them. In particular both sequences of the
single-marker lemma split in the projective category.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.WX.WireBox

open Log P2 SharedCat Limits

private lemma last_rep {P : Type*} [Category* P] [Preadditive P] [IsIdempotentComplete P]
    {K L M : Obj P} {f : K ⟶ L} {g : L ⟶ M} (ses : IsSES f g)
    (hK : (reps P).essImage K) (hL : (reps P).essImage L) :
    (reps P).essImage M := by
  have := ses.mono
  obtain ⟨⟨r⟩⟩ := Obj.splitMono hK hL f
  let s := ShortComplex.Splitting.ofExactOfRetraction ses.sc ses.exact _ r.id ses.epi
  exact ObjectProperty.IsStableUnderRetracts.of_retract ⟨s.s,g,s.s_g⟩ hL

variable {C : Context} {W : WX C} {x : W.WireBox} {v : W.Plc} {a b : W.Cap} {k l : W.Depth}

namespace Valid
variable (hx : x.Valid)

include hx in
lemma degree_one_rep (ha : x.Low a) : (reps W.vp).essImage (x.hOne a) := by
  let v : W.Plc := Places.const _ .two
  have hb : x.High (v.bump a x.ceil) := v.high_bump _ _
  exact last_rep (hx.delta_upper (v.shotBump a x.ceil) ha hb)
    (hx.soundE hb).repr (hx.band ..).repr

-- As in [Stencil](Stencil.lean), via a virtual trivialization of the plot.
private lemma exists_concrete_rep
    {R : Type*} [Ring R] {L : Plot R} {I : Type} {b : Budget I} {S : I → Subring R}
    {K : Obj (VP L b S)} (h : (reps _).essImage K) :
    ∃ U : VP L b S, Nonempty (RepBy K U) ∧ U.IsConcrete := by
  obtain ⟨v,⟨r⟩⟩ := RepBy.exists_repBy h
  let t := L.trivialization b S
  exact ⟨_,⟨r.post (t.forget.objObjPreimageIso v).symm⟩,t.isConcrete _⟩

/-- Concrete coordinates at the low cap. -/
def cupU (ha : x.Low a) : W.vp :=
  (exists_concrete_rep (hx.degree_one_rep ha)).choose

lemma cupU_concrete (ha : x.Low a) : (hx.cupU ha).IsConcrete :=
  (exists_concrete_rep (hx.degree_one_rep ha)).choose_spec.2

/-- The presenting isomorphism in the category of tests. -/
def cupRep (ha : x.Low a) : RepBy (x.hOne a) (hx.cupU ha) :=
  Classical.choice (exists_concrete_rep (hx.degree_one_rep ha)).choose_spec.1

variable {y : W.WireBox} (hy : y.Valid)

/-- An arrow on Čech degree one in coordinates. -/
def cupMap (ha : x.Low a) (hb : y.Low b)
    (f : (x.boxE a).leafChart ⟶ (y.boxE b).leafChart) :
    hx.cupU ha ⟶ hy.cupU hb :=
  (hx.cupRep ha).send (hy.cupRep hb) (W.slotH1.map f)

lemma cupMap_rel (ha : x.Low a) (hb : y.Low b)
    (f : (x.boxE a).leafChart ⟶ (y.boxE b).leafChart) :
    (hx.cupRep ha).Rel (hy.cupRep hb) (W.slotH1.map f) (hx.cupMap hy ha hb f) :=
  RepBy.rel_send ..

abbrev cupRise (ha : x.Low a) (hb : x.Low b) (ab : a ≤ b) :=
  hx.cupMap hx ha hb (x.refinesE ab).leafChart

lemma cupRise_rel (ha : x.Low a) (hb : x.Low b) (ab : a ≤ b) :
    (hx.cupRep ha).Rel (hx.cupRep hb) (x.hRise ab) (hx.cupRise ha hb ab) :=
  hx.cupMap_rel ..

lemma cupRise_refl (ha : x.Low a) : hx.cupRise ha ha le_rfl = 𝟙 _ :=
  (hx.cupRise_rel ha ha le_rfl).unique (by rw [hRise_refl]; exact .id _)

end Valid

namespace Records

variable {X : W.α → TreeWire C} (hx : x.Records X)

/-- Single marker boundary arrow in coordinates. -/
def pot (ha : x.Low a) (s : v.Shot a b k l) :
    hx.B v k l ⟶ hx.valid.cupU ha :=
  (hx.capturesB ..).rep.send (hx.valid.cupRep ha) (hx.valid.delta s)

lemma pot_rel (ha : x.Low a) (s : v.Shot a b k l) :
    (hx.capturesB ..).rep.Rel (hx.valid.cupRep ha) (hx.valid.delta s) (hx.pot ha s) :=
  RepBy.rel_send ..

lemma pot_upper (ha : x.Low a) (hb : x.High b) (s : v.Shot a b k l) :
    Wide.Splits (hx.read v l hb s.start'.le) (hx.pot ha s) :=
  (hx.lifts_read v l hb s.start'.le).rel.wide_splits (hx.pot_rel ha s)
    (hx.valid.delta_upper s ha hb)

lemma pot_lower (ha : x.Low a) (hb : x.Low b) (s : v.Shot a b k l) :
    Wide.Splits (hx.pot ha s) (hx.valid.cupRise ha hb s.le) :=
  (hx.pot_rel ha s).wide_splits (hx.valid.cupRise_rel ha hb s.le)
    (hx.valid.delta_lower s hb)

variable {a' b' : W.Cap} {k' l' : W.Depth}

lemma pot_rise (ha : x.Low a) (ha' : x.Low a')
    (s : v.Shot a b k l) (s' : v.Shot a' b' k' l')
    (aa : a ≤ a') (hk : k' ≤ k) (hl : l' ≤ l) :
    hx.tr v hk hl ≫ hx.pot ha' s' = hx.pot ha s ≫ hx.valid.cupRise ha ha' aa := by
  refine ((hx.lifts_tr v hk hl).rel.comp (hx.pot_rel ha' s')).unique ?_
  rw [hx.valid.delta_rise s s' aa hk hl]
  exact (hx.pot_rel ha s).comp (hx.valid.cupRise_rel ha ha' aa)

lemma pot_tr (ha : x.Low a) (s : v.Shot a b k l) (s' : v.Shot a b' k' l)
    (hk : k' ≤ k) :
    hx.tr v hk le_rfl ≫ hx.pot ha s' = hx.pot ha s := by
  rw [hx.pot_rise ha ha s s' le_rfl hk le_rfl,hx.valid.cupRise_refl,Category.comp_id]

end Records

end BSD.P4.WX.WireBox

/-! ## For the mixed sequences -/

namespace BSD.P4.SlotLES

open P2 Limits

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {I : Type} [Finite I]
variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (F : C ⥤ D) [F.Additive] {X : I → C} {Y : I → D} (e : ∀ i, F.obj (X i) ≅ Y i)

/-- Assemble identifications at the summands. -/
def bundleIso : F.obj (⨁ X) ≅ ⨁ Y :=
  F.mapBiproduct X ≪≫ biproduct.mapIso e

@[reassoc]
lemma bundleIso_π (i) :
    (bundleIso F e).hom ≫ biproduct.π _ i =
      F.map (biproduct.π _ i) ≫ (e i).hom := by
  rw [bundleIso,Iso.trans_hom,Category.assoc,biproduct.mapIso_hom,
    biproduct.map_π,Functor.mapBiproduct_hom]
  exact biproduct.lift_π_assoc (fun j => F.map (biproduct.π X j)) _ _

@[reassoc]
lemma ι_bundleIso_inv (i) :
    biproduct.ι _ i ≫ (bundleIso F e).inv =
      (e i).inv ≫ F.map (biproduct.ι _ i) := by
  rw [bundleIso,Iso.trans_inv,biproduct.mapIso_inv,
    biproduct.ι_map_assoc,Functor.mapBiproduct_inv]
  exact congrArg ((e i).inv ≫ ·) (biproduct.ι_desc (fun j => F.map (biproduct.ι X j)) i)

@[reassoc]
lemma ι_bundleIso (i) :
    F.map (biproduct.ι _ i) ≫ (bundleIso F e).hom =
      (e i).hom ≫ biproduct.ι _ i := by
  rw [← cancel_mono (bundleIso F e).inv,Category.assoc,Iso.hom_inv_id,Category.comp_id,
    Category.assoc,ι_bundleIso_inv,Iso.hom_inv_id_assoc]

end

variable {I : Type} [Finite I]
variable {P : Type*} [Category* P] [Preadditive P] [HasFiniteBiproducts P]
variable {X : I → Obj P} {x : I → P} (r : ∀ i, RepBy (X i) (x i))

def bundleRep : RepBy (⨁ X) (⨁ x) :=
  ⟨(bundleIso (reps P) (fun i => (r i).iso.symm)).symm⟩

lemma bundleRep_π (i) :
    (bundleRep r).Rel (r i) (biproduct.π _ i) (biproduct.π _ i) := by
  rw [RepBy.Rel, ← cancel_epi (bundleRep r).iso.inv,Iso.inv_hom_id_assoc]
  change (bundleIso _ _).hom ≫ _ = _
  rw [bundleIso_π_assoc,Iso.symm_hom,Iso.inv_hom_id,Category.comp_id]

lemma bundleRep_ι (i) :
    (r i).Rel (bundleRep r) (biproduct.ι _ i) (biproduct.ι _ i) :=
  ι_bundleIso_inv (reps P) (fun i => (r i).iso.symm) i

variable {Y : Obj P} {y : P} {s : RepBy Y y}

lemma bundleRep_lift {f : ∀ i, Y ⟶ X i} {g : ∀ i, y ⟶ x i}
    (h : ∀ i, s.Rel (r i) (f i) (g i)) :
    s.Rel (bundleRep r) (biproduct.lift f) (biproduct.lift g) := by
  apply (RepBy.send_eq ..).mp
  apply biproduct.hom_ext
  intro i
  refine (((s.rel_send ..).comp (bundleRep_π r i)).unique ?_)
  rw [biproduct.lift_π,biproduct.lift_π]
  exact h i

lemma bundleRep_desc {f : ∀ i, X i ⟶ Y} {g : ∀ i, x i ⟶ y}
    (h : ∀ i, (r i).Rel s (f i) (g i)) :
    (bundleRep r).Rel s (biproduct.desc f) (biproduct.desc g) := by
  apply (RepBy.send_eq ..).mp
  apply biproduct.hom_ext'
  intro i
  refine ((bundleRep_ι r i).comp (RepBy.rel_send ..)).unique ?_
  rw [biproduct.ι_desc,biproduct.ι_desc]
  exact h i

end BSD.P4.SlotLES

end OAI.NumberTheory.BirchSwinnertonDyer
