module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Tatting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fell


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory Limits
open SharedCat P3.Stars Shore Rect

variable (B : Basin)
variable {C : Type*} [Category* C] [Abelian C] (J : Air B.R ⥤ C) [J.Additive]
variable {p : Site} {Y Z : Primary} (y : p.Admits Y) (z : p.Admits Z)
open Spindle Category

/-! ### Laurent coordinates in the diagrams -/

abbrev portLV (v : p.cfg.V) :=
  B.plays p ⋙ (B.raw J y).lv v

@[instance_reducible]
def portParts : Parts (B.portLV J y) (B.rimL J y) :=
  (B.raw J y).lParts.map ((Functor.whiskeringLeft ..).obj (B.plays p))

@[instance_reducible]
def portLVMap (v : p.cfg.V) (f : Y ⟶ Z) :
    B.portLV J y v ⟶ B.portLV J z v :=
  Functor.whiskerLeft _ ((B.raw J y).lvhom (B.raw J z) (B.rawMap J y z f) v)

@[reassoc]
lemma portParts_coeff (v : p.cfg.V) (f : Y ⟶ Z) :
    B.rimLMap J y z f ≫ (B.portParts J z).π v =
    (B.portParts J y).π v ≫ B.portLVMap J y z v f := by
  ext s
  exact ((B.raw J y).hom (B.raw J z) (B.rawMap J y z f)).lMap_π v (B.play p s)

@[reassoc]
lemma portParts_in_coeff (v : p.cfg.V) (f : Y ⟶ Z) :
    (B.portParts J y).ι v ≫ B.rimLMap J y z f =
    B.portLVMap J y z v f ≫ (B.portParts J z).ι v := by
  ext s
  exact ((B.raw J y).hom (B.raw J z) (B.rawMap J y z f)).ι_lMap v (B.play p s)


def portGL (v : p.cfg.V) : B.rimG J y ⟶ B.portLV J y v :=
  B.rimGL J y ≫ (B.portParts J y).π v

lemma portGL_coeff (v : p.cfg.V) (f : Y ⟶ Z) :
    B.rimGMap J y z f ≫ B.portGL J z v =
    B.portGL J y v ≫ B.portLVMap J y z v f := by
  have e : B.rimGMap J y z f ≫ B.rimGL J z = B.rimGL J y ≫ B.rimLMap J y z f := by
    ext s
    exact ((B.raw J y).hom (B.raw J z) (B.rawMap J y z f)).gMap_gl (B.play p s)
  rw [portGL, portGL, ← assoc, e, assoc, portParts_coeff,assoc]

section
open Rec.Scribe Wide
variable {I : Type} [Finite I] {D : Type*} [Category* D]
    (F : I → D ⥤ Band C)

@[instance_reducible]
def soundParts : Parts (fun i => F i ⋙ Band.laurFunctor C) (Rec.Scribe.sound F) where
  π i := {
    app := fun _ => biproduct.π _ i
    naturality := fun _ _ f => biproduct.map_π (fun i => ((F i).map f).laurMap) i }
  ι i := {
    app := fun X => biproduct.ι (fun v => ((F v).obj X).laur) i
    naturality := fun _ _ f => (biproduct.ι_map (fun i => ((F i).map f).laurMap) i).symm }
  ι_π _ := by ext; exact biproduct.ι_π_self ..
  ι_π_ne e := by ext; exact biproduct.ι_π_ne _ e
  sum_id := by
    let := Fintype.ofFinite I
    refine ⟨Finset.univ, ?_⟩
    ext
    rw [NatTrans.app_sum]
    exact biproduct.total

end

abbrev bankPlace (q : p.S) :=
  Restrict.ranges (Air.lee J) p.S q ⋙ Wide.Band.laurFunctor C

abbrev bankLV (q : p.S) :=
  B.coast y ⋙ B.bankPlace J q

@[instance_reducible]
def bankParts : Parts (B.bankLV J y) (B.rimN J y) :=
  (soundParts (Restrict.ranges (Air.lee J) p.S)).map
    ((Functor.whiskeringLeft ..).obj (B.coast y))

@[instance_reducible]
def bankLVMap (q : p.S) (f : Y ⟶ Z) : B.bankLV J y q ⟶ B.bankLV J z q :=
  Functor.whiskerRight (B.coastCoeff y z f) (B.bankPlace J q)

@[reassoc]
lemma bankParts_coeff (q : p.S) (f : Y ⟶ Z) :
    B.rimNMap J y z f ≫ (B.bankParts J z).π q =
    (B.bankParts J y).π q ≫ B.bankLVMap J y z q f := by
  ext s
  exact ((soundParts (Restrict.ranges (Air.lee J) p.S)).π q).naturality
    ((B.coastCoeff y z f).app s)


/-! ### Naturality by density -/

lemma arch_square {s t}
    (g : (B.rimG J y).obj s ⟶ (B.rimG J z).obj t)
    (l : (B.portLV J y p.arch).obj s ⟶ (B.portLV J z p.arch).obj t)
    (gl : g ≫ (B.portGL J z p.arch).app t = (B.portGL J y p.arch).app s ≫ l)
    (u : (weft B J Y).obj s ⟶ (weft B J Z).obj t)
    (gu : g ≫ (B.fringeLift J z).app t = (B.fringeLift J y).app s ≫ u)
    (k : (silence B J Y).obj s ⟶ (silence B J Z).obj t)
    (ku : k ≫ (hush B J Z).app t = (hush B J Y).app s ≫ u) :
    u ≫ B.archTwist J z t = B.archTwist J y s ≫ l := by
  symm
  refine Rect.Valid.natural_from_dense_ses (x := B.raw J y) (y := B.raw J z)
    (s := B.play p s) (t := B.play p t) (v := p.arch)
    g l ⟨gl.symm⟩ u ⟨gu.symm⟩ (B.arch_GL J y s) (B.arch_GL J z t) (B.arch_ses J y s) ?_
  rw [← assoc, ← ku, assoc, (B.arch_ses J z t).zero, comp_zero]

@[instance_reducible]
def pick : weft B J Y ⟶ B.portLV J y p.arch where
  app := B.archTwist J y
  naturality _ _ f := B.arch_square J y y _ _ ((B.portGL J y p.arch).naturality f)
    _ ((B.fringeLift J y).naturality f) _ ((hush B J Y).naturality f)

@[reassoc]
lemma pick_gl :
    B.fringeLift J y ≫ B.pick J y = B.portGL J y p.arch := by
  ext s; exact B.arch_GL J y s

lemma pick_ses : IsSES (hush B J Y) (B.pick J y) :=
  IsSES.of_app fun s => by exact B.arch_ses J y s

@[reassoc]
lemma pick_coeff (f : Y ⟶ Z) :
    weftCoeff B J f ≫ B.pick J z =
    B.pick J y ≫ B.portLVMap J y z p.arch f := by
  ext s
  exact B.arch_square J y z ((B.rimGMap J y z f).app s) _
    (NatTrans.congr_app (B.portGL_coeff J y z p.arch f) s) _
    (NatTrans.congr_app (B.fringeLift_coeff J y z f) s)
    ((silenceCoeff B J f).app s) (NatTrans.congr_app (hush_coeff B J f) s)

section
variable (q : p.S)

def bankGL : B.rimG J y ⟶ B.bankLV J y q :=
  B.ply J y ≫ B.rimJ J y ≫ (B.bankParts J y).π q

lemma bankGL_coeff (f : Y ⟶ Z) :
    B.rimGMap J y z f ≫ B.bankGL J z q =
    B.bankGL J y q ≫ B.bankLVMap J y z q f := by
  have h : B.rimXMap J y z f ≫ B.rimJ J z = B.rimJ J y ≫ B.rimNMap J y z f := by
    ext s
    exact (B.tideJ J p).naturality ((B.coastCoeff y z f).app s)
  rw [bankGL,bankGL,gMap_ply_assoc, ← assoc (B.rimXMap ..), h, assoc, bankParts_coeff, assoc, assoc]


abbrev strandIso (s) :
    (B.bankLV J y q).obj s ≅ (B.portLV J y (pierPlace p q)).obj s :=
  B.bankTwist J y s q

lemma strand_square {s t}
    (g : (B.rimG J y).obj s ⟶ (B.rimG J z).obj t)
    (l : (B.portLV J y (pierPlace p q)).obj s ⟶ (B.portLV J z (pierPlace p q)).obj t)
    (gl : g ≫ (B.portGL J z (pierPlace p q)).app t = (B.portGL J y (pierPlace p q)).app s ≫ l)
    (u : (B.bankLV J y q).obj s ⟶ (B.bankLV J z q).obj t)
    (gu : g ≫ (B.bankGL J z q).app t = (B.bankGL J y q).app s ≫ u) :
    u ≫ (B.strandIso J z q t).hom = (B.strandIso J y q s).hom ≫ l := by
  symm
  exact Rect.Valid.natural_from_dense_iso (x := B.raw J y) (y := B.raw J z)
    (s := B.play p s) (t := B.play p t) (v := pierPlace p q)
    g l ⟨gl.symm⟩ u ⟨gu.symm⟩ (B.bank_GL J y s q) (B.bank_GL J z t q)

def paperStrand : B.bankLV J y q ≅ B.portLV J y (pierPlace p q) :=
  NatIso.ofComponents (B.strandIso J y q) (fun f => B.strand_square J y y q _ _
    ((B.portGL J y (pierPlace p q)).naturality f) _ ((B.bankGL J y q).naturality f))

lemma paperStrand_gl :
    B.bankGL J y q ≫ (B.paperStrand J y q).hom = B.portGL J y (pierPlace p q) := by
  ext s
  exact B.bank_GL J y s q

@[reassoc]
lemma paperStrand_coeff (f : Y ⟶ Z) :
    B.bankLVMap J y z q f ≫ (B.paperStrand J z q).hom =
    (B.paperStrand J y q).hom ≫ B.portLVMap J y z (pierPlace p q) f := by
  ext s
  exact B.strand_square J y z q ((B.rimGMap J y z f).app s) _
    (NatTrans.congr_app (B.portGL_coeff J y z (pierPlace p q) f) s) _
    (NatTrans.congr_app (B.bankGL_coeff J y z q f) s)

end


/-! ### Assemble the seams -/

lemma allPlace (P : p.cfg.V → Prop) (a : P p.arch) (b : ∀ q, P (pierPlace p q)) :
    ∀ v, P v := by
  rintro ⟨(_|_),h⟩
  · exact b ⟨_,h⟩
  · exact a

lemma arch_ne (q : p.S) : p.arch ≠ pierPlace p q :=
  fun h => by cases h

def spoolUp : B.rimN J y ⟶ B.rimL J y :=
  (B.portParts J y).lift fun
    | ⟨.finite q,h⟩ => (B.bankParts J y).π ⟨q,h⟩ ≫ (B.paperStrand J y ⟨q,h⟩).hom
    | ⟨.infinite _, _⟩ => 0

def spoolDown : B.rimL J y ⟶ B.rimN J y :=
  (B.bankParts J y).lift fun q =>
    (B.portParts J y).π (pierPlace p q) ≫ (B.paperStrand J y q).inv

@[reassoc]
lemma spoolUp_arch :
    B.spoolUp J y ≫ (B.portParts J y).π p.arch = 0 := by
  rw [spoolUp,Parts.lift_π]

@[reassoc]
lemma spoolUp_finite (q : p.S) :
    B.spoolUp J y ≫ (B.portParts J y).π (pierPlace p q) =
    (B.bankParts J y).π q ≫ (B.paperStrand J y q).hom := by
  rw [spoolUp,Parts.lift_π]

@[reassoc]
lemma spoolDown_finite (q : p.S) :
    B.spoolDown J y ≫ (B.bankParts J y).π q =
    (B.portParts J y).π (pierPlace p q) ≫ (B.paperStrand J y q).inv :=
  (B.bankParts J y).lift_π ..

lemma spool_retract : B.spoolUp J y ≫ B.spoolDown J y = 𝟙 _ := by
  refine (B.bankParts J y).π_ext fun q => ?_
  rw [assoc,spoolDown_finite,spoolUp_finite_assoc,Iso.hom_inv_id,comp_id,id_comp]

def warp : weft B J Y ⟶ B.rimL J y :=
  B.pick J y ≫ (B.portParts J y).ι p.arch

lemma warp_seam : Seam (hush B J Y) 0 (B.warp J y) (B.spoolUp J y) := by
  refine darn (B.pick_ses J y) _ ((B.portParts J y).π p.arch) _ (B.spoolDown J y)
    ((B.portParts J y).ι_π _) ?_ (B.spoolUp_arch J y) (B.spool_retract J y) ?_
  · refine (B.bankParts J y).π_ext fun q => ?_
    rw [assoc,spoolDown_finite,Parts.ι_π_ne_assoc _ (arch_ne q),zero_comp,zero_comp]
  · apply (B.portParts J y).π_ext
    apply allPlace
    · rw [Preadditive.add_comp,assoc,Parts.ι_π,comp_id,assoc,spoolUp_arch,comp_zero,add_zero,id_comp]
    · intro q
      rw [Preadditive.add_comp,assoc,Parts.ι_π_ne _ (arch_ne q),comp_zero,zero_add,
          assoc,spoolUp_finite,spoolDown_finite_assoc,Iso.inv_hom_id,comp_id,id_comp]

lemma warp_arch :
    B.warp J y ≫ (B.portParts J y).π p.arch = B.pick J y := by
  rw [warp,assoc,Parts.ι_π,comp_id]

lemma warp_finite (q) :
    B.warp J y ≫ (B.portParts J y).π (pierPlace p q) = 0 := by
  rw [warp,assoc,Parts.ι_π_ne _ (arch_ne q),comp_zero]

lemma warp_seal :
    B.rimGL J y = B.fringeLift J y ≫ B.warp J y +
      B.ply J y ≫ B.rimJ J y ≫ B.spoolUp J y := by
  apply (B.portParts J y).π_ext
  apply allPlace
  · rw [Preadditive.add_comp,assoc,warp_arch,pick_gl,assoc,assoc,spoolUp_arch,
        comp_zero,comp_zero,add_zero,portGL]
  · intro q
    rw [Preadditive.add_comp,assoc,warp_finite,comp_zero,zero_add,assoc,assoc,spoolUp_finite]
    have h := B.paperStrand_gl J y q
    rw [portGL,bankGL,assoc,assoc] at h
    exact h.symm

lemma warp_coeff (f : Y ⟶ Z) :
    weftCoeff B J f ≫ B.warp J z = B.warp J y ≫ B.rimLMap J y z f := by
  rw [warp,warp,pick_coeff_assoc,assoc,portParts_in_coeff]

lemma spoolUp_coeff (f : Y ⟶ Z) :
    B.rimNMap J y z f ≫ B.spoolUp J z =
    B.spoolUp J y ≫ B.rimLMap J y z f := by
  apply (B.portParts J z).π_ext
  apply allPlace
  · rw [assoc,spoolUp_arch,comp_zero,assoc,portParts_coeff,spoolUp_arch_assoc,zero_comp]
  · intro q
    rw [assoc,spoolUp_finite,bankParts_coeff_assoc,paperStrand_coeff,assoc,
        portParts_coeff,spoolUp_finite_assoc]

lemma spoolDown_coeff (f : Y ⟶ Z) :
    B.rimLMap J y z f ≫ B.spoolDown J z =
    B.spoolDown J y ≫ B.rimNMap J y z f := by
  refine (B.bankParts J z).π_ext fun q => ?_
  rw [assoc,assoc,spoolDown_finite,bankParts_coeff,spoolDown_finite_assoc,portParts_coeff_assoc]
  congr 1
  rw [← cancel_mono (B.paperStrand J z q).hom,assoc,assoc,paperStrand_coeff,
      Iso.inv_hom_id,comp_id,Iso.inv_hom_id_assoc]

lemma port_ext (s) {D : IP C} {f g : D ⟶ (B.rimL J y).obj s}
    (h : ∀ v, f ≫ ((B.portParts J y).π v).app s = g ≫ ((B.portParts J y).π v).app s) :
    f = g := by
  exact ((B.raw J y).lparts (B.play p s)).π_ext h


lemma warp_mark (s : B.Rim) {U} (b : (heart B.R).obj U ⟶ (B.yarn y s).B)
    (a : (B.baseArch y s).Local U) (ha : a.Depth 0) (h : B.Anchors y s b a) :
    ∃ x : (B.yarnA J).obj U ⟶ (weft B J Y).obj s,
      x ≫ (B.tassel J y).app s = (B.strandJ J).map b ∧
      ∀ n z, B.Strung J y s a ha n z →
        x ≫ (B.warp J y).app s + n ≫ (B.spoolUp J y).app s = z := by
  obtain ⟨x,xb,w⟩ := B.arch_mark J y s b a h ha
  refine ⟨x,xb,fun n z e => ?_⟩
  apply B.port_ext J y s
  apply allPlace
  · rw [Preadditive.add_comp,assoc, ← NatTrans.comp_app,warp_arch, assoc,
        ← NatTrans.comp_app,spoolUp_arch,NatTrans.app_zero,comp_zero,add_zero]
    exact w n z e
  · intro q
    rw [Preadditive.add_comp,assoc, ← NatTrans.comp_app,warp_finite,NatTrans.app_zero,comp_zero,
        zero_add,assoc, ← NatTrans.comp_app,spoolUp_finite,NatTrans.comp_app]
    exact B.bank_mark J y s q a ha e

def tensionLine : B.Stitch J y where
  S := weft B J Y
  K := silence B J Y
  ks := hush B J Y
  sb := B.tassel J y
  sl := B.warp J y
  nl := B.spoolUp J y
  ln := B.spoolDown J y
  gx := B.ply J y
  gs := B.fringeLift J y
  regular_s := regular_weft ..
  regular_k := regular_silence ..
  regular_b := B.rimB_regular J y
  quiet := quiet B J Y
  mono_sb := inferInstance
  nl_ln := B.spool_retract J y
  sections := B.sections_fell J y (B.mono_ply J y)
  bands := B.warp_seam J y
  gl_eq := B.warp_seal J y
  enter_gx := B.enter_ply J y
  mark := B.warp_mark J y

def tensionMap (f : Y ⟶ Z) : (B.tensionLine J y).Map (B.tensionLine J z) f where
  S := weftCoeff B J f
  sb := B.tassel_coeff J y z f
  sl := B.warp_coeff J y z f
  nl := B.spoolUp_coeff J y z f
  ln := B.spoolDown_coeff J y z f
  gx := B.gMap_ply J y z f
  gs := B.fringeLift_coeff J y z f

def tension (p : Site) : B.Stitching J p where
  line := B.tensionLine J
  map := B.tensionMap J
  B_SES := B.rimB_SES J

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
