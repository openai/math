module

public import OAI.NumberTheory.Langlands.AG.ZariskiDefs
public import OAI.NumberTheory.Langlands.AG.Palette
import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.Space.Sheafify
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.SpaceNear
import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Zariski sheaf property via field values
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}
variable {U Y : Space k} {i : U ⟶ Y}

/-- Lift to colors through Zariski equivalence. The color at a prime
is forced by the unique lift over its residue field; it is locally
constant since we can find lifts even Zariski-locally. -/
private theorem descend (h : ZarEquiv i) (cf : Colorable f)
    (g : U ⟶ colors f α) {b : Y ⟶ X} (hb : i ≫ b = g ≫ colors.proj f α) :
    ∃ t, i ≫ t = g ∧ t ≫ colors.proj f α = b := by
  have bij {A : CommAlgCat.{0} k} (hA : IsField A) :
      Function.Bijective (fun x : U A => i.app x) := by
    let := hA.toField
    constructor
    · intro x y e
      have hh := h.inj e
      unfold LocEq at hh
      simpa using hh.localRing
    · intro y
      have hh := h.surj y
      unfold Subsp.LocalMem at hh
      simpa using hh.localRing
  let c {A : CommAlgCat.{0} k} (u : U A) := colors.read (g.app u)
  have cm {A B} (φ : A ⟶ B) u : c (U.map φ u) = (c u).map φ := by
    unfold c
    rw [g.naturality,colors.read_map]
  let tint {A} (u : U A) (z : Z A) (e : b.app (i.app u) = f.app z) :=
    (c u).color (𝟙 _) z (by
      rw [X.map_id]
      change (colors.proj f α).app (g.app u) = _
      rw [←comp_app,←hb]
      exact e)
  have tm {A B} (φ : A ⟶ B) (u : U A) (z : Z A) e e' p :
      tint u z e (primeMap φ p) = tint (U.map φ u) (Z.map φ z) e' p := by
    unfold tint
    simp only [cm]
    rw [Coloring.naturality]
    exact congrFun (Coloring.congr rfl (by simp : 𝟙 _ ≫ φ = φ ≫ 𝟙 _) rfl) _
  have tc {A} {u v : U A} {z z'} (hu : u = v) (hz : z = z') {e e' p q} (hp : p = q) :
      tint u z e p = tint v z' e' q := by subst v; subst z'; subst q; rfl
  have lift {A} (y : Y A) (p : PrimeSpectrum A) :
      ∃ u, i.app u = Y.map (toResidue p) y :=
    (bij (A := residueAlg p) (Field.toIsField _)).2 _
  choose s hs using @lift
  have over {A B} (φ : A ⟶ B) (y : Y A) (z : Z A) (e : b.app y = f.app z) :
      b.app (Y.map φ y) = f.app (Z.map φ z) := by rw [b.naturality,f.naturality,e]
  let t {A} (y : Y A) z (e : b.app y = f.app z) (p : PrimeSpectrum A) :=
    tint (s y p) (Z.map (toResidue p) z) ((congrArg b.app (hs y p)).trans (over _ y z e)) ⊥

  have cong {A} {y y' : Y A} {z z'} (hy : y = y') (hz : z = z') {e e'} :
      t y z e = t y' z' e' := by subst y'; subst z'; rfl
  have key {A B : CommAlgCat.{0} k} (φ : A ⟶ B) (hB : IsField B) (y : Y A) z e
      p (u : U B) (hu : i.app u = Y.map φ y) eu :
      t y z e (primeMap φ p) = tint u (Z.map φ z) eu p := by
    let q := primeMap φ p
    obtain ⟨ψ,hψ⟩ := exists_liftResidue q φ hB p rfl
    have he : U.map ψ (s y q) = u := by
      apply (bij hB).1
      change i.app _ = i.app u
      rw [i.naturality,hs,hu,←Y.map_comp,hψ]
    have hz : Z.map ψ (Z.map (toResidue q) z) = Z.map φ z := by rw [←Z.map_comp,hψ]
    unfold t
    have eu' : b.app (i.app (U.map ψ (s y q))) = f.app (Z.map ψ (Z.map (toResidue q) z)) := by
      rwa [he,hz]
    exact (congrArg _ (Subsingleton.elim ⊥ (primeMap ψ p))).trans
      ((tm ψ _ _ ((congrArg b.app (hs y q)).trans (over _ y z e)) eu' p).trans (tc (e := eu') (e' := eu) he hz rfl))

  have nat {A B} (φ : A ⟶ B) (y : Y A) z e e' p :
      t y z e (primeMap φ p) = t (Y.map φ y) (Z.map φ z) e' p := by
    let u := s (Y.map φ y) p
    have hu : i.app u = Y.map (φ ≫ toResidue p) y := by rw [hs,Y.map_comp]
    have eu : b.app (i.app u) = f.app (Z.map (φ ≫ toResidue p) z) :=
      (congrArg b.app hu).trans (over _ y z e)
    have hz := key (φ ≫ toResidue p) (Field.toIsField _) y z e ⊥ u hu eu
    rw [primeMap_comp,primeMap_toResidue] at hz
    exact hz.trans (tc (e := eu) (e' := by rwa [← Z.map_comp]) rfl (Z.map_comp ..) rfl)
  have app {A} (u : U A) z e p : t (i.app u) z e p = tint u z e p := by
    have eu : b.app (i.app (U.map (toResidue p) u)) = f.app (Z.map (toResidue p) z) :=
      (congrArg b.app (i.naturality ..)).trans (over _ _ _ e)
    have h1 := key (toResidue p) (Field.toIsField _) _ z e ⊥ _ (i.naturality ..) eu
    rw [←tm (toResidue p) _ _ e eu,primeMap_toResidue] at h1
    exact h1

  have lc {A} (y : Y A) z e : IsLocallyConstant (t y z e) := by
    intro s
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨a,ha,u,hu⟩ := (h.surj y p).exists_away
    let φ := toAway a
    have eu : b.app (i.app u) = f.app (Z.map φ z) :=
      (congrArg b.app hu).trans (over _ y z e)
    have eql q : t y z e (primeMap φ q) = tint u (Z.map φ z) eu q := by
      rw [nat φ _ _ e (over φ y z e), ← app _ _ eu]
      exact congrFun (cong (e := over φ y z e) (e' := eu) hu.symm rfl) q
    have ho : IsOpen (primeMap φ '' (tint u (Z.map φ z) eu ⁻¹' s)) :=
      (isOpenEmbedding_primeMap_toAway _).isOpenMap _ ((c u).lc _ _ _ _)
    obtain ⟨q,hq⟩ := exists_primeMap_toAway ha
    apply Filter.mem_of_superset (ho.mem_nhds (show p ∈ _ from ⟨q,?_,hq⟩))
    · rintro _ ⟨q',hq',rfl⟩
      exact (mem_preimage.trans (by rw [eql]; rfl)).mpr hq'
    · rw [mem_preimage, ← eql,hq]
      exact hp
  let v {A} (y : Y A) : Coloring f α A :=
    { base := b.app y
      color := fun φ z e => t (Y.map φ y) z ((b.naturality ..).trans e)
      lc := fun _ _ e => lc _ _ ((b.naturality ..).trans e)
      naturality := fun φ ψ z e p => by
        rw [nat ψ _ _ ((b.naturality ..).trans e) (over _ _ _ ((b.naturality ..).trans e))]
        simp only [Y.map_comp] }
  have vn {A B} (φ : A ⟶ B) y : v (Y.map φ y) = (v y).map φ :=
    Coloring.ext (b.naturality ..) fun _ ψ z e e' =>
      congrFun (cong (e := (b.naturality ..).trans e)
        (e' := (b.naturality ..).trans ((X.map_comp ..).trans e')) (Y.map_comp ..).symm rfl)
  refine ⟨colors.lift cf v vn,?_,hom_ext fun _ y =>
    congrArg Coloring.base (colors.read_write cf (v y))⟩
  refine hom_ext fun A u => colors.read_injective ((colors.read_write ..).trans ?_)
  have e0 : b.app (i.app u) = (c u).base := by
    rw [←comp_app,hb]
    rfl
  refine Coloring.ext e0 fun B φ z e e' p => ?_
  have e1 : b.app (i.app (U.map φ u)) = f.app z := by rw [i.naturality,b.naturality]; exact e
  have h1 := app (U.map φ u) z e1 p
  unfold tint at h1
  simp only [cm] at h1
  exact (congrFun (cong (e := (b.naturality ..).trans e) (e' := e1) (i.naturality ..).symm rfl) p).trans
    (h1.trans (congrFun (Coloring.congr rfl (Category.comp_id φ) rfl) p))

lemma colors.zariski [Zariski X] (cf : Colorable f) (α : Type) :
    Zariski (colors f α) := by
  let D := colors f α
  have h := D.zarEquiv_toSheafify
  obtain ⟨b,hb⟩ := h.exists_desc (proj f α)
  obtain ⟨t,ht,_⟩ := descend h cf (𝟙 _) hb
  refine Zariski.of_iso (X := D.sheafify) ⟨t,D.toSheafify,?_,ht⟩
  exact h.surj.hom_ext (by rw [←Category.assoc,ht,Category.id_comp,Category.comp_id])

lemma palette.zariski [Zariski X] (cf : Colorable f) (α : Type) :
    Zariski (palette f α) := by
  have hh := colors.zariski cf (Option α)
  have : Mono (inclusion f α) := ⟨fun _ _ e => hom_ext fun _ x =>
    Subtype.ext (congrArg (fun t => Hom.app t x) e)⟩
  apply Zariski.of_mono (inclusion f α)
  intro A y hy
  refine ⟨⟨y,?_⟩,rfl⟩
  intro B φ p z w e d h h'
  let C := residueAlg p
  let ψ : A ⟶ C := φ ≫ toResidue p
  have loc := (hy.base ψ).localRing
  rw [Category.comp_id] at loc
  obtain ⟨x,hx⟩ := loc
  have single : ((colors.read y).map ψ).Single := by
    rw [← colors.read_map,←hx]
    exact x.2
  let q : PrimeSpectrum C := ⊥
  obtain ⟨l,hl⟩ := exists_liftResidue q (𝟙 _) (Field.toIsField _) q (by simp)
  have refl (z : Z B) (e : X.map φ (colors.read y).base = f.app z) : X.map (𝟙 _) ((colors.read y).map ψ).base =
      f.app (Z.map (toResidue p) z) :=
    (X.map_id _).trans (by rw [f.naturality]; exact (X.map_comp ..).trans (congrArg _ e))
  have col z e :
      (colors.read y).color φ z e p =
      ((colors.read y).map ψ).color (𝟙 _) (Z.map (toResidue p) z) (refl z e) q := calc
    _ = _ := congrArg _ (primeMap_toResidue p q).symm
    _ = _ := ((colors.read y).naturality φ _ z e q).trans
      (congrFun (Coloring.congr rfl (Category.comp_id ψ).symm rfl) _)
  rw [col z e] at h
  rw [col w d] at h'
  have eq := congrArg (Z.map l)
    (single (𝟙 _) q _ _ (refl z e) (refl w d) h h')
  rwa [← Z.map_comp _ l, ← Z.map_comp _ l, hl,Z.map_id,Z.map_id] at eq

end OAI.NumberTheory.Langlands.AG
