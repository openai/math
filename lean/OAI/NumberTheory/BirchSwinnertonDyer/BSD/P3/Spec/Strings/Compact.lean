module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Expansion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Precision

/-!
# Data for length recovery: arithmetic and sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent Score Impact Replay

open _root_.HomologicalComplex HomologicalComplex Opposite SharedCat

section
open _root_.CochainComplex CochainComplex mappingFiber

variable {C : Type 1} [LargeCategory C] [Abelian C] [HasBinaryBiproducts C] {ι : Type}
  {X T X' T' : Cpx C} {Y Y' : ι → Cpx C}
  {φ : X ⟶ T} {p : Parts Y T} {loc : ∀ w, X ⟶ Y w}
  {hφ : ∀ w, φ ≫ p.π w = loc w}
  {ψ : X' ⟶ T'} {q : Parts Y' T'} {loc' : ∀ w, X' ⟶ Y' w}
  {hψ : ∀ w, ψ ≫ q.π w = loc' w}

abbrev gather {g : X ⟶ X'} {l : ∀ w, Y w ⟶ Y' w}
    (b : T ⟶ T') (h : g ≫ ψ = φ ≫ b)
    (hb : ∀ w, b ≫ q.π w = p.π w ≫ l w) :
    OnFiber (Hub.gather φ p loc hφ) (Hub.gather ψ q loc' hψ) g l where
  map := map _ _ _ _ h
  fst := map_π ..
  snd w i j e := by
    dsimp only [Hub.gather]
    rw [map_f_snd_assoc, ← comp_f, hb, comp_f, Category.assoc]

end

open Raw Common
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {p : Nat.Primes}
  (A : Atlas K S)
variable {C : P4.Context} (D : Sheet C) (I : Finset ℝ)

lemma parts_nat {M N : FRep (GalS K S)} (f : M ⟶ N) (w) :
    (A.placesFunctorC .f D I).map f ≫ (Hub.parts D A I N).π w =
      (Hub.parts D A I M).π w ≫
        (A.anyFunctorC .f D I w.val).map ((FRep.resFunctor (GalS.loc S A.ref w.val)).map f) := by
  dsimp only [Hub.parts, Hub.changeParts]
  rw [A.placesMap_πC_assoc, A.toAny_naturalityC, Category.assoc]

def transfers : Transfers (Hub.diagram D A I) :=
  fun a => gather (hφ := Hub.expand_π D A I _) (hψ := Hub.expand_π D A I _)
    _ (A.loc_naturalityC .f D I (Hub.arrow a)) (parts_nat A D I _)

variable {A}

def lat (T : Firm (Hub.lobby A) p) : Lattices K S p :=
  ⟨rep T.a,T.lattice⟩

abbrev run {T T' : Firm (Hub.lobby A) p} (f : T.Map T') : lat T ⟶ lat T' :=
  ⟨⟨f.f.hom,f.ok.equivariant,f.ok.continuous⟩⟩

variable (A)

def loop (hp : p ∈ S) : Score.Loop (Hub.lobby A) p where
  G T := (lat T).obj.cochains
  D T v := ((lat T).obj.loc A.ref v.val).cochains
  gRead T := notationOf (lat T).obj
  dRead T v := notationOf ((lat T).obj.loc A.ref v.val)
  loc T v := (lat T).obj.locAt A.ref v.val
  loc_read T v := writes (M := (lat T).obj) (q := GalS.loc S A.ref v.val) (𝟙 _)
  fiber T := Hub.gather ((lat T).obj.locMap A.ref) (piComplex.parts _) _ (piComplex.lift_π _)
  fg T := (lat T).obj.fg_Hc A.ref hp
  g f := (run f).hom.cochains
  d f v := ((run f).hom.loc A.ref v.val).cochains
  global_read {T} _ f := writes (M := (lat T).obj) (q := .id _) (run f).hom
  place_read {T} _ f v := writes (M := (lat T).obj.loc A.ref v.val)
    (q := .id _) ((run f).hom.loc A.ref v.val)
  coeff f := gather (hφ := piComplex.lift_π _) (hψ := piComplex.lift_π _)
    _ (CRep.locMap_naturality A.ref (run f).hom) (piComplex.map_π _)

def scale (hp : p ∈ S) : Scale (Hub.lobby A) p where
  red T n := Hub.coeff (((Precision.labels K S p).obj (lat T)).obj (op n))
  allowed T n := Precision.adm hp (lat T) (op n)
  π T n := ModuleCat.ofHom ((lat T).obj.toModPow n).ab.hom
  surj T := (lat T).obj.toModPow_surjective
  ker T := (lat T).obj.toModPow_exact
  equivariant T n := ((lat T).obj.toModPow n).comm
  step T {_ _} h := Hub.unarrow (((Precision.labels K S p).obj (lat T)).map (homOfLE h).op)
  step_π T _ _ h := (lat T).obj.modPowDesc_mk h
  via f n := Hub.unarrow (((Precision.labels K S p).map (run f)).app (op n))
  via_π f := CRep.map_modPow_mk (run f).hom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings
