module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Topos.SingleColumns
import Mathlib.AlgebraicGeometry.PullbackCarrier
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-! # Godement cochains on O -/

public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

private abbrev osingle (X : Scheme.{0}) := X.𝒪.self.ab.asSingle 0

def orgLow (X : Scheme.{0}) : X.org.E 0 ≃+ X.Raw :=
  (osingle X).low0

lemma orgLow_pull (f : X ⟶ Y) (y : Y.org.E 0) :
    X.orgLow (f.opull.f 0 y) = f.rawMap (Y.orgLow y) :=
  (osingle Y).low0_arrow (osingle X) _ _ (AbSh.asSingle_arrow f.map𝒪.toMod.arrow 0) y

lemma orgLow_smul (f : X ⟶ Sp R) (r : R) (x : X.org.E 0) :
    letI := f.osc
    X.orgLow (r • x) = f.spCoord r * X.orgLow x := by
  let := f.osc
  have h := (osingle X).low0_hom (osingle X) _ _
    (AbSh.asSingle_hom (X.𝒪.self.ab.smulMap r) 0) x
  rw [AbSh.single_smulMap,CxSh.rg_smulMap] at h
  exact h

lemma orgLow_cycle (x : X.org.E 0) :
    X.org.Cycle x ↔ X.RegOn Set.univ (X.orgLow x) := by
  rw [← X.regOn_𝒪]
  refine Iff.trans ?_ (Sheets.regOn_univ (a := X.𝒪.self.ab.sheets)).symm
  refine Iff.trans ?_ (X.𝒪.self.ab.δ0_zero_iff (X.orgLow x))
  unfold orgLow
  rw [← (osingle X).low1_d rfl, map_eq_zero_iff _ ((osingle X).low1 _).injective]
  rfl

def spAug : R →+ (Sp R).org.E 0 :=
  (Sp R).orgLow.symm.toAddMonoidHom.comp Sp.raw.toAddMonoidHom

lemma orgLow_spAug (r : R) :
    (Sp R).orgLow (spAug r) = Sp.raw r :=
  (Sp R).orgLow.apply_symm_apply _

lemma spAug_inj : Injective (spAug (R := R)) :=
  (Sp R).orgLow.symm.injective.comp Sp.raw_injective

lemma cycle_spAug (r : R) : (Sp R).org.Cycle (spAug r) := by
  rw [orgLow_cycle,orgLow_spAug]
  exact fun _ _ => Sp.regAt_raw ..

lemma spAug_surj {x : (Sp R).org.E 0} (h : (Sp R).org.Cycle x) :
    ∃ r, spAug r = x := by
  obtain ⟨r,e⟩ := Sp.exists_raw _ ((orgLow_cycle x).mp h)
  exact ⟨r,(Sp R).orgLow.injective ((orgLow_spAug r).trans e)⟩

private lemma raw_eq (f : Sp S ⟶ Sp R) (r : R) :
    f.spCoord r = Sp.raw (Sp.pre f r) := by
  conv_lhs => rw [← Sp.map_pre f]
  funext x
  rw [Hom.spCoord_apply,Sp.map_pt,Sp.toRingHom_pt,Sp.raw_apply]
  rfl

lemma spAug_pull (φ : R →+* S) (r : R) :
    (Sp.map φ).opull.f 0 (spAug r) = spAug (φ r) := by
  apply (Sp S).orgLow.injective
  rw [orgLow_pull,orgLow_spAug,orgLow_spAug]
  exact (raw_eq (Sp.map φ) r).trans (by rw [Sp.pre_map])

lemma spAug_smul (f : Sp S ⟶ Sp R) (r : R) (s : S) :
    letI := f.osc
    r • spAug s = spAug (Sp.pre f r * s) := by
  let := f.osc
  apply (Sp S).orgLow.injective
  rw [orgLow_smul f,raw_eq,orgLow_spAug,orgLow_spAug,map_mul]

lemma opull_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (i) (z) :
    (f ≫ g).opull.f i z = f.opull.f i (g.opull.f i z) := by
  rw [Hom.opull_comp]
  rfl

/-! ### Descent from affine points -/

private abbrev sh (X : Scheme.{0}) := X.𝒪.self.ab.single 0

private lemma bij (i : X ⟶ Y) [IsOpenImmersion i] (x) (n) :
    Bijective (i.oarrow.dataMap x n) := by
  have := TopSite.LocalSlice.assemblyStep.{0,0}
  refine TopSite.LocalSlice.dataMap _ i.isOpenEmbedding.isLocalHomeomorph
    (fun z m => ?_) x n
  have b : Bijective (i.map𝒪.toMod.arrow.app z) := ConcreteCategory.bijective_of_isIso (i.stalkMap z)
  exact ⟨Cx.single.map_f_injective _ _ _ b.1, Cx.single.map_f_surjective _ _ _ b.2⟩

variable {n : ℤ}

private abbrev Agrees (x : X) (a b : X.org.E n) : Prop :=
  (sh X).dataGlobal x n a = (sh X).dataGlobal x n b

private lemma data_pull (f : X ⟶ Y) (x : X) (a : Y.org.E n) :
    (sh X).dataGlobal x n (f.opull.f n a) =
      f.oarrow.dataMap x n ((sh Y).dataGlobal (f x) n a) :=
  f.oarrow.dataGlobal_rg x a

private lemma agrees_pull (f : X ⟶ Y) (x : X) {a b : Y.org.E n}
    (h : Agrees (f x) a b) :
    Agrees x (f.opull.f n a) (f.opull.f n b) := by
  unfold Agrees
  rw [data_pull,data_pull,h]

private lemma agrees_of (f : X ⟶ Y) [IsOpenImmersion f] (x : X) {a b : Y.org.E n}
    (h : Agrees x (f.opull.f n a) (f.opull.f n b)) : Agrees (f x) a b := by
  unfold Agrees at h
  rw [data_pull,data_pull] at h
  exact (bij f x n).1 h

private lemma affine (x : X) :
    ∃ (A : Type) (_ : CommRing A) (p : X.pt A) (_ : IsOpenImmersion p.hom)
      (y : Sp A), p.hom y = x := by
  obtain ⟨i,y,e⟩ := X.affineCover.exists_eq x
  exact ⟨_,_,⟨X.affineCover.f i⟩,by change IsOpenImmersion (X.affineCover.f i); infer_instance,y,e⟩

lemma org_ext {a b : X.org.E n}
    (h : ∀ {R : Type} [CommRing R] (x : X.pt R), x.hom.opull.f n a = x.hom.opull.f n b) :
    a = b := by
  apply ((sh X).dataGlobal_bijective n).1
  funext x
  change Agrees x a b
  obtain ⟨A,_,p,_,y,rfl⟩ := affine x
  exact agrees_of p.hom y (by rw [h])

private lemma lift_at (p : X ⟶ Y) [IsOpenImmersion p] (x : X) (a : X.org.E n) :
    ∃ b, Agrees x (p.opull.f n b) a := by
  classical
  obtain ⟨z,h⟩ := (bij p x n).2 ((sh X).dataGlobal x n a)
  obtain ⟨b,hb⟩ := ((sh Y).dataGlobal_bijective n).2 (Pi.single (p x) z)
  refine ⟨b,?_⟩
  have e : (sh Y).dataGlobal (p x) n b = z := (congrFun hb (p x)).trans (Pi.single_eq_same ..)
  unfold Agrees
  rw [data_pull,e,h]

open Limits

lemma org_glue
    (u : ∀ {R : Type} [CommRing R], X.pt R → (Sp R).org.E n)
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] (p : X.pt R) (φ : R →+* S),
      u (p.map φ) = (Sp.map φ).opull.f n (u p)) :
    ∃ a, ∀ {R : Type} [CommRing R] (p : X.pt R), p.hom.opull.f n a = u p := by
  have h' {R S : Type} [CommRing R] [CommRing S] (p : X.pt R) (f : Sp S ⟶ Sp R) :
      f.opull.f n (u p) = u ⟨f ≫ p.hom⟩ := by
    rw [← Sp.map_pre f]
    exact (h ..).symm
  have atx (x : X) : ∃ a, ∀ {R : Type} [CommRing R] (p : X.pt R) (y : Sp R),
      p.hom y = x → Agrees y (p.hom.opull.f n a) (u p) := by
    obtain ⟨S,_,q,_,z,rfl⟩ := affine x
    obtain ⟨a,ha⟩ := lift_at q.hom z (u q)
    use a
    intro R _ p y e
    obtain ⟨v,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback y z e
    obtain ⟨D,_,t,_,w,rfl⟩ := affine v
    apply agrees_of (t.hom ≫ pullback.fst p.hom q.hom) w
    have hq := agrees_pull (t.hom ≫ pullback.snd p.hom q.hom) w ha
    rw [← opull_comp_apply,h'] at hq ⊢
    rw [Category.assoc,pullback.condition,← Category.assoc]
    exact hq
  choose a ha using atx
  obtain ⟨b,hb⟩ := ((sh X).dataGlobal_bijective n).2 (fun x => (sh X).dataGlobal x n (a x))
  use b
  intro R _ p
  apply ((sh (Sp R)).dataGlobal_bijective n).1
  funext y
  exact (agrees_pull p.hom y (a := b) (b := a _) (congrFun hb (p.hom y))).trans
    (ha _ p y rfl)

end AlgebraicGeometry.Scheme
