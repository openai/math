module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing

/-!
# Characters give H¹ classes

For an étale torsor, construct the character-to-H¹ map. By explicit
Godement descent. We use that Godement cochains are coordinatewise
pulled back along étale maps.
-/

open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Et
open Function (Injective)

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly

variable {X Y X' Y' : Scheme.{0}}
variable {G G' A B : Type} [AddCommGroup G] [AddCommGroup G']
  [AddCommGroup A] [AddCommGroup B]

public structure Deck (G : Type) [AddCommGroup G] (p : X ⟶ Y) where
  tr : G → (X ⟶ X)
  etale : Etale p
  surj : Function.Surjective (fun x : X.GeomPt => x.push p)
  over (g : G) : tr g ≫ p = p
  comp (g h) : tr g ≫ tr h = tr (g+h)
  torsor (x y : X.GeomPt) (e : x.push p = y.push p) :
    ∃! g, x.push (tr g) = y

namespace Deck
noncomputable section

variable {p : X ⟶ Y} {p' : X' ⟶ Y'} (D : Deck G p)

local instance (g : G) : Etale (D.tr g) := by
  have := D.etale
  have : Etale (D.tr g ≫ p) := by rwa [D.over]
  exact Etale.of_comp _ p

private abbrev P (A : Type) [AddCommGroup A] (X : Scheme.{0}) :
    Cx.ProductShape (cochain A X) X.GeomPt :=
  (coeff A X).rgShape

private lemma matchEt (A : Type) [AddCommGroup A] (p : X ⟶ Y) [Etale p] (x : X.GeomPt) :
    (P A Y).Match (P A X) (pull A p) (x.push p) x :=
  let h : (CxSh.Arrow.const (EtSite.map p) (.id (Cx.single 0 A))).IsPull :=
    fun _ _ => Function.bijective_id
  CxSh.Arrow.match_rg _ (h.dataMap_etale p rfl x)

private lemma pull2 (u : X' ⟶ X) (p : X ⟶ Y) (i) (a) :
    (pull A u).f i ((pull A p).f i a) = (pull A (u ≫ p)).f i a := by
  rw [pull_comp]
  rfl

lemma pull_invar (g : G) (i) (a) :
    (pull A (D.tr g)).f i ((pull A p).f i a) = (pull A p).f i a := by
  rw [pull2,D.over]

include D in
public lemma pull_inj (i : ℤ) : Injective ((pull A p).f i) := by
  have := D.etale
  exact Cx.ProductShape.injective (matchEt A p) D.surj i

public lemma descend {i} (a : (cochain A X).E i)
    (h : ∀ g, (pull A (D.tr g)).f i a = a) : ∃ b, (pull A p).f i b = a := by
  have := D.etale
  have aux (y : Y.GeomPt) : ∃ c, ∀ b, (P A Y).ev y i b = c →
      ∀ x : X.GeomPt, x.push p = y →
        (P A X).ev x i ((pull A p).f i b) = (P A X).ev x i a := by
    obtain ⟨z,rfl⟩ := D.surj y
    obtain ⟨c,hc⟩ := (matchEt A p z).lift ((P A X).ev z i a)
    refine ⟨c,fun b hb x e => ?_⟩
    obtain ⟨g,hg⟩ := (D.torsor z x e.symm).exists
    rw [← hg, ← (matchEt A (D.tr g) z).eq_iff, h, pull_invar]
    exact hc b hb
  choose c hc using aux
  obtain ⟨b,hb⟩ := (P A Y).exists_ev c
  exact ⟨b,(P A X).ext_ev fun x => hc _ b (hb _) x rfl⟩

private lemma split : ∃ k : X.GeomPt → G, ∀ x g, k (x.push (D.tr g)) = k x + g := by
  choose s hs using D.surj
  have ex (x : X.GeomPt) := D.torsor (s (x.push p)) x (hs _)
  choose k hk using fun x => (ex x).exists
  refine ⟨k,fun x g => (ex _).unique (hk _) ?_⟩
  rw [← OverPoint.push_comp,D.over,← D.comp,OverPoint.push_comp,hk]

private def Rel (χ : G →+ A) (c : cohom A Y 1) : Prop :=
  ∃ z : (cochain A Y).E 1, (cochain A Y).Cycle z ∧ (cochain A Y).cl z = c ∧
    ∃ w : (cochain A X).E 0,
      (cochain A X).d (zero_add _) w = (pull A p).f 1 z ∧
      ∀ g, (pull A (D.tr g)).f 0 w = w + aug X (χ g)

private lemma ex (χ : G →+ A) : ∃ c, D.Rel χ c := by
  obtain ⟨k,hk⟩ := D.split
  obtain ⟨w,hw⟩ := (P A X).exists_ev fun x => (P A X).ev x 0 (aug X (χ (k x)))
  have shift (g) : (pull A (D.tr g)).f 0 w = w + aug X (χ g) := by
    refine (P A X).ext_ev fun x => ?_
    rw [map_add, hw, ← map_add, ← map_add, ← map_add, ← hk,
      ← pull_aug (D.tr g), (matchEt A _ x).eq_iff]
    exact hw _
  obtain ⟨z,hz⟩ := D.descend ((cochain A X).d (zero_add _) w) (fun g => by
    rw [← Cx.Hom.comm, shift, map_add, add_eq_left]
    exact cycle_aug _)
  have h : (cochain A Y).Cycle z := by
    unfold Cx.Cycle
    apply D.pull_inj
    rw [← Cx.Hom.comm,hz,map_zero]
    exact Cx.cycle_d _ _
  exact ⟨_,z,h,rfl,w,hz.symm,shift⟩

private lemma sub {χ χ' : G →+ A} {c c'} (h : D.Rel χ c) (h' : D.Rel χ' c') :
    D.Rel (χ - χ') (c - c') := by
  obtain ⟨z,hz,rfl,w,hw,hg⟩ := h
  obtain ⟨z',hz',rfl,w',hw',hg'⟩ := h'
  refine ⟨_,hz.sub hz',Cx.cl_sub hz hz',w-w',by rw [map_sub,map_sub,hw,hw'],fun g => ?_⟩
  rw [map_sub,hg,hg',AddMonoidHom.sub_apply,map_sub,add_sub_add_comm]

private lemma rel_zero {c : cohom A Y 1} (h : D.Rel 0 c) : c = 0 := by
  obtain ⟨z,hz,rfl,w,hw,hg⟩ := h
  obtain ⟨w,rfl⟩ := D.descend w (by simpa using hg)
  rw [Cx.Hom.comm] at hw
  rw [← D.pull_inj _ hw,Cx.cl_d]

private lemma zero_rel [ConnectedSpace X] {χ : G →+ A} (h : D.Rel χ 0) : χ = 0 := by
  obtain ⟨z,hz,e,w,hw,hg⟩ := h
  obtain ⟨b,rfl⟩ := (Cx.cl_eq_zero hz).mp e
  let v := w - (pull A p).f 0 b
  have hv : (cochain A X).Cycle v := by
    change (cochain A X).d (zero_add _) v = 0
    rw [map_sub, hw, Cx.Hom.comm]
    exact sub_self _
  ext g
  obtain ⟨a,ha⟩ := (bijective_constClass ..).2 ((cochain A X).cl v)

  have e := pull_constClass (D.tr g) a
  have v_shift : (pull A (D.tr g)).f 0 v = v + aug X (χ g) := by
    rw [map_sub, hg, pull_invar, add_sub_right_comm]
  rw [ha,Cx.Hom.H_cl _ hv,v_shift,Cx.cl_add hv (cycle_aug _),cl_aug,add_eq_left] at e
  exact (bijective_constClass X A).1 (e.trans (map_zero _).symm)

private lemma uniq {χ : G →+ A} {c c'} (h : D.Rel χ c) (h' : D.Rel χ c') : c = c' :=
  sub_eq_zero.mp (D.rel_zero (by simpa using D.sub h h'))

/-- Class of a character of the deck group. -/
public def cl : (G →+ A) →+ cohom A Y 1 :=
  .ofMapSub (fun χ => (D.ex χ).choose) (fun _ _ =>
    D.uniq (D.ex _).choose_spec (D.sub (D.ex _).choose_spec (D.ex _).choose_spec))

private lemma rel_cl (χ : G →+ A) : D.Rel χ (D.cl χ) := (D.ex χ).choose_spec

public lemma cl_inj [ConnectedSpace X] : Injective (D.cl (A := A)) :=
  (injective_iff_map_eq_zero _).mpr fun _ h => D.zero_rel (h ▸ D.rel_cl _)

public lemma cl_post (f : A →+ B) (χ : G →+ A) :
    D.cl (f.comp χ) = (post Y f).H 1 (D.cl χ) := by
  have aux (U V : Scheme) (p : U ⟶ V) (i) (z) :
      (pull B p).f i ((post V f).f i z) = (post U f).f i ((pull A p).f i z) := by
    rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_f,← post_pull]; rfl
  refine D.uniq (D.rel_cl _) ?_
  obtain ⟨z,hz,e,w,hw,hg⟩ := D.rel_cl χ
  rw [← e,Cx.Hom.H_cl _ hz]
  exact ⟨_,hz.map _,rfl,(post X f).f 0 w,by rw [Cx.Hom.comm,hw,aux],
    fun g => by rw [aux,hg,map_add,post_aug]; rfl⟩

public lemma cl_pull (D' : Deck G' p') (f : G' →+ G) (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hp : p' ≫ v = u ≫ p) (hf : ∀ g, D'.tr g ≫ u = u ≫ D.tr (f g))
    (χ : G →+ A) :
    D'.cl (χ.comp f) = (pull A v).H 1 (D.cl χ) := by
  refine D'.uniq (D'.rel_cl _) ?_
  obtain ⟨z,hz,e,w,hw,hg⟩ := D.rel_cl χ
  rw [← e,Cx.Hom.H_cl _ hz]
  exact ⟨_,hz.map _,rfl,(pull A u).f 0 w,by rw [Cx.Hom.comm,hw,pull2,pull2,hp],
    fun g => by rw [pull2,hf,←pull2,hg,map_add,pull_aug]; rfl⟩

end
end Deck
end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly
