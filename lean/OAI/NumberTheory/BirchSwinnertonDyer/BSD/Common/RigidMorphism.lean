module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Morphism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PanelLink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Graph.GraphOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open GS.Var

variable {R S : Type} [CommRing R] [CommRing S]
variable {G H G' H' : GS R} {X : Sch R}
variable {P : Biext G H} {Q : Biext G' H'}
variable {u : G ⟶ G'} {v : H ⟶ H'} {w : H' ⟶ H}

namespace Biext

namespace Morphism

variable (F : P.Morphism Q u v)
variable {C : Ctx X} {a : G.Var X} {b : H.Var X}

def token (x : P.panel.Token C a b) : Q.panel.Token C (push u a) (push v b) where
  val s := F.app _ (x.val s)
  fst s := (F.fst_app _ _).trans (congrArg (u.app _) (x.fst s))
  snd s := (F.snd_app _ _).trans (congrArg (v.app _) (x.snd s))
  naturality _ _ := by rw [← x.naturality]; exact (F.naturality ..).symm

@[simp] lemma weight_token (x : P.panel.Token C a b) :
    (F.token x).weight = x.weight := by
  apply Panel.Token.weight_eq
  intro p s t
  exact (F.app_smul ..).symm.trans (congrArg _ (x.weight_smul s t))

include F

lemma pair_eq (a : G.Var X) (b : H.Var X) :
    pairCls a b P.line.cl = pairCls (push u a) (push v b) Q.line.cl :=
  let x := P.panel.taut a b
  x.recipe.cl_eq (F.token x).recipe (F.weight_token x).symm

lemma line_cl : P.line.cl = GS.prodPull u v Q.line.cl :=
  (pairCls_fst_snd _).symm.trans (F.pair_eq _ _)

variable (f : R →+* S)

lemma exists_preimage (y : (Q.obj f).E) (a b)
    (ha : (Q.obj f).fst y = u.app f a) (hb : (Q.obj f).snd y = v.app f b) :
    ∃ x, (P.obj f).fst x = a ∧ (P.obj f).snd x = b ∧ F.app f x = y := by
  have pushPt {A B : GS R} (z : A ⟶ B) (x : A.pt f) :
      push z (ofPt x) = ofPt (z.app f x) := by
    apply GS.Var.ext
    intro T _ g i
    exact z.naturality i.1 i.2 x
  have e : pairCls (ofPt a) (ofPt b) P.line.cl = 0 := by
    rw [F.pair_eq,pushPt,pushPt]
    exact (Q.panel.populated _ _).mp ⟨y,ha,hb⟩
  obtain ⟨x,k,l⟩ := (P.panel.populated _ _).mpr e
  change (P.obj f).E at x
  let r := (Q.obj f).ratio y (F.app f x)
  change (P.obj f).fst _ = _ at k
  change (P.obj f).snd _ = _ at l
  refine ⟨r • x, by simp [k], by simp [l], ?_⟩
  rw [F.app_smul]
  exact (Q.obj f).ratio_smul (by rw [F.fst_app,k,ha]) (by rw [F.snd_app,l,hb])

lemma surjective (hu : Function.Surjective (u.app f)) (hv : Function.Surjective (v.app f)) :
    Function.Surjective (F.app f) := fun y =>
  let ⟨_,_,_,e⟩ := F.exists_preimage f y _ _ (hu _).choose_spec.symm (hv _).choose_spec.symm
  ⟨_,e⟩

end Morphism

variable {M : Biext G' H}

def Morphism.adjoint (F : P.Morphism M u (𝟙 H)) : P.Adjoint M u (𝟙 H) where
  graph f := {
    rel x y := F.app f x = y
    fst := by rintro x y rfl; exact F.fst_app ..
    snd := by rintro x y rfl; exact (F.snd_app ..).symm
    forth := fun x b e =>
      ⟨_,⟨(F.snd_app ..).trans e,rfl⟩,fun _ h => h.2.symm⟩
    back := by
      intro y a e
      obtain ⟨x,h,k,rfl⟩ := F.exists_preimage f y a _ e rfl
      refine ⟨x,⟨h,rfl⟩,fun z hz => F.inj f (hz.1.trans h.symm) ?_ hz.2⟩
      exact (F.snd_app f z).symm.trans
        ((congrArg _ hz.2).trans (F.snd_app _ _))
    smul := by rintro r x y rfl; exact F.app_smul ..
    add_h := by
      rintro _ _ _ _ rfl rfl e
      rw [F.snd_app,F.snd_app] at e
      exact F.app_h f e
    add_v := by rintro _ _ _ _ rfl rfl e; exact F.app_v f e }
  naturality := by rintro _ _ _ _ _ _ _ _ x y rfl; exact F.naturality ..

namespace Adjoint

variable (F : P.Adjoint M u (𝟙 H)) (f : R →+* S)

def app (x : (P.obj f).E) := (F.graph f).push x ((P.obj f).snd x) rfl

lemma rel_app (x) : (F.graph f).rel x (F.app f x) := (F.graph f).rel_push ..

lemma app_eq {x y} (h : (F.graph f).rel x y) : F.app f x = y :=
  (F.graph f).push_eq h rfl ((F.graph f).snd h).symm

lemma snd_app (x) : (M.obj f).snd (F.app f x) = (P.obj f).snd x :=
  ((F.graph f).snd (F.rel_app ..)).symm

def morphism : P.Morphism M u (𝟙 H) where
  app := F.app
  fst_app _ _ := (F.graph _).fst (F.rel_app ..)
  snd_app := F.snd_app
  app_smul _ r _ := F.app_eq _ ((F.graph _).smul r (F.rel_app ..))
  app_h _ _ _ h := F.app_eq _
    ((F.graph _).add_h (F.rel_app ..) (F.rel_app ..) (by rw [snd_app,snd_app,h]))
  app_v _ _ _ h := F.app_eq _ ((F.graph _).add_v (F.rel_app ..) (F.rel_app ..) h)
  naturality i hi _ := F.app_eq _ (F.naturality i hi (F.rel_app ..))

end Adjoint

lemma morphism_id_iff : Nonempty (P.Morphism M u (𝟙 H)) ↔ P.IsAdjoint M u (𝟙 H) :=
  ⟨fun ⟨F⟩ => ⟨F.adjoint⟩,fun ⟨F⟩ => ⟨F.morphism⟩⟩

lemma morphism_id_left_iff {N : Biext G H'} :
    Nonempty (P.Morphism N (𝟙 G) v) ↔ N.IsAdjoint P (𝟙 G) v :=
  ⟨fun ⟨F⟩ => ⟨F.flip.adjoint.flip⟩, fun ⟨F⟩ => ⟨F.flip.morphism.flip⟩⟩

lemma Adjoint.rel_origin (F : P.Adjoint Q u w) :
    (F.graph _).rel P.origin.val Q.origin.val := by
  have h := (F.graph (.id R)).zero_h 0
  rw [map_zero] at h
  exact h

lemma Morphism.app_origin (F : P.Morphism Q u v) :
    F.app _ P.origin.val = Q.origin.val := by
  exact (F.app_h_zero ..).trans (congrArg _ (map_zero (v.app _)))

lemma Adjoint.ext {F D : P.Adjoint Q u w}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) (x y),
      (F.graph f).rel x y ↔ (D.graph f).rel x y) : F = D := by
  have he {S : Type} [CommRing S] (f : R →+* S) : F.graph f = D.graph f := by
    have : (F.graph f).rel = (D.graph f).rel := by funext; exact propext (h ..)
    revert this
    cases F.graph f
    cases D.graph f
    rintro rfl
    rfl
  cases F; cases D; congr; funext; apply he

end Biext

namespace RigidDomain

open Biext

variable (d : RigidDomain R)

lemma adjoint_le (hg : d.good G) (hh : d.good H') (F D : P.Adjoint Q u w)
    (f : R →+* S) {x y} (h : (F.graph f).rel x y) : (D.graph f).rel x y := by
  let a := fst G H'.space
  let b := snd G.space H'
  let C := P.panel.ctx a (push w b)
  let z := P.panel.taut a (push w b)
  let o : (G.prod H').pt (.id R) := 0
  let s : C (.of o) :=
    ⟨P.origin.val,P.origin.fst,P.origin.snd.trans (map_zero (w.app _)).symm⟩
  let p : (G.prod H').pt f := ((P.obj f).fst x,(Q.obj f).snd y)
  let t : C (.of p) := ⟨x,rfl,(F.graph f).snd h⟩
  have hs : (F.link.token z).val s = (D.link.token z).val s := by
    rw [F.link.token_eq z s _ F.rel_origin Q.origin.snd,
      D.link.token_eq z s _ D.rel_origin Q.origin.snd]
  have ht := (F.link.token z).coincide (D.link.token z) rfl rfl (by simp)
    (d.rigid (d.prod hg hh)) s hs t
  rw [F.link.token_eq z t y h rfl] at ht
  exact Eq.mpr (congrArg _ ht) (D.link.rel_token z t)

lemma adjoint_subsingleton (hg : d.good G) (hh : d.good H') :
    Subsingleton (P.Adjoint Q u w) :=
  ⟨fun _ _ => Adjoint.ext fun _ _ _ => ⟨d.adjoint_le hg hh _ _ _,d.adjoint_le hg hh _ _ _⟩⟩

lemma morphism_subsingleton (hg : d.good G) (hh : d.good H) :
    Subsingleton (P.Morphism Q u v) := by
  constructor
  intro F D
  refine Morphism.ext fun {S} _ f x => ?_
  let a := fst G H.space
  let b := snd G.space H
  let C := P.panel.ctx a b
  let z := P.panel.taut a b
  let o : (G.prod H).pt (.id R) := 0
  let s : C (.of o) := ⟨P.origin.val,P.origin.fst,P.origin.snd⟩
  let p : (G.prod H).pt f := ((P.obj f).fst x,(P.obj f).snd x)
  let t : C (.of p) := ⟨x,rfl,rfl⟩
  exact (F.token z).coincide (D.token z) rfl rfl (by simp)
    (d.rigid (d.prod hg hh)) s (F.app_origin.trans D.app_origin.symm) t

lemma diag (hg : d.good G) {P : Biext G G}
    (F : P.Morphism P.flip (𝟙 G) (𝟙 G)) (f : R →+* S) {x : (P.obj f).E}
    (h : (P.obj f).fst x = (P.obj f).snd x) : F.app f x = x := by
  let a := gen G
  let C := P.panel.ctx a a
  let z := P.panel.taut a a
  let s : C (.of (0 : G.pt (.id R))) := ⟨P.origin.val,P.origin.fst,P.origin.snd⟩
  let t : C (.of ((P.obj f).fst x)) := ⟨x,rfl,h.symm⟩
  exact (F.token z).coincide z.flip rfl rfl (by simp) (d.rigid hg) s
    (F.app_origin.trans (P.obj _).zero_eq.symm) t

lemma morphism_iff (hg : d.good G) (hh : d.good H) (hh' : d.good H') :
    Nonempty (P.Morphism Q u v) ↔ P.line.cl = GS.prodPull u v Q.line.cl := by
  refine ⟨fun ⟨F⟩ => F.line_cl, fun h => ?_⟩
  obtain ⟨M,k⟩ := (d.exists_biext_iff hg hh' _).mpr (Q.biPrimitive.prodPull u (𝟙 H'))
  obtain ⟨D⟩ : Nonempty (M.Morphism Q u (𝟙 H')) := by
    rw [morphism_id_iff,d.isAdjoint_iff hg hh',k]
    simp; rfl
  obtain ⟨F⟩ : Nonempty (P.Morphism M (𝟙 G) v) := by
    rw [morphism_id_left_iff,d.isAdjoint_iff hg hh,h,k]
    simp; rfl
  exact ⟨F.trans D⟩

lemma exists_pull (hg : d.good G) (hh : d.good H) (hh' : d.good H')
    (Q : Biext G' H') (u : G ⟶ G') (v : H ⟶ H') :
    ∃ P : Biext G H, Nonempty (P.Morphism Q u v) := by
  obtain ⟨P,h⟩ := (d.exists_biext_iff hg hh _).mpr (Q.biPrimitive.prodPull u v)
  exact ⟨P,(d.morphism_iff hg hh hh').mpr h⟩

end RigidDomain

namespace Biext

variable {K : Type} [Field K] {A B A' B' : GS K}
variable {P : Biext A B} {Q : Biext A' B'}
variable {u : A ⟶ A'} {v : B ⟶ B'} {w : B' ⟶ B}

variable [ha : A.IsAV]

instance [hb' : B'.IsAV] : Subsingleton (P.Adjoint Q u w) :=
  (RigidDomain.av K).adjoint_subsingleton ha hb'

lemma Morphism.diag {P : Biext A A} (F : P.Morphism P.flip (𝟙 A) (𝟙 A))
    (f : K →+* S) {x : (P.obj f).E}
    (h : (P.obj f).fst x = (P.obj f).snd x) : F.app f x = x :=
  (RigidDomain.av K).diag ha F f h

variable [hb : B.IsAV]

instance : Subsingleton (P.Morphism Q u v) :=
  (RigidDomain.av K).morphism_subsingleton ha hb

lemma Morphism.unique {u' : A ⟶ A'} {v' : B ⟶ B'}
    (F : P.Morphism Q u v) (D : P.Morphism Q u' v') (hu : u = u') (hv : v = v')
    (f : K →+* S) (x) : F.app f x = D.app f x := by
  subst u' v'
  rw [Subsingleton.elim F D]

variable [hb' : B'.IsAV]

lemma morphism_iff :
    Nonempty (P.Morphism Q u v) ↔ P.line.cl = GS.prodPull u v Q.line.cl :=
  (RigidDomain.av K).morphism_iff ha hb hb'

lemma exists_pull (Q : Biext A' B') (u : A ⟶ A') (v : B ⟶ B') :
    ∃ P, Nonempty (Morphism P Q u v) :=
  (RigidDomain.av K).exists_pull ha hb hb' Q u v

end Biext
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
