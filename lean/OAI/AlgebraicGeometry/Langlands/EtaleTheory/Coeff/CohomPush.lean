module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cech

/-! # Pushing coefficients, and Čech descent -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory NumberTheory.Langlands.AG.Space Function

variable {S : Site} {X X' Y Y' Z U V W : Spc}

variable (A B C : Coeff X) (f : X ⟶ Y)

def pushMap (u : U ⟶ Y) (v : V ⟶ U) : pb f (v ≫ u) ⟶ pb f u :=
  pb.lift (pb.fst ..) (pb.snd .. ≫ v) (pb.condition ..)

/-- On each space over Y, take the value on its base change. -/
@[instance_reducible]
def push : Coeff Y where
  val u := A.val (pb.fst f u)
  r u v := A.r _ (pushMap f u v)
  laws.r_id _ := A.r_id _
  laws.r_r u v w := A.r_r _ (pushMap f u v) (pushMap f _ w)

/-- Restriction to any space over the base change. -/
def pushRes (u : U ⟶ Y) (p : V ⟶ X) (q : V ⟶ U)
    (e : p ≫ f = q ≫ u) :
    ((A.push f).val u).Hom (A.val p) :=
  A.r _ (pb.lift p q e)

lemma pushRes_fst (u : U ⟶ Y) (i x) :
    (A.pushRes f u _ _ (pb.condition f u)).f i x = x :=
  A.r_id ..

lemma pushRes_bijective {u : U ⟶ Y} {p : V ⟶ X} {q : V ⟶ U}
    (h : IsPullback p q f u) (i) : Bijective ((A.pushRes f u p q h.w).f i) := by
  let : IsIso (pb.lift p q h.w) :=
    ⟨h.lift _ _ (pb.condition ..), by
      constructor
      · apply h.hom_ext <;> simp
      · apply pb.hom_ext <;> simp⟩
  exact A.res_bijective (pb.lift p q h.w) rfl i

lemma pushRes_res {u : U ⟶ Y} {v : V ⟶ Y} (a : V ⟶ U) (s : a ≫ u = v)
    (p : W ⟶ X) (q : W ⟶ V) (e : p ≫ f = q ≫ v) (i x) :
    (A.pushRes f v p q e).f i (((A.push f).res a s).f i x) =
      (A.pushRes f u p (q ≫ a) (by rw [Category.assoc, s, e])).f i x := by
  subst v
  exact A.r_r _ (pushMap f u a) (pb.lift p q e) i x

lemma res_pushRes (u : U ⟶ Y) (p : V ⟶ X) (q : V ⟶ U)
    (e : p ≫ f = q ≫ u) (a : W ⟶ V) {r : W ⟶ X} (s : a ≫ p = r) (i x) :
    (A.res a s).f i ((A.pushRes f u p q e).f i x) =
      (A.pushRes f u r (a ≫ q) (by rw [← s, Category.assoc, e, Category.assoc])).f i x := by
  subst r
  exact A.r_r _ (pb.lift p q e) a i x

/-- Restriction (fibre product with Y). -/
def pushX : A.Ob.Hom (A.push f).Ob :=
  A.ρ (pb.fst f (𝟙 Y))

lemma pushX_bijective (i) : Bijective ((A.pushX f).f i) := by
  have : IsIso (pb.fst f (𝟙 Y)) := (pb.isPullback ..).isIso_fst_of_isIso
  exact A.res_bijective (u := 𝟙 X) _ rfl i

lemma ρ_pushX (u : U ⟶ Y) (i x) :
    ((A.push f).ρ u).f i ((A.pushX f).f i x) =
      (A.ρ (pb.fst f u)).f i x :=
  A.r_ρ _ (pushMap f (𝟙 Y) u) i x

variable {A B C}

def Hom.push (h : A.Hom B) : (A.push f).Hom (B.push f) where
  app u := h.app (pb.fst f u)
  natural u v := h.natural _ (pushMap f u v)

def Pair.push (h : A.Pair B C) : (A.push f).Pair (B.push f) (C.push f) where
  app u := h.app (pb.fst f u)
  natural u v := h.natural _ (pushMap f u v)

lemma Hom.pushX (h : A.Hom B) (i x) :
    (B.pushX f).f i (h.atX.f i x) = (h.push f).atX.f i ((A.pushX f).f i x) :=
  h.natural _ (pb.fst f (𝟙 Y)) i x

lemma Pair.pushX (h : A.Pair B C) :
    h.atX.Comm (h.push f).atX (A.pushX f) (B.pushX f) (C.pushX f) :=
  h.natural _ (pb.fst f (𝟙 Y))

/-- Adjunction unit. -/
def intoPush (D : Coeff Y) (f : X ⟶ Y) : D.Hom ((D.pull f).push f) where
  app u := D.res _ (pb.condition f u).symm
  natural u v i x :=
    (D.res_res _ _ (pb.condition f u).symm (show pushMap f u v ≫ _ = _ from rfl) i x).trans
      (D.res_res v _ rfl (pb.condition f (v ≫ u)).symm i x).symm

/-- Adjunction counit. -/
def evalPush (A : Coeff X) (f : X ⟶ Y) : ((A.push f).pull f).Hom A where
  app u := A.pushRes f (u ≫ f) u (𝟙 _) rfl
  natural u v i x :=
    (A.res_pushRes f _ u (𝟙 _) rfl v rfl i x).trans
      (A.pushRes_res f v rfl _ (𝟙 _) rfl i x).symm

lemma intoPush_atX (D : Coeff Y) (f : X ⟶ Y) (i x) :
    (D.intoPush f).atX.f i x = ((D.pull f).pushX f).f i ((D.ρ f).f i x) := by
  change (D.res _ (pb.condition f (𝟙 Y)).symm).f i x = _
  rw [D.res_congr (show pb.snd _ _ = pb.fst _ _ ≫ f from (pb.condition ..).symm) (d := rfl)]
  exact (D.r_ρ f _ i x).symm

section Base

variable (A) (u : Y' ⟶ Y) (p : X' ⟶ X) (q : X' ⟶ Y') (e : p ≫ f = q ≫ u)

lemma baseSquare (e : p ≫ f = q ≫ u) (a : U ⟶ Y') :
    (pb.fst q a ≫ p) ≫ f = pb.snd q a ≫ a ≫ u := by
  rw [Category.assoc, e, ← Category.assoc, pb.condition, Category.assoc]

/-- Base-change map for a commutative square. -/
def pushBase (e : p ≫ f = q ≫ u) :
    ((A.push f).pull u).Hom ((A.pull p).push q) where
  app a := A.pushRes f _ _ _ (baseSquare f u p q e a)
  natural a b i x :=
    (A.res_pushRes f _ _ _ (baseSquare f u p q e a) (pushMap q a b) rfl i x).trans
      (A.pushRes_res f b rfl _ _ (baseSquare f u p q e (b ≫ a)) i x).symm

lemma pushBase_bijective (h : IsPullback p q f u) (a : U ⟶ Y') (i) :
    Bijective (((A.pushBase f u p q h.w).app a).f i) :=
  A.pushRes_bijective _ ((pb.isPullback q a).paste_horiz h) i

lemma pushBase_X (i x) :
    (A.pushBase f u p q e).atX.f i (((A.push f).ρ u).f i ((A.pushX f).f i x)) =
      ((A.pull p).pushX q).f i ((A.ρ p).f i x) := by
  rw [ρ_pushX]
  exact (A.r_ρ _ (pb.lift _ _ (baseSquare f u p q e (𝟙 _))) i x).trans
    (A.r_ρ p _ i x).symm

lemma res_pushBase (a : U ⟶ Y') (b : V ⟶ X') (c : V ⟶ U)
    (d : b ≫ q = c ≫ a) (i x) :
    ((A.pull p).pushRes q a b c d).f i (((A.pushBase f u p q e).app a).f i x) =
      (A.pushRes f (a ≫ u) (b ≫ p) c
        (by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc])).f i x :=
  A.res_pushRes f _ _ _ (baseSquare f u p q e a) (pb.lift b c d) rfl i x

variable {A}

lemma Hom.pushBase (h : A.Hom B) :
    (B.pushBase f u p q e).comp ((h.push f).pull u) =
      ((h.pull p).push q).comp (A.pushBase f u p q e) := by
  ext _ a i x
  exact h.natural _ (pb.lift _ _ (baseSquare f u p q e a)) i x

lemma Pair.pushBase (h : A.Pair B C) :
    ((h.push f).pull u).Comm ((h.pull p).push q)
      (A.pushBase f u p q e) (B.pushBase f u p q e) (C.pushBase f u p q e) :=
  fun _ a => h.natural _ (pb.lift _ _ (baseSquare f u p q e a))

end Base

variable (A)

lemma pushBase_id :
    A.pushBase f (𝟙 Y) (𝟙 X) f rfl = (A.push f).id := by
  ext _ u i x
  exact A.pushRes_fst f u i x

lemma pushBase_base {X'' Y'' : Spc}
    (u : Y' ⟶ Y) (p : X' ⟶ X) (f' : X' ⟶ Y') (e : p ≫ f = f' ≫ u)
    (v : Y'' ⟶ Y') (r : X'' ⟶ X') (f'' : X'' ⟶ Y'') (d : r ≫ f' = f'' ≫ v) :
    ((A.pull p).pushBase f' v r f'' d).comp ((A.pushBase f u p f' e).pull v) =
      A.pushBase f (v ≫ u) (r ≫ p) f''
        (by rw [Category.assoc, e, ← Category.assoc, d, Category.assoc]) := by
  ext _ a i x
  exact A.res_pushBase f u p f' e _ _ _ (baseSquare f' v r f'' d a) i x

section Comp

variable (g : Y ⟶ Z)

lemma compSquare (u : U ⟶ Z) :
    IsPullback (pb.fst f (pb.fst g u)) (pb.snd _ _ ≫ pb.snd _ _) (f ≫ g) u :=
  (pb.isPullback ..).paste_vert (pb.isPullback ..)

def pushComp : (A.push (f ≫ g)).Hom ((A.push f).push g) where
  app u := A.pushRes _ _ _ _ (compSquare f g u).w
  natural u v i x := by
    have h := A.res_pushRes _ _ _ _ (compSquare f g u).w
      (pushMap f _ (pushMap g u v)) rfl i x
    exact h.trans (A.pushRes_res _ v rfl _ _ (compSquare f g (v ≫ u)).w i x).symm

lemma pushComp_bijective (u : U ⟶ Z) (i) :
    Bijective (((A.pushComp f g).app u).f i) :=
  A.pushRes_bijective _ (compSquare f g u) i

lemma pushComp_X (i x) :
    (A.pushComp f g).atX.f i ((A.pushX (f ≫ g)).f i x) =
      ((A.push f).pushX g).f i ((A.pushX f).f i x) :=
  (A.r_ρ _ (pb.lift _ _ (compSquare f g (𝟙 _)).w) i x).trans
    (A.ρ_pushX f (pb.fst g (𝟙 _)) i x).symm

variable {A}

lemma Hom.pushComp (h : A.Hom B) :
    (B.pushComp f g).comp (h.push (f ≫ g)) =
      ((h.push f).push g).comp (A.pushComp f g) := by
  ext _ a i x
  exact h.natural _ (pb.lift _ _ (compSquare f g a).w) i x

end Comp

/-! ## Descent -/

variable (P : Family Y)

def pushCech : ((A.push f).cech P).Hom (A.cech (P.pull f)) where
  hom _ := Cx.Pi.map fun w => A.pushRes f _ _ _ (P.pull_isPullback f w).flip.w
  comm α i x := by
    funext w
    exact (A.res_pushRes f _ _ _ (P.pull_isPullback f _).flip.w
        ((P.pull f).face w α) rfl i (x _)).trans
      (A.pushRes_res f (P.face w α) rfl _ _ (P.pull_isPullback f w).flip.w i (x _)).symm

lemma desc_iff_cech {D : Coeff X} {Q : Family X} :
    D.Desc Q ↔ (D.cech Q).aug.QI :=
  let h := Cx.Hom.qi_of_bijective _ (D.pre_zero Q)
  ⟨fun a => h.of_comp' a, fun a => a.comp h⟩

lemma desc_iff_of_cech {D : Coeff X} {D' : Coeff X'} {Q : Family X} {Q' : Family X'}
    (k : (D.cech Q).Hom (D'.cech Q')) (h : ∀ n, (k.hom n).QI) :
    D.Desc Q ↔ D'.Desc Q' := by
  rw [desc_iff_cech, desc_iff_cech]
  have e : k.total.comp (D.cech Q).aug = (D'.cech Q').aug.comp (k.hom 0) := by
    ext; exact k.total_aug ..
  have t := k.total_qi fun _ => h _
  exact ⟨fun a => (h 0).of_comp' (e ▸ t.comp a), fun b => t.of_comp (e.symm ▸ b.comp (h 0))⟩

lemma Hom.desc_iff {D D' : Coeff X} (Q : Family X) (k : D.Hom D')
    (h : ∀ {V} (v : V ⟶ X), (k.app v).QI) :
    D.Desc Q ↔ D'.Desc Q :=
  desc_iff_of_cech (k.cech Q) (fun _ => Cx.Pi.qi _ (fun _ => h _))

lemma push_desc_iff : (A.push f).Desc P ↔ A.Desc (P.pull f) :=
  desc_iff_of_cech (A.pushCech f P) (fun _ => Cx.Pi.qi _ fun w =>
    Cx.Hom.qi_of_bijective _ (A.pushRes_bijective f (P.pull_isPullback f w).flip))

lemma pull_push_desc_iff {u : Y' ⟶ Y} {p : X' ⟶ X} {q : X' ⟶ Y'}
    (hp : IsPullback p q f u) (Q : Family Y') :
    ((A.push f).pull u).Desc Q ↔ (A.pull p).Desc (Q.pull q) := by
  rw [← push_desc_iff]
  refine (A.pushBase f u p q hp.w).desc_iff Q ?_
  intro V v
  exact Cx.Hom.qi_of_bijective _ (A.pushBase_bijective _ _ _ _ hp v)

variable {A} in
lemma Descent.push (h : A.Descent S) : (A.push f).Descent S :=
  fun _ u _ c => (A.pull_push_desc_iff f (pb.isPullback f u) _).mpr (h _ (c.pull _))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
