module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

/-! # Affine coefficients

Right Kan extension from affine schemes. Used to pass from functorial complexes
on rings (de Rham and infinitesimal complexes) to functorial coefficients on
all spaces over an affine base.
-/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory

variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

/-- Presheaf of complexes on affines over Spec R. -/
structure AffCoeff (R : Type) [CommRing R] where
  val {A : Type} [CommRing A] : (R →+* A) → Cx
  r {A B : Type} [CommRing A] [CommRing B] (x : R →+* A)
    (f : A →+* B) : (val x).Hom (val (f.comp x))
  r_id {A : Type} [CommRing A] (x : R →+* A) (i) (z : (val x).X i) :
    (r x (.id A)).f i z = z
  r_r {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (x : R →+* A) (f : A →+* B) (g : B →+* C) (i) (z) :
    (r _ g).f i ((r x f).f i z) = (r x (g.comp f)).f i z

namespace AffCoeff

open NumberTheory.Langlands

variable (D E F : AffCoeff R)

@[expose] def res {x : R →+* A} {y : R →+* B} (f : A →+* B)
    (e : f.comp x = y) : (D.val x).Hom (D.val y) :=
  e ▸ D.r x f

lemma res_res {x : R →+* A} {y : R →+* B} {z : R →+* C}
    (f : A →+* B) (g : B →+* C) (e : f.comp x = y) (d : g.comp y = z) (i) (a) :
    (D.res g d).f i ((D.res f e).f i a) =
      (D.res (g.comp f) (by rw [RingHom.comp_assoc, e, d])).f i a := by
  subst y; subst z; exact D.r_r ..


/-- Inverse to `sp`. -/
abbrev ring (x : spec A ⟶ spec R) : R →+* A :=
  (x.app (𝟙 _)).hom.toRingHom

lemma ring_sp (x : R →+* A) : ring (sp x) = x := rfl

lemma sp_ring (x : spec A ⟶ spec R) : sp (ring x) = x :=
  AG.Space.ext_spec rfl

lemma ring_comp (g : spec B ⟶ spec A) (x : spec A ⟶ spec R) :
    ring (g ≫ x) = (ring g).comp (ring x) := by
  rw [← sp_ring g, ← sp_ring x]
  rfl

variable {U V : Spc}

private def tuple (u : U ⟶ spec R) (i : ℕ) :
    AddSubgroup (∀ {A : Type} [CommRing A] (x : spec A ⟶ U),
      (D.val (ring (x ≫ u))).X i) where
  carrier := {s | ∀ {A B : Type} [CommRing A] [CommRing B] (x : spec A ⟶ U) (g : spec B ⟶ spec A),
    (D.res (ring g) (ring_comp g (x ≫ u)).symm).f i (s x) = s (g ≫ x)}
  zero_mem' _ _ := map_zero _
  add_mem' h k _ _ _ _ x g := (map_add ..).trans (congrArg₂ _ (h x g) (k x g))
  neg_mem' h _ _ _ _ x g := (map_neg ..).trans (congrArg _ (h x g))

private def tupleCx (u : U ⟶ spec R) : Cx where
  X i := Ab.of (D.tuple u i)
  d i := {
    toFun s := ⟨fun x => (D.val _).d i (s.val x), by
      intro _ _ _ _ x g
      exact (Cx.Hom.comm ..).symm.trans (congrArg _ (s.property x g))⟩
    map_zero' := by
      refine Subtype.ext ?_
      funext _ _ x
      exact map_zero ((D.val _).d i)
    map_add' s t := by
      refine Subtype.ext ?_
      funext _ _ x
      exact map_add ((D.val _).d i) (s.val x) (t.val x)
  }
  d_d i s := by
    refine Subtype.ext ?_
    funext _ _ x
    exact (D.val _).d_d i _

private def literal : Coeff (spec R) :=
  ⟨fun u => D.tupleCx u, fun _ f => {
    f _ := {
      toFun s := ⟨fun x => s.val (x ≫ f), fun x g => s.property (x ≫ f) g⟩
      map_zero' := rfl
      map_add' _ _ := rfl
    }
    comm _ _ := rfl
  }, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

private structure Extension where
  coeff : Coeff (spec R)
  atPt {U : Spc} {A : Type} [CommRing A] (u : U ⟶ spec R) (x : spec A ⟶ U) :
    (coeff.val u).Hom (D.val (ring (x ≫ u)))
  build {U : Spc} (u : U ⟶ spec R) (i : ℕ)
    (s : ∀ {A} [CommRing A] (x : spec A ⟶ U), (D.val (ring (x ≫ u))).X i)
    (hs : ∀ {A B} [CommRing A] [CommRing B] (x : spec A ⟶ U) (g : spec B ⟶ spec A),
      (D.res (ring g) (ring_comp g (x ≫ u)).symm).f i (s x) = s (g ≫ x)) :
    (coeff.val u).X i
  inj {A : Type} [CommRing A] (x : R →+* A) : (D.val x).Hom (coeff.val (sp x))

private def literalAt (u : U ⟶ spec R) (x : spec A ⟶ U) :
    (D.literal.val u).Hom (D.val (ring (x ≫ u))) where
  f _ := { toFun := fun s => s.val x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  comm _ _ := rfl

private lemma literal_ext (u : U ⟶ spec R) (i) {s t : (D.literal.val u).X i}
    (h : ∀ {A} [CommRing A] (x : spec A ⟶ U),
      (D.literalAt u x).f i s = (D.literalAt u x).f i t) : s = t :=
  Subtype.ext (by funext _ _ x; exact h x)

private def literalInj (x : R →+* A) : (D.val x).Hom (D.literal.val (sp x)) where
  f i := {
    toFun s := ⟨fun g => (D.res (ring g) (ring_comp g (sp x)).symm).f i s, by
      intro B C _ _ g h
      change (D.res (ring h) _).f i ((D.res _ _).f i s) =
        (D.res (ring (h ≫ g)) _).f i s
      erw [D.res_res]
      congr 3
      exact (ring_comp ..).symm⟩
    map_zero' := D.literal_ext _ _ (fun g =>
      map_zero ((D.res (ring g) (ring_comp g (sp x)).symm).f i))
    map_add' a b := D.literal_ext _ _ (fun g =>
      map_add ((D.res (ring g) (ring_comp g (sp x)).symm).f i) a b)
  }
  comm i a := D.literal_ext _ _ (fun g =>
    (D.res (ring g) (ring_comp g (sp x)).symm).comm i a)

private def data : Extension D where
  coeff := D.literal
  atPt := D.literalAt
  build _ _ s hs := ⟨s,hs⟩
  inj := D.literalInj

-- Keep tuple construction sealed even when checking downstream
-- declarations with full bodies visible, avoiding potentially very
-- costly definitional comparisons (e.g., in cast reduction).
private opaque package : {x : Extension D // x = D.data} :=
  ⟨_, rfl⟩

/-- Right Kan extension. -/
def extend : Coeff (spec R) :=
  D.package.val.coeff

def atPt (u : U ⟶ spec R) (x : spec A ⟶ U) :
    (D.extend.val u).Hom (D.val (ring (x ≫ u))) :=
  D.package.val.atPt u x

lemma ext_pt (u : U ⟶ spec R) (i) {s t : (D.extend.val u).X i}
    (h : ∀ {A} [CommRing A] (x : spec A ⟶ U),
      (D.atPt u x).f i s = (D.atPt u x).f i t) : s = t := by
  revert s t
  unfold atPt extend
  rewrite [D.package.property]
  intro s t h
  exact D.literal_ext u i h

lemma at_r (u : U ⟶ spec R) (f : V ⟶ U) (x : spec A ⟶ V) :
    (D.atPt (f ≫ u) x).comp (D.extend.r u f) = D.atPt u (x ≫ f) := by
  unfold atPt extend
  rewrite [D.package.property]
  rfl

lemma res_at (u : U ⟶ spec R) (x : spec A ⟶ U) (g : spec B ⟶ spec A) (i) (s) :
    (D.res (ring g) (ring_comp g (x ≫ u)).symm).f i ((D.atPt u x).f i s) =
      (D.atPt u (g ≫ x)).f i s := by
  revert s
  unfold atPt extend
  rewrite [D.package.property]
  intro s
  exact s.property x g

def build (u : U ⟶ spec R) (i)
    (s : ∀ {A} [CommRing A] (x : spec A ⟶ U), (D.val (ring (x ≫ u))).X i)
    (hs : ∀ {A B} [CommRing A] [CommRing B] (x : spec A ⟶ U) (g : spec B ⟶ spec A),
      (D.res (ring g) (ring_comp g (x ≫ u)).symm).f i (s x) = s (g ≫ x)) :
    (D.extend.val u).X i :=
  D.package.val.build u i s hs

lemma at_build (u : U ⟶ spec R) (i) (s) (hs) (x : spec A ⟶ U) :
    (D.atPt u x).f i (D.build u i s hs) = s x := by
  unfold atPt build extend
  rewrite [D.package.property]
  rfl

/-- Evaluation on an affine. -/
@[expose] def ev (x : R →+* A) : (D.extend.val (sp x)).Hom (D.val x) :=
  D.atPt _ (𝟙 _)

/-- Inverse of evaluation. -/
def inj (x : R →+* A) : (D.val x).Hom (D.extend.val (sp x)) :=
  D.package.val.inj x

lemma ev_inj (x : R →+* A) (i) (a) : (D.ev x).f i ((D.inj x).f i a) = a := by
  unfold ev atPt inj extend
  rewrite [D.package.property]
  exact D.r_id x i a

lemma inj_ev (x : R →+* A) (i) (a) : (D.inj x).f i ((D.ev x).f i a) = a := by
  revert a
  unfold ev atPt inj extend
  rewrite [D.package.property]
  intro a
  exact D.literal_ext _ _ fun g => a.property (𝟙 _) g

lemma ev_r (x : R →+* A) (f : A →+* B) (i) (a) :
    (D.r x f).f i ((D.ev x).f i a) =
    (D.ev (f.comp x)).f i ((D.extend.r (sp x) (sp f)).f i a) := by
  revert a
  unfold ev atPt extend
  rewrite [D.package.property]
  intro a
  exact a.property (𝟙 _) (sp f)

lemma ev_bijective (D : AffCoeff R) (x : R →+* A) (i) :
    Function.Bijective ((D.ev x).f i) :=
  ⟨Function.LeftInverse.injective (D.inj_ev x i), fun a => ⟨_, D.ev_inj x i a⟩⟩

lemma ev_qi (D : AffCoeff R) (x : R →+* A) : (D.ev x).QI :=
  (D.ev x).qi_of_bijective (D.ev_bijective x)

end AffCoeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
