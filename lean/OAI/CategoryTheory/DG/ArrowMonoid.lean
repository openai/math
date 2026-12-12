import Mathlib.Algebra.PresentedMonoid.Basic
import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.DG.MarkedDG

/-!
The presented monoid records composition of graded cohomology arrows. Its units specify the
components of comparisons between marked arrows.
-/

/-! `ArrowMonoid A` for DG A is the universal monoid of its H-category. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG
open scoped Morita

variable {I : Type} {A : Morita.IndexedCategory I}

structure ArrowMonoid.Letter (A : Morita.IndexedCategory I) where
  source : I
  target : I
  arrow : A.cohomHom source target

inductive ArrowMonoid.Rel (A : Morita.IndexedCategory I) :
    FreeMonoid (ArrowMonoid.Letter A) → FreeMonoid (ArrowMonoid.Letter A) → Prop
  | one (i) : Rel A (FreeMonoid.of ⟨i,i,A.one i⟩) 1
  | seq (i j k) (x : A.cohomHom i j) (y : A.cohomHom j k) : Rel A
      (FreeMonoid.of ⟨i, k, y ⋄ x⟩) (FreeMonoid.of ⟨i, j, x⟩ * FreeMonoid.of ⟨j, k, y⟩)

def ArrowMonoid (A : Morita.IndexedCategory I) : Type := PresentedMonoid (ArrowMonoid.Rel A)

namespace ArrowMonoid

instance : Monoid (ArrowMonoid A) :=
  inferInstanceAs (Monoid (PresentedMonoid (ArrowMonoid.Rel A)))

variable {i j k : I}

def tag (x : A.cohomHom i j) : ArrowMonoid A :=
  PresentedMonoid.of _ ⟨i, j, x⟩

lemma tag_one (i : I) : tag (A.one i) = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.one i)

lemma tag_mul (y : A.cohomHom j k) (x : A.cohomHom i j) :
    tag (y ⋄ x) = tag x * tag y :=
  PresentedMonoid.mk_eq_mk_of_rel (.seq _ _ _ x y)

section
variable {M : Type*} [Monoid M]

variable (f : ∀ i j, A.cohomHom i j → M) (hf : ∀ i, f i i (A.one i) = 1)
  (hg : ∀ i j k (x : A.cohomHom i j) (y : A.cohomHom j k), f i k (y ⋄ x) = f i j x * f j k y)

def lift : ArrowMonoid A →* M :=
  PresentedMonoid.lift (fun l => f _ _ l.arrow) (by
    rintro _ _ (⟨i⟩ | ⟨i,j,k,x,y⟩)
    · simpa using hf i
    · simpa using hg _ _ _ x y)

lemma lift_tag (x : A.cohomHom i j) :
    lift f hf hg (tag x) = f _ _ x := rfl

lemma hom_ext (a b : ArrowMonoid A →* M)
    (h : ∀ i j (x : A.cohomHom i j), a (tag x) = b (tag x)) : a = b :=
  PresentedMonoid.ext _ (fun _ => h _ _ _)

end

section

private def shift (X : Type) : (ℕ → X) ≃ X × (ℕ → X) where
  toFun f := (f 0, fun n => f (n+1))
  invFun x
    | 0 => x.1
    | n+1 => x.2 n
  left_inv _ := by funext n; cases n <;> rfl
  right_inv _ := rfl

private abbrev HomSequences (A : Morita.IndexedCategory I) (k : I) := ∀ i, ℕ → A.cohomHom i k

private def split (A : Morita.IndexedCategory I) (k i : I) :
    HomSequences A k ≃ A.cohomHom i k × HomSequences A k := by
  classical
  let e := Equiv.piSplitAt i (fun j => ℕ → A.cohomHom j k)
  exact (e.trans ((shift _).prodCongr (Equiv.refl _))).trans
    ((Equiv.prodAssoc ..).trans ((Equiv.refl _).prodCongr e.symm))

private def precompose (k : I) (x : A.cohomHom i j) : Function.End (HomSequences A k) :=
  fun s => (split A k i).symm ((split A k j s).1 ⋄ x, (split A k j s).2)

private def action (A : Morita.IndexedCategory I) (k : I) :
    ArrowMonoid A →* Function.End (HomSequences A k) :=
  lift (fun _ _ => precompose k)
    (by
      intro i
      funext s
      change (split A k i).symm ((split A k i s).1 ⋄ _, _) = s
      rw [Morita.cohomComp_id, Prod.mk.eta, Equiv.symm_apply_apply])
    (by
      intro i j l x y
      funext s
      change precompose _ (y ⋄ x) s = precompose _ x (precompose _ y s)
      unfold precompose
      rw [Equiv.apply_symm_apply, Morita.cohomComp_assoc])

end

lemma tag_inj : Injective (@tag I A i j) := by
  intro x y e
  let s : HomSequences A j := fun _ _ => 0
  have e' := congrArg (fun m => action A j m ((split A j j).symm (A.one j, s))) e
  simp only [action, lift_tag, precompose, Equiv.apply_symm_apply,
    Morita.id_cohomComp, EmbeddingLike.apply_eq_iff_eq] at e'
  exact (Prod.mk.inj e').1

/-- Reads as a cohomology arrow. -/
def Represents (i j : I) (m : ArrowMonoid A) : Prop := ∃ x : A.cohomHom i j, tag x = m

private def endpointWeight (A : Morita.IndexedCategory I) (g : I → Multiplicative ℤ) :
    ArrowMonoid A →* Multiplicative ℤ :=
  lift (fun i j _ => (g i)⁻¹ * g j)
    (fun _ => inv_mul_cancel _)
    (fun _ _ _ _ _ => by simp)

lemma endpoints (x : A.cohomHom i j) : tag x = 1 → i = j := by
  classical
  intro e
  by_contra h
  let g : I → Multiplicative ℤ := fun k => if i = k then Multiplicative.ofAdd 1 else 1
  have w := congrArg (endpointWeight A g) e
  simp [endpointWeight, lift_tag, g, h] at w

lemma represents_tag (x : A.cohomHom i j) : Represents i j (tag x) := ⟨x, rfl⟩

variable {m n : ArrowMonoid A}

lemma represents_one : Represents i j (1 : ArrowMonoid A) ↔ i = j :=
  ⟨by rintro ⟨x, e⟩; exact endpoints _ e, by rintro rfl; exact ⟨_, tag_one _⟩⟩

lemma Represents.mul (h : Represents i j m) (h' : Represents j k n) : Represents i k (m * n) := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨_, tag_mul y x⟩

def Represents.hom (h : Represents i j m) : A.cohomHom i j := h.choose

lemma Represents.tag_hom (h : Represents i j m) : tag h.hom = m := h.choose_spec

end ArrowMonoid

/-- Group of units in `ArrowMonoid`. -/
abbrev ArrowUnit (A : Morita.IndexedCategory I) := (ArrowMonoid A)ˣ

namespace ArrowUnit
open ArrowMonoid

variable {i j k : I}

def ofIso (p : Morita.CohomologyIso A i j) : ArrowUnit A where
  val := tag p.val
  inv := tag p.inv
  val_inv := by rw [← tag_mul, p.inverse_laws.2, tag_one]
  inv_val := by rw [← tag_mul, p.inverse_laws.1, tag_one]

lemma val_ofIso (p : Morita.CohomologyIso A i j) : (ofIso p : ArrowMonoid A) = tag p.val := rfl

lemma ofIso_refl (i : I) : ofIso (.refl A i) = 1 := Units.ext (tag_one _)

lemma ofIso_symm (p : Morita.CohomologyIso A i j) : ofIso p.symm = (ofIso p)⁻¹ := rfl

lemma ofIso_trans (p : Morita.CohomologyIso A i j) (q : Morita.CohomologyIso A j k) :
    ofIso (p.trans q) = ofIso p * ofIso q :=
  Units.ext (tag_mul q.val p.val)

lemma ofIso_inj : Injective (@ofIso I A i j) :=
  fun _ _ h => Morita.CohomologyIso.unique (tag_inj (congrArg Units.val h))

def RepresentsIso (i j : I) (t : ArrowUnit A) := ∃ p : Morita.CohomologyIso A i j, ofIso p = t

lemma representsIso_ofIso (p : Morita.CohomologyIso A i j) : RepresentsIso i j (ofIso p) := ⟨p, rfl⟩

variable {t u : ArrowUnit A}

lemma RepresentsIso.represents (h : RepresentsIso i j t) : Represents i j (t : ArrowMonoid A) := by
  obtain ⟨p, rfl⟩ := h
  exact represents_tag p.val

lemma representsIso_one : RepresentsIso i j (1 : ArrowUnit A) ↔ i = j :=
  ⟨fun h => represents_one.mp h.represents, by rintro rfl; exact ⟨_, ofIso_refl _⟩⟩

lemma RepresentsIso.inv (h : RepresentsIso i j t) : RepresentsIso j i t⁻¹ := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨_, ofIso_symm p⟩

lemma RepresentsIso.mul (h : RepresentsIso i j t) (h' : RepresentsIso j k u) :
    RepresentsIso i k (t * u) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact ⟨_, ofIso_trans p q⟩

def RepresentsIso.iso (h : RepresentsIso i j t) : Morita.CohomologyIso A i j := h.choose

lemma RepresentsIso.arrowUnit_iso (h : RepresentsIso i j t) : ofIso h.iso = t := h.choose_spec

lemma RepresentsIso.target (h : RepresentsIso i j t) (h' : RepresentsIso i k t) : j = k := by
  have a := h.inv.mul h'
  rwa [inv_mul_cancel, representsIso_one] at a

end ArrowUnit

namespace MarkedDG
open ArrowMonoid ArrowUnit
variable {X Y Z : MarkedDG}

namespace Hom

def monoidMap (a : X ⟶ Y) : ArrowMonoid X.dg →* ArrowMonoid Y.dg :=
  ArrowMonoid.lift (fun _ _ x => tag (a.map x))
    (fun _ => by rw [map_one, tag_one])
    (fun _ _ _ _ _ => by rw [map_mul, tag_mul])

lemma monoidMap_tag (a : X ⟶ Y) {i j : X.Obj} (x : X.dg.cohomHom i j) :
    a.monoidMap (tag x) = tag (a.map x) := rfl

lemma read (a : X ⟶ Y) {i j : X.Obj} {m : ArrowMonoid X.dg} (h : Represents i j m) :
    Represents (a.obj i) (a.obj j) (a.monoidMap m) := by
  obtain ⟨x, rfl⟩ := h
  exact represents_tag (a.map x)

def arrowUnit (a : X ⟶ Y) : ArrowUnit X.dg →* ArrowUnit Y.dg :=
  Units.map a.monoidMap

lemma val_arrowUnit (a : X ⟶ Y) (t : ArrowUnit X.dg) :
    (a.arrowUnit t : ArrowMonoid Y.dg) = a.monoidMap ↑t := rfl

lemma representsIso (a : X ⟶ Y) {i j : X.Obj} {t : ArrowUnit X.dg} (h : RepresentsIso i j t) :
    RepresentsIso (a.obj i) (a.obj j) (a.arrowUnit t) := by
  induction a using induction with | named _ F =>
  obtain ⟨p, rfl⟩ := h
  exact ⟨p.map F, Units.ext rfl⟩

end Hom

lemma id_monoidMap_hom (X : MarkedDG) :
    (𝟙 X : X ⟶ X).monoidMap = MonoidHom.id _ :=
  ArrowMonoid.hom_ext _ _ (by intros; rw [Hom.monoidMap_tag]; exact congrArg tag (id_map _))

lemma comp_monoidMap_hom (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b).monoidMap = b.monoidMap.comp a.monoidMap :=
  ArrowMonoid.hom_ext _ _ (by
    intro i j x
    rw [Hom.monoidMap_tag, MonoidHom.comp_apply, Hom.monoidMap_tag, Hom.monoidMap_tag]
    exact congrArg tag (comp_map a b x))

@[simp] lemma id_monoidMap (x : ArrowMonoid X.dg) :
    (𝟙 X : X ⟶ X).monoidMap x = x := by rw [id_monoidMap_hom]; rfl

@[simp] lemma comp_monoidMap (a : X ⟶ Y) (b : Y ⟶ Z) (x : ArrowMonoid X.dg) :
    (a ≫ b).monoidMap x = b.monoidMap (a.monoidMap x) := by rw [comp_monoidMap_hom]; rfl

@[simp] lemma id_arrowUnit (t : ArrowUnit X.dg) :
    (𝟙 X : X ⟶ X).arrowUnit t = t := Units.ext (id_monoidMap _)

@[simp] lemma comp_arrowUnit (a : X ⟶ Y) (b : Y ⟶ Z) (t : ArrowUnit X.dg) :
    (a ≫ b).arrowUnit t = b.arrowUnit (a.arrowUnit t) := Units.ext (comp_monoidMap a b _)

variable {i j : X.Obj}

lemma QuasiFullyFaithful.monoidMap_inj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {m n : ArrowMonoid X.dg}
    (hm : Represents i j m) (hn : Represents i j n) (h : a.monoidMap m = a.monoidMap n) : m =
      n := by
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨y, rfl⟩ := hn
  rw [Hom.monoidMap_tag, Hom.monoidMap_tag] at h
  rw [(fa _ _).injective (tag_inj h)]

lemma QuasiFullyFaithful.arrowUnit_inj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {m n : ArrowUnit X.dg}
    (hm : RepresentsIso i j m) (hn : RepresentsIso i j n) (h : a.arrowUnit m = a.arrowUnit n) : m =
      n :=
  Units.ext (fa.monoidMap_inj hm.represents hn.represents (congrArg Units.val h))

lemma QuasiFullyFaithful.monoidMap_surj {a : X ⟶ Y} (fa : QuasiFullyFaithful a)
    {n : ArrowMonoid Y.dg}
    (hn : Represents (a.obj i) (a.obj j) n) :
    ∃ m, Represents i j m ∧ a.monoidMap m = n := by
  obtain ⟨y, rfl⟩ := hn
  obtain ⟨x, rfl⟩ := (fa _ _).surjective y
  exact ⟨_, represents_tag x, rfl⟩

lemma QuasiFullyFaithful.arrowUnit_surj {a : X ⟶ Y} (fa : QuasiFullyFaithful a) {n : ArrowUnit Y.dg}
    (hn : RepresentsIso (a.obj i) (a.obj j) n) :
    ∃ m, RepresentsIso i j m ∧ a.arrowUnit m = n := by
  induction a using induction with | named _ F =>
  obtain ⟨q, rfl⟩ := hn
  have f' : F.FullyFaithful := fa
  refine ⟨_, representsIso_ofIso (q.lift f'), Units.ext ?_⟩
  rw [Hom.val_arrowUnit, val_ofIso, val_ofIso, Hom.monoidMap_tag]
  exact congrArg tag (F.mapCohomology.apply_inv (f' i j) q.val)

end MarkedDG

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

variable {I J K L : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J}
  {C : Morita.IndexedCategory K}
  {f g v : I → J} {F : Morita.QuasiFunctor A B f} {G : Morita.QuasiFunctor A B g}
  {t u : I → ArrowUnit B}

def ComparesArrows (F : Morita.QuasiFunctor A B f) (G : Morita.QuasiFunctor A B g)
    (t : I → ArrowUnit B) :
    Prop :=
  ∃ p : ∀ i, Morita.CohomologyIso B (f i) (g i),
    (∀ i, ofIso (p i) = t i) ∧ Nonempty (F.Comparison G fun i => (p i).val)

lemma ComparesArrows.representsIso (e : ComparesArrows F G t) (i : I) :
    RepresentsIso (f i) (g i) (t i) :=
  let ⟨p, h, _⟩ := e
  ⟨p i, h i⟩

lemma ComparesArrows.trans {H : Morita.QuasiFunctor A B v} (e : ComparesArrows F G t)
    (d : ComparesArrows G H u) :
    ComparesArrows F H (t * u) := by
  obtain ⟨p, h, ⟨k⟩⟩ := e
  obtain ⟨q, j, ⟨l⟩⟩ := d
  refine ⟨fun i => (p i).trans (q i), ?_, ⟨⟨k.eqv.trans l.eqv, ?_⟩⟩⟩
  · intro i; rw [ofIso_trans, h, j]; rfl
  · intro i; rw [Morita.Zigzag.trans_cohomMap, k.app, Morita.Zigzag.rightAction, l.app, Morita.CohomologyIso.trans_val, Morita.rightAction_assoc]

lemma ComparesArrows.symm (e : ComparesArrows F G t) : ComparesArrows G F t⁻¹ := by
  obtain ⟨p, h, ⟨k⟩⟩ := e
  refine ⟨fun i => (p i).symm, ?_, ⟨⟨k.eqv.symm, ?_⟩⟩⟩
  · intro i; rw [ofIso_symm, h]; rfl
  · intro i
    apply (k.eqv.bijective _ _).injective
    rw [Morita.Zigzag.apply_symm, Morita.Zigzag.rightAction, k.app, Morita.rightAction_assoc,
        Morita.CohomologyIso.symm_val, Morita.CohomologyIso.val_inv, Morita.rightAction_one]

lemma comparesArrows_one : ComparesArrows F G 1 ↔ F.markedMap = G.markedMap := by
  constructor
  · intro e
    have fg : f = g := funext fun i => representsIso_one.mp (e.representsIso i)
    subst g
    obtain ⟨p, h, ⟨k⟩⟩ := e
    refine marked_eq.mpr ⟨⟨k.eqv, ?_⟩⟩
    intro i
    have s : p i = .refl B _ := ofIso_inj ((h i).trans (ofIso_refl _).symm)
    rw [k.app, s, Morita.CohomologyIso.refl_val, Morita.rightAction_one]
  · intro e
    have fg : f = g := congrArg (fun a => a.obj) e
    subst g
    obtain ⟨p⟩ := marked_eq.mp e
    refine ⟨fun i => .refl B _, fun _ => ofIso_refl _, ⟨⟨p.eqv, ?_⟩⟩⟩
    intro i
    rw [p.mark, Morita.CohomologyIso.refl_val, Morita.rightAction_one]

lemma ComparesArrows.pre {r : K → I} (e : ComparesArrows F G t) (P : Morita.QuasiFunctor C A r) :
    ComparesArrows (P.compose F) (P.compose G) (fun i => t (r i)) := by
  obtain ⟨p, h, ⟨k⟩⟩ := e
  refine ⟨fun i => p (r i), fun i => h (r i), ⟨⟨k.eqv.prepend P.bimodule, ?_⟩⟩⟩
  intro i
  dsimp only [Morita.QuasiFunctor.compose]
  rw [Morita.Zigzag.prepend_barPairing, k.app, Morita.barPairing_rightAction]

lemma ComparesArrows.post {r : J → K} (e : ComparesArrows F G t) (P : Morita.QuasiFunctor B C r) :
    ComparesArrows (F.compose P) (G.compose P) (fun i => P.markedMap.arrowUnit (t i)) := by
  obtain ⟨p, h, ⟨k⟩⟩ := e
  refine ⟨fun i => (p i).map P, ?_, ⟨⟨k.eqv.append P.bimodule, ?_⟩⟩⟩
  · intro i
    beta_reduce
    rw [← h]
    exact Units.ext rfl
  · intro i
    dsimp only [Morita.QuasiFunctor.compose]
    rw [Morita.Zigzag.append_barPairing, k.app, Morita.barPairing_balance,
        Morita.barPairing_rightAction]
    rw [← P.lift_mark]
    rfl

variable {X Y Z : MarkedDG}

def Comparison (a b : X ⟶ Y) (t : X.Obj → ArrowUnit Y.dg) : Prop :=
  ComparesArrows a.rep b.rep t

lemma comparison_marked : Comparison F.markedMap G.markedMap t ↔ ComparesArrows F G t := by
  have fwd : ComparesArrows F.markedMap.rep F 1 := comparesArrows_one.mpr (rep_marked _)
  have fw : ComparesArrows G.markedMap.rep G 1 := comparesArrows_one.mpr (rep_marked _)
  constructor
  · intro e
    simpa using (fwd.symm.trans e).trans fw
  · intro e
    unfold Comparison
    simpa using (fwd.trans e).trans fw.symm

variable {a b c : X ⟶ Y} {p q : X.Obj → ArrowUnit Y.dg}

lemma comparison_one : Comparison a b 1 ↔ a = b := by
  rw [Comparison, comparesArrows_one, rep_marked, rep_marked]

namespace Comparison

lemma refl (a : X ⟶ Y) : Comparison a a 1 := comparison_one.mpr rfl

lemma representsIso (e : Comparison a b p) (i : X.Obj) : RepresentsIso (a.obj i) (b.obj i) (p i) :=
  ComparesArrows.representsIso e i

lemma symm (e : Comparison a b p) : Comparison b a p⁻¹ := ComparesArrows.symm e

lemma trans (e : Comparison a b p) (d : Comparison b c q) : Comparison a c (p * q) :=
  ComparesArrows.trans e d

lemma eq (e : Comparison a b p) (d : Comparison a c p) : b = c :=
  comparison_one.mp (by simpa using e.symm.trans d)

lemma congr (e : Comparison a b p) (h : ∀ i, p i = q i) : Comparison a b q :=
  funext h ▸ e

lemma pre (e : Comparison a b p) (d : Z ⟶ X) :
    Comparison (d ≫ a) (d ≫ b) (fun i => p (d.obj i)) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  induction d using induction with | named _ P =>
  exact comparison_marked.mpr ((comparison_marked.mp e).pre P)

lemma post (e : Comparison a b p) (d : Y ⟶ Z) :
    Comparison (a ≫ d) (b ≫ d) (fun i => d.arrowUnit (p i)) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  induction d using induction with | named _ P =>
  exact comparison_marked.mpr ((comparison_marked.mp e).post P)

lemma natural (e : Comparison a b p) {i j : X.Obj} {m : ArrowMonoid X.dg} (h : Represents i j m) :
    (p i : ArrowMonoid Y.dg) * b.monoidMap m = a.monoidMap m * (p j : ArrowMonoid Y.dg) := by
  induction a using induction with | named _ F =>
  induction b using induction with | named _ G =>
  obtain ⟨r, hr, ⟨k⟩⟩ := comparison_marked.mp e
  obtain ⟨x, rfl⟩ := h
  rw [← hr, ← hr, val_ofIso, val_ofIso, Hom.monoidMap_tag, Hom.monoidMap_tag,
    ← tag_mul, ← tag_mul]
  exact congrArg tag (k.nat x)

lemma natural_arrowUnit (e : Comparison a b p) {i j : X.Obj} {t : ArrowUnit X.dg}
    (h : RepresentsIso i j t) :
    p i * b.arrowUnit t = a.arrowUnit t * p j :=
  Units.ext (e.natural h.represents)

end Comparison

/-- Change a representative's marks along isos. -/
def relabel (F : Morita.QuasiFunctor A B f) (g : I → J) (p : ∀ i, Morita.CohomologyIso B (f i)
      (g i)) :
    Morita.QuasiFunctor A B g where
  bimodule := F.bimodule
  mark i := F.mark i ◁ (p i).inv
  degree_mark i := by simpa using (F.degree_mark i).rightAction (p i).inv_degree
  universal i j := by
    simp only [Morita.rightAction_assoc]
    have h : Bijective (fun x : B.cohomHom j (g i) => (p i).inv ⋄ x) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨fun x => (p i).val ⋄ x, (p i).val_inv_mul, (p i).inv_val_mul⟩
    exact (F.universal i j).comp h

lemma comparison_relabel (F : Morita.QuasiFunctor A B f) (g : I → J)
    (p : ∀ i, Morita.CohomologyIso B (f i) (g i)) :
    Comparison F.markedMap (relabel F g p).markedMap (fun i => ofIso (p i)) := by
  refine comparison_marked.mpr ⟨p, fun _ => rfl, ⟨⟨.refl F.bimodule, ?_⟩⟩⟩
  intro i
  dsimp only [relabel]
  rw [Morita.Zigzag.refl_cohomMap, Morita.rightAction_assoc, Morita.CohomologyIso.inv_val,
      Morita.rightAction_one]

namespace Hom

variable (a : X ⟶ Y) (g : X.Obj → Y.Obj) (p : X.Obj → ArrowUnit Y.dg)
  (hp : ∀ i, RepresentsIso (a.obj i) (g i) (p i))

def shift : X ⟶ Y := (relabel a.rep g (fun i => (hp i).iso)).markedMap

lemma shift_obj : (a.shift g p hp).obj = g := rfl

lemma comparison_shift : Comparison a (a.shift g p hp) p := by
  have h := (comparison_relabel a.rep g (fun i => (hp i).iso)).congr
    (q := p) (fun i => (hp i).arrowUnit_iso)
  rwa [rep_marked] at h

end Hom
end MarkedDG

end

end OAI.CategoryTheory.DG
