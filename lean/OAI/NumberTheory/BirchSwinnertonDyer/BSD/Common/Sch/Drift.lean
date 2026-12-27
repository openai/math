module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.BinaryGlue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread

/-!
# Transport as the ring map varies slightly in pointwise-discrete topology

For finitely presented schemes, the germ of the transport is canonical. Think
an open-neighborhood restriction on Galois. We make particular choices to have
on-the-nose composition.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R} {a b c : R →+* S}

private structure Source (X : Sch R) where
  A : Type
  [ring : CommRing A]
  u : A →+* R
  X₀ : Sch A
  e : X₀.bc u ≅ X

attribute [local instance] Source.ring

private def Small (w : Source X) : Prop :=
  Algebra.FiniteType ℤ w.A ∧ w.X₀.FP

private theorem exists_source (X : Sch R) : ∃ w : Source X, X.FP → Small w := by
  by_cases h : X.FP
  · obtain ⟨A,hA,X₀,hX₀,⟨e⟩⟩ := X.descend_fg ℤ h
    exact ⟨⟨A,algebraMap A R,X₀,e⟩, fun _ => ⟨A.fg_iff_finiteType.mp hA,hX₀⟩⟩
  · exact ⟨⟨R,RingHom.id _, X,.refl _⟩, fun hx => (h hx).elim⟩

private def src (X : Sch R) : Source X := (exists_source X).choose
private theorem src_small (h : X.FP) : Small (src X) :=
  (exists_source X).choose_spec h

private def via (w : Source X) (h : a.comp w.u = b.comp w.u) : X.bc a ⟶ X.bc b :=
  w.e.inv.bc a ≫ eqToHom (congrArg (w.X₀.bc ·) h) ≫ w.e.hom.bc b

/-! ## API -/

/-- For finitely presented `X`, agreement on some fixed finite set of coefficients. -/
public def Close (X : Sch R) (a b : R →+* S) : Prop :=
  a.comp (src X).u = b.comp (src X).u

namespace Close

public theorem refl (X : Sch R) (a : R →+* S) : X.Close a a :=
  by rfl

public theorem symm (h : X.Close a b) : X.Close b a :=
  Eq.symm h

public theorem trans (h : X.Close a b) (k : X.Close b c) : X.Close a c :=
  Eq.trans h k

public theorem bc (h : X.Close a b) (d : S →+* T) : X.Close (d.comp a) (d.comp b) :=
  congrArg (d.comp ·) h

/-- The chosen transport map. -/
public def hom (h : X.Close a b) : X.bc a ⟶ X.bc b :=
  via (src X) h

@[simp]
public theorem hom_refl (h : X.Close a a) : h.hom = 𝟙 _ := by
  unfold hom via
  rw [eqToHom_refl, Category.id_comp]
  exact congrArg (fun f => f.bc a) (src X).e.inv_hom_id

public theorem hom_comp (h : X.Close a b) (k : X.Close b c) :
    h.hom ≫ k.hom = (h.trans k).hom := by
  have e : (src X).e.hom.bc b ≫ (src X).e.inv.bc b = 𝟙 _ :=
    congrArg (fun f => f.bc b) (src X).e.hom_inv_id
  unfold hom via
  rw [Category.assoc, Category.assoc, ← Category.assoc ((src X).e.hom.bc b), e,
    Category.id_comp, eqToHom_trans_assoc]

public theorem hom_bc (h : X.Close a b) (d : S →+* T) :
    h.hom.bc d = (h.bc d).hom := by
  unfold hom via
  change (Sch.baseChange d).map _ = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map]
  rfl


@[expose]
public def iso (h : X.Close a b) : X.bc a ≅ X.bc b where
  hom := h.hom
  inv := h.symm.hom
  hom_inv_id := (h.hom_comp h.symm).trans (hom_refl _)
  inv_hom_id := (h.symm.hom_comp h).trans (hom_refl _)

public instance (h : X.Close a b) : IsIso h.hom :=
  inferInstanceAs (IsIso h.iso.hom)

end Close

variable {ι : Type*} {l : Filter ι}

private theorem agree {R' : Type} [CommRing R'] {a b : ι → R →+* S}
    (h : ∀ x, ∀ᶠ i in l, a i x = b i x) (h' : Algebra.FiniteType ℤ R')
    (u : R' →+* R) : ∀ᶠ i in l, (a i).comp u = (b i).comp u := by
  obtain ⟨t,ht⟩ := h'.out
  filter_upwards [eventually_all_finset t |>.mpr fun x _ => h (u x)] with i hi

  have : ((a i).comp u).toIntAlgHom = ((b i).comp u).toIntAlgHom :=
    AlgHom.ext_of_adjoin_eq_top ht (fun x hx => hi x hx)
  exact congrArg AlgHom.toRingHom this

public theorem FP.eventually_close (h : X.FP) {a b : ι → R →+* S}
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, X.Close (a i) (b i) :=
  agree hab (src_small h).1 _

private theorem square {a b : R →+* S} (hab : a = b) (f : X ⟶ Y) :
    f.bc a ≫ eqToHom (congrArg (Y.bc ·) hab) =
      eqToHom (congrArg (X.bc ·) hab) ≫ f.bc b := by
  subst b; simp

open RingNet in
private theorem square₂ {a b : ι → R →+* S}
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x)
    (k : FinStage ℤ R) {X₀ Y₀ : Sch k.subalg}
    (hx : X₀.FP) (hy : Y₀.FP)
    (f : X₀.bc ((finStageNet ℤ R).ι k) ⟶ Y₀.bc ((finStageNet ℤ R).ι k)) :
    ∀ᶠ i in l, ∀ h h', f.bc (a i) ≫ eqToHom h' = eqToHom h ≫ f.bc (b i) := by
  rcases hx with ⟨⟩
  rcases hy with ⟨⟩
  obtain ⟨j,hkj,g,hg⟩ := (finStageNet ℤ R).exists_hom f

  subst f
  filter_upwards [agree hab (j.subalg.fg_iff_finiteType.mp j.fg)
    ((finStageNet ℤ R).ι j)] with i hi
  intro _ _
  exact square hi g

private theorem range_fg (w : Source X) (hw : Small w) : w.u.toIntAlgHom.range.FG := by
  rw [← Algebra.map_top]
  exact hw.1.out.map _

open RingNet in
private theorem square₃ {a b : ι → R →+* S}
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x)
    (x : Source X) (y : Source Y) (hx : Small x) (hy : Small y)
    (f : x.X₀.bc x.u ⟶ y.X₀.bc y.u) :
    ∀ᶠ i in l, ∀ h h', f.bc (a i) ≫ eqToHom h' = eqToHom h ≫ f.bc (b i) := by
  let k : FinStage ℤ R := ⟨_, (range_fg x hx).sup (range_fg y hy)⟩
  have ex : x.u.toIntAlgHom.range ≤ k.subalg := le_sup_left
  have ey : y.u.toIntAlgHom.range ≤ k.subalg := le_sup_right
  let p := (x.u.toIntAlgHom.codRestrict _ (fun t => ex ⟨t,rfl⟩)).toRingHom
  let q := (y.u.toIntAlgHom.codRestrict _ (fun t => ey ⟨t,rfl⟩)).toRingHom
  exact square₂ hab k (hx.2.bc p) (hy.2.bc q) f

private theorem square₄ {a b : ι → R →+* S}
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x)
    (x : Source X) (y : Source Y) (hx : Small x) (hy : Small y)
    (f : X ⟶ Y) :
    ∀ᶠ i in l, ∀ h h', f.bc (a i) ≫ via y h' = via x h ≫ f.bc (b i) := by
  filter_upwards [square₃ hab x y hx hy (x.e.hom ≫ f ≫ y.e.inv)] with i hi
  intro h h'
  let A := baseChange (a i)
  let B := baseChange (b i)
  let α := eqToHom (congrArg (x.X₀.bc ·) h)
  let β := eqToHom (congrArg (y.X₀.bc ·) h')
  change A.map f ≫ A.map y.e.inv ≫ β ≫ B.map y.e.hom =
    (A.map x.e.inv ≫ α ≫ B.map x.e.hom) ≫ B.map f
  rw [← cancel_epi (A.map x.e.hom), ← cancel_mono (B.map y.e.inv)]
  simp only [Category.assoc, Iso.map_hom_inv_id, Iso.map_hom_inv_id_assoc]
  exact hi _ _

/-- Naturality germ. -/
public theorem eventually_close_naturality (f : X ⟶ Y) (hx : X.FP) (hy : Y.FP)
    {a b : ι → R →+* S} (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : X.Close (a i) (b i)) (h' : Y.Close (a i) (b i)),
      f.bc (a i) ≫ h'.hom = h.hom ≫ f.bc (b i) :=
  square₄ hab _ _ (src_small hx) (src_small hy) _

/-- Transport on a base change agrees, as a germ, with the original transport. -/
public theorem FP.eventually_close_bc (hx : X.FP) (c : R →+* S)
    {a b : ι → S →+* T} (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : (X.bc c).Close (a i) (b i))
      (h' : X.Close ((a i).comp c) ((b i).comp c)), h.hom = h'.hom := by
  let x := src X
  let y : Source (X.bc c) := ⟨_, c.comp x.u, x.X₀, (baseChange c).mapIso x.e⟩
  have hy : Small y := src_small hx
  filter_upwards [square₄ hab y _ hy (src_small (hx.bc c)) (𝟙 _)] with i hi
  intro h h'
  exact hi h' h

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
