module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Drift

/-!
# Transport as the ring map varies slightly in pointwise-discrete topology

We extend [transport on schemes](../Common/Sch/Drift.lean) to diagrams.
Base change varies functorially on coefficient fields
(e.g. Galois). For small enough variation there is also transport in a *fixed*
target base, canonically as a germ.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open BSD.Common

namespace BSD.Plate

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {a b c : R →+* S}
variable {ι : Type*} {l : Filter ι}

namespace QP

variable {X Y : QP R}

/-- Agreement on finitely many chosen coefficients. -/
def Close (X : QP R) (a b : R →+* S) : Prop := X.space.Close a b

namespace Close

theorem sch (h : X.Close a b) : X.space.Close a b := h

theorem refl (X : QP R) (a : R →+* S) : X.Close a a := Sch.Close.refl _ _

theorem symm (h : X.Close a b) : X.Close b a := h.sch.symm

theorem trans (h : X.Close a b) (k : X.Close b c) : X.Close a c := h.sch.trans k

theorem bc (h : X.Close a b) (d : S →+* T) : X.Close (d.comp a) (d.comp b) := h.sch.bc _

/-- The chosen transport map. -/
def hom (h : X.Close a b) : X.bc a ⟶ X.bc b := ⟨h.sch.hom⟩

@[simp]
theorem hom_refl (h : X.Close a a) : h.hom = 𝟙 _ := hom_ext h.sch.hom_refl

theorem hom_comp (h : X.Close a b) (k : X.Close b c) :
    h.hom ≫ k.hom = (h.trans k).hom :=
  hom_ext (h.sch.hom_comp k)

theorem hom_bc (h : X.Close a b) (d : S →+* T) :
    h.hom.bc d = (h.bc d).hom :=
  hom_ext (h.sch.hom_bc d)

def iso (h : X.Close a b) : X.bc a ≅ X.bc b where
  hom := h.hom
  inv := h.symm.hom
  hom_inv_id := (h.hom_comp h.symm).trans (hom_refl _)
  inv_hom_id := (h.symm.hom_comp h).trans (hom_refl _)

instance (h : X.Close a b) : IsIso h.hom :=
  inferInstanceAs (IsIso h.iso.hom)

end Close

private theorem fpSpace (X : QP R) : X.space.FP := by
  constructor <;> infer_instance

variable {a b : ι → R →+* S}

theorem eventually_close (X : QP R) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, X.Close (a i) (b i) :=
  X.fpSpace.eventually_close hab

/-- Naturality germ. -/
theorem eventually_close_naturality (f : X ⟶ Y) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : X.Close (a i) (b i)) (k : Y.Close (a i) (b i)),
      f.bc (a i) ≫ k.hom = h.hom ≫ f.bc (b i) := by
  filter_upwards [Sch.eventually_close_naturality f.hom X.fpSpace Y.fpSpace hab] with i hi
  exact fun h k => hom_ext (hi h k)

/-- Transport on a base change agrees, as a germ, with the original transport. -/
theorem eventually_close_bc (X : QP R) (c : R →+* S)
    {a b : ι → S →+* T} (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : (X.bc c).Close (a i) (b i))
      (k : X.Close ((a i).comp c) ((b i).comp c)), h.hom = k.hom := by
  filter_upwards [X.fpSpace.eventually_close_bc c hab] with i hi
  exact fun h k => hom_ext (hi h k)

/-- Transport on a product agrees, as a germ, with product transport. -/
theorem eventually_close_prod (X Y : QP R) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : X.Close (a i) (b i)) (k : Y.Close (a i) (b i))
      (u : (X.prod Y).Close (a i) (b i)), u.hom = h.hom.prod k.hom := by
  filter_upwards [eventually_close_naturality (prodFst X Y) hab,
    eventually_close_naturality (prodSnd X Y) hab] with i h1 h2
  exact fun h k u => prod_ext (X := X.bc _) (Y := Y.bc _) (u := u.hom) (v := h.hom.prod k.hom)
    (h1 u h).symm (h2 u k).symm

end QP

namespace DMat

variable {I J : Type} {X : I → QP R} {Y : J → QP R}

def CloseSquare (m : DMat X Y) (h : ∀ i, (X i).Close a b) (k : ∀ j, (Y j).Close a b) :
    Prop :=
  ∀ i, (m i).All fun f =>
    CommSq (f.2.bc a) (h i).hom (k f.1).hom (f.2.bc b)

theorem CloseSquare.comm {m : DMat X Y} {h : ∀ i, (X i).Close a b}
    {k : ∀ j, (Y j).Close a b} (hm : CloseSquare m h k) :
    m.map (QP.baseChange a) ≫ₘ diag (fun j => (k j).hom) =
      diag (fun i => (h i).hom) ≫ₘ m.map (QP.baseChange b) := by
  funext i
  let A := Σ j, (X i).bc a ⟶ (Y j).bc b
  change (m i).map (fun f => (⟨f.1, f.2.bc a ≫ (k f.1).hom⟩ : A)) =
    (m i).map (fun f => (⟨f.1, (h i).hom ≫ f.2.bc b⟩ : A))
  exact (hm i).map_congr fun f hf => congrArg _ hf.w

theorem eventually_closeSquare [Finite I] (m : DMat X Y) {a b : ι → R →+* S}
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : ∀ j, (X j).Close (a i) (b i)) (k : ∀ j, (Y j).Close (a i) (b i)),
      CloseSquare m h k := by
  choose s hs using fun i => (m i).exists_finset
  filter_upwards [eventually_all.mpr fun i : I =>
    (eventually_all_finset (s i)).mpr fun f _ =>
      QP.eventually_close_naturality f.2 hab] with i hi
  intro h k j
  exact (hs j).mono fun f hf => ⟨hi j f hf _ _⟩

end DMat

namespace Dia

/-- Close on objects, with the transport natural for all arrows occurring. -/
structure Close (D : Dia (QP R)) (a b : R →+* S) : Prop where
  obj : ∀ i, (D.X i).Close a b
  arrows : D.δ.CloseSquare obj obj

variable {D E : Dia (QP R)}

namespace Close

theorem refl (D : Dia (QP R)) (a : R →+* S) : D.Close a a := by
  refine ⟨fun _ => .refl _ _, fun i => .of_forall fun f => ⟨?_⟩⟩
  simp

theorem symm (h : D.Close a b) : D.Close b a where
  obj i := (h.obj i).symm
  arrows i := (h.arrows i).mono fun f hf =>
    CommSq.vert_inv (g := (h.obj i).iso) (h := (h.obj f.1).iso) hf

theorem trans (h : D.Close a b) (k : D.Close b c) : D.Close a c where
  obj i := (h.obj i).trans (k.obj i)
  arrows i := ((h.arrows i).and (k.arrows i)).mono fun f hf => by
    simpa only [QP.Close.hom_comp] using hf.1.vert_comp hf.2

theorem bc (h : D.Close a b) (d : S →+* T) : D.Close (d.comp a) (d.comp b) where
  obj i := (h.obj i).bc d
  arrows i := (h.arrows i).mono fun f hf => by
    rw [← QP.Close.hom_bc, ← QP.Close.hom_bc]
    exact hf.map (QP.baseChange d)

/-- The chosen transport map. -/
@[instance_reducible] def hom (h : D.Close a b) : D.bc a ⟶ᵈ D.bc b :=
  .mk₀ (DMat.diag (fun i => (h.obj i).hom)) .diag h.arrows.comm

theorem hom_mat (h : D.Close a b) :
    h.hom.mat = DMat.diag (fun i => (h.obj i).hom) := rfl

@[simp]
theorem hom_refl (h : D.Close a a) : h.hom = (D.bc a).id := by
  apply Hom.ext
  rw [hom_mat]
  simp only [QP.Close.hom_refl]
  rfl

theorem hom_comp (h : D.Close a b) (k : D.Close b c) :
    h.hom ≫ᵈ k.hom = (h.trans k).hom := by
  apply Hom.ext
  change DMat.diag (fun i => (h.obj i).hom ≫ (k.obj i).hom) = _
  simp only [QP.Close.hom_comp]
  rfl

theorem hom_bc (h : D.Close a b) (d : S →+* T) :
    h.hom.bc d = (h.bc d).hom := by
  apply Hom.ext
  change DMat.diag (fun i => (h.obj i).hom.bc d) = _
  simp only [QP.Close.hom_bc]
  rfl

@[instance_reducible] def iso (h : D.Close a b) : (D.bc a).Iso (D.bc b) where
  hom := h.hom
  inv := h.symm.hom
  hom_inv := (h.hom_comp h.symm).trans (hom_refl _)
  inv_hom := (h.symm.hom_comp h).trans (hom_refl _)

theorem of {X : QP R} (h : X.Close a b) : (of X).Close a b where
  obj _ := h
  arrows _ := Word.All.zero

theorem of_hom {X : QP R} (h : X.Close a b) :
    (of h).hom = ofHom h.hom := rfl

theorem of_iff (X : QP R) : (Dia.of X).Close a b ↔ X.Close a b :=
  ⟨fun h => h.obj (), of⟩

end Close

variable {a b : ι → R →+* S}

theorem eventually_close (D : Dia (QP R)) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, D.Close (a i) (b i) := by
  filter_upwards [eventually_all.mpr fun i => (D.X i).eventually_close hab,
    D.δ.eventually_closeSquare hab] with i hi hi'
  exact ⟨hi, hi' hi hi⟩

/-- Naturality germ. -/
theorem eventually_close_naturality {n : ℤ} (f : D.Hom E n)
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : D.Close (a i) (b i)) (k : E.Close (a i) (b i)),
      f.bc (a i) ≫ᵈ k.hom = (f.bc (b i)).pre h.hom := by
  filter_upwards [f.mat.eventually_closeSquare hab] with i hi
  exact fun h k => Hom.ext (hi h.obj k.obj).comm

/-- Transport on a base change agrees, as a germ, with the original transport. -/
theorem eventually_close_bc (D : Dia (QP R)) (c : R →+* S)
    {a b : ι → S →+* T} (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : (D.bc c).Close (a i) (b i))
      (k : D.Close ((a i).comp c) ((b i).comp c)), h.hom = k.hom := by
  filter_upwards [eventually_all.mpr fun i => (D.X i).eventually_close_bc c hab] with i hi
  intro h k
  have e : (fun j => (h.obj j).hom) = (fun j => (k.obj j).hom) :=
    funext fun j => hi j (h.obj j) (k.obj j)
  exact Hom.ext (congrArg DMat.diag e)

section Cone

/-- Transport on a cone agrees, as a germ, with the map of cones. The commuting
square assumption itself holds eventually by `eventually_close_naturality`. -/
theorem ConeView.eventually_close_square {K : Dia (QP R)} {f : D ⟶ᵈ E}
    (t : ConeView f K) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : D.Close (a i) (b i)) (k : E.Close (a i) (b i))
      (u : K.Close (a i) (b i))
      (sq : f.bc (a i) ≫ᵈ k.hom = h.hom ≫ᵈ f.bc (b i)),
      u.hom = (t.map (QP.baseChange (a i))).square
        (t.map (QP.baseChange (b i))) h.hom k.hom sq := by
  filter_upwards [t.inl.eventually_closeSquare hab, t.inr.eventually_closeSquare hab]
    with i hi hi'
  intro h k u sq
  apply (t.map (QP.baseChange (a i))).hom_ext
  · rw [inl_square]
    exact (hi h.obj u.obj).comm
  · rw [inr_square]
    exact (hi' k.obj u.obj).comm

theorem eventually_close_coneMap (f : D ⟶ᵈ E)
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : D.Close (a i) (b i)) (k : E.Close (a i) (b i))
      (u : f.cone.Close (a i) (b i))
      (sq : f.bc (a i) ≫ᵈ k.hom = h.hom ≫ᵈ f.bc (b i)),
      u.hom ≫ᵈ (f.mapConeIso (QP.baseChange (b i))).hom =
        (f.mapConeIso (QP.baseChange (a i))).hom ≫ᵈ coneMap h.hom k.hom sq := by
  filter_upwards [f.view.eventually_close_square hab] with i hi
  intro h k u sq
  rw [coneMap_eq, hi h k u sq]
  simp only [Hom.mapConeIso, ConeView.hom_iso, ConeView.square_square, Hom.post_id, Hom.id_post]

theorem eventually_close_pairMap {X Y : QP R} (f : X ⟶ Y)
    (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : X.Close (a i) (b i)) (k : Y.Close (a i) (b i))
      (u : (pair f).Close (a i) (b i))
      (sq : f.bc (a i) ≫ k.hom = h.hom ≫ f.bc (b i)),
      u.hom ≫ᵈ ((ofHom f).mapConeIso (QP.baseChange (b i))).hom =
        ((ofHom f).mapConeIso (QP.baseChange (a i))).hom ≫ᵈ pairMap h.hom k.hom sq := by
  filter_upwards [eventually_close_coneMap (ofHom f) hab] with i hi
  exact fun h k u sq => hi (.of h) (.of k) u (congrArg ofHom sq)

end Cone

theorem eventually_close_tensor (D E : Dia (QP R)) (hab : ∀ x, ∀ᶠ i in l, a i x = b i x) :
    ∀ᶠ i in l, ∀ (h : D.Close (a i) (b i)) (k : E.Close (a i) (b i))
      (u : (D.tensor E).Close (a i) (b i)), u.hom = h.hom.tensor k.hom := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    QP.eventually_close_prod (D.X i) (E.X j) hab] with i hi
  intro h k u
  have e : (fun j => (u.obj j).hom) =
      (fun j : D.I × E.I => (h.obj j.1).hom.prod (k.obj j.2).hom) :=
    funext fun j => hi j.1 j.2 (h.obj j.1) (k.obj j.2) (u.obj j)
  exact Hom.ext (congrArg DMat.diag e)

end Dia

end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
