module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PartialBasic

/-!
# Functoriality of partial maps and homotopies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory
open CochainComplex CochainComplex.HomComplex

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Preadditive D] [Preadditive E]
variable {X Y Z : CochainComplex C ℤ} {k n : ℤ}
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

lemma EqLE.map {f g : Cochain X Y n} (e : EqLE k f g) :
    EqLE k (f.map F) (g.map F) :=
  fun i j h d => congrArg F.map (e i j h d)

/-- Apply an additive functor to a partial homotopy. -/
def HomotopyLE.map {f g : Cochain X Y 0} (e : HomotopyLE k f g) :
    HomotopyLE k (f.map F) (g.map F) :=
  ⟨e.h.map F, by rw [δ_map, ← Cochain.map_sub]; exact e.eqn.map F⟩

namespace PMor

/-- Apply an additive functor to a partial map. -/
def map (f : PMor k X Y) :
    PMor k ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y) :=
  mk (f.coe.map F) (by
    rw [δ_map]
    simpa only [Cochain.map_zero] using f.closed.map F)

@[simp] lemma coe_map (f : PMor k X Y) : (f.map F).coe = f.coe.map F := rfl

@[simp] lemma map_f (f : PMor k X Y) (i) : (f.map F).f i = F.map (f.f i) := rfl

@[simp] lemma map_zero : (0 : PMor k X Y).map F = 0 := ext (Cochain.map_zero ..)

@[simp] lemma map_add (f g : PMor k X Y) : (f + g).map F = f.map F + g.map F :=
  ext (Cochain.map_add ..)

@[simp] lemma map_neg (f : PMor k X Y) : (-f).map F = - f.map F := ext (Cochain.map_neg ..)

@[simp] lemma map_sub (f g : PMor k X Y) : (f - g).map F = f.map F - g.map F := by
  simp [sub_eq_add_neg]

@[simp] lemma map_comp (f : PMor k X Y) (g : PMor k Y Z) :
    (f.comp g).map F = (f.map F).comp (g.map F) := ext (Cochain.map_comp _ _ _ (zero_add _) _)

@[simp] lemma map_ofHom (k : ℤ) (f : X ⟶ Y) :
    (ofHom k f).map F = ofHom k ((F.mapHomologicalComplex _).map f) :=
  ext (Cochain.map_ofHom ..)

lemma id_map (f : PMor k X Y) : f.map (𝟭 C) = f := rfl

lemma compFunctor_map (f : PMor k X Y) :
    f.map (F ⋙ G) = (f.map F).map G := rfl

lemma naturality {F G : C ⥤ D} [F.Additive] [G.Additive] (η : F ⟶ G)
    (f : PMor k X Y) :
    (f.map F).comp (ofHom k ((η.mapHomologicalComplex _).app Y)) =
      (ofHom k ((η.mapHomologicalComplex _).app X)).comp (f.map G) :=
  f_ext fun i => by simpa only [comp_f, ofHom_f, map_f] using! η.naturality (f.f i)

lemma class_map_eq {f g : PMor k X Y} (h : f.classOf = g.classOf) :
    (f.map F).classOf = (g.map F).classOf := by
  obtain ⟨e⟩ := (class_eq_iff _ _).mp h
  exact class_eq (e.map F)

end PMor

def Partial.map (k : ℤ) : Partial C k ⥤ Partial D k where
  obj X := ⟨(F.mapHomologicalComplex _).obj X.complex⟩
  map := PMor.map F
  map_id X := by
    change (PMor.ofHom k (𝟙 X.complex)).map F = PMor.ofHom k _
    rw [PMor.map_ofHom, CategoryTheory.Functor.map_id]
  map_comp := PMor.map_comp F

instance : (Partial.map F k).Additive where
  map_add := PMor.map_add F _ _

section

variable (A : Partial C k ⥤ D)
  (h : ∀ ⦃X Y : CochainComplex C ℤ⦄ ⦃f g : PMor k X Y⦄,
    f.Homotopy g → A.map f.hom = A.map g.hom)

/-- Descend a homotopy-invariant functor. -/
def HPartial.lift : HPartial C k ⥤ D :=
  CategoryTheory.Quotient.lift _ A (fun _ _ _ _ ⟨e⟩ => h e)

omit [Preadditive D] in
lemma HPartial.lift_map (f : PMor k X Y) :
    (lift A h).map f.classOf = A.map f.hom := rfl

instance [A.Additive] : (HPartial.lift A h).Additive where
  map_add := by
    rintro X Y ⟨f⟩ ⟨g⟩
    exact A.map_add (f := f) (g := g)

end

def HPartial.map (k : ℤ) : HPartial C k ⥤ HPartial D k :=
  lift (Partial.map F k ⋙ Partial.quot k) (fun _ _ _ _ e => PMor.class_eq (e.map F))

instance : (HPartial.map F k).Additive :=
  inferInstanceAs (HPartial.lift _ _).Additive

lemma PMor.classOf_map (f : PMor k X Y) :
    (f.map F).classOf = (HPartial.map F k).map f.classOf := rfl

section

variable [F.Faithful]

lemma EqLE.of_map {f g : Cochain X Y n}
    (e : EqLE k (f.map F) (g.map F)) : EqLE k f g :=
  fun i j h d => F.map_injective (e i j h d)

lemma PMor.map_injective : Function.Injective (map F (k := k) (X := X) (Y := Y)) :=
  fun _ _ h => f_ext fun i => F.map_injective (congrArg (·.f i) h)

instance : (Partial.map F k).Faithful where
  map_injective h := PMor.map_injective F h

end

def cochainPreimage [F.Full]
    (f : Cochain ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y) n) :
    Cochain X Y n :=
  .mk (fun i j h => F.preimage (f.v i j h))

@[simp] lemma map_cochainPreimage [F.Full]
    (f : Cochain ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y) n) :
    (cochainPreimage F f).map F = f := by
  ext i j h
  exact F.map_preimage _

section

variable [F.Full] [F.Faithful]

def PMor.preimage
    (f : PMor k ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y)) :
    PMor k X Y :=
  mk (cochainPreimage F f.coe) (by
    apply EqLE.of_map F
    rw [← δ_map, map_cochainPreimage, Cochain.map_zero]
    exact f.closed)

@[simp] lemma PMor.map_preimage
    (f : PMor k ((F.mapHomologicalComplex _).obj X) ((F.mapHomologicalComplex _).obj Y)) :
    (f.preimage F).map F = f := ext (map_cochainPreimage F _)

instance : (Partial.map F k).Full where
  map_surjective f := ⟨PMor.preimage F f, PMor.map_preimage F f⟩

def HomotopyLE.preimage {f g : Cochain X Y 0}
    (e : HomotopyLE k (f.map F) (g.map F)) :
    HomotopyLE k f g :=
  ⟨cochainPreimage F e.h, by
    apply EqLE.of_map F
    rw [← δ_map, map_cochainPreimage, Cochain.map_sub]
    exact e.eqn⟩

lemma PMor.class_map_injective {f g : PMor k X Y}
    (h : (f.map F).classOf = (g.map F).classOf) :
    f.classOf = g.classOf := by
  obtain ⟨e⟩ := (class_eq_iff _ _).mp h
  exact class_eq (HomotopyLE.preimage F e)

instance : (HPartial.map F k).Faithful where
  map_injective := by
    rintro X Y ⟨f⟩ ⟨g⟩ h
    exact PMor.class_map_injective F (f := f) (g := g) h

instance : (HPartial.map F k).Full where
  map_surjective := by
    rintro X Y ⟨f⟩
    exact ⟨(PMor.preimage F f).classOf, congrArg PMor.classOf (PMor.map_preimage F f)⟩

end

namespace PMor

variable {i : ℤ}

/-- Induced map on short complexes in degree i ≤ k. -/
def sc (f : PMor k X Y) (hi : i ≤ k) : X.sc i ⟶ Y.sc i where
  τ₁ := f.f _
  τ₂ := f.f _
  τ₃ := f.f _
  comm₁₂ := f.comm _ _ (by simp; omega)
  comm₂₃ := f.comm _ _ hi

variable [X.HasHomology i] [Y.HasHomology i] [Z.HasHomology i]

/-- Induced map on homology in degree i ≤ k. -/
def H (f : PMor k X Y) (hi : i ≤ k) : X.homology i ⟶ Y.homology i :=
  ShortComplex.homologyMap (f.sc hi)

@[reassoc] lemma π_H_ι (f : PMor k X Y) (hi : i ≤ k) :
    X.homologyπ i ≫ f.H hi ≫ Y.homologyι i =
      X.iCycles i ≫ f.f i ≫ Y.pOpcycles i :=
  ShortComplex.π_homologyMap_ι (f.sc hi)

@[simp] lemma H_comp (f : PMor k X Y) (g : PMor k Y Z) (hi : i ≤ k) :
    (f.comp g).H hi = f.H hi ≫ g.H hi := by
  have e : (f.comp g).sc hi = f.sc hi ≫ g.sc hi := by
    ext <;> exact comp_f ..
  unfold H
  rw [e]
  exact ShortComplex.homologyMap_comp ..

@[simp] lemma H_add (f g : PMor k X Y) (hi : i ≤ k) :
    (f + g).H hi = f.H hi + g.H hi :=
  ShortComplex.homologyMap_add (f.sc hi) (g.sc hi)

@[simp] lemma H_neg (f : PMor k X Y) (hi : i ≤ k) : (-f).H hi = - f.H hi :=
  ShortComplex.homologyMap_neg (f.sc hi)

@[simp] lemma H_zero (hi : i ≤ k) : (0 : PMor k X Y).H hi = 0 := by
  simpa using (H_add (0 : PMor k X Y) 0 hi).symm

@[simp] lemma H_sub (f g : PMor k X Y) (hi : i ≤ k) :
    (f - g).H hi = f.H hi - g.H hi := by simp [sub_eq_add_neg]

@[simp] lemma H_ofHom (f : X ⟶ Y) (hi : i ≤ k) :
    (ofHom k f).H hi = HomologicalComplex.homologyMap f i := by
  unfold H HomologicalComplex.homologyMap
  congr 1
  ext <;> exact ofHom_f k ..

@[simp] lemma H_weaken {j} (f : PMor k X Y) (le : j ≤ k) (hi : i ≤ j) :
    (f.weaken le).H hi = f.H (hi.trans le) := rfl

lemma H_congr {l} {f : PMor k X Y} {g : PMor l X Y}
    (e : f.f i = g.f i) (hi : i ≤ k) (hi' : i ≤ l) :
    f.H hi = g.H hi' := by
  rw [← cancel_mono (Y.homologyι i), ← cancel_epi (X.homologyπ i), π_H_ι, π_H_ι, e]

lemma Homotopy.H_eq {f g : PMor k X Y} (e : f.Homotopy g) (hi : i ≤ k) :
    f.H hi = g.H hi := by
  rw [← sub_eq_zero, ← H_sub, ← cancel_mono (Y.homologyι i),
    ← cancel_epi (X.homologyπ i), π_H_ι, sub_f, ← e.comm i _ (i+1) rfl (by omega) hi]
  simp [Preadditive.add_comp]

lemma H_eq {f g : PMor k X Y} (e : f.classOf = g.classOf) (hi : i ≤ k) :
    f.H hi = g.H hi := by
  obtain ⟨h⟩ := (class_eq_iff _ _).mp e
  exact h.H_eq hi

lemma isIso_H (f : PMor k X Y) (hi : i ≤ k)
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → IsIso (f.f j)) :
    IsIso (f.H hi) := by
  let : IsIso (f.sc hi).τ₁ := h _ (by simp) (by simp; omega)
  let : IsIso (f.sc hi).τ₂ := h _ (by omega) (by omega)
  let : IsIso (f.sc hi).τ₃ := h _ (by simp; omega) (by simp)
  exact ShortComplex.isIso_homologyMap_of_epi_of_isIso_of_mono (f.sc hi)

/-- Vanishing by invertibility of the complementary map. -/
lemma H_fixed_zero (f : PMor k X X) (hi : i ≤ k)
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → IsIso (𝟙 _ - f.f j))
    {A : C} (s : A ⟶ X.homology i) (hs : s ≫ f.H hi = s) :
    s = 0 := by
  let : IsIso (𝟙 _ - f.H hi) := by
    have := isIso_H (ofHom k (𝟙 _) - f) hi (by simpa using h)
    simpa using this
  rw [← cancel_mono (𝟙 _ - f.H hi), Preadditive.comp_sub, Category.comp_id, hs, sub_self]
  simp

lemma H_projector_zero (f : PMor k X X) (hi : i ≤ k)
    (idem : f.classOf ≫ f.classOf = f.classOf)
    (h : ∀ j, i - 1 ≤ j → j ≤ i + 1 → IsIso (𝟙 _ - f.f j)) :
    f.H hi = 0 :=
  f.H_fixed_zero hi h _ (by rw [← H_comp]; exact H_eq idem hi)

end PMor

variable [CategoryWithHomology C] {i : ℤ}

def Partial.homology (hi : i ≤ k) : Partial C k ⥤ C where
  obj X := X.complex.homology i
  map f := PMor.H f hi
  map_id X := (PMor.H_ofHom (𝟙 X.complex) hi).trans (HomologicalComplex.homologyMap_id ..)
  map_comp f g := PMor.H_comp f g hi

instance (hi : i ≤ k) : (Partial.homology (C := C) hi).Additive where
  map_add := PMor.H_add _ _ hi

/-- Degree i homology as a functor on the partial homotopy category, for i ≤ k. -/
def HPartial.homology (hi : i ≤ k) : HPartial C k ⥤ C :=
  lift (Partial.homology hi) (fun _ _ _ _ e => e.H_eq hi)

instance (hi : i ≤ k) : (HPartial.homology (C := C) hi).Additive :=
  inferInstanceAs (HPartial.lift _ _).Additive

lemma HPartial.homology_map (hi : i ≤ k) (f : PMor k X Y) :
    (homology hi).map f.classOf = f.H hi := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
