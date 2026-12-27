module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ToTopFam
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.FamDia

/-!
# Families of QP diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false


namespace Dia

variable {R S : Type} [CommRing R] [CommRing S]
  {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
  {D E : Dia (QP R)} {k : ℤ}

abbrev total (D : Dia (QP R)) (σ : Param R B) : Dia TopCat.{0} :=
  D.map (QP.totalFunctor σ)

abbrev Hom.total (f : D.Hom E k) (σ : Param R B) :
    (D.total σ).Hom (E.total σ) k :=
  f.map (QP.totalFunctor σ)

abbrev Iso.total (e : D.Iso E) (σ : Param R B) :
    (D.total σ).Iso (E.total σ) :=
  e.map (QP.totalFunctor σ)

abbrev family (D : Dia (QP R)) (σ : Param R B) : Dia (TopFam B) :=
  D.map (QP.family σ)

abbrev Hom.family (f : D.Hom E k) (σ : Param R B) :
    (D.family σ).Hom (E.family σ) k :=
  f.map (QP.family σ)

abbrev Iso.family (e : D.Iso E) (σ : Param R B) :
    (D.family σ).Iso (E.family σ) :=
  e.map (QP.family σ)

variable (D) (σ : Param R B) {r s : R →+* ℂ}

lemma fiber_family (b : B) : (D.family σ).fiber b = D.pt (σ b) := rfl

lemma total_family : (D.family σ).totalT = D.total σ := rfl

lemma pull_family (g : C → B) (hg : Continuous g) :
    (D.family σ).pullT g hg = D.family (σ.pull g hg) :=
  rfl

abbrev ptIncl (b : B) : D.pt (σ b) ⟶ᵈ D.total σ :=
  D.nat (QP.ptIncl σ b)

abbrev ptIncl' (b : B) (e : r = σ b) : D.pt r ⟶ᵈ D.total σ :=
  D.nat (QP.ptIncl' σ b e)

abbrev pullTotal (g : C → B) (hg : Continuous g) :
    D.total (σ.pull g hg) ⟶ᵈ D.total σ :=
  D.nat (QP.pullTotal σ g hg)

lemma ptIncl'_eq (b : B) (e : r = σ b) :
    D.ptIncl' σ b e = (D.ptTransport e).hom ≫ᵈ D.ptIncl σ b :=
  rfl

lemma ptIncl'_rfl (b : B) : D.ptIncl' σ b rfl = D.ptIncl σ b :=
  congrArg D.nat (QP.ptIncl'_rfl σ b)

lemma ptIncl_pullTotal (g : C → B) (hg : Continuous g) (c : C) :
    D.ptIncl (σ.pull g hg) c ≫ᵈ D.pullTotal σ g hg = D.ptIncl σ (g c) :=
  rfl

lemma ptIncl'_pullTotal (g : C → B) (hg : Continuous g) (c : C) (e : r = σ (g c)) :
    D.ptIncl' (σ.pull g hg) c e ≫ᵈ D.pullTotal σ g hg = D.ptIncl' σ (g c) e :=
  rfl

lemma enterT_family (g : C → B) (hg : Continuous g) (c : C) {b : B} (e : b = g c) :
    (D.family σ).enterT g hg c e = D.ptIncl' (σ.pull g hg) c (congrArg σ e) :=
  rfl

abbrev totalSnd (B : Type) [TopologicalSpace B] (r : R →+* ℂ) :
    D.total (.const B r) ⟶ᵈ D.pt r :=
  D.nat (QP.totalSnd B r)

lemma ptIncl_totalSnd (b : B) (r : R →+* ℂ) :
    D.ptIncl (.const B r) b ≫ᵈ D.totalSnd B r = (D.pt r).id :=
  rfl

abbrev totalCmp (D E : Dia (QP R)) (σ : Param R B) :
    (D.tensor E).total σ ⟶ᵈ (D.total σ).tensor (E.total σ) :=
  D.tensorCmp E (QP.totalFunctor σ)

lemma ptIncl_cmp (D E : Dia (QP R)) (σ : Param R B) (b : B) :
    (D.tensor E).ptIncl σ b ≫ᵈ D.totalCmp E σ =
      (D.ptTensor E (σ b)).hom ≫ᵈ (D.ptIncl σ b).tensor (E.ptIncl σ b) :=
  rfl

lemma ptIncl'_cmp (D E : Dia (QP R)) (σ : Param R B) (b : B) (e : r = σ b) :
    (D.tensor E).ptIncl' σ b e ≫ᵈ D.totalCmp E σ =
      (D.ptTensor E r).hom ≫ᵈ (D.ptIncl' σ b e).tensor (E.ptIncl' σ b e) :=
  rfl

variable {σ} {τ : Param R C}

abbrev mapTotal (g : B → C) (i : ℂ →+* ℂ) (h : ∀ b, i.comp (σ b) = τ (g b))
    (hg : Continuous g) (hi : Continuous i) :
    D.total σ ⟶ᵈ D.total τ :=
  D.nat (QP.mapTotal g i h hg hi)

lemma ptIncl_mapTotal (g : B → C) (i : ℂ →+* ℂ)
    (h : ∀ b, i.comp (σ b) = τ (g b)) (hg : Continuous g) (hi : Continuous i) (b : B) :
    D.ptIncl σ b ≫ᵈ D.mapTotal g i h hg hi =
      D.ptMap i (h b) hi ≫ᵈ D.ptIncl τ (g b) :=
  rfl

lemma ptIncl'_mapTotal (g : B → C) (i : ℂ →+* ℂ)
    (h : ∀ b, i.comp (σ b) = τ (g b)) (hg : Continuous g) (hi : Continuous i)
    (b : B) (c : C) (e : g b = c) (k : i.comp r = s) (hb : r = σ b) (hc : s = τ c) :
    D.ptIncl' σ b hb ≫ᵈ D.mapTotal g i h hg hi =
      D.ptMap i k hi ≫ᵈ D.ptIncl' τ c hc :=
  congrArg D.nat (QP.ptIncl'_mapTotal g i h hg hi b c e k hb hc)

abbrev familyMap {τ : Param R B} (i : ℂ →+* ℂ)
    (h : ∀ b, i.comp (σ b) = τ b) (hi : Continuous i) :
    D.family σ ⟶ᵈ D.family τ :=
  D.nat (QP.familyMap i h hi)

abbrev familyMapIso {τ : Param R B} (i : ℂ →+* ℂ)
    (h : ∀ b, i.comp (σ b) = τ b) (hi : Continuous i) :
    (D.family σ).Iso (D.family τ) :=
  D.natIso (QP.familyMapIso i h hi)

abbrev familyConst (B : Type) [TopologicalSpace B] (r : R →+* ℂ) :
    (D.family (.const B r)).Iso ((D.pt r).constT B) :=
  D.natIso (QP.familyConst B r)

variable {D}

lemma ptIncl_natural (f : D.Hom E k) (σ : Param R B) (b : B) :
    f.pt (σ b) ≫ᵈ E.ptIncl σ b = (f.total σ).pre (D.ptIncl σ b) :=
  naturality ..

lemma ptIncl'_natural (f : D.Hom E k) (σ : Param R B) (b : B) (e : r = σ b) :
    f.pt r ≫ᵈ E.ptIncl' σ b e = (f.total σ).pre (D.ptIncl' σ b e) :=
  naturality ..

lemma pullTotal_natural (f : D.Hom E k) (σ : Param R B)
    (g : C → B) (hg : Continuous g) :
    f.total (σ.pull g hg) ≫ᵈ E.pullTotal σ g hg = (f.total σ).pre (D.pullTotal σ g hg) :=
  naturality ..

lemma mapTotal_natural (f : D.Hom E k) (g : B → C) (i : ℂ →+* ℂ)
    (h : ∀ b, i.comp (σ b) = τ (g b)) (hg : Continuous g) (hi : Continuous i) :
    f.total σ ≫ᵈ E.mapTotal g i h hg hi = (f.total τ).pre (D.mapTotal g i h hg hi) :=
  naturality ..

open TopologicalSpace

@[instance_reducible]
def Fibered (D : Dia (QP R)) (σ : Param R B) : Prop := ∀ i, (D.X i).Fibered σ
@[instance_reducible]
def Threaded (D : Dia (QP R)) (σ : Param R B) : Prop := ∀ i, (D.X i).Threaded σ
@[instance_reducible]
def Woven (D : Dia (QP R)) : Prop := ∀ i, (D.X i).Woven

lemma Fibered.family (h : D.Fibered σ) : (D.family σ).FiberedT := h
lemma Threaded.family (h : D.Threaded σ) : (D.family σ).ThreadedT := h

lemma Fibered.threaded (h : D.Fibered σ) : D.Threaded σ :=
  fun i => (h i).threaded

lemma Threaded.fibered [MetrizableSpace B] [OpenLC B] (h : D.Threaded σ) : D.Fibered σ :=
  fun i => (h i).fibered

lemma Woven.threaded (h : D.Woven) (σ : Param R B) : D.Threaded σ :=
  fun i => (h i).threaded σ

lemma Woven.fibered [MetrizableSpace B] [OpenLC B] (h : D.Woven) (σ : Param R B) :
    D.Fibered σ := (h.threaded σ).fibered

lemma Woven.bc (h : D.Woven) (a : R →+* S) : (D.bc a).Woven :=
  fun i => (h i).bc a

variable {X Y : QP R}

lemma Fibered.tensor (h : D.Fibered σ) (k : E.Fibered σ) : (D.tensor E).Fibered σ :=
  fun i => (h i.1).prod (k i.2)

lemma Fibered.cone (h : D.Fibered σ) (k : E.Fibered σ) (f : D ⟶ᵈ E) :
    f.cone.Fibered σ := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma Fibered.of (h : X.Fibered σ) : (of X).Fibered σ :=
  fun _ => h

lemma Fibered.pair (h : X.Fibered σ) (k : Y.Fibered σ) (u : X ⟶ Y) :
    (pair u).Fibered σ :=
  .cone (.of h) (.of k) _

lemma Threaded.tensor (h : D.Threaded σ) (k : E.Threaded σ) : (D.tensor E).Threaded σ :=
  fun i => (h i.1).prod (k i.2)

lemma Threaded.cone (h : D.Threaded σ) (k : E.Threaded σ) (f : D ⟶ᵈ E) :
    f.cone.Threaded σ := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma Threaded.of (h : X.Threaded σ) : (of X).Threaded σ :=
  fun _ => h

lemma Threaded.pair (h : X.Threaded σ) (k : Y.Threaded σ) (u : X ⟶ Y) :
    (pair u).Threaded σ :=
  .cone (.of h) (.of k) _

lemma Woven.tensor (h : D.Woven) (k : E.Woven) : (D.tensor E).Woven :=
  fun i => (h i.1).prod (k i.2)

lemma Woven.cone (h : D.Woven) (k : E.Woven) (f : D ⟶ᵈ E) :
    f.cone.Woven := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma Woven.of (h : X.Woven) : (of X).Woven :=
  fun _ => h

lemma Woven.pair (h : X.Woven) (k : Y.Woven) (u : X ⟶ Y) :
    (pair u).Woven :=
  .cone (.of h) (.of k) _

lemma Fibered.bc (a : R →+* S) (η : Param S B) (h : D.Fibered (η.pre a)) :
    (D.bc a).Fibered η := h

lemma Fibered.pull (h : D.Fibered σ) (g : C → B) (hg : Continuous g) :
    D.Fibered (σ.pull g hg) :=
  fun i => (h i).pull _ _

lemma Fibered.of_map (h : D.Fibered σ) (τ : Param R C)
    (g : C → B) (j : ℂ →+* ℂ) (w : ∀ c, j.comp (τ c) = σ (g c))
    (hg : Continuous g) (hj : Continuous j) :
    D.Fibered τ :=
  fun i => (h i).of_map τ g j w hg hj

lemma Fibered.of_eq (h : D.Fibered σ) (τ : Param R C)
    (g : C → B) (w : ∀ c, τ c = σ (g c)) (hg : Continuous g) :
    D.Fibered τ :=
  fun i => (h i).of_eq τ g w hg

lemma Threaded.bc (a : R →+* S) (η : Param S B) (h : D.Threaded (η.pre a)) :
    (D.bc a).Threaded η := h

lemma Threaded.pull (h : D.Threaded σ) (g : C → B) (hg : Continuous g) :
    D.Threaded (σ.pull g hg) :=
  fun i => (h i).pull _ _

lemma Threaded.of_map (h : D.Threaded σ) (τ : Param R C)
    (g : C → B) (j : ℂ →+* ℂ) (w : ∀ c, j.comp (τ c) = σ (g c))
    (hg : Continuous g) (hj : Continuous j) :
    D.Threaded τ :=
  fun i => (h i).of_map τ g j w hg hj

lemma Threaded.of_eq (h : D.Threaded σ) (τ : Param R C)
    (g : C → B) (w : ∀ c, τ c = σ (g c)) (hg : Continuous g) :
    D.Threaded τ :=
  fun i => (h i).of_eq τ g w hg

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
