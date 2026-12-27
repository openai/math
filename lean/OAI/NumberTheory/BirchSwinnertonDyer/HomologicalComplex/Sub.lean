module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.MapsTo
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Subcomplexes by a predicate on graded subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Subobject

namespace HomologicalComplex
open _root_.HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] {I : Type*} {c : ComplexShape I}

/-- A family of subobjects forms a subcomplex. -/
def IsSub (K : HomologicalComplex C c) (S : ∀ i, Subobject (K.X i)) : Prop :=
  ∀ i j, MapsTo (K.d i j) (S i) (S j)

namespace IsSub
variable {K L : HomologicalComplex C c}
variable {S S' : ∀ i, Subobject (K.X i)} {T : ∀ i, Subobject (L.X i)}

lemma mk (h : ∀ i j, c.Rel i j → MapsTo (K.d i j) (S i) (S j)) : IsSub K S := by
  intro i j
  by_cases hij : c.Rel i j
  · exact h i j hij
  · rw [K.shape _ _ hij]
    exact MapsTo.zero _ _

lemma mkUp [AddRightCancelSemigroup I] [One I]
    {K : CochainComplex C I} {S : ∀ i, Subobject (K.X i)}
    (h : ∀ i, MapsTo (K.d i (i+1)) (S i) (S (i+1))) : IsSub K S :=
  .mk (by rintro i j rfl; exact h i)

lemma push (h : IsSub K S) (f : K ⟶ L) :
    IsSub L (fun i => (S i).push (f.f i)) :=
  fun i j => (h i j).sq_push (f.comm i j).symm

lemma pull (h : IsSub L T) (f : K ⟶ L) :
    IsSub K (fun i => (T i).pull (f.f i)) :=
  fun i j => (h i j).sq_pull (f.comm i j)

lemma top : IsSub K (fun _ => ⊤) := fun _ _ => .top _ _
lemma bot : IsSub K (fun _ => ⊥) := fun _ _ => .bot _ _

lemma sup (h : IsSub K S) (h' : IsSub K S') :
    IsSub K (fun i => S i ⊔ S' i) :=
  fun i j => (h i j).sup (h' i j)

lemma inf (h : IsSub K S) (h' : IsSub K S') :
    IsSub K (fun i => S i ⊓ S' i) :=
  fun i j => (h i j).inf (h' i j)

section
variable [BSD.SharedCat.SubobjectComplete C] {α : Sort*}
    {s : α → ∀ i, Subobject (K.X i)}

lemma iSup (h : ∀ a, IsSub K (s a)) : IsSub K (fun i => ⨆ a, s a i) :=
  fun i j => .iSup (fun a => h a i j)

lemma iInf (h : ∀ a, IsSub K (s a)) : IsSub K (fun i => ⨅ a, s a i) :=
  fun i j => .iInf (fun a => h a i j)

end

variable (h : IsSub K S)

/-- The subcomplex. -/
@[simps]
abbrev complex : HomologicalComplex C c where
  X i := S i
  d i j := (h i j).restrict
  shape i j e := by simp [← cancel_mono (S j).arrow, K.shape i j e]
  d_comp_d' i j k _ _ := by simp [← cancel_mono (S k).arrow]

@[simps]
def ι : h.complex ⟶ K where
  f i := (S i).arrow
  comm' i j _ := (h i j).restrict_arrow.symm

/-- The quotient complex. -/
@[simps]
abbrev quotient : HomologicalComplex C c where
  X i := (S i).quot
  d i j := (h i j).quot
  shape i j e := by simp [← cancel_epi (S i).proj, K.shape i j e]
  d_comp_d' i j k _ _ := by simp [← cancel_epi (S i).proj]

@[simps]
def π : K ⟶ h.quotient where
  f i := (S i).proj
  comm' i j _ := (h i j).proj_quot

@[reassoc (attr := simp)] lemma ι_π : h.ι ≫ h.π = 0 := by ext; simp

lemma isSES : IsSES h.ι h.π :=
  (shortExact_of_degreewise_shortExact (ShortComplex.mk h.ι h.π h.ι_π)
    (fun i => (IsSES.cokernel (S i).arrow).shortExact)).ses

instance : Mono h.ι := h.isSES.mono
instance : Epi h.π := h.isSES.epi

variable (k : IsSub L T) (f : K ⟶ L) (hf : ∀ i, MapsTo (f.f i) (S i) (T i))

@[simps]
def restrict : h.complex ⟶ k.complex where
  f i := (hf i).restrict
  comm' i j _ := MapsTo.restrict_sq (hf i) (k i j) (h i j) (hf j) (f.comm i j)

@[simps]
def quot : h.quotient ⟶ k.quotient where
  f i := (hf i).quot
  comm' i j _ := MapsTo.quot_sq (hf i) (k i j) (h i j) (hf j) (f.comm i j)

@[reassoc (attr := simp)]
lemma restrict_ι : h.restrict k f hf ≫ k.ι = h.ι ≫ f := by ext; simp

@[reassoc (attr := simp)]
lemma π_quot : h.π ≫ h.quot k f hf = f ≫ k.π := by ext; simp

instance [Mono f] : Mono (h.restrict k f hf) := mono_of_mono_fac (restrict_ι ..)
instance [Epi f] : Epi (h.quot k f hf) := epi_of_epi_fac (π_quot ..)

section
variable (h' : IsSub K S') (le : ∀ i, S i ≤ S' i)

def ofLE : h.complex ⟶ h'.complex :=
  h.restrict h' (𝟙 K) (fun i => MapsTo.of_le (le i))

@[simp] lemma ofLE_f (i) :
    (h.ofLE h' le).f i = Subobject.ofLE _ _ (le i) :=
  MapsTo.restrict_of_le (le i)

@[reassoc (attr := simp)] lemma ofLE_ι : h.ofLE h' le ≫ h'.ι = h.ι := by simp [ofLE]

instance : Mono (h.ofLE h' le) := mono_of_mono_fac (ofLE_ι ..)

end

section
variable (g : L ⟶ K) (hg : ∀ i, (S i).Factors (g.f i))
include hg

@[simps]
def lift : L ⟶ h.complex where
  f i := (S i).factorThru _ (hg i)
  comm' i j _ := by
    rw [← cancel_mono (S j).arrow]
    simp [g.comm]

@[reassoc (attr := simp)] lemma lift_ι : h.lift g hg ≫ h.ι = g := by ext; simp

instance [Mono g] : Mono (h.lift g hg) := mono_of_mono_fac (lift_ι ..)

end

section
variable (hzero : ∀ i, (S i).arrow ≫ f.f i = 0)

@[simps]
def desc : h.quotient ⟶ L where
  f i := cokernel.desc _ _ (hzero i)
  comm' i j _ := by
    rw [← cancel_epi (S i).proj]
    simp [f.comm]

@[reassoc (attr := simp)] lemma π_desc : h.π ≫ h.desc f hzero = f := by ext; simp

instance [Epi f] : Epi (h.desc f hzero) := epi_of_epi_fac (π_desc ..)

end

end IsSub
end HomologicalComplex

end OAI.NumberTheory.BirchSwinnertonDyer
