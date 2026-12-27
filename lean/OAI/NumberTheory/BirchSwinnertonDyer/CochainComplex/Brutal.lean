module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ComplexesBasic

/-!
# Brutal truncation of cochain complexes

The more general `brutal` operation retains arbitrary degrees and
kills the rest. For upper/lower rays have inclusion/projection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open CategoryTheory Category Limits HomologicalComplex ZeroObject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ) (p : ℤ → Prop)

namespace Brutal

open Classical in
def obj (i : ℤ) := if p i then K.X i else (0 : C)

open Classical in
def inc (i : ℤ) : obj K p i ⟶ K.X i :=
  if h : p i then eqToHom (_root_.ite_eq_left h) else 0

open Classical in
def proj (i : ℤ) : K.X i ⟶ obj K p i :=
  if h : p i then eqToHom (_root_.ite_eq_left h).symm else 0

lemma pin (i : ℤ) (h : p i) : proj K p i ≫ inc K p i = 𝟙 _ := by simp [proj, inc, h]

end Brutal

open Brutal

def brutal : CochainComplex C ℤ where
  X := obj K p
  d i j := inc K p i ≫ K.d i j ≫ proj K p j
  shape i j h := by simp [K.shape i j h]
  d_comp_d' i j k _ _ := by
    by_cases h : p j
    · rw [assoc, assoc, ← assoc (proj K p j), pin _ _ _ h]; simp
    · simp [proj, h]

def bin (i : ℤ) : (K.brutal p).X i ⟶ K.X i := inc K p i
def bout (i : ℤ) : K.X i ⟶ (K.brutal p).X i := proj K p i

lemma isZero_brutal (i : ℤ) (h : ¬p i) : IsZero ((K.brutal p).X i) := by
  change IsZero (obj K p i)
  simpa [obj, h] using isZero_zero C

@[reassoc]
lemma bout_bin (i : ℤ) (h : p i) : K.bout p i ≫ K.bin p i = 𝟙 _ := pin _ _ _ h

@[reassoc (attr := simp)]
lemma bin_bout (i : ℤ) : K.bin p i ≫ K.bout p i = 𝟙 _ := by
  by_cases h : p i
  · change inc K p i ≫ proj K p i = 𝟙 _
    simp [inc, proj, h]
  exact (K.isZero_brutal p i h).eq_of_src _ _

instance (i : ℤ) : Mono (K.bin p i) := mono_of_mono_fac (K.bin_bout p i)
instance (i : ℤ) : Epi (K.bout p i) := epi_of_epi_fac (K.bin_bout p i)

lemma brutal_d (i j : ℤ) :
    (K.brutal p).d i j = K.bin p i ≫ K.d i j ≫ K.bout p j := rfl

@[reassoc]
lemma d_bin (i j : ℤ) (h : p j) :
    (K.brutal p).d i j ≫ K.bin p j = K.bin p i ≫ K.d i j := by
  rw [brutal_d, assoc, assoc, K.bout_bin _ _ h, comp_id]

@[reassoc]
lemma bout_d (i j : ℤ) (h : p i) :
    K.bout p i ≫ (K.brutal p).d i j = K.d i j ≫ K.bout p j := by
  rw [brutal_d, K.bout_bin_assoc _ _ h]

@[simps]
def brutalXIso (i : ℤ) (h : p i) : (K.brutal p).X i ≅ K.X i where
  hom := K.bin p i
  inv := K.bout p i
  inv_hom_id := K.bout_bin _ _ h

section
variable {K} {L M : CochainComplex C ℤ} (f : K ⟶ L) (g : L ⟶ M)

def brutalMap : K.brutal p ⟶ L.brutal p where
  f i := K.bin p i ≫ f.f i ≫ L.bout p i
  comm' i j _ := by
    by_cases hi : p i
    · by_cases hj : p j
      · rw [assoc, assoc, L.bout_d _ _ _ hi, K.d_bin_assoc _ _ _ hj, f.comm_assoc]
      exact (L.isZero_brutal p j hj).eq_of_tgt _ _
    exact (K.isZero_brutal p i hi).eq_of_src _ _

@[reassoc]
lemma brutalMap_bin (i : ℤ) :
    (brutalMap p f).f i ≫ L.bin p i = K.bin p i ≫ f.f i := by
  by_cases h : p i
  · rw [brutalMap]; dsimp
    rw [assoc, assoc, L.bout_bin _ _ h, comp_id]
  exact (K.isZero_brutal p i h).eq_of_src _ _

@[reassoc]
lemma bout_brutalMap (i : ℤ) :
    K.bout p i ≫ (brutalMap p f).f i = f.f i ≫ L.bout p i := by
  by_cases h : p i
  · exact K.bout_bin_assoc p i h _
  exact (L.isZero_brutal p i h).eq_of_tgt _ _

lemma brutalMap_id : brutalMap p (𝟙 K) = 𝟙 _ := by
  ext i; rw [← cancel_mono (K.bin p i), brutalMap_bin, id_f, id_f, comp_id, id_comp]

lemma brutalMap_comp : brutalMap p (f ≫ g) = brutalMap p f ≫ brutalMap p g := by
  ext i
  rw [← cancel_mono (M.bin p i), brutalMap_bin,
    comp_f, comp_f, assoc, brutalMap_bin, brutalMap_bin_assoc]

end

variable (n : ℤ)

abbrev brutalGE := K.brutal (n ≤ ·)
abbrev brutalLT := K.brutal (· < n)

instance : (K.brutalGE n).IsStrictlyGE n :=
  (isStrictlyGE_iff ..).mpr (fun _ h => K.isZero_brutal _ _ (not_le.mpr h))
instance : (K.brutalLT n).IsStrictlyLE (n-1) :=
  (isStrictlyLE_iff ..).mpr (fun _ h => K.isZero_brutal _ _ (by omega))

@[simps]
def ιBrutalGE : K.brutalGE n ⟶ K where
  f := K.bin _
  comm' i _ h := by
    cases h
    by_cases hi : n ≤ i
    · exact (K.d_bin _ _ _ (by omega)).symm
    exact (K.isZero_brutal _ _ hi).eq_of_src _ _

@[simps]
def πBrutalLT : K ⟶ K.brutalLT n where
  f := K.bout _
  comm' i _ h := by
    cases h
    by_cases hi : i+1 < n
    · exact K.bout_d _ _ _ (by omega)
    exact (K.isZero_brutal (· < n) _ hi).eq_of_tgt _ _

instance (i : ℤ) : Mono ((K.ιBrutalGE n).f i) := by rw [ιBrutalGE_f]; infer_instance
instance (i : ℤ) : Epi ((K.πBrutalLT n).f i) := by rw [πBrutalLT_f]; infer_instance

instance : Mono (K.ιBrutalGE n) := by
  constructor; intro Z g g' h
  ext i
  rw [← cancel_mono ((K.ιBrutalGE n).f i), ← comp_f, ← comp_f, h]
instance : Epi (K.πBrutalLT n) := by
  constructor; intro Z g g' h
  ext i
  rw [← cancel_epi ((K.πBrutalLT n).f i), ← comp_f, ← comp_f, h]

lemma isIso_ιBrutalGE_f (i : ℤ) (h : n ≤ i) : IsIso ((K.ιBrutalGE n).f i) :=
  (K.brutalXIso (n ≤ ·) i h).isIso_hom
lemma isIso_πBrutalLT_f (i : ℤ) (h : i < n) : IsIso ((K.πBrutalLT n).f i) :=
  (K.brutalXIso (· < n) i h).isIso_inv

variable {K} {L : CochainComplex C ℤ} (f : K ⟶ L)

@[reassoc]
lemma brutalMap_ιBrutalGE :
    brutalMap (n ≤ ·) f ≫ L.ιBrutalGE n = K.ιBrutalGE n ≫ f := by
  ext i; exact brutalMap_bin (n ≤ ·) f i

@[reassoc]
lemma πBrutalLT_brutalMap :
    K.πBrutalLT n ≫ brutalMap (· < n) f = f ≫ L.πBrutalLT n := by
  ext i; exact bout_brutalMap (· < n) f i

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
