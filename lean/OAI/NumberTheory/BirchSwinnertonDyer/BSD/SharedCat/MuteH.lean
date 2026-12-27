module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Mute
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.IsClass
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Cohomology of muted cellular total
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits _root_.HomologicalComplex HomologicalComplex

namespace BSD.SharedCat

namespace Parts

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C]
  {X Y : I → C} {A : C}

/-- Transport summands. -/
@[simps]
def replace (p : Parts X A) (e : ∀ i, X i ≅ Y i) : Parts Y A where
  ι i := (e i).inv ≫ p.ι i
  π i := p.π i ≫ (e i).hom
  ι_π i := by simp
  ι_π_ne h := by simp [p.ι_π_ne_assoc h]
  sum_id := ⟨p.support, by simpa using p.total_support⟩

end Parts

variable {C : Type*} [Category* C] [Abelian C]

def unshiftH (K : CochainComplex C ℤ) (s n q : ℤ) (h : n+s=q) :
    (K⟦s⟧).homology n ≅ K.homology q :=
  (CochainComplex.ShiftSequence.shiftIso C s n q (by omega)).app K

set_option backward.isDefEq.respectTransparency false

lemma IsClass.unshift {K : CochainComplex C ℤ} {P : C} {s n : ℤ}
    {x : P ⟶ (K⟦s⟧).X n} {a : P ⟶ (K⟦s⟧).homology n}
    (ha : IsClass x a) :
    IsClass (K := K) (i := n+s) x (a ≫ (unshiftH K s n (n+s) rfl).hom) := by
  have h := K.liftCycles_shift_homologyπ x (n+1) (by simp) (ha.d _)
    (n+s) (add_comm s n) (n+s+1) (by simp)
  rw [← ha.unique (of_zero (ha.d _)), ← assoc] at h
  let y : P ⟶ K.X (n+s) := x ≫ (K.shiftFunctorObjXIso s n (n+s) rfl).hom
  change a = (K.liftCycles y _ _ _ ≫ _) ≫ (unshiftH K s n (n+s) rfl).inv at h
  have hy : y = x := comp_id _
  rw [← hy, h, assoc, Iso.inv_hom_id, comp_id]
  exact of_zero _

lemma IsClass.shift {K : CochainComplex C ℤ} {P : C} {s n : ℤ}
    {x : P ⟶ K.X (n+s)} {a : P ⟶ K.homology (n+s)}
    (ha : IsClass x a) :
    IsClass (K := K⟦s⟧) (i := n) x (a ≫ (unshiftH K s n (n+s) rfl).inv) := by
  obtain ⟨b, hb⟩ := exists_class (K := K⟦s⟧) (i := n) (x := x) (by
    rw [CochainComplex.shiftFunctor_obj_d', Linear.comp_units_smul, ha.d, smul_zero])
  rwa [ha.unique hb.unshift, assoc, Iso.hom_inv_id, comp_id]

namespace Cell.Mute

variable {I : Type*} [Preorder I] [Finite I] {c : Cell I}
  {X : ChDiagram I C} (h : c.Mute X)

/-- Cohomology decomposition by cells. -/
def hParts (n : ℤ) :
    Parts (fun t : c.Term n => (X.obj t.i).homology t.q) ((c.total X).homology n) :=
  ((h.parts.map (homologyFunctor _ _ n)).reindex (c.termEquiv n)).replace
    (fun t => unshiftH (X.obj t.i) (-c.deg t.i) n t.q (by have := t.ok; omega))

def hπ (n q) (i) (hi : n - c.deg i = q) :
    (c.total X).homology n ⟶ (X.obj i).homology q :=
  (h.hParts n).π ⟨i,q,hi⟩

def hι (n q) (i) (hi : n - c.deg i = q) :
    (X.obj i).homology q ⟶ (c.total X).homology n :=
  (h.hParts n).ι ⟨i,q,hi⟩

variable {n : ℤ} {P : C}

lemma proj {x : P ⟶ (c.total X).X n} {a : P ⟶ (c.total X).homology n}
    (ha : IsClass x a) (q i hi) :
    IsClass (x ≫ c.totalπ X n q i) (a ≫ h.hπ n q i hi) := by
  subst q
  have w := (ha.map (h.π i)).unshift
  rw [assoc] at w
  exact w

lemma incl {i q} {x : P ⟶ (X.obj i).X q} {a : P ⟶ (X.obj i).homology q}
    (ha : IsClass x a) (hi : n - c.deg i = q) :
    IsClass (x ≫ c.totalι X n q i) (a ≫ h.hι n q i hi) := by
  subst q
  have w := (ha.shift (n := n) (s := -c.deg i)).map (h.ι i)
  rw [assoc] at w
  exact w

lemma of_proj {x : P ⟶ (c.total X).X n} {a : P ⟶ (c.total X).homology n}
    (ha : ∀ q i hi, IsClass (x ≫ c.totalπ X n q i) (a ≫ h.hπ n q i hi)) :
    IsClass x a := by
  have hx (i) : (x ≫ (h.π i).f n) ≫ ((X.obj i)⟦-c.deg i⟧).d n (n+1) = 0 :=
    ((ha _ i rfl).shift (n := n) (s := -c.deg i)).d _
  obtain ⟨b,hb⟩ := IsClass.exists_class (x := x) (by
    apply totalπ_ext
    rintro _ i rfl
    rw [zero_comp, assoc]
    exact (congrArg (fun g => x ≫ g) ((h.π i).comm _ _).symm).trans
      ((assoc ..).symm.trans (hx i)))
  have : a = b :=
    (h.hParts n).π_ext (fun t =>
      (ha _ _ t.ok).unique (h.proj hb _ _ t.ok))
  rwa [this]

@[reassoc]
lemma proj_naturality {Y : ChDiagram I C} (h' : c.Mute Y) (f : X ⟶ Y) (n q i hi) :
    homologyMap (c.totalMap f) n ≫ h'.hπ n q i hi =
      h.hπ n q i hi ≫ homologyMap (f.app i) q := by
  obtain ⟨_, a, _, x, hx⟩ := IsClass.cover (𝟙 ((c.total X).X n))
  rw [← cancel_epi a, ← assoc, ← assoc]
  -- normalize associativity
  exact (h'.proj (hx.map _) q i hi).congr ((h.proj hx q i hi).map _) (by
    simp only [assoc, totalMap_totalπ])

@[reassoc]
lemma incl_naturality {Y : ChDiagram I C} (h' : c.Mute Y) (f : X ⟶ Y) (n q i hi) :
    h.hι n q i hi ≫ homologyMap (c.totalMap f) n =
      homologyMap (f.app i) q ≫ h'.hι n q i hi := by
  obtain ⟨_, a, _, x, hx⟩ := IsClass.cover (𝟙 ((X.obj i).X q))
  rw [← cancel_epi a, ← assoc, ← assoc]
  exact ((h.incl hx hi).map _).congr (h'.incl (hx.map _) hi) (by
    simp only [assoc, totalι_totalMap])

end Cell.Mute
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
