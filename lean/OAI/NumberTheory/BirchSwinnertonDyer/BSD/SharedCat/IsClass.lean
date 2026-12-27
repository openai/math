module
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Cohomology representatives on generalized elements

The assertion `IsClass x c` means: x is a cycle, representing c.
The bundled Prop is convenient for calculations with connecting maps,
exact functors, and projective sources.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {K L M : CochainComplex C ℤ} {P Q : C} {i : ℤ}

/-- The indicated element represents the class. -/
structure IsClass (x : P ⟶ K.X i) (c : P ⟶ K.homology i) : Prop where
  eqn : x ≫ K.pOpcycles i = c ≫ K.homologyι i

namespace IsClass

variable {x y : P ⟶ K.X i} {a b : P ⟶ K.homology i}

attribute [reassoc] eqn

lemma d (ha : IsClass x a) (j : ℤ) : x ≫ K.d i j = 0 := by
  rw [← p_fromOpcycles, ha.eqn_assoc]; simp

lemma unique (ha : IsClass x a) (hb : IsClass x b) : a = b := by
  rw [← cancel_mono (K.homologyι i), ← ha.eqn, ← hb.eqn]

lemma congr (ha : IsClass x a) (hb : IsClass y b) (h : x = y) : a = b :=
  ha.unique (h ▸ hb)

lemma of_cycles (z : P ⟶ K.cycles i) :
    IsClass (z ≫ K.iCycles i) (z ≫ K.homologyπ i) :=
  ⟨by simp only [Category.assoc, homology_π_ι]⟩

lemma of_zero (hx : x ≫ K.d i (i+1) = 0) :
    IsClass x (K.liftCycles x _ (by simp) hx ≫ K.homologyπ i) := by
  simpa using of_cycles (K.liftCycles x _ (by simp) hx)

lemma exists_class (hx : x ≫ K.d i (i+1) = 0) : ∃ a, IsClass x a := ⟨_, of_zero hx⟩

lemma boundary (j : ℤ) (y : P ⟶ K.X j) (i : ℤ) :
    IsClass (y ≫ K.d j i) 0 := ⟨by simp⟩

lemma zero (P : C) (K : CochainComplex C ℤ) (i : ℤ) :
    IsClass (0 : P ⟶ K.X i) 0 := ⟨by simp⟩

lemma add (ha : IsClass x a) (hb : IsClass y b) : IsClass (x+y) (a+b) :=
  ⟨by rw [Preadditive.add_comp, Preadditive.add_comp, ha.eqn, hb.eqn]⟩

lemma neg (ha : IsClass x a) : IsClass (-x) (-a) :=
  ⟨by rw [Preadditive.neg_comp, Preadditive.neg_comp, ha.eqn]⟩

lemma sub (ha : IsClass x a) (hb : IsClass y b) : IsClass (x-y) (a-b) :=
  _root_.sub_eq_add_neg x y ▸ _root_.sub_eq_add_neg a b ▸ ha.add hb.neg

lemma zsmul (ha : IsClass x a) (n : ℤ) : IsClass (n • x) (n • a) :=
  ⟨by rw [Preadditive.zsmul_comp, Preadditive.zsmul_comp, ha.eqn]⟩

lemma pre (ha : IsClass x a) (p : Q ⟶ P) : IsClass (p ≫ x) (p ≫ a) :=
  ⟨by rw [Category.assoc, Category.assoc, ha.eqn]⟩

lemma map (ha : IsClass x a) (f : K ⟶ L) :
    IsClass (x ≫ f.f i) (a ≫ homologyMap f i) :=
  ⟨by rw [Category.assoc, Category.assoc, homologyι_naturality,
        ← p_opcyclesMap, ha.eqn_assoc]⟩

lemma exists_repr (a : P ⟶ K.homology i) [Projective P] : ∃ x, IsClass x a :=
  ⟨_, ⟨Projective.factorThru_comp (a ≫ K.homologyι i) (K.pOpcycles i)⟩⟩

lemma exists_boundary [Projective P] (ha : IsClass x 0) (j : ℤ) (h : j+1 = i) :
    ∃ y : P ⟶ K.X j, y ≫ K.d j i = x := by
  subst i
  have e : ExactPair (K.d j (j+1)) (K.pOpcycles (j+1)) :=
    .of_isCokernel _ (K.opcyclesIsCokernel _ _ (by simp))
  exact ⟨_, e.exact.liftFromProjective_comp x (ha.eqn.trans (by simp))⟩

/-- The connecting map on representatives. -/
lemma δ (ha : IsClass x a) {f : L ⟶ M} {g : M ⟶ K} (e : IsSES f g)
    (y : P ⟶ M.X i) (hy : y ≫ g.f i = x)
    (z : P ⟶ L.X (i+1)) (hz : z ≫ f.f (i+1) = y ≫ M.d i (i+1)) :
    IsClass z (a ≫ e.δ i) := by
  have w := e.shortExact.δ_eq _ _ rfl x (ha.d _) y hy z hz (i+1+1) (by simp)
  rw [← Category.assoc] at w
  rw [ha.unique (of_zero (ha.d _))]
  exact w.symm ▸ of_zero _

lemma exists_δ (ha : IsClass x a) {f : L ⟶ M} {g : M ⟶ K} (e : IsSES f g)
    (y : P ⟶ M.X i) (hy : y ≫ g.f i = x) :
    ∃ z, IsClass z (a ≫ e.δ i) ∧ z ≫ f.f (i+1) = y ≫ M.d i (i+1) := by
  have hz := (e.f (i+1)).lift_f (y ≫ M.d i (i+1)) (by
    rw [Category.assoc, ← g.comm, ← Category.assoc, hy, ha.d])
  exact ⟨_, ha.δ e y hy _ hz, hz⟩

lemma cycles (ha : IsClass x a) :
    ∃ z : P ⟶ K.cycles i, z ≫ K.iCycles i = x ∧ z ≫ K.homologyπ i = a :=
  ⟨_, by simp, (of_zero (ha.d _)).unique ha⟩

end IsClass

lemma IsClass.cover (g : Q ⟶ K.X i) [Epi g] :
    ∃ (A : C) (a : A ⟶ K.homology i), Epi a ∧ ∃ x, IsClass (x ≫ g) a := by
  obtain ⟨A, π, _, x, hx⟩ := surjective_up_to_refinements_of_epi g (K.iCycles i)
  exact ⟨A, π ≫ K.homologyπ i, inferInstance, x, hx ▸ IsClass.of_cycles π⟩

lemma IsClass.isIso {x : P ⟶ K.X i} {a : P ⟶ K.homology i}
    (h : IsClass x a) (hx : IsIso x)
    (hf : K.d (i-1) i = 0) : IsIso a := by
  have hg : K.d i (i+1) = 0 := by rw [← cancel_epi x, h.d, comp_zero]
  have := K.isIso_pOpcycles _ _ (by simp) hf
  have := K.isIso_homologyι _ _ (by simp) hg
  rw [← isIso_comp_right_iff a (K.homologyι i), ← h.eqn]
  infer_instance

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
