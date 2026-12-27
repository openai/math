module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Total

/-!
# Change of cellular indices

Transfer along order isomorphisms simultaneously with reorientation of
cells and degree offset. The natural comparison with shifted complexes
incorporates a Koszul sign on cell degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive Limits

namespace BSD.SharedCat.Cell

variable {ι κ μ : Type*} [Preorder ι] [Preorder κ] [Preorder μ]

/-- Order-isomorphism of cells up to reorientation and uniform degree offset. -/
structure Change (c : Cell ι) (d : Cell κ) (a : ℤ) where
  e : ι ≃o κ
  sign : ι → ℤˣ
  deg : ∀ i, c.deg i + a = d.deg (e i)
  inc : ∀ i j, c.inc i j * (sign j : ℤ) = sign i * d.inc (e i) (e j)

namespace Change

variable {c : Cell ι} {d : Cell κ} {k : Cell μ} {a b : ℤ}

@[simps]
def refl (c : Cell ι) : Change c c 0 where
  e := OrderIso.refl _
  sign _ := 1
  deg _ := add_zero _
  inc _ _ := mul_comm _ _

@[simps]
def offset (c : Cell ι) (a : ℤ) : Change c (c.offset a) a where
  e := OrderIso.refl _
  sign _ := 1
  deg _ := rfl
  inc _ _ := mul_comm _ _

@[simps]
def reorient (c : Cell ι) (ε : ι → ℤˣ) : Change c (c.reorient ε) 0 where
  e := OrderIso.refl _
  sign i := (ε i)⁻¹
  deg _ := add_zero _
  inc i j := by rw [reorient_inc]; dsimp; rw [mul_assoc, Units.inv_mul_cancel_left]

variable (E : Change c d a)

@[simps]
def symm : Change d c (-a) where
  e := E.e.symm
  sign i := (E.sign (E.e.symm i))⁻¹
  deg i := by rw [← add_left_inj a, E.deg]; simp
  inc i j := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, E.inc, Units.inv_mul_cancel_left]; simp

@[simps]
def trans (F : Change d k b) : Change c k (a+b) where
  e := E.e.trans F.e
  sign i := E.sign i * F.sign (E.e i)
  deg i := by rw [← add_assoc, E.deg, F.deg]; rfl
  inc i j := by rw [Units.val_mul, Units.val_mul, ← mul_assoc, E.inc, mul_assoc, F.inc, ← mul_assoc]; rfl

/-- Reindexing functor. -/
abbrev functor : ι ⥤ κ := E.e.monotone.functor

@[simp] lemma functor_obj (i) : E.functor.obj i = E.e i := rfl

/-- Cell sign including Koszul correction for the offset. -/
def twist (i : ι) : ℤˣ := E.sign i * Int.negOnePow (c.deg i * a)

@[simp] lemma twist_zero (E : Change c d 0) (i : ι) : E.twist i = E.sign i := by simp [twist]

lemma mem_faces (i j) : i ∈ c.faces j ↔ E.e i ∈ d.faces (E.e j) := by
  rw [c.mem_faces, d.mem_faces,
    ← mul_ne_zero_iff_right (E.sign j).ne_zero, E.inc,
    mul_ne_zero_iff_left (E.sign i).ne_zero]

lemma inc_twist (i j) :
    (E.twist j : ℤ) * c.inc i j =
      (a.negOnePow : ℤ) * (d.inc (E.e i) (E.e j) * E.twist i) := by
  by_cases h : c.inc i j = 0
  · have h' := mt (E.mem_faces i j).mpr (by simp [h])
    simp only [d.mem_faces, not_not] at h'
    simp [h, h']
  rw [twist, twist, ← c.step h, add_mul, one_mul, Int.negOnePow_add, mul_comm _ (c.inc i j),
      Units.val_mul, ← mul_assoc, E.inc, Units.val_mul, Units.val_mul]
  ac_rfl

variable {C : Type*} [Category* C] [Preadditive C]

/-- Reindexed diagram, definitionally equal to `E.functor ⋙ X`. -/
abbrev pull {D : Type*} [Category* D] (X : κ ⥤ D) : ι ⥤ D :=
  { E.functor ⋙ X with
    obj i := X.obj (E.e i)
    map f := X.map (homOfLE (E.e.monotone (leOfHom f))) }

lemma δ_twist {A : C} (X : κ ⥤ C)
    (g : ∀ i, A ⟶ (E.pull X).obj i)
    (g' : ∀ j, A ⟶ X.obj j)
    (h : ∀ i, g' (E.e i) = (E.twist i : ℤ) • g i)
    (j) :
    (E.twist j : ℤ) • c.δ (E.pull X) g j =
      (a.negOnePow : ℤ) • d.δ X g' (E.e j) := by
  rw [δ, δ, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_equiv E.e.toEquiv (fun i => E.mem_faces i j) (fun i hi => ?_)
  let hij := c.le (c.mem_faces.mp hi)
  change _ = (a.negOnePow : ℤ) • (g' (E.e i) ≫ d.edge X (E.e i) (E.e j))
  rw [h, c.edge_of_le _ hij, d.edge_of_le _ (E.e.monotone hij),
      comp_zsmul, comp_zsmul, zsmul_comp, smul_smul, E.inc_twist, mul_smul, mul_smul]

abbrev pullMap {D : Type*} [Category* D] {X Y : κ ⥤ D} (f : X ⟶ Y) :
    E.pull X ⟶ E.pull Y where
  app i := f.app (E.e i)
  naturality _ _ _ := f.naturality _

section Cochain
variable [c.HasCochain C] [d.HasCochain C] (X : κ ⥤ C)

def termHom (n m : ℤ) :
    (c.cochain (E.pull X)).X n ⟶ (d.cochain X).X m :=
  d.lift X m fun j _ =>
    (E.e.toEquiv.piCongrLeft (fun j => _ ⟶ X.obj j))
      (fun i => (E.twist i : ℤ) • c.π (E.pull X) n i) j

def termInv (n m : ℤ) :
    (d.cochain X).X m ⟶ (c.cochain (E.pull X)).X n :=
  c.lift (E.pull X) n fun i _ => (E.twist i : ℤ) • d.π X m (E.e i)

@[reassoc] lemma termHom_π {n m} (h : n + a = m) (i) :
    E.termHom X n m ≫ d.π X m (E.e i) = (E.twist i : ℤ) • c.π (E.pull X) n i := by
  by_cases hi : d.deg (E.e i) = m
  · rw [termHom, lift_π _ _ _ _ hi]
    exact Equiv.piCongrLeft_apply_apply ..
  · rw [π_zero _ _ hi, π_zero _ _ (by rw [← E.deg, ← h] at hi; omega), comp_zero, smul_zero]

@[reassoc] lemma termInv_π {n m} (h : n + a = m) (i) :
    E.termInv X n m ≫ c.π (E.pull X) n i = (E.twist i : ℤ) • d.π X m (E.e i) := by
  by_cases hi : c.deg i = n
  · rw [termInv, lift_π _ _ _ _ hi]
  · rw [π_zero _ _ hi, π_zero _ _ (by rw [← E.deg, ← h]; omega), comp_zero, smul_zero]

/-- Comparison, term by term. -/
def termIso (n m : ℤ) (h : n + a = m) :
    (c.cochain (E.pull X)).X n ≅ (d.cochain X).X m where
  hom := E.termHom X n m
  inv := E.termInv X n m
  hom_inv_id := by
    apply c.π_ext
    intro i _
    rw [Category.assoc, Category.id_comp, termInv_π _ _ h, comp_zsmul, termHom_π _ _ h,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  inv_hom_id := by
    apply d.π_ext
    intro j _
    obtain ⟨i,rfl⟩ := E.e.surjective j
    rw [Category.assoc, Category.id_comp, termHom_π _ _ h, comp_zsmul, termInv_π _ _ h,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

lemma termHom_comm {n m n' m'} (h : n + a = m) (h' : n' + a = m') :
    E.termHom X n m ≫ ((a.negOnePow : ℤ) • (d.cochain X).d m m') =
      (c.cochain (E.pull X)).d n n' ≫ E.termHom X n' m' := by
  by_cases r : n + 1 = n'
  · obtain rfl : m + 1 = m' := by omega
    subst n'
    apply d.π_ext
    intro j _
    obtain ⟨i,rfl⟩ := E.e.surjective j
    rw [Category.assoc, zsmul_comp, comp_zsmul, d_π, comp_δ,
      Category.assoc, termHom_π _ _ h', comp_zsmul, d_π]
    exact (E.δ_twist X _ _ (E.termHom_π X h) i).symm
  · rw [HomologicalComplex.shape, HomologicalComplex.shape]
    · simp
    · exact r
    · change m + 1 ≠ m'; omega

lemma termHom_naturality {X Y : κ ⥤ C} (f : X ⟶ Y) {n m} (h : n + a = m) :
    (c.cochainMap (E.pullMap f)).f n ≫ E.termHom Y n m =
      E.termHom X n m ≫ (d.cochainMap f).f m := by
  apply d.π_ext
  intro j _
  obtain ⟨i,rfl⟩ := E.e.surjective j
  rw [Category.assoc, termHom_π _ _ h, comp_zsmul, cochainMap_π,
    Category.assoc, cochainMap_π, ← Category.assoc, termHom_π _ _ h, zsmul_comp]

/-- Cochains on the reindexed diagram are shifted cochains. -/
def cochainIso : c.cochain (E.pull X) ≅ (d.cochain X)⟦a⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun n => E.termIso X n (n+a) rfl)
    (fun _ _ _ => E.termHom_comm X rfl rfl)

lemma cochainIso_hom_f (n) : (E.cochainIso X).hom.f n = E.termHom X n (n+a) := rfl
lemma cochainIso_inv_f (n) : (E.cochainIso X).inv.f n = E.termInv X n (n+a) := rfl

@[reassoc] lemma cochainIso_naturality {X Y : κ ⥤ C} (f : X ⟶ Y) :
    c.cochainMap (E.pullMap f) ≫ (E.cochainIso Y).hom =
      (E.cochainIso X).hom ≫ (d.cochainMap f)⟦a⟧' := by
  ext n
  exact E.termHom_naturality f rfl

section
variable (E : Change c d 0) (X : κ ⥤ C)

/-- Cochain comparison without shift. -/
def cochainIso₀ : c.cochain (E.pull X) ≅ d.cochain X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => E.termIso X n n (add_zero n))
    (fun n m _ => by
      have h := E.termHom_comm X (add_zero n) (add_zero m)
      rw [Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact h)

@[reassoc] lemma cochainIso₀_hom_π (n i) :
    (E.cochainIso₀ X).hom.f n ≫ d.π X n (E.e i) =
      (E.sign i : ℤ) • c.π (E.pull X) n i := by
  rw [← E.twist_zero]
  exact E.termHom_π X (add_zero _) i

@[reassoc] lemma cochainIso₀_inv_π (n i) :
    (E.cochainIso₀ X).inv.f n ≫ c.π (E.pull X) n i =
      (E.sign i : ℤ) • d.π X n (E.e i) := by
  rw [← E.twist_zero]
  exact E.termInv_π X (add_zero _) i

@[reassoc] lemma cochainIso₀_naturality {X Y : κ ⥤ C} (f : X ⟶ Y) :
    c.cochainMap (E.pullMap f) ≫ (E.cochainIso₀ Y).hom =
      (E.cochainIso₀ X).hom ≫ d.cochainMap f := by
  ext n
  exact E.termHom_naturality f (add_zero _)

end
end Cochain

lemma Δ_twist {A : C} (X : ChDiagram κ C)
    (g : ∀ q i, A ⟶ ((E.pull X).obj i).X q)
    (g' : ∀ q j, A ⟶ (X.obj j).X q)
    (h : ∀ q i, g' q (E.e i) = (E.twist i : ℤ) • g q i)
    (q j) :
    (E.twist j : ℤ) • c.Δ (E.pull X) g q j =
      (a.negOnePow : ℤ) • d.Δ X g' q (E.e j) := by
  rw [Δ, Δ, smul_add, smul_add]
  apply congrArg₂ (· + ·)
  · exact E.δ_twist (X ⋙ HomologicalComplex.eval C _ q) (g q) (g' q) (h q) j
  · rw [h, zsmul_comp, ← E.deg, add_comm, Int.negOnePow_add,
      smul_smul (a.negOnePow : ℤ), ← Units.val_mul, ← mul_assoc, Int.units_mul_self,
      one_mul, smul_comm]

section Total
variable [HasLimitsOfShape (Discrete ι) C] [HasLimitsOfShape (Discrete κ) C] (X : ChDiagram κ C)

def totalTermHom (n m : ℤ) :
    (c.total (E.pull X)).X n ⟶ (d.total X).X m :=
  d.totalLift X m fun q j _ =>
    (E.e.toEquiv.piCongrLeft (fun j => _ ⟶ (X.obj j).X q))
      (fun i => (E.twist i : ℤ) • c.totalπ (E.pull X) n q i) j

def totalTermInv (n m : ℤ) :
    (d.total X).X m ⟶ (c.total (E.pull X)).X n :=
  c.totalLift (E.pull X) n fun q i _ => (E.twist i : ℤ) • d.totalπ X m q (E.e i)

@[reassoc] lemma totalTermHom_totalπ {n m} (h : n + a = m) (q i) :
    E.totalTermHom X n m ≫ d.totalπ X m q (E.e i) = (E.twist i : ℤ) • c.totalπ (E.pull X) n q i := by
  by_cases hi : m - d.deg (E.e i) = q
  · rw [totalTermHom, totalLift_totalπ _ _ _ _ _ hi]
    exact Equiv.piCongrLeft_apply_apply ..
  · rw [totalπ_zero _ _ hi, totalπ_zero _ _ (by rw [← E.deg, ← h] at hi; omega), comp_zero, smul_zero]

@[reassoc] lemma totalTermInv_totalπ {n m} (h : n + a = m) (q i) :
    E.totalTermInv X n m ≫ c.totalπ (E.pull X) n q i = (E.twist i : ℤ) • d.totalπ X m q (E.e i) := by
  by_cases hi : n - c.deg i = q
  · rw [totalTermInv, totalLift_totalπ _ _ _ _ _ hi]
  · rw [totalπ_zero _ _ hi, totalπ_zero _ _ (by rw [← E.deg, ← h]; omega), comp_zero, smul_zero]

/-- Comparison, term by term. -/
def totalTermIso (n m : ℤ) (h : n + a = m) :
    (c.total (E.pull X)).X n ≅ (d.total X).X m where
  hom := E.totalTermHom X n m
  inv := E.totalTermInv X n m
  hom_inv_id := by
    apply c.totalπ_ext
    intro q i _
    rw [Category.assoc, Category.id_comp, totalTermInv_totalπ _ _ h, comp_zsmul, totalTermHom_totalπ _ _ h,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  inv_hom_id := by
    apply d.totalπ_ext
    intro q j _
    obtain ⟨i,rfl⟩ := E.e.surjective j
    rw [Category.assoc, Category.id_comp, totalTermHom_totalπ _ _ h, comp_zsmul, totalTermInv_totalπ _ _ h,
      smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

lemma totalTermHom_comm {n m n' m'} (h : n + a = m) (h' : n' + a = m') :
    E.totalTermHom X n m ≫ ((a.negOnePow : ℤ) • (d.total X).d m m') =
      (c.total (E.pull X)).d n n' ≫ E.totalTermHom X n' m' := by
  by_cases r : n + 1 = n'
  · obtain rfl : m + 1 = m' := by omega
    subst n'
    apply d.totalπ_ext
    intro q j _
    obtain ⟨i,rfl⟩ := E.e.surjective j
    rw [Category.assoc, zsmul_comp, comp_zsmul, d_totalπ, comp_Δ,
      Category.assoc, totalTermHom_totalπ _ _ h', comp_zsmul, d_totalπ]
    exact (E.Δ_twist X _ _ (E.totalTermHom_totalπ X h) q i).symm
  · rw [HomologicalComplex.shape, HomologicalComplex.shape]
    · simp
    · exact r
    · change m + 1 ≠ m'; omega

lemma totalTermHom_naturality {X Y : ChDiagram κ C} (f : X ⟶ Y) {n m} (h : n + a = m) :
    (c.totalMap (E.pullMap f)).f n ≫ E.totalTermHom Y n m =
      E.totalTermHom X n m ≫ (d.totalMap f).f m := by
  apply d.totalπ_ext
  intro q j _
  obtain ⟨i,rfl⟩ := E.e.surjective j
  rw [Category.assoc, totalTermHom_totalπ _ _ h, comp_zsmul, totalMap_totalπ,
    Category.assoc, totalMap_totalπ, ← Category.assoc, totalTermHom_totalπ _ _ h, zsmul_comp]

/-- Totals on the reindexed diagram are shifted totals. -/
def totalIso : c.total (E.pull X) ≅ (d.total X)⟦a⟧ :=
  HomologicalComplex.Hom.isoOfComponents (fun n => E.totalTermIso X n (n+a) rfl)
    (fun _ _ _ => E.totalTermHom_comm X rfl rfl)

lemma totalIso_hom_f (n) : (E.totalIso X).hom.f n = E.totalTermHom X n (n+a) := rfl
lemma totalIso_inv_f (n) : (E.totalIso X).inv.f n = E.totalTermInv X n (n+a) := rfl

@[reassoc] lemma totalIso_naturality {X Y : ChDiagram κ C} (f : X ⟶ Y) :
    c.totalMap (E.pullMap f) ≫ (E.totalIso Y).hom =
      (E.totalIso X).hom ≫ (d.totalMap f)⟦a⟧' := by
  ext n
  exact E.totalTermHom_naturality f rfl

section
variable (E : Change c d 0) (X : ChDiagram κ C)

/-- Total comparison without shift. -/
def totalIso₀ : c.total (E.pull X) ≅ d.total X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => E.totalTermIso X n n (add_zero n))
    (fun n m _ => by
      have h := E.totalTermHom_comm X (add_zero n) (add_zero m)
      rw [Int.negOnePow_zero, Units.val_one, one_smul] at h
      exact h)

@[reassoc] lemma totalIso₀_hom_totalπ (n q i) :
    (E.totalIso₀ X).hom.f n ≫ d.totalπ X n q (E.e i) =
      (E.sign i : ℤ) • c.totalπ (E.pull X) n q i := by
  rw [← E.twist_zero]
  exact E.totalTermHom_totalπ X (add_zero _) q i

@[reassoc] lemma totalIso₀_inv_totalπ (n q i) :
    (E.totalIso₀ X).inv.f n ≫ c.totalπ (E.pull X) n q i =
      (E.sign i : ℤ) • d.totalπ X n q (E.e i) := by
  rw [← E.twist_zero]
  exact E.totalTermInv_totalπ X (add_zero _) q i

@[reassoc] lemma totalIso₀_naturality {X Y : ChDiagram κ C} (f : X ⟶ Y) :
    c.totalMap (E.pullMap f) ≫ (E.totalIso₀ Y).hom =
      (E.totalIso₀ X).hom ≫ d.totalMap f := by
  ext n
  exact E.totalTermHom_naturality f (add_zero _)

end
end Total

end Change
end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
