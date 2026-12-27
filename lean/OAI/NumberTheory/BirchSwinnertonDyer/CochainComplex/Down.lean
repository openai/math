module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.Classes
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel

/-!
# Reindexing down a degree (without sign on differential)

* `down` takes degree `i+1` to degree `i`.
* We identify `loop (down.obj X)` with `X`, normalized with sign
  plus in degree 1.
* Given `φ : U ⟶ V` and `g : V ⟶ down.obj X` with zero composite,
  `mappingFiber.project` is a map from the fiber of `φ` to `X`. In
  degree 1, it is the second projection followed by `g.f 0`.
* Conversely `includeDown` provides a map to the fiber using
  `down.obj X ⟶ V`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- Reindex down one degree; **positive** differential. -/
def down : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj X :=
    { X := fun i => X.X (i+1)
      d := fun i j => X.d (i+1) (j+1)
      shape := by
        intro i j h
        apply X.shape
        change i+1+1 ≠ j+1
        change i+1 ≠ j at h
        omega
      d_comp_d' := fun _ _ _ _ _ => X.d_comp_d .. }
  map f :=
    { f := fun i => f.f (i+1)
      comm' := fun _ _ _ => f.comm .. }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace down

variable {X Y : CochainComplex C ℤ}

lemma obj_X (i : ℤ) : (down.obj X).X i = X.X (i+1) := rfl

lemma obj_d (i j : ℤ) : (down.obj X).d i j = X.d (i+1) (j+1) := rfl

lemma map_f (f : X ⟶ Y) (i : ℤ) : (down.map f).f i = f.f (i+1) := rfl

instance : (down (C := C)).Additive where
  map_add := rfl

instance (R : Type*) [Semiring R] [Linear R C] :
    (down (C := C)).Linear R where
  map_smul _ _ := rfl

lemma isSES_map {Z : CochainComplex C ℤ}
    {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g) :
    IsSES (down.map f) (down.map g) :=
  .of_f fun i => h.f (i+1)

/-- Alternating integer sign, positive in odd degree. -/
def sign (i : ℤ) : ℤ := if i % 2 = 1 then 1 else -1

@[simp] lemma sign_one : sign 1 = 1 := by decide

lemma sign_add_one (i : ℤ) : sign (i+1) = -sign i := by
  unfold sign; split_ifs <;> omega

lemma sign_sq (i : ℤ) : sign i * sign i = 1 := by
  unfold sign; split <;> decide

open mappingFiber
open scoped ZeroObject

def coeff (X : CochainComplex C ℤ) (i j : ℤ) (h : j + 1 = i) :
    (down.obj X).X j ⟶ X.X i :=
  sign i • eqToHom (congrArg X.X h)

lemma coeff_d (X : CochainComplex C ℤ) (i k j : ℤ) (h : i + 1 = k) (hj : j + 1 = i) :
    coeff X i j hj ≫ X.d i k =
      -((down.obj X).d j i ≫ coeff X k i h) := by
  subst k
  subst i
  change (sign (j+1) • 𝟙 (X.X (j+1))) ≫ X.d (j+1) (j+1+1) =
    -(X.d (j+1) (j+1+1) ≫ (sign (j+1+1) • 𝟙 _))
  simp [sign_add_one]

/-- Cancel loop after down. -/
def cancel (X : CochainComplex C ℤ) : loop (down.obj X) ⟶ X :=
  desc _ (fun _ => 0) (coeff X) (by intros; simp) (coeff_d X)

lemma cancel_f (X : CochainComplex C ℤ) (i j : ℤ) (h : j + 1 = i) :
    (cancel X).f i = snd _ i j h ≫ coeff X i j h := by
  apply mappingFiber.hom_ext' _ j h <;> simp [cancel]

lemma isIso_sign_smul {A B : C} (i : ℤ) (f : A ⟶ B) [IsIso f] :
    IsIso (sign i • f) :=
  ⟨sign i • inv f,
    by simp [← smul_assoc, sign_sq],
    by simp [← smul_assoc, sign_sq]⟩

instance (X : CochainComplex C ℤ) (i j : ℤ) (h : j + 1 = i) :
    IsIso (coeff X i j h) :=
  isIso_sign_smul _ (eqToHom (congrArg X.X h))

lemma isIso_loop_snd (X : CochainComplex C ℤ) (i j : ℤ) (h : j + 1 = i) :
    IsIso (snd (0 : 0 ⟶ X) i j h) := by
  refine ⟨inr _ i j h, ?_, inr_snd ..⟩
  apply mappingFiber.hom_ext _ j h
  · exact ((eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)).eq_of_tgt _ _
  · simp

instance (X : CochainComplex C ℤ) : IsIso (cancel X) := by
  have : ∀ i, IsIso ((cancel X).f i) := fun i => by
    rw [cancel_f X i (i-1) (by omega)]
    have := isIso_loop_snd (down.obj X) i (i-1) (by omega)
    infer_instance
  exact Hom.isIso_of_components _

@[reassoc]
lemma coeff_natural (f : X ⟶ Y) (i j : ℤ) (h : j + 1 = i) :
    (down.map f).f j ≫ coeff Y i j h =
      coeff X i j h ≫ f.f i := by
  subst i
  change f.f (j+1) ≫ (sign (j+1) • 𝟙 _) = (sign (j+1) • 𝟙 _) ≫ f.f (j+1)
  simp

@[reassoc]
lemma cancel_natural (f : X ⟶ Y) :
    loopMap (down.map f) ≫ cancel Y = cancel X ≫ f := by
  ext i
  rw [comp_f, comp_f, cancel_f Y i (i-1) (by omega), cancel_f X i (i-1) (by omega),
    loopMap, map_f_snd_assoc, coeff_natural, Category.assoc]

lemma cancel_inv_f (X : CochainComplex C ℤ) (i j : ℤ) (h : j + 1 = i) :
    (inv (cancel X)).f i =
      inv (coeff X i j h) ≫ inr _ i j h := by
  rw [← cancel_mono ((cancel X).f i), ← comp_f, IsIso.inv_hom_id, id_f,
    cancel_f X i j h]
  simp

lemma coeff_one (X : CochainComplex C ℤ) :
    coeff X 1 0 rfl = 𝟙 (X.X 1) := by
  change sign 1 • 𝟙 (X.X 1) = 𝟙 (X.X 1)
  simp

section
variable (X : CochainComplex C ℤ) (i j : ℤ) (h : i + 1 = j)

/-- Cohomology comparison, no sign on cycle representatives. -/
def cohom :
    (down.obj X).homology i ⟶ X.homology j :=
  sign j • (loopH _ i j h ≫ homologyMap (cancel X) j)

instance : IsIso (cohom X i j h) :=
  isIso_sign_smul _ _

@[reassoc]
lemma cohom_natural (f : X ⟶ Y) :
    homologyMap (down.map f) i ≫ cohom Y i j h =
      cohom X i j h ≫ homologyMap f j := by
  rw [cohom, cohom, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    loopH_natural_assoc, homologyMap_square (cancel_natural f), Category.assoc]

@[reassoc]
lemma clsHom_cohom {A : C} (x : A ⟶ (down.obj X).X i)
    (hx : x ≫ (down.obj X).d i (i+1) = 0) :
    (down.obj X).clsHom i x hx ≫ cohom X i (i+1) rfl =
      X.clsHom (i+1) x hx := by
  rw [cohom, Preadditive.comp_zsmul, clsHom_loopH_assoc, clsHom_homologyMap]
  rw [← cancel_mono (X.homologyι (i+1)), Preadditive.zsmul_comp,
    clsHom_homologyι, clsHom_homologyι,
    cancel_f X (i+1) i rfl, Category.assoc x, inr_snd_assoc]
  let z : A ⟶ X.X (i+1) := x
  change sign (i+1) • ((z ≫ (sign (i+1) • 𝟙 _)) ≫ X.pOpcycles (i+1)) =
    z ≫ X.pOpcycles (i+1)
  simp [← smul_assoc, sign_sq]

end

lemma quasiIso_map_iff (f : X ⟶ Y) : QuasiIso (down.map f) ↔ QuasiIso f := by
  rw [← quasiIso_loopMap_iff, ← quasiIso_iff_comp_right _ (cancel Y),
    cancel_natural, quasiIso_iff_comp_left]

instance (f : X ⟶ Y) [QuasiIso f] : QuasiIso (down.map f) :=
  (quasiIso_map_iff f).mpr inferInstance

end down

namespace mappingFiber

variable {U V X : CochainComplex C ℤ} (φ : U ⟶ V)

section
variable (g : V ⟶ down.obj X) (h : φ ≫ g = 0)

/-- Project via the second component, with alternating sign. -/
def project : mappingFiber φ ⟶ X :=
  cokernelMap φ g h ≫ down.cancel X

lemma quasiIso_project (e : IsSES φ g) : QuasiIso (project φ g e.zero) := by
  have := quasiIso_cokernelMap φ g e
  unfold project
  infer_instance

lemma project_f (i j : ℤ) (hj : j + 1 = i) :
    (project φ g h).f i =
      snd φ i j hj ≫ g.f j ≫ down.coeff X i j hj := by
  rw [project, cokernelMap, comp_f, down.cancel_f X i j hj, map_f_snd_assoc]

lemma project_f_one : (project φ g h).f 1 = snd φ 1 0 rfl ≫ g.f 0 := by
  rw [project_f _ _ _ 1 0 rfl, down.coeff_one, ← Category.assoc]
  exact Category.comp_id (snd φ 1 0 rfl ≫ g.f 0)

end

section
variable (b : down.obj X ⟶ V)

/-- Include into second component, with alternating sign. -/
def includeDown : X ⟶ mappingFiber φ :=
  inv (down.cancel X) ≫ loopMap b ≫ ι φ

lemma quasiIso_includeDown (hu : U.Acyclic) (hb : QuasiIso b) :
    QuasiIso (includeDown φ b) := by
  have := quasiIso_ι φ hu
  unfold includeDown loopMap
  infer_instance

lemma includeDown_f (i j : ℤ) (hj : j + 1 = i) :
    (includeDown φ b).f i =
      inv (down.coeff X i j hj) ≫ b.f j ≫ inr φ i j hj := by
  rw [includeDown, comp_f, comp_f, down.cancel_inv_f X i j hj, Category.assoc,
    loopMap, inr_map_f_assoc, inr_ι_f]

lemma includeDown_f_one :
    (includeDown φ b).f 1 = b.f 0 ≫ inr φ 1 0 rfl := by
  rw [includeDown_f _ _ 1 0 rfl]
  have h : inv (down.coeff X 1 0 rfl) = 𝟙 (X.X 1) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [down.coeff_one]
    exact Category.id_comp _
  rw [h]
  exact Category.id_comp (b.f 0 ≫ inr φ 1 0 rfl)

end

section
variable {U' V' X' : CochainComplex C ℤ}
  (φ' : U' ⟶ V') (u : U ⟶ U') (v : V ⟶ V')
  (w : u ≫ φ' = φ ≫ v) (x : X ⟶ X')

@[reassoc]
lemma project_natural (g : V ⟶ down.obj X) (h : φ ≫ g = 0)
    (g' : V' ⟶ down.obj X') (h' : φ' ≫ g' = 0)
    (hx : v ≫ g' = g ≫ down.map x) :
    map φ φ' u v w ≫ project φ' g' h' =
      project φ g h ≫ x := by
  rw [project, project, cokernelMap_natural_assoc φ g h φ' g' h' u v _ w hx,
    down.cancel_natural, Category.assoc]

@[reassoc]
lemma includeDown_natural (b : down.obj X ⟶ V) (b' : down.obj X' ⟶ V')
    (hx : down.map x ≫ b' = b ≫ v) :
    x ≫ includeDown φ' b' =
      includeDown φ b ≫ map φ φ' u v w := by
  rw [← cancel_epi (down.cancel X), ← Category.assoc, ← down.cancel_natural]
  simp only [includeDown, Category.assoc, IsIso.hom_inv_id_assoc, ι, loopMap,
    ← map_comp, zero_comp, Category.id_comp, Category.comp_id, hx]

end

@[reassoc]
lemma includeDown_project {X' : CochainComplex C ℤ} (x : X ⟶ X')
    (b : down.obj X ⟶ V) (g : V ⟶ down.obj X') (h : φ ≫ g = 0)
    (hx : b ≫ g = down.map x) :
    includeDown φ b ≫ project φ g h = x := by
  have hm : loopMap b ≫ ι φ ≫ cokernelMap φ g h = loopMap (down.map x) := by
    simp only [loopMap, ι, cokernelMap, ← map_comp, Category.id_comp, hx, zero_comp]
    congr
    exact (isZero_zero _).eq_of_src _ _
  rw [includeDown, project, Category.assoc, Category.assoc,
    ← Category.assoc (ι φ), ← Category.assoc (loopMap b), hm,
    down.cancel_natural, IsIso.inv_hom_id_assoc]

end mappingFiber
end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex
