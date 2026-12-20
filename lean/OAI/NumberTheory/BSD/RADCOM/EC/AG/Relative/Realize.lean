module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Relative.Vector

/-!
# Realization of vector families by bundles

Choose coordinates at local-ring points. These induce coordinates on
points over arbitrary products of local rings (using cartesian property
and finite projectivity), giving the grid action matrices. This defines
a bundle together with an isomorphism of families.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space

variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]
variable {X Y T : Space A}
variable {m : Type}
variable {ι κ : Type}
variable {U : Type} [CommRing U]

namespace LinFam.Vector

open Function Mat

variable {M : LinFam Y} (h : Vector M m)
variable {D : ι → Type} [∀ i, CommRing (D i)] [∀ i, IsLocalRing (D i)]

def coord [IsLocalRing R] (q : FiberPt Y R) : M q ≃ₗ[R] Matrix m Unit R :=
  (h.free q).some

/-- Coordinates after base change to a local ring. -/
def value [IsLocalRing S] (q : FiberPt Y R) (f : R →+* S) :
    M q →ₛₗ[f] Matrix m Unit S :=
  (h.coord (q.map f)).toLinearMap.comp (M.map q f)

lemma value_bc [IsLocalRing S] (q : FiberPt Y R) (f : R →+* S) : IsBC (h.value q f) :=
  ((h.bc q f).iff_bijective (h.coord _).toLinearMap (fun _ => rfl)).mpr (h.coord _).bijective

lemma value_comp [IsLocalRing U] (q : FiberPt Y R) (f : R →+* S) (g : S →+* U) (z : M q) :
    h.value (q.map f) g (M.map q f z) = h.value q (g.comp f) z :=
  congrArg (h.coord _) (M.map_comp q f g z).symm

lemma value_congr [IsLocalRing S] (q : FiberPt Y R) {f g : R →+* S} (e : f = g) (z : M q) :
    h.value q f z = h.value q g z := by subst g; rfl

section

variable (q : FiberPt Y (∀ i, D i))

/-- Coordinates over a product. -/
def valuePi : M q →ₗ[∀ i, D i] Matrix m Unit (∀ i, D i) where
  toFun z := Matrix.of fun j k i => h.value q (Pi.evalRingHom D i) z j k
  map_add' z w := Matrix.ext fun j k => funext fun i =>
    Matrix.ext_iff.mpr (_root_.map_add (h.value q (Pi.evalRingHom D i)) z w) j k
  map_smul' a z := Matrix.ext fun j k => funext fun i =>
    Matrix.ext_iff.mpr (map_smulₛₗ (h.value q (Pi.evalRingHom D i)) a z) j k

def coordPi : M q ≃ₗ[∀ i, D i] Matrix m Unit (∀ i, D i) :=
  .ofBijective (h.valuePi q) <| by
    let e : (∀ i, Matrix m Unit (D i)) ≃ Matrix m Unit (∀ i, D i) :=
      ⟨fun v => Matrix.of fun j k i => v i j k,
       fun M i => M.map (Pi.evalRingHom D i),
       fun _ => rfl, fun _ => rfl⟩
    let := h.finite q
    let := h.proj q
    exact e.bijective.comp (IsBC.bijective_of_pi _ (fun _ => h.value_bc q _))

lemma coordPi_proj (z : M q) (i : ι) :
    (h.coordPi q z).map (Pi.evalRingHom D i) = h.value q (Pi.evalRingHom D i) z := rfl

variable [IsLocalRing S] (f : (∀ i, D i) →+* S)

def actLin : Matrix m Unit (∀ i, D i) →ₛₗ[f] Matrix m Unit S :=
  (h.value q f).comp (h.coordPi q).symm.toLinearMap

variable [DecidableEq m]

def act : Matrix m m S := ofCols fun j => h.actLin q f (vecOne _ j)

variable [Fintype m]

lemma act_mul (z : M q) :
    h.act q f * (h.coordPi q z).map f = h.value q f z :=
  (ofCols_mul (h.actLin q f) _).trans
    (congrArg (h.value q f) ((h.coordPi q).symm_apply_apply z))

lemma act_eq (a : Matrix m m S)
    (ha : ∀ z, a * (h.coordPi q z).map f = h.value q f z) :
    h.act q f = a := by
  apply ext_vecOne
  intro j
  obtain ⟨z,hz⟩ := (h.coordPi q).surjective (vecOne _ j)
  rw [← map_vecOne f, ← hz, act_mul, ha]

lemma act_unit : IsUnit (h.act q f) :=
  unit_ofCols (u := h.actLin q f) <|
    (h.value_bc q f).comp ((IsBC.linear_iff _).mpr (h.coordPi q).symm.bijective)

lemma act_proj (i : ι) : h.act q (Pi.evalRingHom D i) = 1 :=
  h.act_eq _ _ _ fun _ => (Matrix.one_mul _).trans (h.coordPi_proj ..)

lemma act_comp {E : κ → Type} [∀ j, CommRing (E j)] [∀ j, IsLocalRing (E j)]
    (f : (∀ i, D i) →+* ∀ j, E j) (g : (∀ j, E j) →+* S)
    (a : Matrix m m (∀ j, E j))
    (ha : ∀ j, a.map (Pi.evalRingHom E j) = h.act q ((Pi.evalRingHom E j).comp f)) :
    h.act q (g.comp f) = h.act (q.map f) g * a.map g := by
  refine h.act_eq _ _ _ fun z => ?_
  have he (j) : (a * (h.coordPi q z).map f).map (Pi.evalRingHom E j) =
      (h.coordPi (q.map f) (M.map q f z)).map (Pi.evalRingHom E j) := by
    rw [Matrix.map_mul, ha, coordPi_proj, value_comp]
    exact h.act_mul q _ z
  have k : a * (h.coordPi q z).map f = h.coordPi (q.map f) (M.map q f z) :=
    Matrix.ext fun _ _ => funext fun j => Matrix.ext_iff.mpr (he j) _ _
  change _ * ((h.coordPi q z).map f).map g = _
  rw [Matrix.mul_assoc, ← Matrix.map_mul, k, act_mul, value_comp]

end

variable [Fintype m] [DecidableEq m]

def bundle : Bundle Y m where
  act t := h.act (.grid t.x) t.grid.toRingHom
  unit _ := h.act_unit ..
  proj _ i _ := h.act_proj _ i
  comp {ι κ R S T} f g x := by
    let a : Matrix m m (∀ j, S j) :=
      Matrix.of fun k l j => h.act (.grid x) (f j).toRingHom k l
    have e := h.act_comp (.grid x) (AlgHom.pi f).toRingHom g.toRingHom a (fun _ => rfl)
    rw [FiberPt.grid_map_pi] at e
    exact e

section

variable (q : FiberPt Y R)

def render (z : M q) : Matrix m Unit (pt R).Fn :=
  Mat.fn fun {S} _ => h.value q (algebraMap R S) z

lemma value_grid {S : ι → LR R} {T : LR R} (g : Grid S T) (z : M q) :
    h.value q (algebraMap R T) z =
      h.act (q.map (algebraMap R (∀ i, S i))) g.toRingHom *
        g.mat (fun i => h.value q (algebraMap R (S i)) z) := by
  let f := algebraMap R (∀ i, S i)
  have e : g.mat (fun i => h.value q (algebraMap R (S i)) z) =
      (h.coordPi (q.map f) (M.map q f z)).map g.toRingHom := by
    have k (i) : h.value q (algebraMap R (S i)) z =
        h.value (q.map f) (Pi.evalRingHom _ i) (M.map q f z) :=
      (h.value_comp q f (Pi.evalRingHom _ i) z).symm
    simp_rw [k]
    rfl
  rw [e, act_mul, value_comp]
  exact h.value_congr q (RingHom.ext fun _ => (g.commutes _).symm) z

lemma render_mem (z : M q) : h.render q z ∈ (q.vb h.bundle).sects := by
  rw [Bundle.mem_sects]
  intro _ t
  have k := h.value_grid q t.grid z
  rw [FiberPt.grid_test] at k
  exact k

def renderLinear : M q →ₗ[R] h.bundle.fam q where
  toFun z := ⟨_, h.render_mem q z⟩
  map_add' z w := Subtype.ext (Matrix.ext fun i j => Fn.ext _ _ fun {S} _ =>
    Matrix.ext_iff.mpr (_root_.map_add (h.value q (algebraMap R S)) z w) i j)
  map_smul' a z := Subtype.ext (Matrix.ext fun i j => Fn.ext _ _ fun {S} _ =>
    (Matrix.ext_iff.mpr (map_smulₛₗ (h.value q (algebraMap R S)) a z) i j).trans
      (algebraMap_smul S a _))

lemma renderLocal [IsLocalRing R] (z : M q) :
    h.bundle.coords q (h.renderLinear q z) = h.coord q z :=
  congrArg (h.coord q) (M.map_id q z)

end

def renderHom : M.Hom h.bundle.fam where
  app := h.renderLinear
  natural {_ S} _ _ q f z := Subtype.ext (Mat.fn_ext fun {T} _ =>
    (h.value_comp q f (algebraMap S T) z).symm)

lemma bijective_renderLocal [IsLocalRing R] (q : FiberPt Y R) :
    Bijective (h.renderLinear q) := by
  apply ((h.bundle.coords q).bijective.of_comp_iff' _).mp
  rw [show h.bundle.coords q ∘ h.renderLinear q = h.coord q from funext (h.renderLocal q)]
  exact (h.coord q).bijective

def renderIso : M.Iso h.bundle.fam :=
  h.renderHom.toIso (h.renderHom.bijective_of_local h.bc h.bundle.fam_vector.bc h.bijective_renderLocal)

include h

/-- Every vector family comes from a bundle. -/
theorem realize : ∃ V : Bundle Y m, Nonempty (V.fam.Iso M) :=
  ⟨h.bundle, ⟨h.renderIso.symm⟩⟩

end LinFam.Vector

end OAI.NumberTheory.BSD.RADCOM.AG
