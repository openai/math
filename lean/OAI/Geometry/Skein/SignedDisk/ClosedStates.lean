import OAI.Geometry.Skein.SignedDisk.Homology
import OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-!
Evaluation on cycles identifies the closed web sector with cube homology and intertwines movie maps
and gluing.
-/

namespace OAI.Geometry.Skein.SignedDisk.ClosedStates

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open SignedDisk
open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord

section
open scoped DirectSum

variable {V : Type} [AddCommGroup V] [Module ℂ V] (L : Grading ℂ V)
variable {A : Degree → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  (f : ∀ i, A i ≃ₗ[ℂ] L.component i)

def degreeMap (i) : A i →ₗ[ℂ] V :=
  (L.component i).subtype.comp (f i).toLinearMap

def assemble : (⨁ i, A i) →ₗ[ℂ] V :=
  DirectSum.toModule ℂ Degree V (degreeMap L f)

lemma assemble_lof (i a) : assemble L f (DirectSum.lof ℂ _ A i a) = (f i a : V) :=
  DirectSum.toModule_lof ℂ i a

lemma assemble_proj (i x) :
    L.proj i (assemble L f x) = (f i (DirectSum.component ℂ _ _ i x) : V) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · simp
  · intro j a
    change L.proj i (assemble L f (DirectSum.lof ℂ _ _ j a)) =
      (f i (DirectSum.component ℂ _ _ i (DirectSum.lof ℂ _ _ j a)) : V)
    rw [assemble_lof]
    by_cases eq : i = j
    · subst j
      rw [DirectSum.component.lof_self]
      exact L.mem_component.mp (f i a).property
    rw [show (DirectSum.component ℂ _ _ i (DirectSum.lof ℂ _ _ j a)) = 0 from
      DirectSum.of_eq_of_ne _ _ _ eq]
    rw [map_zero]
    exact L.proj_eq_zero_of_ne eq (f j a).property
  · intro x y hx hy
    rw [map_add, map_add, hx, hy, map_add, map_add]
    rfl

lemma assemble_bijective : Function.Bijective (assemble L f) := by
  constructor
  · intro x y h
    apply DirectSum.ext_component ℂ
    intro i
    apply (f i).injective
    apply Subtype.ext
    rw [← assemble_proj, h, assemble_proj]
  · intro v
    induction v using L.induction with
    | H i v hv =>
      obtain ⟨x, hx⟩ := (f i).surjective ⟨v, hv⟩
      exact ⟨_, (assemble_lof L f i x).trans (congrArg Subtype.val hx)⟩
    | A x y hx hy =>
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      exact ⟨x+y, map_add _ _ _⟩

lemma assemble_equiv :
    ∃ e : (⨁ i, A i) ≃ₗ[ℂ] V, ∀ i v, e (DirectSum.lof ℂ _ A i v) = (f i v : V) :=
  ⟨LinearEquiv.ofBijective (assemble L f) (assemble_bijective ..), assemble_lof L f⟩

end

variable {F : Sectors} (D : WordModel F)

abbrev FormalHom (x y : Lee.Khovanov.ClosedTangles.ClosedWord) : Cochain :=
  (F.formal.port emptyBoundary emptyBoundary).homComplex (D.cube x) (D.cube y)

abbrev SpecializedHom (x y : Lee.Khovanov.ClosedTangles.ClosedWord) : Cochain :=
  F.simple.homComplex (D.reduced x) (D.reduced y)

abbrev specialization (x y : Lee.Khovanov.ClosedTangles.ClosedWord) :
    Hom (FormalHom D x y) (SpecializedHom D x y) :=
  (F.reduce ..).map ..

lemma specialization_lift {x y : Lee.Khovanov.ClosedTangles.ClosedWord} {i : Degree}
    {b : SpecializedHom D x y}
    (h : b ∈ (SpecializedHom D x y).G i) :
    ∃ a ∈ (FormalHom D x y).G i, specialization D x y a = b := by
  obtain ⟨a, rfl⟩ := D.read.surj x y b
  let P := (FormalHom D x y).cx.toGrading
  let Q := (SpecializedHom D x y).cx.toGrading
  exact ⟨P.proj i a, P.mem_component.mpr (P.proj_idempotent ..),
    (P.map_proj Q (specialization D x y).map (fun _ _ k => (specialization D x y).preservesDegree k) i a).trans (Q.mem_component.mp h)⟩

variable {x : Lee.Khovanov.ClosedTangles.ClosedWord}
local notation "A" => FormalHom D emptyWord x
local notation "B" => SpecializedHom D emptyWord x
local notation "R" => specialization D emptyWord x

lemma o_d {i : Degree} {a : A} (g : a ∈ (A).G i) :
    D.read.matrix emptyWord x ((A).d a) = Equivariant.d x * D.read.matrix emptyWord x a := by
  rw [D.read.diff emptyWord x i.1 i.2 a g, Equivariant.diff]
  erw [d_nil, Matrix.mul_zero, smul_zero, sub_zero]

lemma closed_iff {i : Degree} {a : A} (g : a ∈ (A).G i) :
    (B).d (R a) = 0 ↔ D.read.matrix emptyWord x a ∈ cycles x i := by
  have gd : (A).d a ∈ (A).G (i.1+1, i.2) :=
    (A).cx.d_mem_component (by change (_, _) = (_, i.2+0); rw [add_zero]) g
  rw [mem_cycles, and_iff_right (show HasDegree i.1 i.2 (D.read.matrix emptyWord x a) from
    (D.read.chart emptyWord x i.1 i.2).mapsTo g)]
  unfold IsCycleModLower
  rw [← o_d D g, ← (R).commute_d]
  exact D.read.ker_reduce emptyWord x (i.1+1) i.2 _ gd

lemma boundary_test {i : Degree} {a t : A} (g : a ∈ (A).G i)
    (gt : t ∈ (A).G (i.1-1, i.2)) :
    HasDegree i.1 (i.2-4) (D.read.matrix emptyWord x a - Equivariant.d x * D.read.matrix emptyWord x t) ↔ (B).d (R t) = R a := by
  have gd : (A).d t ∈ (A).G i :=
    (A).cx.d_mem_component (by change i = (i.1-1+1, i.2+0); simp) gt
  rw [← o_d D gt, ← map_sub, ← D.read.ker_reduce emptyWord x i.1 i.2 _
    (((A).G _).sub_mem g gd)]
  rw [(R).map_sub, (R).commute_d]
  exact sub_eq_zero.trans eq_comm

lemma boundary_iff {i : Degree} {a : A} {h : (B).d (R a) = 0} (g : a ∈ (A).G i) :
    IsBoundaryModLower x i (D.read.matrix emptyWord x a) ↔ (B).cl _ h = 0 := by
  constructor
  · rintro ⟨k, hk, e⟩
    obtain ⟨t, gt, rfl⟩ := (D.read.chart emptyWord x (i.1-1) i.2).surjOn hk
    exact ((B).cl_eq0 h).mpr ⟨_, (boundary_test D g gt).mp e⟩
  · intro e
    let w := Morita.primitiveOfEq (X := B) ((R).preservesDegree g) (((B).G i).zero_mem)
      (e.trans ((B).cl_zero (map_zero _)).symm)
    obtain ⟨t, gt, r⟩ := specialization_lift D w.degree
    have sub : i-step = (i.1-1, i.2) := by
      change (i.1-1, i.2-0) = _
      simp
    rw [sub] at gt
    have n : (B).d (R t) = R a := by rw [r,w.boundary,sub_zero]; rfl
    exact ⟨D.read.matrix emptyWord x t, (D.read.chart ..).mapsTo gt, (boundary_test D g gt).mpr n⟩

structure HomogeneousLift (i : Degree) (f : cycles x i) where
  representative : A
  homogeneous : representative ∈ (A).G i
  eval_eq : D.read.matrix emptyWord x representative = f.val

variable {i : Degree}

def read (f : cycles x i) : HomogeneousLift D i f :=
  Classical.choice (by
    obtain ⟨a, g, h⟩ := (D.read.chart emptyWord x i.1 i.2).surjOn (hasDegree_cycle f)
    exact ⟨⟨a, g, h⟩⟩)

lemma read_eq (f : cycles x i) {a : A} (g : a ∈ (A).G i) (p : D.read.matrix emptyWord x a = f.val) :
    (read D f).representative = a :=
  (D.read.chart emptyWord x i.1 i.2).injOn (read D f).homogeneous g
    ((read D f).eval_eq.trans p.symm)

lemma read_closed (f : cycles x i) : (B).d (R (read D f).representative) = 0 :=
  (closed_iff D (read D f).homogeneous).mpr (by rw [(read D f).eval_eq]; exact f.property)

variable (x)

def toClass (i : Degree) :
    cycles x i →ₗ[ℂ] (B).coh.G i where
  toFun f := ⟨(B).cl _ (read_closed D f),
    (B).cl_G _ ((R).preservesDegree (read D f).homogeneous)⟩
  map_add' f f' := by
    refine Subtype.ext (((B).cl_congr ?_).trans
      ((B).cl_add (read_closed D f) (read_closed D f')))
    rw [← (R).map_add]
    refine congrArg _ (read_eq D _
      (((A).G _).add_mem (read D f).homogeneous (read D f').homogeneous) ?_)
    rw [map_add, (read D f).eval_eq, (read D f').eval_eq]
    rfl
  map_smul' c f := by
    refine Subtype.ext (((B).cl_congr ?_).trans ((B).cl_smul (read_closed D f) c))
    rw [← (R).map_smul]
    refine congrArg _ (read_eq D _ (((A).G _).smul_mem c (read D f).homogeneous) ?_)
    rw [map_smul, (read D f).eval_eq]
    rfl

lemma toClass_read (f : cycles x i) {a : A} (g : a ∈ (A).G i) (p : D.read.matrix emptyWord x a = f.val)
    (h : (B).d (R a) = 0) :
    (toClass D x i f).val = (B).cl _ h :=
  (B).cl_congr (congrArg _ (read_eq D f g p))

lemma toClass_surj : Function.Surjective (toClass D x i) := by
  rintro ⟨z, hz⟩
  obtain ⟨b, hb, c, rfl⟩ := (B).surj_G hz
  obtain ⟨a, g, rfl⟩ := specialization_lift D hb
  exact ⟨⟨D.read.matrix emptyWord x a, (closed_iff D g).mp c⟩, Subtype.ext (toClass_read D x _ g rfl c)⟩

lemma toClass_ker : boundaries x i = LinearMap.ker (toClass D x i) := by
  refine Submodule.ext fun f => ?_
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change IsBoundaryModLower x i f.val ↔ (B).cl _ (read_closed D f) = 0
  rw [← (read D f).eval_eq]
  exact boundary_iff D (read D f).homogeneous

def degreeIso (i : Degree) : HomologyPiece x i ≃ₗ[ℂ] (B).coh.G i :=
  (Submodule.quotEquivOfEq _ _ (toClass_ker D x)).trans
    ((toClass D x i).quotKerEquivOfSurjective (toClass_surj D x))

lemma exists_stateEquiv :
    ∃ e : Kh x ≃ₗ[ℂ] D.State x,
      ∀ i v, e (DirectSum.lof ℂ _ _ i v) = (degreeIso D x i v).val :=
  assemble_equiv («A» := HomologyPiece x) (B).coh.cx.toGrading (degreeIso D x)

def stateEquiv : Kh x ≃ₗ[ℂ] D.State x := (exists_stateEquiv D x).choose

lemma stateEquiv_lof (i v) :
    stateEquiv D x (DirectSum.lof ℂ _ _ i v) = (degreeIso D x i v).val :=
  (exists_stateEquiv D x).choose_spec i v

lemma stateEquiv_homogeneousClass (f : cycles x i) {a : A} (g : a ∈ (A).G i) (p : D.read.matrix emptyWord x a = f.val)
    (h : (B).d (R a) = 0) :
    stateEquiv D x (cycleClass f) = (B).cl _ h := by
  rw [cycleClass, stateEquiv_lof]
  exact toClass_read D x f g p h

lemma stateEquiv_gr (f : Kh x) :
    ClosedWord.HasFramedDegree x 0 i f ↔ Morita.Homogeneous i (stateEquiv D x f) := by
  unfold ClosedWord.HasFramedDegree
  rw [Lee.Khovanov.quantumShift_zero, add_zero]
  constructor
  · rintro ⟨u, rfl⟩
    rw [stateEquiv_lof]
    exact (degreeIso D x i u).property
  · intro h
    obtain ⟨u, hu⟩ := (degreeIso D x i).surjective ⟨_, h⟩
    refine ⟨u, (stateEquiv D x).injective ?_⟩
    rw [stateEquiv_lof, hu]

lemma stateEquiv_unit :
    stateEquiv D emptyWord ClosedWord.unit = F.simple.one _ := by
  refine (stateEquiv_homogeneousClass D emptyWord ClosedWord.unitCycle
    ((F.formal.port emptyBoundary emptyBoundary).underlying.id_degree _) (D.read.one emptyWord)
    (map_closed _ ((F.formal.port emptyBoundary emptyBoundary).underlying.id_closed _))).trans ?_
  exact Cochain.cl_congr _ ((F.reduce ..).map_unit _)

variable {x} {y : Lee.Khovanov.ClosedTangles.ClosedWord}

lemma stateEquiv_action_homogeneousClass {q : ℤ} {f : FormalHom D x y}
    (g : f ∈ (FormalHom D x y).G (0, q))
    (z : (FormalHom D x y).d f = 0) (u : cycles x i) :
    stateEquiv D y (ClosedWord.inducedMap (D.read.cycle g z) (cycleClass u)) =
      ((SpecializedHom D x y).cl _ (map_closed (specialization D x y) z)) ⋄ stateEquiv D x
        (cycleClass u) := by
  let a := read D u
  rw [inducedMap_class, stateEquiv_homogeneousClass D x u a.homogeneous a.eval_eq (read_closed D u),
    Morita.IndexedCategory.mul, Pairing.H_cl]
  let v := ClosedWord.mapCycles (D.read.cycle g z) u
  let op :=
    (F.formal.port emptyBoundary emptyBoundary).underlying.compPair (D.cube emptyWord) (D.cube x)
      (D.cube y)
  let w := op.e f a.representative
  have pic : D.read.matrix emptyWord y w = v.val := by
    refine (D.read.mul emptyWord x y a.representative f).trans (congrArg _ a.eval_eq)
  have gr := op.deg g a.homogeneous
  exact (stateEquiv_homogeneousClass D y v gr pic
    ((closed_iff D gr).mpr (pic.symm ▸ v.property))).trans
    (Cochain.cl_congr _ ((F.reduce ..).map_comp ..))

@[elab_as_elim]
lemma on_add_homogeneousClass (v : Kh x) {P : Kh x → Prop}
    (add : ∀ a b, P a → P b → P (a+b)) (single : ∀ i (u : cycles x i), P (cycleClass u)) :
    P v := by
  have s (i : Degree) (w : HomologyPiece x i) : P (DirectSum.lof ℂ _ _ i w) := by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ w
    exact single i u
  exact DirectSum.induction_on v (by simpa using s 0 0) s add

lemma stateEquiv_action {q : ℤ} {f : FormalHom D x y} (g : f ∈ (FormalHom D x y).G (0, q))
    (z : (FormalHom D x y).d f = 0) (u : Kh x) :
    stateEquiv D y (ClosedWord.inducedMap (D.read.cycle g z) u) =
      (mapH (specialization D x y) ((FormalHom D x y).cl _ z)) ⋄ stateEquiv D x u := by
  rw [mapH_cl]
  induction u using on_add_homogeneousClass with
  | add u v e d => rw [map_add,map_add,e,d,map_add,map_add]
  | single _ u => exact stateEquiv_action_homogeneousClass D g z u

lemma stateEquiv_movieAction (M : MovieEvaluation D) {s : Box} (f : Film s x y) (u : Kh x) :
    stateEquiv D y (ClosedWord.inducedMap (movieMap M f).isCycle u) =
      M.reduced f ⋄ stateEquiv D x u := by
  let a := (M.graded f).representative
  have e := stateEquiv_action D a.degree a.closed u
  rw [a.class_eq] at e
  exact e

end

end OAI.Geometry.Skein.SignedDisk.ClosedStates

/-! Assume the sectors have a natural layout comparing stacking before and after reduction
(`StackReductionIso`). -/

namespace OAI.Geometry.Skein.SignedDisk.ClosedStates

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open SignedDisk
open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord
open OAI.CategoryTheory.TwistedComplex

abbrev formalCategory (F : Sectors) := F.formal.port emptyBoundary emptyBoundary

abbrev formalStack (F : Sectors) :
    (formalCategory F).tensorProduct (formalCategory F) ⥤₀ formalCategory F :=
  F.formal.stack ..

abbrev reductionFunctor (F : Sectors) : formalCategory F ⥤₀ F.simple :=
  F.reduce ..

structure StackReductionIso (F : Sectors) where
  comparison (u v : formalCategory F) : ChainIso F.simple
    (F.simpleStack.obj ((reductionFunctor F).obj u, (reductionFunctor F).obj v))
    ((reductionFunctor F).obj ((formalStack F).obj (u, v)))
  natural {u u' v v'} (a : (formalCategory F).homComplex u u') (b : (formalCategory F).homComplex v v') :
    (comparison u' v').val ⊚₀ map F.simpleStack (map (reductionFunctor F) a ⊗₀ map (reductionFunctor F) b) =
      map (reductionFunctor F) (map (formalStack F) (a ⊗₀ b)) ⊚₀ (comparison u v).val

variable {F : Sectors} (π : StackReductionIso F) (D : WordModel F)

def join (x y : Lee.Khovanov.ClosedTangles.ClosedWord) : ChainIso F.simple
    (F.simpleStack.obj (D.reduced x, D.reduced y)) (D.reduced (x.cat y)) :=
  (π.comparison (D.cube x) (D.cube y)).trans ((D.cat x y).map (reductionFunctor F))

def link : TensorIdentification D := fun x y => (join π D x y).iso

variable {x y x' y' : Lee.Khovanov.ClosedTangles.ClosedWord}

def paste (a : FormalHom D x x') (b : FormalHom D y y') :
    FormalHom D (x.cat y) (x'.cat y') :=
  (D.cat x' y').val ⊚₀ map (formalStack F) (a ⊗₀ b) ⊚₀ (D.cat x y).inv

lemma specialization_paste (a : FormalHom D x x') (b : FormalHom D y y') :
    map (reductionFunctor F) (paste D a b) =
      (join π D x' y').val ⊚₀
        map F.simpleStack (map (reductionFunctor F) a ⊗₀ map (reductionFunctor F) b) ⊚₀
        (join π D x y).inv := by
  change _ =
      (map (reductionFunctor F) (D.cat x' y').val ⊚₀ (π.comparison (D.cube x') (D.cube y')).val) ⊚₀
        _ ⊚₀ (π.comparison (D.cube x) (D.cube y)).inv ⊚₀ map (reductionFunctor F) (D.cat x y).inv
  rw [paste, map_mul, map_mul, assoc,
    ← assoc (π.comparison (D.cube x') (D.cube y')).val, π.natural, assoc, ChainIso.val_inv_assoc]

lemma paste_loc {a : FormalHom D x x'} {b : FormalHom D y y'} {i j}
    (ga : Homogeneous i a) (gb : Homogeneous j b) :
    Homogeneous (i+j) (paste D a b) := by
  have h := homogeneous_mul (D.cat x' y').gr
    (homogeneous_mul (homogeneous_map (formalStack F) (homogeneous_tensor ga gb)) (D.cat x y).grInv)
  rw [add_zero, zero_add] at h
  exact h

/-- Compatibility with the unreduced word product. -/
lemma stack_holds {a : FormalHom D emptyWord x} {b : FormalHom D emptyWord y}
    {u : D.State x} {v : D.State y}
    (hu : CategoryTheory.TwistedComplex.Represents (map (reductionFunctor F) a) u)
      (hv : CategoryTheory.TwistedComplex.Represents (map (reductionFunctor F) b) v) :
    CategoryTheory.TwistedComplex.Represents (map (reductionFunctor F) (paste D a b))
      (tensorState (link π D) u v) := by
  rw [specialization_paste π]
  exact (Represents.val (join π D x y)).mul
    ((hu.binary F.simpleStack hv).mul (Represents.inv (join π D emptyWord emptyWord)))

lemma stateEquiv_homogeneousClass_holds {i : Degree} (u : cycles x i) {a : FormalHom D emptyWord x}
    (g : Homogeneous i a) (p : D.read.matrix emptyWord x a = u.val) :
    CategoryTheory.TwistedComplex.Represents (map (reductionFunctor F) a)
      (stateEquiv D x (cycleClass u)) := by
  have c := (closed_iff D g).mpr (p.symm ▸ u.property)
  exact ⟨c, (stateEquiv_homogeneousClass D x u g p c).symm⟩

lemma stateEquiv_pair_homogeneousClass {i j : Degree} (u : cycles x i) (v : cycles y j) :
    stateEquiv D _ (ClosedWord.pair x y (cycleClass u) (cycleClass v)) =
      tensorState (link π D) (stateEquiv D x (cycleClass u)) (stateEquiv D y (cycleClass v)) := by
  rw [pair_class]
  let a := read D u
  let b := read D v
  refine ((stack_holds π D (stateEquiv_homogeneousClass_holds D u a.homogeneous a.eval_eq)
    (stateEquiv_homogeneousClass_holds D v b.homogeneous b.eval_eq)).unique
      (stateEquiv_homogeneousClass_holds D (tensorCycles u v) (paste_loc D a.homogeneous b.homogeneous) ?_)).symm
  have d := D.paste emptyWord x emptyWord y j.1 j.2 a.representative b.representative b.homogeneous
  rw [a.eval_eq, b.eval_eq] at d
  exact d

section
variable {S T U : Morita.BundledCategory} (R : S.tensorProduct T ⥤₀ U) {l m : S} {n p : T}

lemma holds_add {C : Cochain} {u v : Morita.Cohomology C} {a b}
    (h : CategoryTheory.TwistedComplex.Represents a u) (k : CategoryTheory.TwistedComplex.Represents
        b v) : CategoryTheory.TwistedComplex.Represents (a+b) (u+v) := by
  obtain ⟨ca, rfl⟩ := h
  obtain ⟨cb, rfl⟩ := k
  exact ⟨_, C.cl_add ca cb⟩

lemma pair_add_left (u v : S.cohomology l m) (w : T.cohomology n p) :
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ R (u + v) w =
      Morita.BundledCategory.StrictFunctor.mapCohomology₂ R u w +
      Morita.BundledCategory.StrictFunctor.mapCohomology₂ R v w := by
  obtain ⟨a, hu⟩ := rep u
  obtain ⟨b, hv⟩ := rep v
  obtain ⟨c, hw⟩ := rep w
  apply ((holds_add hu hv).binary R hw).unique
  rw [map_add, LinearMap.add_apply, map_add]
  exact holds_add (hu.binary R hw) (hv.binary R hw)

lemma pair_add_right (u : S.cohomology l m) (v w : T.cohomology n p) :
    Morita.BundledCategory.StrictFunctor.mapCohomology₂ R u (v + w) =
      Morita.BundledCategory.StrictFunctor.mapCohomology₂ R u v +
      Morita.BundledCategory.StrictFunctor.mapCohomology₂ R u w := by
  obtain ⟨a, hu⟩ := rep u
  obtain ⟨b, hv⟩ := rep v
  obtain ⟨c, hw⟩ := rep w
  apply (hu.binary R (holds_add hv hw)).unique
  rw [map_add, map_add]
  exact holds_add (hu.binary R hv) (hu.binary R hw)

end

lemma stateEquiv_pair (u : Kh x) (v : Kh y) :
    stateEquiv D _ (ClosedWord.pair x y u v) =
      tensorState (link π D) (stateEquiv D x u) (stateEquiv D y v) := by
  induction u using on_add_homogeneousClass with
  | add u u' h h' =>
    rw [map_add, LinearMap.add_apply, map_add, h, h', map_add]
    unfold tensorState
    erw [pair_add_left, map_add, LinearMap.add_apply, map_add]
  | single i g =>
    induction v using on_add_homogeneousClass with
    | add v v' h h' =>
      rw [map_add, map_add, h, h', map_add]
      unfold tensorState
      erw [pair_add_right, map_add, LinearMap.add_apply, map_add]
    | single _ f =>
      exact stateEquiv_pair_homogeneousClass π D g f

def states (M : MovieEvaluation D) : HomologyComparison M where
  equiv x := (stateEquiv D x).symm
  gr x i u := by rw [stateEquiv_gr, LinearEquiv.apply_symm_apply]
  film f u := by
    erw [LinearEquiv.symm_apply_eq, stateEquiv_movieAction, LinearEquiv.apply_symm_apply]
  link := link π D
  pair u v := by
    rw [LinearEquiv.symm_apply_eq, stateEquiv_pair π,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  unit := by rw [LinearEquiv.symm_apply_eq,stateEquiv_unit]

end

end OAI.Geometry.Skein.SignedDisk.ClosedStates

namespace OAI.Geometry.Skein.SignedDisk.ClosedStates

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open SignedDisk
open Lee.Khovanov.ClosedTangles (ClosedWord emptyBoundary emptyWord)
open TangleMovie TangleMovie.Equivariant TangleMovie.ClosedWord

local notation "g" => WebSector.boundaryDegree (boundaryList emptyBoundary)

def stackReductionIso : StackReductionIso webSectors where
  comparison := @ResolutionCube.reduceStack g g g
  natural := @ResolutionCube.reduceStack_nat g g g

end

end OAI.Geometry.Skein.SignedDisk.ClosedStates

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

def cubeStates : HomologyComparison movieMaps :=
  ClosedStates.states ClosedStates.stackReductionIso resolutionCubes movieMaps

end

end OAI.Geometry.Skein.SignedDisk
