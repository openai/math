import OAI.CategoryTheory.GroupoidCoefficients.ParameterSpaces

/-!
Coordinate functions on parameter spaces with pullbacks, gauge variation and a differential on
families.
-/

/-! Free modules with flat differential. Pointwise presentation. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open scoped TensorProduct

variable {P Q R : Type} [Group P] [Group Q] [Group R]
variable {S : DilationGroup P} {T : DilationGroup Q} {U : DilationGroup R}
variable {V W M : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
variable {X : ParameterSpace S} {Y : ParameterSpace T} {Z : ParameterSpace U}
variable {p : P →* Q} {q : Q →* R}

namespace ParameterSpace

variable (X)

def CoordinateRing : Type := X.O

instance : CommRing X.CoordinateRing := inferInstanceAs (CommRing X.O)

instance : Algebra ℂ X.CoordinateRing := inferInstanceAs (_root_.Algebra ℂ X.O)

/-- Identity, as a map to Stone. -/
def toCoordinateRing : X.O ≃ₐ[ℂ] X.CoordinateRing := AlgEquiv.refl

def eval (x : X.X) : X.CoordinateRing →ₐ[ℂ] ℂ := ev x

theorem eval_toCoordinateRing (a : X.O) (x) : X.eval x (X.toCoordinateRing a) = ev x a := rfl

theorem eval_ext {a b} (h : ∀ x, X.eval x a = X.eval x b) : a = b := ev_ext h

theorem poly_eval (a) : IsPolynomial X.O (fun x => X.eval x a) := poly_ev a

def coordinateDGA : DGAlgebra ℂ X.CoordinateRing := X.dg

abbrev levelsOfFunctions := X.coordinateDGA.toGrading

def inducedAction : RationalRep S.O X.CoordinateRing := X.gauge

theorem eval_scale (z a x) :
    X.eval x (scale X.levelsOfFunctions z a) = X.eval (X.ν z x) a := X.ev_scale z a x

theorem eval_inducedAction (g a x) :
    X.eval x (X.inducedAction g a) = X.eval (X.act g⁻¹ x) a := rfl

theorem d_coordinateRing (a) : X.coordinateDGA.d a = 0 := rfl

theorem flip_coordinateRing (a) : flipSign X.levelsOfFunctions a = a := X.flip a

theorem super_coordinateRing : (underlyingGrading X.coordinateDGA).Supercommutative := X.super

theorem within_coordinateRing :
    SupportedIn X.levelsOfFunctions (fun i => ∃ n : ℤ, i = loopDegree n) := X.within

theorem induction_coordinateRing {motive : X.CoordinateRing → Prop} (f : X.CoordinateRing)
    (add : ∀ f g, motive f → motive g → motive (f+g))
    (loop : ∀ (n : ℤ) f, f ∈ X.levelsOfFunctions.component (loopDegree n) → motive f) :
    motive f := X.induction (motive := motive) f add loop

theorem mem_loop_coordinateRing (n : ℤ) (a : X.CoordinateRing) :
    a ∈ X.levelsOfFunctions.component (loopDegree n) ↔
      ∀ z : ℂˣ, ∀ x, X.eval (X.dilate z x) a = z.val ^ n * X.eval x a :=
  X.mem_loop n a

theorem compatibleAction_coordinateRing : S.EquivariantAlgebra X.coordinateDGA X.inducedAction :=
  X.compatibleAction

theorem compat_coordinateRing : S.Compat X.levelsOfFunctions X.inducedAction :=
  X.compatibleAction_coordinateRing.compatibleAction.compat

namespace Map
variable {X}

def take (f : X.Map Y p) : Y.CoordinateRing →ₐ[ℂ] X.CoordinateRing := f.pull

theorem eval_take (f : X.Map Y p) (a x) : X.eval x (f.take a) = Y.eval (f x) a := rfl

theorem dmap_take (f : X.Map Y p) : IsDGMap Y.coordinateDGA X.coordinateDGA f.take := f.dmap

theorem inducedAction_take (f : X.Map Y p) (g a) :
    f.take (Y.inducedAction (p g) a) = X.inducedAction g (f.take a) := f.gauge_pull g a

end Map

/-- Read a polynomial section at a point. -/
def evalTensor (x : X.X) : X.CoordinateRing ⊗[ℂ] V →ₗ[ℂ] V :=
  RepresentationTheory.Algebraic.evalTensor x

def writeVector : (X.X → V) →ₗ[ℂ] X.CoordinateRing ⊗[ℂ] V := tensorOfFun X.O

theorem evalTensor_ext {t u : X.CoordinateRing ⊗[ℂ] V} (h : ∀ x, X.evalTensor x t =
      X.evalTensor x u) :
    t = u :=
  RepresentationTheory.Algebraic.evalTensor_ext h

theorem evalTensor_tmul (a : X.CoordinateRing) (v : V) (x) :
    X.evalTensor x (a ⊗ₜ[ℂ] v) = X.eval x a • v := RepresentationTheory.Algebraic.evalTensor_tmul x
      a v

theorem poly_evalTensor (t : X.CoordinateRing ⊗[ℂ] V) :
    IsPolynomial X.O (fun x => X.evalTensor x t) :=
  poly_readAt t

theorem evalTensor_scale (L : Grading ℂ V) (z t x) :
    X.evalTensor x (scale (tensorL X.levelsOfFunctions L) z t) =
      scale L z (X.evalTensor (X.ν z x) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [scale_tmul,ParameterSpace.evalTensor_tmul,eval_scale]
  | add => simp [*]

theorem evalTensor_inducedAction (ρ : RationalRep S.O V) (g t x) :
    X.evalTensor x (X.inducedAction.tensor ρ g t) = ρ g (X.evalTensor (X.act g⁻¹ x) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [ParameterSpace.evalTensor_tmul,eval_inducedAction]
  | add => simp only [map_add, *]

theorem evalTensor_writeVector {f : X.X → V} (h : IsPolynomial X.O f) (x) :
    X.evalTensor x (X.writeVector f) = f x := h.evalTensor_tensorOfFun x

theorem evalTensor_smul (f : X.CoordinateRing) (t : X.CoordinateRing ⊗[ℂ] V) (x) :
    X.evalTensor x (f • t) = X.eval x f • X.evalTensor x t := by
  induction t using TensorProduct.inductionOn with
  | tmul => simp [TensorProduct.smul_tmul',ParameterSpace.evalTensor_tmul,mul_smul]
  | add => simp [smul_add, *]

theorem evalTensor_map (l : V →ₗ[ℂ] W) (t : X.CoordinateRing ⊗[ℂ] V) (x) :
    X.evalTensor x (TensorProduct.map LinearMap.id l t) = l (X.evalTensor x t) := by
  induction t with
  | tmul => simp [ParameterSpace.evalTensor_tmul]
  | add => simp [*]

theorem Map.evalTensor_take {X : ParameterSpace S} (f : X.Map Y p) (l : V →ₗ[ℂ] W)
    (t : Y.CoordinateRing ⊗[ℂ] V) (x) :
    X.evalTensor x (TensorProduct.map f.take.toLinearMap l t) = l (Y.evalTensor (f x) t) := by
  induction t with
  | tmul => simp [ParameterSpace.evalTensor_tmul,f.eval_take]
  | add => simp [*]

end ParameterSpace

structure DifferentialFamily (X : ParameterSpace S) (V : Type) [AddCommGroup V] [Module ℂ V] where
  L : Grading ℂ V
  ρ : RationalRep S.O V
  compat : S.Compat L ρ
  d : X.X → V →ₗ[ℂ] V
  poly (v) : IsPolynomial X.O (fun x => d x v)
  square (x v) : d x (d x v) = 0
  raises (z x v) : scale L z (d (X.ν z x) v) = z.1.val • d x (scale L z v)
  equiv (g x v) : ρ g (d x v) = d (X.act g x) (ρ g v)

namespace DifferentialFamily

variable (C : DifferentialFamily X V)

/-- Module on sections. -/
abbrev levels := tensorL X.levelsOfFunctions C.L

abbrev gauge := X.inducedAction.tensor C.ρ

def diff : (X.CoordinateRing ⊗[ℂ] V) →ₗ[ℂ] X.CoordinateRing ⊗[ℂ] V :=
  X.writeVector ∘ₗ LinearMap.pi (fun x => C.d x ∘ₗ X.evalTensor x)

theorem eval_diff (t) (x) : X.evalTensor x (C.diff t) = C.d x (X.evalTensor x t) :=
  X.evalTensor_writeVector ((X.poly_evalTensor t).app C.poly) x

theorem eval_scale (z t x) : X.evalTensor x (scale C.levels z t) =
    scale C.L z (X.evalTensor (X.ν z x) t) := X.evalTensor_scale ..

theorem eval_gauge (g t x) : X.evalTensor x (C.gauge g t) =
    C.ρ g (X.evalTensor (X.act g⁻¹ x) t) := X.evalTensor_inducedAction ..

def cx : Complex ℂ (X.CoordinateRing ⊗[ℂ] V) where
  toGrading := C.levels
  d := C.diff
  d_sq t := X.evalTensor_ext fun x => by rw [eval_diff,eval_diff,C.square,map_zero]
  d_mem := shift_iff.mpr fun z t => X.evalTensor_ext fun x => by
    rw [character_step, eval_scale, map_smul, eval_diff, eval_diff, eval_scale, C.raises]

theorem fit : S.CompatibleAction C.cx C.gauge :=
  ⟨X.compat_coordinateRing.tensor C.compat, fun g t => X.evalTensor_ext fun x => by
    change X.evalTensor x (C.diff _) = X.evalTensor x (C.gauge g (C.diff t))
    rw [eval_diff, eval_gauge, eval_gauge, eval_diff, C.equiv, ← X.act_mul,
      mul_inv_cancel, X.act_one]⟩

/-- Left action of coordinates. -/
def scalar (X : ParameterSpace S) (V : Type) [AddCommGroup V] [Module ℂ V] :
    X.CoordinateRing →ₗ[ℂ] (X.CoordinateRing ⊗[ℂ] V) →ₗ[ℂ] X.CoordinateRing ⊗[ℂ] V :=
  (Algebra.lsmul ℂ ℂ _).toLinearMap

theorem scalar_apply (f : X.CoordinateRing) (t : X.CoordinateRing ⊗[ℂ] V) :
    scalar X V f t = f • t := rfl

theorem diff_smul (f : X.CoordinateRing) (t) :
    C.diff (f • t) = f • C.diff t :=
  X.evalTensor_ext fun x => by rw [eval_diff,X.evalTensor_smul,X.evalTensor_smul,eval_diff,map_smul]

theorem graded_scalar : Graded₂ X.levelsOfFunctions C.levels C.levels (scalar X V) :=
  graded₂_iff.mpr fun z f t => X.evalTensor_ext fun x => by
    rw [scalar_apply, scalar_apply]
    change X.evalTensor x (scale C.levels z (f • t)) =
      X.evalTensor x (scale X.levelsOfFunctions z f • scale C.levels z t)
    rw [eval_scale, X.evalTensor_smul, X.evalTensor_smul, eval_scale, X.eval_scale, map_smul]

theorem pair_scalar : IsChainPairing X.coordinateDGA.toComplex C.cx C.cx (scalar X V) :=
  ⟨C.graded_scalar, fun f t => by
    rw [scalar_apply, scalar_apply, scalar_apply]
    change C.diff (f • t) = (0 : X.CoordinateRing) • t + flipSign X.levelsOfFunctions f • C.diff t
    rw [zero_smul, zero_add, diff_smul, X.flip_coordinateRing]⟩

theorem gauge_smul (g) (f : X.CoordinateRing) (t) :
    C.gauge g (f • t) = X.inducedAction g f • C.gauge g t :=
  X.evalTensor_ext fun x => by rw [eval_gauge,X.evalTensor_smul,X.evalTensor_smul,
    eval_gauge, map_smul, X.eval_inducedAction]

/-- Semilinear substitution on sections. Map of bases indexing the semilinearity, so that
compositions do not require bookkeeping of choices of pullback. -/
structure Map (D : DifferentialFamily Y W) (C : DifferentialFamily X V) (f : X.Map Y p) where
  val : X.X → W →ₗ[ℂ] V
  poly (w) : IsPolynomial X.O (fun x => val x w)
  scales (z x w) : scale C.L z (val (X.ν z x) w) = val x (scale D.L z w)
  equiv (g x w) : C.ρ g (val x w) = val (X.act g x) (D.ρ (p g) w)
  comm (x w) : C.d x (val x w) = val x (D.d (f x) w)

abbrev Hom (C : DifferentialFamily X V) (D : DifferentialFamily X W) := C.Map D (.id X)

variable {C} {D : DifferentialFamily Y W} {E : DifferentialFamily Z M} {f : X.Map Y p}
  {g : Y.Map Z q}

namespace Map

variable (F : D.Map C f)

def pull : Y.CoordinateRing ⊗[ℂ] W →ₗ[ℂ] X.CoordinateRing ⊗[ℂ] V :=
  X.writeVector ∘ₗ LinearMap.pi (fun x => F.val x ∘ₗ Y.evalTensor (f x))

theorem eval_pull (t x) : X.evalTensor x (F.pull t) = F.val x (Y.evalTensor (f x) t) :=
  X.evalTensor_writeVector (((Y.poly_evalTensor t).comp f.reg).app F.poly) x

theorem smul (a : Y.CoordinateRing) (t) : F.pull (a • t) = f.take a • F.pull t :=
  X.evalTensor_ext fun x => by rw [eval_pull,X.evalTensor_smul,Y.evalTensor_smul,eval_pull,map_smul,f.eval_take]

theorem link : ChainCompatible D.cx C.cx F.pull where
  grade := by
    change OAI.RepresentationTheory.Graded.PreservesDegree D.levels C.levels _
    exact graded_iff.mpr fun z t => X.evalTensor_ext fun x => by
      rw [eval_pull, C.eval_scale, D.eval_scale, eval_pull, f.ν, F.scales]
  d t := X.evalTensor_ext fun x => by
    change X.evalTensor x (F.pull (D.diff t)) = X.evalTensor x (C.diff _)
    rw [eval_pull, C.eval_diff, D.eval_diff, eval_pull, F.comm]

theorem gauge (g : P) (t) : F.pull (D.gauge (p g) t) = C.gauge g (F.pull t) :=
  X.evalTensor_ext fun x => by
    rw [eval_pull, C.eval_gauge, D.eval_gauge, eval_pull, f.act, F.equiv,
      ← X.act_mul, mul_inv_cancel, X.act_one, map_inv]

theorem ext (G : D.Map C f) (h : ∀ x w, F.val x w = G.val x w) : F = G := by
  have e : F.val = G.val := funext fun x => LinearMap.ext (h x)
  cases F; cases G; congr

def comp (G : E.Map D g) : E.Map C (g.comp f) where
  val x := F.val x ∘ₗ G.val (f x)
  poly m := ((G.poly m).comp f.reg).app F.poly
  scales z x m := by simp [f.ν,F.scales,G.scales]
  equiv h x m := by simp [f.act,F.equiv,G.equiv]
  comm x m := by rw [LinearMap.comp_apply,F.comm,G.comm]; rfl

theorem pull_comp (G : E.Map D g) :
    (F.comp G).pull = F.pull ∘ₗ G.pull :=
  LinearMap.ext fun t => X.evalTensor_ext fun x => by
    rw [LinearMap.comp_apply, eval_pull, F.eval_pull, G.eval_pull]; rfl

def id (C : DifferentialFamily X V) : C.Hom C :=
  ⟨fun _ => LinearMap.id, fun _ => IsPolynomial.const _, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem pull_id (C : DifferentialFamily X V) : (id C).pull = LinearMap.id :=
  LinearMap.ext fun t => X.evalTensor_ext fun x => (id C).eval_pull t x

theorem pull_constant (l : W →ₗ[ℂ] V) (h : ∀ x, F.val x = l) :
    F.pull = TensorProduct.map f.take.toLinearMap l :=
  LinearMap.ext fun t => X.evalTensor_ext fun x => by rw [eval_pull,f.evalTensor_take,h]

theorem pull_constant' {D : DifferentialFamily X W} (F : D.Hom C)
    (l : W →ₗ[ℂ] V) (h : ∀ x, F.val x = l) :
    F.pull = TensorProduct.map LinearMap.id l :=
  F.pull_constant l h

end Map

/-- Base change. -/
def base (D : DifferentialFamily Y W) (f : X.Map Y p) (h : S.DilationMap T p) :
    DifferentialFamily X W where
  L := D.L
  ρ := D.ρ.along p h.reg
  compat := h.compat D.compat
  d x := D.d (f x)
  poly w := (D.poly w).comp f.reg
  square x := D.square (f x)
  raises z x w := by rw [f.ν,D.raises]
  equiv g x w := by rw [f.act]; exact D.equiv _ _ _

def toBase (D : DifferentialFamily Y W) (f : X.Map Y p) (h : S.DilationMap T p) :
    D.Map (D.base f h) f :=
  ⟨fun _ => LinearMap.id, fun _ => IsPolynomial.const _, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

abbrev rebase (D : DifferentialFamily Y W) {Y' : ParameterSpace T} (f : Y'.Map Y (.id Q)) :=
  D.base f (.id _)

/-- Zero differential. -/
def plain (X : ParameterSpace S) (L : Grading ℂ V) (ρ : RationalRep S.O V) (h : S.Compat L ρ) :
    DifferentialFamily X V :=
  ⟨L, ρ, h, fun _ => 0, fun _ => IsPolynomial.const _, fun _ _ => rfl, by simp, by simp⟩

structure Slice (C : DifferentialFamily X V) (M : Submodule ℂ V) : Prop where
  grade : GradedSubspace C.L M
  stable : C.ρ.Stable M
  mem (x : X.X) ⦃v : V⦄ : v ∈ M → C.d x v ∈ M

namespace Slice

variable {H : Submodule ℂ V} (h : C.Slice H)

def sub : DifferentialFamily X H where
  L := h.grade.sub
  ρ := C.ρ.sub H h.stable
  compat := C.compat.reflect h.grade.into (C.ρ.maps_sub H _) Subtype.val_injective
  d x := (C.d x).restrict (fun _ hv => h.mem x hv)
  poly v := IsPolynomial.subtype (C.poly v)
  square x v := Subtype.ext (C.square x v)
  raises z x v := H.subtype_injective <| by
    rw [map_smul, h.grade.into.scale]
    change scale C.L z (C.d (X.ν z x) v) =
      _ • C.d x (H.subtype (scale h.grade.sub z v))
    rw [C.raises, h.grade.into.scale]; rfl
  equiv g x v := Subtype.ext (C.equiv g x v)

def inclusion : h.sub.Hom C :=
  ⟨fun _ => H.subtype, fun _ => IsPolynomial.const _, fun z _ v => (h.grade.into.scale z v).symm,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem inclusion_pull : h.inclusion.pull = TensorProduct.map LinearMap.id H.subtype :=
  h.inclusion.pull_constant' _ fun _ => rfl

def quot : DifferentialFamily X (V ⧸ H) where
  L := h.grade.quot
  ρ := C.ρ.quot H h.stable
  compat := C.compat.descend h.grade.out (C.ρ.maps_quot H _) H.mkQ_surjective
  d x := H.mapQ H (C.d x) (fun _ hv => h.mem x hv)
  poly v := by
    obtain ⟨v, rfl⟩ := H.mkQ_surjective v
    exact (C.poly v).map H.mkQ
  square x v := by
    obtain ⟨v, rfl⟩ := H.mkQ_surjective v
    change H.mkQ (C.d x (C.d x v)) = 0
    rw [C.square, map_zero]
  raises z x v := by
    obtain ⟨v, rfl⟩ := H.mkQ_surjective v
    rw [← h.grade.out.scale]
    change scale _ z (H.mkQ _) = _ • H.mkQ _
    rw [← h.grade.out.scale, C.raises, map_smul]
  equiv g x v := by
    obtain ⟨v, rfl⟩ := H.mkQ_surjective v
    rw [← C.ρ.maps_quot]
    change (C.ρ.quot H h.stable) g (H.mkQ _) = H.mkQ _
    rw [← C.ρ.maps_quot, C.equiv]

def projection : C.Hom h.quot :=
  ⟨fun _ => H.mkQ, fun _ => IsPolynomial.const _, fun z _ v => (h.grade.out.scale z v).symm,
    fun g _ v => (C.ρ.maps_quot H _ g v).symm, fun _ _ => rfl⟩

theorem projection_pull : h.projection.pull = TensorProduct.map LinearMap.id H.mkQ :=
  h.projection.pull_constant' _ fun _ => rfl

end Slice

def Map.codRestrict (F : D.Map C f) {H : Submodule ℂ V} (h : C.Slice H)
    (r : ∀ x w, F.val x w ∈ H) : D.Map h.sub f where
  val x := (F.val x).codRestrict H (r x)
  poly w := IsPolynomial.subtype (F.poly w)
  scales z x w := H.subtype_injective <| by
    rw [show h.sub.L = h.grade.sub from rfl, h.grade.into.scale]
    exact F.scales z x w
  equiv g x w := Subtype.ext (F.equiv g x w)
  comm x w := Subtype.ext (F.comm x w)

end DifferentialFamily

abbrev diagonal (L : Grading ℂ V) (d : ℤ) := region L (fun i => totalDegree i = d)

variable {L : Grading ℂ V} {d : ℤ}

theorem mem_diagonal {v : V} :
    v ∈ diagonal L d ↔ ∀ t : ℂˣ, scale L (t, 1) v = t.val ^ d • v := by
  constructor
  · intro h t
    refine on_region h (by simp) ?_ ?_
    · intros; simp [smul_add, *]
    · intro i hi v hv
      rw [scale_on hv, character_left, hi]
  · intro h
    refine mem_region.mpr fun i hn => zpow_distinct fun t => ?_
    have e := congrArg (L.proj i) (h t)
    rw [proj_scale, character_left, map_smul] at e
    exact smul_left_injective ℂ hn e

theorem diagonal_stable {ρ : RationalRep S.O V} (h : S.Compat L ρ) (d) :
    ρ.Stable (diagonal L d) := by
  intro g v hv
  refine mem_diagonal.mpr fun t => ?_
  simpa [DilationGroup.ν, mem_diagonal.mp hv t] using h (t, 1) g v

theorem diagonal_region (q : ℤ → Prop) (hd : q d) :
    diagonal L d ≤ region L (fun i => q (totalDegree i)) :=
  fun _ h => mem_region.mpr fun _ hn => (mem_region.mp h _ hn).symm ▸ hd

theorem diagonal_region_stable {ρ : RationalRep S.O V} (h : S.Compat L ρ) (q : ℤ → Prop) :
    ρ.Stable (region L (fun i => q (totalDegree i))) := by
  intro g v hv
  refine on_region hv (by simp) ?_ ?_
  · intros; rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  exact fun i hi _ he => diagonal_region q hi (diagonal_stable h _ g (region_on he rfl))

namespace DifferentialFamily

variable {C : DifferentialFamily X V}

theorem d_diagonal (x : X.X) {v} (hv : v ∈ diagonal C.L d) :
    C.d x v ∈ diagonal C.L (d+1) := by
  refine mem_diagonal.mpr fun t => ?_
  have e := C.raises (t, 1) x v
  rw [mem_diagonal.mp hv t, map_smul, smul_smul, mul_comm] at e
  simpa [ParameterSpace.ν, X.dilate_one, zpow_add₀ t.ne_zero] using e

theorem slice_region (C : DifferentialFamily X V) (q : ℤ → Prop) (h : ∀ d, q d → q (d+1)) :
    C.Slice (region C.L (fun i => q (totalDegree i))) := by
  refine ⟨region_gr _ _, diagonal_region_stable C.compat q, fun x v hv => ?_⟩
  refine on_region hv (by simp) ?_ ?_
  · intros; rw [map_add]; exact Submodule.add_mem _ ‹_› ‹_›
  exact fun i hi _ he => diagonal_region q (h _ hi) (d_diagonal x (region_on he rfl))

theorem within_levels {q : ℤ → Prop} (h : SupportedIn C.L (fun i => q (totalDegree i))) :
    SupportedIn C.levels (fun i => q (totalDegree i)) := by
  intro i t ht hn
  have hs : t ∈ diagonal C.levels (totalDegree i) := region_on ht rfl
  by_contra bad
  apply hn
  apply X.evalTensor_ext; intro x
  rw [map_zero]
  have ha : X.evalTensor x t ∈ diagonal C.L (totalDegree i) := by
    refine mem_diagonal.mpr fun z => ?_
    have e := congrArg (X.evalTensor x) (mem_diagonal.mp hs z)
    simpa [eval_scale, ParameterSpace.ν, X.dilate_one] using e
  refine on_region ha rfl (by intros; simp [*]) ?_
  intro j hj w hw
  by_contra ne
  exact bad (hj ▸ h hw ne)

end DifferentialFamily

end

end OAI.CategoryTheory.GroupoidCoefficients
