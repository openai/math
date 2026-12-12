import OAI.Algebra.Graded.KoszulDuality.BarResolution
import OAI.CategoryTheory.BigradedDG.HochschildTrace.MatrixComplexes

/-!
Two-sided bar chains with coefficients in Hom spaces. The augmentation composes the two outer
morphisms on words of length zero.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

/-- Vertex arrows. -/
def generatorHom (C : BasedCompletion A) (a : A.A i j) := C.homEquiv ⌜a⌝

lemma generatorHom_homogeneous (C : BasedCompletion A) (a : A.A i j) :
    Homogeneous (intShift (A.q a)) (generatorHom C a) :=
  C.degreeIff.mpr (SupportedOn.basisVec rfl)

@[scoped simp] lemma generatorHom_one (C : BasedCompletion A) (i) :
    generatorHom C (A.one i) = id _ := C.map_one _

lemma homEquiv_eq_sum (C : BasedCompletion A) (u : Coefficients (A.A i j)) :
    C.homEquiv u = extend u (generatorHom C) := by
  induction u using coefficients_ind <;> simp [*, generatorHom]

lemma generatorHom_pair (C : BasedCompletion A) (a : A.A i j) (b : A.A j k) :
    extend (A.comp a b) (generatorHom C) = generatorHom C a ◆ generatorHom C b := by rw [←homEquiv_eq_sum]; exact C.map_comp a b

/-- Coordinate conveniences. -/
abbrev BasisIndex (x y : C) := (C.homBasis x y).β

abbrev coordinates : hom x y ≃ₗ[ℂ] Coefficients (BasisIndex x y) := (C.homBasis x y).equiv

def basisHom (a : BasisIndex x y) := coordinates.symm ⌜a⌝

abbrev basisIndexWt : BasisIndex x y → Degree := (C.homBasis x y).wt

@[scoped simp] lemma coordinates_basisHom (a : BasisIndex x y) : coordinates (basisHom a) = ⌜a⌝ :=
  coordinates.apply_symm_apply _

lemma coordinates_homogeneous {a : hom x y} :
    Homogeneous w a ↔ SupportedOn (coordinates a) (fun t => basisIndexWt t = w) :=
  (C.homBasis x y).degreeIff

lemma basisHom_homogeneous (a : BasisIndex x y) : Homogeneous (basisIndexWt a) (basisHom a) := by
  rw [coordinates_homogeneous, coordinates_basisHom]; exact SupportedOn.basisVec rfl

@[elab_as_elim] lemma basisHom_ind {motive : hom x y → Prop} (a : hom x y)
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (smul : ∀ (c : ℂ) u, motive u → motive (c • u))
    (twig : ∀ t, motive (basisHom t)) :
    motive a := by
  obtain ⟨u, rfl⟩ := coordinates.symm.surjective a
  induction u using coefficients_ind with
  | zero => rwa [map_zero]
  | add _ _ s t => rw [map_add]; exact add _ _ s t
  | smul _ _ s => rw [map_smul]; exact smul _ _ s
  | ket t => exact twig t

lemma basisHom_roll {V : Type} [AddCommGroup V] [Module ℂ V] (a : hom x y)
    (F : hom x y → V) (add : ∀ u v, F (u+v) = F u + F v)
    (smul : ∀ (c : ℂ) u, F (c • u) = c • F u) :
    (⨍ₘ t ← coordinates a, F (basisHom t)) = F a := by
  have : F 0 = 0 := by simpa using smul 0 a
  induction a using basisHom_ind <;> simp [*]

lemma generatorHom_roll {V : Type} [AddCommGroup V] [Module ℂ V] (C : BasedCompletion A)
    (a : A.A i j)
    (b : A.A j k) (F : hom (C.generator k) (C.generator i) → V)
    (add : ∀ u v, F (u+v) = F u + F v) (smul : ∀ (c : ℂ) u, F (c • u) = c • F u) :
    (⨍ₘ t ← A.comp a b, F (generatorHom C t)) = F (generatorHom C a ◆ generatorHom C b) := by
  rw [←generatorHom_pair]
  have : F 0 = 0 := by simpa using smul 0 0
  induction (A.comp a b) using coefficients_ind <;> simp [*]

abbrev barD {G : BasedComplex} := extendL G.d

lemma barD_sq {G : BasedComplex} (a : Coefficients G) : barD (barD a) = 0 := G.dd' a

lemma barD_at {G : BasedComplex} {a : Coefficients G} (h : G.IsHomogeneous w a) :
    G.IsHomogeneous (w+homShift) (barD a) := G.at_d h

/-- Universal horizontal faces of a path. -/
structure BarFace (A : PositiveCategory I) (i j : I) where
  src : I
  tgt : I
  l : A.A i src
  word : Path A src tgt
  r : A.A tgt j

open OAI.Algebra.Graded.KoszulDuality.Path
namespace BarFace

def initial : Path A i j → Coefficients (BarFace A i j)
  | nil => 0
  | cons a p => ⌜⟨_,_,a,p,A.one _⟩⌝

def finalAux : Tail A i j → Coefficients (BarFace A i j)
  | .nil => 0
  | .mk p a => -(p.sign • ⌜⟨_,_,A.one _,p,a⟩⌝)

def final (p : Path A i j) := finalAux p.tail

lemma final_nil : final (Path.nil : Path A i i) = 0 := rfl

lemma final_snoc (p : Path A i j) (a : A.A j k) :
    final (p.snoc a) = -(p.sign • ⌜⟨_,_,A.one _,p,a⟩⌝) := by rw [final, tail_snoc]; rfl

def internal (p : Path A i j) :=
  (⨍ₘ r ← p.μ, ⌜(⟨_, _, A.one _, r, A.one _⟩ : BarFace A i j)⌝) + initial p + final p

lemma nil : internal (Path.nil : Path A i i) = 0 := by simp [internal, μ, initial, final_nil]

lemma length (p : Path A i j) :
    SupportedOn (internal p) (fun f => p.len = f.word.len + 1) := by
  refine SupportedOn.add (SupportedOn.add ?_ ?_) ?_
  · exact SupportedOn.extend fun r hr => SupportedOn.basisVec (p.len_intDegree_μ r hr).1
  · cases p with
    | nil => exact SupportedOn.zero
    | cons => exact SupportedOn.basisVec rfl
  · cases p using casesSnoc with
    | nil => exact SupportedOn.zero
    | snoc =>
      rw [final_snoc]
      exact SupportedOn.neg (SupportedOn.smul _ (SupportedOn.basisVec (len_snoc ..)))

/-! Universal bar differential via drop. -/
open OAI.Algebra.Graded.KoszulDuality.Hochschild

variable {P : Bimodule A A}

/-- Applying endpoint actions indicated by a face. -/
def act (a : P.G j i) (f : BarFace A i j) : Coefficients (P.G f.tgt f.src) :=
  ⨍ₘ b ← P.R a f.l, P.L f.r b

lemma diff (p : Path A i j) (a : P.G j i) :
    d (CyclicBasis.w a p) = p.sign • (⨍ₘ u ← (P.G j i).d a, ⌜CyclicBasis.w u p⌝) +
      ⨍ₘ f ← internal p, ⨍ₘ b ← act a f, ⌜CyclicBasis.w b f.word⌝ := by
  have l : (⨍ₘ f ← initial p, ⨍ₘ b ← act a f, ⌜CyclicBasis.w b f.word⌝) =
      left (CyclicBasis.w a p) := by
    cases p with
    | nil => simp [initial,left_nil]
    | cons => simp [initial,left_cons,act]
  have r : (⨍ₘ f ← final p, ⨍ₘ b ← act a f, ⌜CyclicBasis.w b f.word⌝) =
      right (CyclicBasis.w a p) := by
    cases p using casesSnoc with
    | nil => simp [final_nil,right_nil]
    | snoc => simp [final_snoc,right_snoc,act]
  rw [internal, extend_add, extend_add, l, r]
  simp [act, d, verticalDiff, innerDiff, add_assoc]

end BarFace

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! The horizontal diagonal resolution. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

abbrev basisGrid (x y : C) := BasedComplex.zeroDiff (BasisIndex x y) basisIndexWt

abbrev rowModule (x : C) : RightModule A where
  G i := basisGrid (C.generator i) x
  act t a := coordinates (basisHom t ◆ generatorHom C a)
  degree t a := coordinates_homogeneous.mp ((basisHom_homogeneous t).comp (generatorHom_homogeneous _ a))
  d t a := by simp [basisGrid, BasedComplex.zeroDiff]
  one t := by simp
  assoc t a b := by
    rw [basisHom_roll _ (fun f => coordinates (f ◆ generatorHom C b)),
      generatorHom_roll _ a b (fun f => coordinates (basisHom t ◆ f)), comp_assoc] <;> simp

abbrev colModule (y : C) : LeftModule A where
  G j := basisGrid y (C.generator j)
  act a t := coordinates (generatorHom C a ◆ basisHom t)
  degree a t := coordinates_homogeneous.mp ((generatorHom_homogeneous _ a).comp (basisHom_homogeneous t))
  d a t := by simp [basisGrid, BasedComplex.zeroDiff]
  one t := by simp
  assoc a b t := by
    rw [generatorHom_roll _ a b (fun f => coordinates (f ◆ basisHom t)),
      basisHom_roll _ (fun f => coordinates (generatorHom C a ◆ f)), comp_assoc] <;> simp

abbrev barComplex (x y : C) := barProduct (rowModule x) (colModule y)

abbrev BarChains (x y : C) := Coefficients (barComplex x y)

def simplex (p : Path A i j) (a : hom (C.generator i) x) (b : hom y (C.generator j)) :
    BarChains x y :=
  ⨍ₘ t ← coordinates a, ⨍ₘ u ← coordinates b,
    ⌜barWord (M := rowModule x) (N := colModule y) t p u⌝

variable (p : Path A i j)

@[scoped simp] lemma simplex_zero1 (b : hom y (C.generator j)) :
    (simplex p 0 b : BarChains x y) = 0 := by simp [simplex]

@[scoped simp] lemma simplex_add1 (a a' : hom (C.generator i) x) (b : hom y (C.generator j)) :
    (simplex p (a+a') b : BarChains x y) = (simplex p a b+simplex p a' b) := by simp [simplex]

@[scoped simp] lemma simplex_smul1 (a : hom (C.generator i) x) (b : hom y (C.generator j)) (c : ℂ) :
    (simplex p (c • a) b : BarChains x y) = (c • simplex p a b) := by simp [simplex]

@[scoped simp] lemma simplex_zero2 (a : hom (C.generator i) x) :
    (simplex p a 0 : BarChains x y) = 0 := by simp [simplex]

@[scoped simp] lemma simplex_add2 (a : hom (C.generator i) x) (b b' : hom y (C.generator j)) :
    (simplex p a (b+b') : BarChains x y) = (simplex p a b+simplex p a b') := by simp [simplex]

@[scoped simp] lemma simplex_smul2 (a : hom (C.generator i) x) (b : hom y (C.generator j)) (c : ℂ) :
    (simplex p a (c • b) : BarChains x y) = (c • simplex p a b) := by simp [simplex]

lemma simplex_basisHom (t : (rowModule x).G i) (u : (colModule y).G j) :
    simplex p (basisHom t) (basisHom u) = ⌜barWord (M := rowModule x)
      (N := colModule y) t p u⌝ := by
  simp [simplex]

lemma simplex_degree {a : hom (C.generator i) x} {b : hom y (C.generator j)} (ca : Homogeneous w a)
    (cb : Homogeneous v b) :
    (barComplex x y).IsHomogeneous (w + p.degree + v) (simplex p a b) := by
  refine SupportedOn.extend fun t ht => SupportedOn.extend fun u hu => SupportedOn.basisVec ?_
  change basisIndexWt u + basisIndexWt t + p.degree = _
  rw [coordinates_homogeneous.mp ca t ht, coordinates_homogeneous.mp cb u hu]
  abel

private lemma actFace_simplex (f : BarFace A i j) (t : (rowModule x).G i) (u : (colModule y).G j) :
    (⨍ₘ z ← BarFace.act (P := externalTensor (colModule y) (rowModule x)) (u, t) f,
        ⌜Hochschild.CyclicBasis.w z f.word⌝) =
      simplex f.word (basisHom t ◆ generatorHom C f.l) (generatorHom C f.r ◆ basisHom u) := by
  simp [simplex, BarFace.act, externalTensor]
  rfl

lemma barD_simplex (a : hom (C.generator i) x) (b : hom y (C.generator j)) :
    barD (simplex p a b) =
      ⨍ₘ f ← BarFace.internal p, simplex f.word (a ◆ generatorHom C f.l)
        (generatorHom C f.r ◆ b) := by
  induction a using basisHom_ind with
  | zero => simp
  | add => simp [*]
  | smul => simp [*]
  | twig t =>
    induction b using basisHom_ind with
    | zero => simp
    | add => simp [*]
    | smul => simp [*]
    | twig u =>
      rw [simplex_basisHom, extendL_apply, extend_basisVec]
      rw [show (barComplex x y).d (barWord _ _ _) = _ from
        BarFace.diff (P := externalTensor (colModule y) (rowModule x)) p (u, t)]
      have : ((externalTensor (colModule y) (rowModule x)).G j i).d (u, t) = 0 := by
        simp [externalTensor, BasedComplex.tens, colModule, rowModule, basisGrid,
            BasedComplex.zeroDiff]
      rw [this, extend_zero, smul_zero, zero_add]
      exact extend_congr fun f _ => actFace_simplex f t u

@[elab_as_elim] lemma barChains_induction {motive : BarChains x y → Prop} (t : BarChains x y)
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (atom : ∀ {i j} (q : Path A i j) (a : hom (C.generator i) x) (b : hom y (C.generator j)),
      motive (simplex q a b)) : motive t := by
  induction t using coefficients_ind' with
  | zero => assumption
  | add => apply add <;> assumption
  | ket t c =>
    cases t using barWord_cases with
    | word b q d =>
      rw [←simplex_basisHom, ←simplex_smul1]
      exact atom ..

@[elab_as_elim] lemma gradedBarChains_induction {motive : BarChains x y → Prop} (t : BarChains x y)
    (ht : (barComplex x y).IsHomogeneous s t)
    (zero : motive 0)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (onSimplex : ∀ {i j w v} (q : Path A i j) (a : hom (C.generator i) x) (b : hom y (C.generator j)),
      Homogeneous w a → Homogeneous v b → w+q.degree+v=s → motive (simplex q a b)) : motive t := by
  refine SupportedOn.ind ht motive zero add ?_
  intro u h c
  cases u using barWord_cases with
  | word b q d =>
    rw [←simplex_basisHom, ←simplex_smul1]
    apply onSimplex _ _ _ ((basisHom_homogeneous _).smul c) (basisHom_homogeneous _)
    change basisIndexWt d + basisIndexWt b + q.degree = s at h
    rw [←h]; abel

def IsLinear {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V → W) :=
  (∀ a b, f (a+b) = f a+f b) ∧ (∀ (c : ℂ) a, f (c • a) = c • f a)

section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

private def liftBasisSimplex (f : ∀ {i j}, Path A i j → hom (C.generator i) x →
      hom y (C.generator j) → V) :
    barComplex x y → V
  | barWord a q b => f q (basisHom a) (basisHom b)

/-- Extend bilinear data. -/
def liftSimplex (f : ∀ {i j}, Path A i j → hom (C.generator i) x → hom y (C.generator j) → V) :
    BarChains x y →ₗ[ℂ] V := extendL (liftBasisSimplex f)

lemma liftSimplex_simplex (f : ∀ {i j}, Path A i j → hom (C.generator i) x → hom y (C.generator j) →
      V)
    (a : hom (C.generator i) x) (b : hom y (C.generator j))
    (l : ∀ b, IsLinear (fun a => f p a b))
    (r : ∀ a, IsLinear (f p a)) :
    liftSimplex f (simplex p a b) = f p a b := by
  simp -proj only [simplex, liftSimplex, extendL_apply, extend_extend, extend_basisVec,
      liftBasisSimplex]
  refine Eq.trans (extend_congr (fun t _ => basisHom_roll _ _ (r (basisHom t)).1 (r _).2)) ?_
  exact basisHom_roll a (fun t => f p t b) (l b).1 (l b).2

end

variable {x' y' : C}

def actEnds (a : hom x x') (b : hom y' y) :=
  liftSimplex (fun q u v => simplex q (a ◆ u) (v ◆ b))

@[scoped simp] lemma actEnds_simplex (a : hom x x') (b : hom y' y)
    (u : hom (C.generator i) x) (v : hom y (C.generator j)) :
    actEnds a b (simplex p u v) = simplex p (a ◆ u) (v ◆ b) :=
  liftSimplex_simplex _ _ _ _ (by simp [IsLinear]) (by simp [IsLinear])

@[scoped simp] lemma actEnds_id (t : BarChains x y) : actEnds (id x) (id y) t = t := by
  induction t using barChains_induction <;> simp [*]

lemma actEnds_actEnds {x'' y'' : C} (a : hom x x') (b : hom y' y)
    (a' : hom x' x'') (b' : hom y'' y') (t : BarChains x y) :
    actEnds a' b' (actEnds a b t) = actEnds (a' ◆ a) (b ◆ b') t := by
  induction t using barChains_induction <;> simp [*]

@[scoped simp] lemma actEnds_add1 (a e : hom x x') (b : hom y' y) (t : BarChains x y) :
    actEnds (a+e) b t = actEnds a b t + actEnds e b t := by
  induction t using barChains_induction with
  | add _ _ l r => rw [map_add,map_add,map_add,l,r]; exact add_add_add_comm ..
  | zero => simp
  | atom => simp

@[scoped simp] lemma actEnds_smul1 (a : hom x x') (b : hom y' y) (t : BarChains x y) (c : ℂ) :
    actEnds (c • a) b t = c • actEnds a b t := by
  induction t using barChains_induction <;> simp [*, smul_add]

@[scoped simp] lemma actEnds_add2 (a : hom x x') (b e : hom y' y) (t : BarChains x y) :
    actEnds a (b+e) t = actEnds a b t + actEnds a e t := by
  induction t using barChains_induction with
  | add _ _ l r => rw [map_add,map_add,map_add,l,r]; exact add_add_add_comm ..
  | zero => simp
  | atom => simp

@[scoped simp] lemma actEnds_smul2 (a : hom x x') (b : hom y' y) (t : BarChains x y) (c : ℂ) :
    actEnds a (c • b) t = c • actEnds a b t := by
  induction t using barChains_induction <;> simp [*, smul_add]

lemma actEnds_barD (a : hom x x') (b : hom y' y) (t : BarChains x y) :
    actEnds a b (barD t) = barD (actEnds a b t) := by
  induction t using barChains_induction with
  | zero => simp
  | add => simp [*]
  | atom q u v => rw [actEnds_simplex,barD_simplex,barD_simplex,extend_post]; simp -proj only [actEnds_simplex,comp_assoc]

lemma actEnds_degree {a : hom x x'} {b : hom y' y} {t : BarChains x y}
    (ca : Homogeneous w a) (cb : Homogeneous v b) (h : (barComplex x y).IsHomogeneous s t) :
    (barComplex x' y').IsHomogeneous (w+s+v) (actEnds a b t) := by
  refine gradedBarChains_induction t h ?_ ?_ ?_
  · rw [map_zero]; exact BasedComplex.IsHomogeneous.zero
  · intro _ _ l r; rw [map_add]; exact BasedComplex.IsHomogeneous.add l r
  · intro _ _ w' v' q u k cu ck eq
    rw [actEnds_simplex, ←eq, show _ = w + w' + q.degree + (v'+v) from
      show w + (w' + q.degree + v') + v = _ by abel]
    exact simplex_degree q (ca.comp cu) (ck.comp cb)

/-- Free generator corresponding to a path. -/
def pathSimplex (C : BasedCompletion A) (q : Path A i j) :=
  simplex q (id (C.generator i)) (id (C.generator j))

lemma actEnds_pathSimplex (a : hom (C.generator i) x) (b : hom y (C.generator j)) :
    actEnds a b (pathSimplex C p) = simplex p a b := by simp [pathSimplex]

lemma pathSimplex_degree (C : BasedCompletion A) :
    (barComplex (C.generator i) (C.generator j)).IsHomogeneous p.degree (pathSimplex C p) := by
  simpa [pathSimplex] using simplex_degree p (Homogeneous.id (C.generator i))
    (Homogeneous.id (C.generator j))

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Exactness of the horizontal diagonal. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

set_option backward.isDefEq.respectTransparency false
variable {I : Type} {A : PositiveCategory I} {C : BasedCompletion A}
variable {i j k : I} {x y z : C} {w v s : Degree}

private def barAugmentation (x y : C) :
    BarProduct.Fold (rowModule x) (colModule y) (basisGrid y x) where
  pair b a := coordinates (basisHom a ◆ basisHom b)
  degree b a := coordinates_homogeneous.mp (((basisHom_homogeneous a).comp (basisHom_homogeneous b)).retag (add_comm _ _))
  diff b a := by simp [colModule,rowModule,basisGrid,BasedComplex.zeroDiff]
  bal a r b := by
    change (⨍ₘ t ← coordinates (basisHom a ◆ generatorHom C r),
        coordinates (basisHom t ◆ basisHom b)) =
      (⨍ₘ t ← coordinates (generatorHom C r ◆ basisHom b), coordinates (basisHom a ◆ basisHom t))
    rw [basisHom_roll _ (fun u => coordinates (u ◆ basisHom b)), basisHom_roll _
        (fun u => coordinates (basisHom a ◆ u)),
      comp_assoc] <;> simp

def augmentation : BarChains x y →ₗ[ℂ] hom y x :=
  coordinates.symm.toLinearMap ∘ₗ extendL (barAugmentation x y).map.m

private lemma augmentation_at (t : BarChains x y) :
    coordinates (augmentation t) = extend t (barAugmentation x y).map.m :=
      coordinates.apply_symm_apply _

lemma augmentation_homogeneous {t : BarChains x y} (h : (barComplex x y).IsHomogeneous w t) :
    Homogeneous w (augmentation t) := by
  rw [coordinates_homogeneous, augmentation_at]
  exact BasedComplex.Map.at_m (f := (barAugmentation x y).map) h

lemma augmentation_barD (t : BarChains x y) : augmentation (barD t) = 0 := by
  apply coordinates.injective
  rw [augmentation_at, map_zero, extendL_apply, ←(barAugmentation x y).map.closed' t]
  exact extend_const_zero _

@[scoped simp] lemma augmentation_nil (a : hom (C.generator i) x) (b : hom y (C.generator i)) :
    augmentation (simplex .nil a b) = a ◆ b := by
  induction a using basisHom_ind with
  | twig t =>
    induction b using basisHom_ind with
    | twig u =>
      apply coordinates.injective
      rw [augmentation_at, simplex_basisHom, extend_basisVec]
      exact BarProduct.fold_nil (f := barAugmentation x y) (x := t) u
    | _ => simp [*]
  | _ => simp [*]

@[scoped simp] lemma augmentation_cons (r : A.A i j) (q : Path A j k)
    (a : hom (C.generator i) x) (b : hom y (C.generator k)) :
    augmentation (simplex (.cons r q) a b) = 0 := by
  apply coordinates.injective
  rw [augmentation_at, map_zero, simplex, extend_extend]
  refine Eq.trans (extend_congr fun t _ => ?_) (extend_const_zero _)
  rw [extend_extend]
  refine Eq.trans (extend_congr fun u _ => ?_) (extend_const_zero _)
  rw [extend_basisVec]
  exact BarProduct.fold_cons (f := barAugmentation x y) (x := t) u r q

lemma augmentation_actEnds {x' y' : C} (a : hom x x') (b : hom y' y) (t : BarChains x y) :
    augmentation (actEnds a b t) = a ◆ augmentation t ◆ b := by
  induction t using barChains_induction with
  | atom q => cases q <;> simp
  | _ => simp [*]

@[scoped simp] lemma barD_nil (a : hom (C.generator i) x) (b : hom y (C.generator i)) :
    barD (simplex .nil a b) = 0 := by rw [barD_simplex, BarFace.nil, extend_zero]

def expandId (a : hom y x) :=
  ∑ k, simplex .nil (a ◆ (C.presentation y).decomposition.i k)
    ((C.presentation y).decomposition.p k)

lemma expandId_homogeneous {a : hom y x} (c : Homogeneous w a) :
    (barComplex x y).IsHomogeneous w (expandId a) := by
  rw [←BasedComplex.mem_levels]
  refine Submodule.sum_mem _ (fun k _ => BasedComplex.mem_levels.mpr ?_)
  simpa only [Path.degree, Path.len, Path.intDegree, Int.ofNat_zero, neg_zero,
    show ((0, 0) : Degree) = 0 from rfl, add_zero, add_neg_cancel_right] using
    simplex_degree .nil (c.comp ((C.presentation y).decomposition.deg_i k)) ((C.presentation y).decomposition.deg_p k)

@[scoped simp] lemma expandId_augmentation (a : hom y x) : augmentation (expandId a) = a := by
  simp [expandId, Decomposition.openR]

@[scoped simp] lemma expandId_barD (a : hom y x) : barD (expandId a) = 0 := by
  rw [expandId, map_sum]
  exact Finset.sum_eq_zero fun _ _ => barD_nil ..

private lemma expand_diagram {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : hom (C.generator j) (C.generator i)) (m : hom (C.generator j) (C.generator i) → V)
      (lin : IsLinear m) :
    (⨍ₘ r ← C.homEquiv.symm f, m (generatorHom C r)) = m f := by
  have : m 0 = 0 := by simpa using lin.2 0 0
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective f
  rw [LinearEquiv.symm_apply_apply]
  induction u using coefficients_ind with
  | ket => rw [extend_basisVec]; rfl
  | _ => simp [*,lin.1,lin.2]

private def generatorOfCol (C : BasedCompletion A) (j : I) :
    LeftModule.GradedMap (colModule (C.generator j)) (A.delta.leftModule j) 0 where
  g k := {
    m t := C.homEquiv.symm (basisHom t)
    degreeM t := by
      rw [intShift_zero, add_zero]
      apply C.degreeIff.mp
      rw [LinearEquiv.apply_symm_apply]
      exact basisHom_homogeneous t
    closed t := by simp [PositiveCategory.delta,Bimodule.leftModule,PositiveCategory.hom,colModule,basisGrid,BasedComplex.zeroDiff]
  }
  act a t := by
    change (⨍ₘ u ← coordinates (generatorHom C a ◆ basisHom t), C.homEquiv.symm (basisHom u)) =
      extend (C.homEquiv.symm (basisHom t)) (A.comp a)
    rw [basisHom_roll _ C.homEquiv.symm (fun _ _ => map_add ..) (fun _ _ => map_smul ..)]
    refine Eq.trans (expand_diagram (basisHom t) (fun u => C.homEquiv.symm (generatorHom C a ◆ u))
      (by simp [IsLinear])).symm ?_
    exact extend_congr fun r _ => C.homEquiv.injective (by
      rw [LinearEquiv.apply_symm_apply]; exact (C.map_comp a r).symm)

private def colOfGenerator (C : BasedCompletion A) (j : I) :
    LeftModule.GradedMap (A.delta.leftModule j) (colModule (C.generator j)) 0 where
  g k := {
    m t := coordinates (generatorHom C t)
    degreeM t := by rw [intShift_zero,add_zero]; exact coordinates_homogeneous.mp (generatorHom_homogeneous C t)
    closed t := by simp [PositiveCategory.delta,Bimodule.leftModule,PositiveCategory.hom,colModule,basisGrid,BasedComplex.zeroDiff]
  }
  act a t := by
    change (⨍ₘ u ← A.comp a t, coordinates (generatorHom C u)) =
      ⨍ₘ u ← coordinates (generatorHom C t), coordinates (generatorHom C a ◆ basisHom u)
    rw [generatorHom_roll C _ _ coordinates, basisHom_roll _ (fun v => coordinates (generatorHom C a ◆ v))] <;> simp

open OAI.Algebra.Graded.KoszulDuality.BarResolution

private def includeColBar (x : C) (j : I) :=
  (BarProduct.stepN (colOfGenerator C j) (rowModule x)).toMap

private def projectColBar (x : C) (j : I) :=
  (BarProduct.stepN (generatorOfCol C j) (rowModule x)).toMap

private lemma includeColBar_basis (t : (rowModule x).G i) (p : Path A i k) (b : A.A k j) :
    (includeColBar x j).m (sp t p b) = simplex p (basisHom t) (generatorHom C b) := by
  simp only [simplex, coordinates_basisHom, extend_basisVec]
  exact BarProduct.stepN_apply (f := colOfGenerator C j) (x := t) (p := p) (y := b)

private lemma includeColBar_augmentation (s : Coefficients ((barResolution (rowModule x)).G j)) :
    coordinates (augmentation (extend s (includeColBar x j).m)) =
      extend s (eps (rowModule x) j).m := by
  induction s using coefficients_ind with
  | ket u =>
    cases u using BarResolution.ind with
    | sp t p b =>
      rw [extend_basisVec, extend_basisVec, includeColBar_basis]
      cases p with
      | nil => rw [augmentation_nil,eps_nil]
      | cons => rw [augmentation_cons,map_zero,eps_cons]
  | _ => simp [*]

private lemma include_project_colBar (s : BarChains x (C.generator j)) :
    extend (extend s (projectColBar x j).m) (includeColBar x j).m = s := by
  induction s using coefficients_ind with
  | ket z =>
    rw [extend_basisVec]
    cases z using barWord_cases with
    | word a q b =>
      have e : (projectColBar x j).m (barWord a q b) =
          ⨍ₘ r ← C.homEquiv.symm (basisHom b), ⌜sp a q r⌝ :=
        BarProduct.stepN_apply (f := generatorOfCol C j) (x := a) (p := q) (y := b)
      rw [e, extend_extend, ← simplex_basisHom,
        ←expand_diagram (basisHom b) (simplex q (basisHom a)) (by simp [IsLinear])]
      exact extend_congr fun r _ => by rw [extend_basisVec, includeColBar_basis]
  | _ => simp [*]

private lemma vertex_exact {s : BarChains x (C.generator j)} (h : barD s = 0)
    (m : augmentation s = 0) :
    ∃ r, barD r = s := by
  let u := extend s (projectColBar x j).m
  have hu := (projectColBar x j).sends h
  have eu : extend u (eps (rowModule x) j).m = 0 := by
    unfold u
    rw [←includeColBar_augmentation, include_project_colBar, m, map_zero]
  obtain ⟨v, eq⟩ : ∃ v, barD v = u := by
    apply (BasedComplex.cls_zero (ha := hu)).mp
    apply (quasi_eps (rowModule x) j).1
    rw [BasedComplex.Map.h_cls, map_zero]
    exact BasedComplex.cls_zero.mpr ⟨0, (extend_zero _).trans eu.symm⟩
  exact ⟨extend v (includeColBar x j).m, ((includeColBar x j).closed' v).trans
    ((congrArg (extendL (includeColBar x j).m) eq).trans (include_project_colBar s))⟩

private lemma actEnds_span (s : BarChains x y) :
    ∑ k, actEnds (id x) ((C.presentation y).decomposition.p k)
      (actEnds (id x) ((C.presentation y).decomposition.i k) s) = s := by
  induction s using barChains_induction with
  | zero => simp
  | add => simp [*,Finset.sum_add_distrib]
  | atom q a b =>
    let M : hom y _ →ₗ[ℂ] BarChains x y :=
      { toFun := simplex q a
        map_add' := simplex_add2 q a
        map_smul' := fun c t => simplex_smul2 .. }
    simp only [actEnds_simplex, id_comp, comp_assoc]
    exact (map_sum M _ _).symm.trans (congrArg M ((C.presentation y).decomposition.openR b))

lemma exact_of_augmentation_zero {s : BarChains x y} (h : barD s = 0) (m : augmentation s = 0) :
    ∃ r, barD r = s := by
  choose d good using fun k => vertex_exact (s := actEnds (id x) ((C.presentation y).decomposition.i k) s)
    (by rw [←actEnds_barD, h, map_zero]) (by rw [augmentation_actEnds, m];simp)
  refine ⟨∑ k, actEnds (id x) ((C.presentation y).decomposition.p k) (d k), ?_⟩
  rw [map_sum]
  simpa -proj only [←actEnds_barD, good] using actEnds_span s

lemma boundaryOfZeroClass_lift {s : BarChains x y} (h : barD s = 0) (m : augmentation s = 0)
    (c : (barComplex x y).IsHomogeneous (w+homShift) s) {a : hom y x} (ca : Homogeneous w a) :
    ∃ r, barD r = s ∧ augmentation r = a ∧ (barComplex x y).IsHomogeneous w r := by
  have zero := (BasedComplex.cls_zero (ha := h)).mpr (exact_of_augmentation_zero h m)
  obtain ⟨r, cr, e⟩ := BasedComplex.cls_zero_at c zero
  rw [add_sub_cancel_right] at cr
  refine ⟨r + expandId (a - augmentation r), ?_, ?_, cr.add (expandId_homogeneous
        (ca.sub (augmentation_homogeneous cr)))⟩
  · rw [map_add, expandId_barD, add_zero]
    exact e
  · rw [map_add, expandId_augmentation, add_comm, sub_add_cancel]

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
