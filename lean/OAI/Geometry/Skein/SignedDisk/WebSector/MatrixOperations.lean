import OAI.Geometry.Skein.SignedDisk.WebSector.WebMatrices

/-!
Web gluing acts on the underlying color matrices and respects their composition.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

section

section
variable {A B C D E F : Type}
  [Fintype A] [Finite B] [Fintype C] [Finite D] [Fintype E] [Finite F]
variable (J : Complexes.TensorOperation A B C D E F)
  {M N : Complexes.Matching A B} {X Y : Complexes.Matching C D}

def jointMap :
    M.StateMatrix N →ₗ[ℂ] X.StateMatrix Y →ₗ[ℂ] (J.obj M X).StateMatrix (J.obj N Y) :=
  LinearMap.mk₂ ℂ (J.lift _ _ _ _)
    (by intros; ext; simp [TensorOperation.lift, add_mul])
    (by intros; ext; simp [TensorOperation.lift, mul_assoc])
    (by intros; ext; simp [TensorOperation.lift, mul_add])
    (by intros; ext; simp [TensorOperation.lift, mul_left_comm])

theorem joint_id {M : Complexes.Matching A B} {X : Complexes.Matching C D} :
    jointMap J (1 : M.StateMatrix M) (1 : X.StateMatrix X) = 1 := by
  ext i j
  change (1 : M.StateMatrix M) (J.stateEmbedding _ _ i).1 (J.stateEmbedding _ _ j).1 *
    (1 : X.StateMatrix X) (J.stateEmbedding _ _ i).2 (J.stateEmbedding _ _ j).2 = _
  by_cases h : i = j
  · subst j; simp
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, ite_eq_right h]
  split
  · rename_i w
    rw [ite_eq_right (fun z => h <| (J.stateEmbedding M X).injective (Prod.ext w z)), mul_zero]
  · exact zero_mul _

theorem joint_mul {O : Complexes.Matching A B} {Z : Complexes.Matching C D} {f : M.StateMatrix N}
    {g : X.StateMatrix Y}
    {k : N.StateMatrix O} {r : Y.StateMatrix Z} {a b c d}
    (s : IsPolynomialAt a f) (t : IsPolynomialAt b g) (u : IsPolynomialAt c k)
      (v : IsPolynomialAt d r) :
    jointMap J (k*f) (r*g) = jointMap J k r * jointMap J f g :=
  (J.preserves_mul _ _ _ _ a b c d s.mem_filtration t.mem_filtration u.mem_filtration
      v.mem_filtration).symm

open Lee.ModFour in
theorem joint_inDegree [DecidableEq A] [DecidableEq C] [DecidableEq E]
    (h : AddsGrades J) {f : M.StateMatrix N} {g : X.StateMatrix Y} {a b}
    (s : IsPolynomialAt a f) (t : IsPolynomialAt b g) :
    IsPolynomialAt (a+b) (jointMap J f g) := by
  have ⟨w, i⟩ := (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp s
  have ⟨z, k⟩ := (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mp t
  exact (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mpr ⟨J.filtered w z,
      h w z i k⟩

end

abbrev stackJoint (a b c : BoundaryDegree) :=
  Boundary.gluing (boundary a.size) (boundary b.size) (boundary c.size)

def stack (a b c : BoundaryDegree) :
    BinaryOp (webModel a b) (webModel b c) (webModel a c) where
  obj := Web.stack
  matrixMap _ _ := jointMap (stackJoint a b c)
  inDegree := joint_inDegree _ (gluing_addsGrades _ _ _)
  map_mul := joint_mul _
  map_id _ _ := joint_id _
  degree_sum _ _ := ⟨rfl, rfl⟩

end

section

section
variable {A B A' B' : Type} [Fintype A] [Fintype A']

structure ColorEquiv (M : Complexes.Matching A B) (N : Complexes.Matching A' B') where
  equiv {X : Type} : M.Coloring X ≃ N.Coloring X
  natural {X Y : Type} (s : M.Coloring X) (g : X → Y) :
    equiv (s.recolor g) = (equiv s).recolor g
  even {X : Type} (s : M.Coloring X) (p : X → ℤ) :
    ∑ i, p (s.L i) = ∑ i, p ((equiv s).L i)

namespace ColorEquiv

variable {M N : Complexes.Matching A B} {M' N' : Complexes.Matching A' B'}
  (u : ColorEquiv M M') (v : ColorEquiv N N')

def Compatible := ∀ (X : Type) (s : M.Coloring X) (t : N.Coloring X),
  SameEnds s t ↔ SameEnds (u.equiv s) (v.equiv t)

def roundEquiv (h : Compatible u v) : (M.pairSystem N).NaturalEquiv (M'.pairSystem N') where
  equiv X := Equiv.ofBijective (fun d => ⟨u.equiv d.source, v.equiv d.target,
    ((h ..).mp ⟨d.left_eq,d.right_eq⟩).1, ((h ..).mp ⟨d.left_eq,d.right_eq⟩).2⟩) (by
      constructor
      · intro s t e
        exact CompatiblePair.ext_of_eq (u.equiv.injective (congrArg CompatiblePair.source e))
          (v.equiv.injective (congrArg CompatiblePair.target e))
      rintro ⟨i, j, x, y⟩
      obtain ⟨i, rfl⟩ := u.equiv.surjective i
      obtain ⟨j, rfl⟩ := v.equiv.surjective j

      obtain ⟨x, y⟩ := (h X i j).mpr ⟨x, y⟩
      exact ⟨⟨i, j, x, y⟩, rfl⟩)
  natural f d := CompatiblePair.ext_of_eq (u.natural d.source f) (v.natural d.target f)

include u in
theorem card : Fintype.card A = Fintype.card A' := by
  obtain ⟨X, _, s, _⟩ := exists_universalColoring M
  simpa using u.even s (fun _ => 1)

private theorem count_energy (p : A → Bool) :
    boundaryFactor p = ∏ b : Bool, leeRoot b ^ Fintype.card {a // p a = b} := by
  unfold boundaryFactor
  rw [← Fintype.prod_fiberwise p]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i _ => congrArg _ i.2

theorem energy_eq (s : M.State) : boundaryFactor s.L = boundaryFactor (u.equiv s).L := by
  rw [count_energy, count_energy]
  refine Finset.prod_congr rfl fun b _ => ?_
  have := u.even s (fun x => if x = b then 1 else 0)
  congr 1
  simpa [Fintype.card_subtype] using this

theorem inDegree (h : Compatible u v) {q : ℤ} {f : M'.StateMatrix N'} (a : IsPolynomialAt q f) :
    IsPolynomialAt q (f.submatrix v.equiv u.equiv) := by
  have eq : q = q + Fintype.card A - Fintype.card A' := by rw [u.card]; omega
  rw [eq]
  apply inDegree_via_baseChangeIso a (roundEquiv u v h)
  · exact fun s t n => a.1 _ _ (n ∘ (h _ s t).mpr)
  intro d
  change _ / boundaryFactor d.source.L = _
  rw [u.energy_eq]
  rfl

end ColorEquiv
end

variable {a b c d e f : BoundaryDegree}
  {x x' : Web a b} {y y' : Web c d} (l : e = a+c) (r : f = b+d)

def sidePair (x : Web a b) (y : Web c d) :
    ColorEquiv (x.side y l r).diagram (x.diagram.union y.diagram) where
  equiv := sideOut.trans (unionEquiv ..)
  natural s g := by
    change unionColoring _ _ (lo (s.recolor g)) (hi (s.recolor g)) = _
    rw [lo_colorMap, hi_colorMap]
    apply Coloring.ext_of_eq
    · rintro (_|_) <;> rfl
    · rintro (_|_) <;> rfl
    · change ∀ i : _ ⊕ _, _
      rintro (_|_) <;> rfl
  even s p := by rw [side_tally]; symm; rw [Fintype.sum_sum_type]; rfl

theorem sidePair_together : ColorEquiv.Compatible (sidePair l r x y) (sidePair l r x' y') :=
  fun _ s t => (aligned_side s t).trans compatible_iff.symm

def tensorMatrix :
    x.Matrix x' →ₗ[ℂ] y.Matrix y' →ₗ[ℂ]
      (x.side y l r).Matrix (x'.side y' l r) :=
  LinearMap.mk₂ ℂ (fun F G => Matrix.of fun t s =>
      F (lo t) (lo s) * G (hi t) (hi s))
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_left_comm])

theorem tensorMatrix_entry (F : x.Matrix x') (G : y.Matrix y') (t s) :
    WebSector.tensorMatrix l r F G t s = F (lo t) (lo s) * G (hi t) (hi s) := rfl

theorem tensorMatrix_eq (F : x.Matrix x') (G : y.Matrix y') :
    WebSector.tensorMatrix l r F G = (Matching.tensorMatrix F G).submatrix
      (sidePair l r x' y').equiv (sidePair l r x y).equiv := rfl

theorem tensorMatrix_inDegree {F : x.Matrix x'} {G : y.Matrix y'} {p q}
    (h : IsPolynomialAt p F) (j : IsPolynomialAt q G) :
    IsPolynomialAt (p+q) (WebSector.tensorMatrix l r F G) := by
  rw [tensorMatrix_eq]
  apply ColorEquiv.inDegree _ _ (sidePair_together l r)
  exact joint_inDegree _ ModFour.tensor_addsGrades h j

theorem tensorMatrix_one : WebSector.tensorMatrix l r (1 : x.Matrix x) (1 : y.Matrix y) = 1 := by
  have hp : Matching.tensorMatrix (1 : x.Matrix x) (1 : y.Matrix y) = 1 :=
    joint_id (TensorOperation.disjointUnion ..)
  rw [tensorMatrix_eq, hp]
  exact Matrix.submatrix_one _ (sidePair l r x y).equiv.injective

theorem tensorMatrix_mul {x'' : Web a b} {y'' : Web c d}
    (F : x.Matrix x') (G : y.Matrix y') (F' : x'.Matrix x'') (G' : y'.Matrix y'') :
    WebSector.tensorMatrix l r (F'*F) (G'*G) = WebSector.tensorMatrix l r F' G' *
      WebSector.tensorMatrix l r F G := by
  rw [tensorMatrix_eq, tensorMatrix_eq, tensorMatrix_eq, Matrix.submatrix_mul_equiv, tensor_comp]

end

namespace PhaseProfile

instance : CommMonoid PhaseProfile where
  one_mul _ := PhaseProfile.ext (funext fun _ => one_mul _)
  mul_one _ := PhaseProfile.ext (funext fun _ => mul_one _)
  mul_assoc _ _ _ := PhaseProfile.ext (funext fun _ => mul_assoc _ _ _)
  mul_comm _ _ := PhaseProfile.ext (funext fun _ => mul_comm _ _)

theorem mul_at (s t : PhaseProfile) (h) : (s*t).atHeight h = s.atHeight h * t.atHeight h := rfl

theorem one_at (h) : (1 : PhaseProfile).atHeight h = 1 := rfl

theorem lift_at (s : PhaseProfile) (k h) :
    (s.shiftBy k).atHeight h = s.atHeight (k+h) / s.atHeight k := rfl

theorem mul_lift (s t : PhaseProfile) (k) :
    (s*t).shiftBy k = s.shiftBy k * t.shiftBy k := by
  apply PhaseProfile.ext; funext i
  simp only [lift_at, mul_at]
  exact mul_div_mul_comm ..

theorem one_lift (k) : (1 : PhaseProfile).shiftBy k = 1 := by
  apply PhaseProfile.ext; funext i
  simp [lift_at, one_at]

theorem lift_lift (s : PhaseProfile) (k j) :
    (s.shiftBy k).shiftBy j = s.shiftBy (j+k) := by
  apply PhaseProfile.ext; funext i
  simp [lift_at, ← add_assoc, add_comm k j]

theorem lift_zero (s : PhaseProfile) : s.shiftBy 0 = s := by
  apply PhaseProfile.ext; funext i
  simp [lift_at, s.zero]

end PhaseProfile

def imagUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

def phaseFactor (s t : PhaseProfile) (q h : ℤ) : ℂˣ :=
  imagUnit ^ (-q*h) * (t.atHeight h / s.atHeight h)

theorem phaseFactor_zero (s t : PhaseProfile) (q) : phaseFactor s t q 0 = 1 := by
  simp [phaseFactor, s.zero, t.zero]

theorem phaseFactor_period (s t : PhaseProfile) (q h) :
    phaseFactor s t (q+4) h = phaseFactor s t q h := by
  have : imagUnit ^ (4 : ℤ) = 1 := by
    apply Units.ext
    change Complex.I ^ (4 : ℕ) = 1
    exact Complex.I_pow_four
  unfold phaseFactor
  rw [show -(q+4)*h = -q*h+4*(-h) by ring, zpow_add, zpow_mul imagUnit 4, this, one_zpow, mul_one]

theorem phaseFactor_one (s : PhaseProfile) (h) : phaseFactor s s 0 h = 1 := by simp [phaseFactor]

theorem phaseFactor_comp (s t u : PhaseProfile) (p q h) :
    phaseFactor t u q h * phaseFactor s t p h = phaseFactor s u (q+p) h := by
  unfold phaseFactor
  rw [mul_mul_mul_comm, div_mul_div_cancel, ← zpow_add, neg_add, add_mul]

theorem phaseFactor_mul (s s' t t' : PhaseProfile) (p q h) :
    phaseFactor (s*t) (s'*t') (p+q) h = phaseFactor s s' p h * phaseFactor t t' q h := by
  unfold phaseFactor
  rw [neg_add, add_mul, zpow_add, PhaseProfile.mul_at, PhaseProfile.mul_at, mul_div_mul_comm,
    mul_mul_mul_comm]

theorem phaseFactor_lift (s t : PhaseProfile) (q k h) :
    phaseFactor (s.shiftBy k) (t.shiftBy k) q h * phaseFactor s t q k = phaseFactor s t q
      (h+k) := by
  unfold phaseFactor
  rw [mul_mul_mul_comm, mul_add, zpow_add, PhaseProfile.lift_at, PhaseProfile.lift_at, add_comm h k,
    div_div_div_comm, div_mul_cancel]

variable {a b c d e f : BoundaryDegree}

theorem phaseProfile_stack (x : Web a b) (y : Web b c) :
    (x.stack y).phaseProfile = x.phaseProfile * y.phaseProfile := rfl

theorem phaseProfile_through (a : BoundaryDegree) : (WebSector.through a).phaseProfile = 1 := rfl

section
variable (l : e = a+c) (r : f = b+d)
  {x x' : Web a b} {y y' : Web c d}

def sideMatrix (q : ℤ) :
    x.Matrix x' →ₗ[ℂ] y.Matrix y' →ₗ[ℂ] (x.side y l r).Matrix (x'.side y' l r) :=
  (phaseFactor y.phaseProfile y'.phaseProfile q a.charge : ℂ) • WebSector.tensorMatrix l r

theorem sideMatrix_eq (q : ℤ) (F : x.Matrix x') (G : y.Matrix y') :
    sideMatrix l r q F G = (phaseFactor y.phaseProfile y'.phaseProfile q a.charge :
        ℂ) • WebSector.tensorMatrix l r F G := rfl

theorem sideMatrix_entry (q : ℤ) (F : x.Matrix x') (G : y.Matrix y') (t s) :
    sideMatrix l r q F G t s =
      (phaseFactor y.phaseProfile y'.phaseProfile q a.charge : ℂ) *
        (F (lo t) (lo s) * G (hi t) (hi s)) := rfl

theorem sideMatrix_inDegree {p q} {F : x.Matrix x'} {G : y.Matrix y'}
    (i : IsPolynomialAt p F) (j : IsPolynomialAt q G) : IsPolynomialAt (p+q)
      (sideMatrix l r q F G) :=
  (tensorMatrix_inDegree l r i j).smul _

theorem sideMatrix_mul {x'' : Web a b} {y'' : Web c d} (p q)
    (F : x.Matrix x') (G : y.Matrix y') (F' : x'.Matrix x'') (G' : y'.Matrix y'') :
    sideMatrix l r (q+p) (F'*F) (G'*G) = sideMatrix l r q F' G' * sideMatrix l r p F G := by
  rw [sideMatrix_eq, sideMatrix_eq, sideMatrix_eq, tensorMatrix_mul, Matrix.smul_mul,
      Matrix.mul_smul,
    smul_smul, ← Units.val_mul, phaseFactor_comp]

theorem sideMatrix_one :
    sideMatrix l r 0 (1 : x.Matrix x) (1 : y.Matrix y) = 1 := by
  rw [sideMatrix_eq, tensorMatrix_one, phaseFactor_one, Units.val_one, one_smul]

theorem sideMatrix_period (q) (F : x.Matrix x') (G : y.Matrix y') :
    sideMatrix l r (q+4) F G = sideMatrix l r q F G := by
  rw [sideMatrix_eq, sideMatrix_eq, phaseFactor_period]

def beside : BinaryOp (webModel a b) (webModel c d) (webModel e f) where
  obj x y := Web.side x y l r
  matrixMap _ q := sideMatrix l r q
  inDegree := sideMatrix_inDegree l r
  map_mul _ _ _ _ := sideMatrix_mul ..
  map_id _ _ := sideMatrix_one ..
  degree_sum _ _ := ⟨rfl, sideMatrix_period ..⟩

end

def operations : WebOperations where
  webModels := rowModel
  matchingModel := matchingModel
  decompositions := WebSector.split
  through r := WebSector.through (boundaryDegree r)
  stack r s t := stack (boundaryDegree r) (boundaryDegree s) (boundaryDegree t)
  beside r s u v := beside (boundaryDegree_add r u) (boundaryDegree_add s v)

end

end OAI.Geometry.Skein.SignedDisk.WebSector

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open scoped Matrix Classical

open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram Lee.Diagram.Position
open BoundaryWord (PreservesProduct SymmetricGroupThree)
open TangleMovie TangleMovie.Foam

variable {a b c d e f : BoundaryDegree} {X Y : Type}

section
variable {x x' : Web a b} {y y' : Web b c}

def leftColors (s : (x.stack y).Coloring X) : x.Coloring X :=
  (Boundary.components (x := x.diagram) (y := y.diagram) s).1

def rightColors (s : (x.stack y).Coloring X) : y.Coloring X :=
  (Boundary.components (x := x.diagram) (y := y.diagram) s).2

theorem leftBoundary_stack (s : (x.stack y).Coloring X) :
    leftBoundary s = leftBoundary (WebSector.leftColors s) :=
  congrArg WebSector.boundaryList (colors_components (x := x.diagram) (y := y.diagram) s).1

theorem rightBoundary_stack (s : (x.stack y).Coloring X) :
    rightBoundary s = rightBoundary (WebSector.rightColors s) :=
  congrArg WebSector.boundaryList (colors_components (x := x.diagram) (y := y.diagram) s).2

theorem seam (s : (x.stack y).Coloring X) :
    rightBoundary (WebSector.leftColors s) = leftBoundary (WebSector.rightColors s) :=
  congrArg WebSector.boundaryList (Boundary.compatible (x := x.diagram) (y := y.diagram) s)

theorem leftColors_colorMap (s : (x.stack y).Coloring X) (g : X → Y) :
    WebSector.leftColors (s.recolor g) = (WebSector.leftColors s).recolor g :=
  congrArg Prod.fst (components_recolor (x := x.diagram) (y := y.diagram) s g)

theorem rightColors_colorMap (s : (x.stack y).Coloring X) (g : X → Y) :
    WebSector.rightColors (s.recolor g) = (WebSector.rightColors s).recolor g :=
  congrArg Prod.snd (components_recolor (x := x.diagram) (y := y.diagram) s g)

theorem stack_ext {s t : (x.stack y).Coloring X} (i : WebSector.leftColors s =
      WebSector.leftColors t) (j : WebSector.rightColors s = WebSector.rightColors t) :
    s = t :=
  Tangle.state_ext (x := x.diagram) (y := y.diagram) (Prod.ext i j)

def glueColors (u : x.Coloring X) (v : y.Coloring X) (h : rightBoundary u = leftBoundary v) :
    (x.stack y).Coloring X :=
  glueColorings u v (boundaryColors_inj h)

theorem leftColors_glueColors (u : x.Coloring X) (v : y.Coloring X) (h) :
    WebSector.leftColors (glueColors u v h) = u :=
  congrArg Prod.fst (components_glue _ _ _)

theorem rightColors_glueColors (u : x.Coloring X) (v : y.Coloring X) (h) :
    WebSector.rightColors (glueColors u v h) = v :=
  congrArg Prod.snd (components_glue _ _ _)

theorem glueColors_eta (s : (x.stack y).Coloring X) :
    glueColors (WebSector.leftColors s) (WebSector.rightColors s) (seam s) = s :=
  stack_ext (leftColors_glueColors ..) (rightColors_glueColors ..)

def stackMatrix :
    x.Matrix x' →ₗ[ℂ] y.Matrix y' →ₗ[ℂ] (x.stack y).Matrix (x'.stack y') :=
  jointMap (stackJoint a b c)

theorem stackMatrix_entry (F : x.Matrix x') (G : y.Matrix y') (t s) :
    stackMatrix F G t s = F (WebSector.leftColors t) (WebSector.leftColors s) *
      G (WebSector.rightColors t) (WebSector.rightColors s) := rfl

theorem stackMatrix_one :
    stackMatrix (1 : x.Matrix x) (1 : y.Matrix y) = 1 :=
  joint_id (stackJoint a b c)

theorem stackMatrix_inDegree {F : x.Matrix x'} {G : y.Matrix y'} {p q}
    (i : IsPolynomialAt p F) (j : IsPolynomialAt q G) : IsPolynomialAt (p+q) (stackMatrix F G) :=
  joint_inDegree _ (gluing_addsGrades _ _ _) i j

end

theorem through_RightBoundary (s : (WebSector.through a).Coloring X) :
    rightBoundary s = leftBoundary s :=
  congrArg WebSector.boundaryList (identity_coloring_colors s).symm

theorem through_ext {s t : (WebSector.through a).Coloring X} (h : leftBoundary s = leftBoundary t) :
    s = t :=
  coloring_ext (boundaryColors_inj h)

def throughColors (a : BoundaryDegree) (w : List X) (h : w.length = a.size) :
    (WebSector.through a).Coloring X :=
  identityColoring _ (boundaryColors_surj w h).choose

theorem leftBoundary_throughColors (a : BoundaryDegree) (w : List X) (h : w.length = a.size) :
    leftBoundary (throughColors a w h) = w :=
  (congrArg WebSector.boundaryList (source_identityColoring _)).trans
    (boundaryColors_surj w h).choose_spec

theorem throughColors_eta (s : (WebSector.through a).Coloring X) :
    throughColors a (leftBoundary s) (leftBoundary_length s) = s :=
  through_ext (leftBoundary_throughColors ..)

section
variable {x x' : Web a b}

/-- Evaluate an entry in height coordinates. -/
def evalAt (h q : ℤ) (F : x.Matrix x') (t s) :=
  (phaseFactor x.phaseProfile x'.phaseProfile q h : ℂ) * F t s

theorem evalAt_zero (q : ℤ) (F : x.Matrix x') (t s) :
    evalAt 0 q F t s = F t s := by simp [evalAt,phaseFactor_zero]

theorem evalAt_sideMatrix (l : e = a+c) (r : f = b+d) {y y' : Web c d}
    (h p q : ℤ) (F : x.Matrix x') (G : y.Matrix y') (t s) :
    evalAt h (p+q) (sideMatrix l r q F G) t s =
      evalAt h p F (lo t) (lo s) * evalAt (h+a.charge) q G (hi t) (hi s) := by
  unfold evalAt
  rw [sideMatrix_entry, ← mul_assoc, ← Units.val_mul, phaseProfile_side, phaseProfile_side,
      phaseFactor_mul, mul_assoc,
    phaseFactor_lift, Units.val_mul, mul_mul_mul_comm]

end

structure WebIso (x y : Web a b) where
  colorEquiv {X : Type} : x.Coloring X ≃ y.Coloring X
  leftBoundary {X : Type} (s : x.Coloring X) : leftBoundary (colorEquiv s) = leftBoundary s
  rightBoundary {X : Type} (s : x.Coloring X) : rightBoundary (colorEquiv s) = rightBoundary s
  natural {X Y : Type} (s : x.Coloring X) (g : X → Y) : colorEquiv (s.recolor g) = (colorEquiv s).recolor g

namespace ColorSimp
attribute [scoped simp]
  leftBoundary_length rightBoundary_length leftBoundary_colorMap rightBoundary_colorMap
  leftBoundary_stack rightBoundary_stack leftBoundary_side rightBoundary_side
  lo_colorMap hi_colorMap leftColors_colorMap rightColors_colorMap
  lo_pairColors hi_pairColors leftColors_glueColors rightColors_glueColors
  through_RightBoundary leftBoundary_throughColors
  WebIso.leftBoundary WebIso.rightBoundary WebIso.natural
end ColorSimp

open scoped ColorSimp

namespace WebIso

variable {x y z : Web a b} (e : WebIso x y)

theorem aligned (s : x.Coloring X) : SameEnds s (e.colorEquiv s) := by simp [WebSector.aligned_iff]

def ofRelabeling (n : ColoringEquiv x.diagram y.diagram) : WebIso x y where
  colorEquiv := n.key.equiv _
  leftBoundary s := ((WebSector.aligned_iff ..).mp (n.align s)).1.symm
  rightBoundary s := ((WebSector.aligned_iff ..).mp (n.align s)).2.symm
  natural s g := n.key.natural g s

def refl (x : Web a b) : WebIso x x :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

def trans (f : WebIso y z) : WebIso x z :=
  ⟨e.colorEquiv.trans f.colorEquiv, by simp, by simp, by simp⟩

def symm : WebIso y x where
  colorEquiv := e.colorEquiv.symm
  leftBoundary s := by rw [← e.leftBoundary, Equiv.apply_symm_apply]
  rightBoundary s := by rw [← e.rightBoundary, Equiv.apply_symm_apply]
  natural s g := by apply e.colorEquiv.injective; simp

theorem colorEquiv_refl (s : x.Coloring X) : (refl x).colorEquiv s = s := rfl

theorem colorEquiv_trans (f : WebIso y z) (s : x.Coloring X) :
    (e.trans f).colorEquiv s = f.colorEquiv (e.colorEquiv s) := rfl

theorem symm_colorEquiv_colorEquiv (s : x.Coloring X) : e.symm.colorEquiv (e.colorEquiv s) = s :=
  e.colorEquiv.symm_apply_apply s

theorem colorEquiv_symm_colorEquiv (s : y.Coloring X) : e.colorEquiv (e.symm.colorEquiv s) = s :=
  e.colorEquiv.apply_symm_apply s

def transportColors : ColorEquiv x.diagram y.diagram where
  equiv := e.colorEquiv
  natural := e.natural
  even s p := by rw [(e.aligned s).1]

/-- Permutation matrix. -/
def mat : x.Matrix y := Matrix.of fun t s => if t = e.colorEquiv s then 1 else 0

theorem mat_entry (t s) : e.mat t s = if t = e.colorEquiv s then 1 else 0 := rfl

theorem mul_mat (F : y.Matrix z) (t s) :
    (F*e.mat) t s = F t (e.colorEquiv s) := by
  simp [Matrix.mul_apply, mat_entry]

theorem mat_mul (F : z.Matrix x) (t s) :
    (e.mat*F) (e.colorEquiv t) s = F t s := by
  simp [Matrix.mul_apply, mat_entry]

theorem mat_refl (x : Web a b) : (refl x).mat = 1 := by
  ext; rw [mat_entry, Matrix.one_apply, colorEquiv_refl]

theorem mat_trans (f : WebIso y z) : (e.trans f).mat = f.mat * e.mat := by
  ext; rw [mul_mat, mat_entry, mat_entry, colorEquiv_trans]

theorem mat_cancel : e.symm.mat * e.mat = 1 := by
  ext; rw [mul_mat, mat_entry, symm_colorEquiv_colorEquiv, Matrix.one_apply]

theorem mat_cancel' : e.mat * e.symm.mat = 1 := e.symm.mat_cancel

theorem tensorMatrix_iff {x' y' : Web a b} (e' : WebIso x' y')
    (F : x.Matrix x') (G : y.Matrix y') :
    e'.mat * F = G * e.mat ↔ ∀ t s, F t s = G (e'.colorEquiv t) (e.colorEquiv s) := by
  constructor
  · intro h t s
    rw [← e'.mat_mul F, h, mul_mat]
  · intro h
    ext t s
    obtain ⟨t, rfl⟩ := e'.colorEquiv.surjective t
    rw [mat_mul, mul_mat, h]

end WebIso

open Lee.ModFour in
theorem Web.one_inDegree (x : Web a b) : IsPolynomialAt 0 (1 : x.Matrix x) :=
  (isPolynomialAt_iff (Decomposition.choose _) (Decomposition.choose _)).mpr
    ⟨identity_filtered, by rw [Homogeneous, quarterTurn_one, phase_zero, one_smul]⟩

theorem WebIso.inDegree {x y : Web a b} (e : WebIso x y) : IsPolynomialAt 0 e.mat := by
  have h : ColorEquiv.Compatible e.transportColors (WebIso.refl y).transportColors := by
    intro X s t
    change _ ↔ SameEnds (e.colorEquiv s) t
    simp [WebSector.aligned_iff]
  convert ColorEquiv.inDegree _ _ h (Web.one_inDegree y) using 1
  ext t s
  change _ = (1 : y.Matrix y) t (e.colorEquiv s)
  rw [Matrix.one_apply, WebIso.mat_entry]

namespace ColorSimp
attribute [scoped simp] WebIso.colorEquiv_refl WebIso.colorEquiv_trans WebIso.symm_colorEquiv_colorEquiv WebIso.colorEquiv_symm_colorEquiv
end ColorSimp

namespace WebIso

def form {x y : Web a b}
    (f : ∀ {X}, x.Coloring X → y.Coloring X) (g : ∀ {X}, y.Coloring X → x.Coloring X)
    (l : ∀ {X} (s : x.Coloring X), g (f s) = s) (r : ∀ {X} (s : y.Coloring X), f (g s) = s)
    (w : ∀ {X} (s : x.Coloring X), WebSector.leftBoundary (f s) = WebSector.leftBoundary s)
    (e : ∀ {X} (s : x.Coloring X), WebSector.rightBoundary (f s) = WebSector.rightBoundary s)
    (n : ∀ {X Y} (s : x.Coloring X) (h : X → Y), f (s.recolor h) = (f s).recolor h) : WebIso x y :=
  ⟨⟨f, g, l, r⟩, w, e, n⟩

section
variable {x x' : Web a b} {y y' : Web b c}
    (u : WebIso x x') (v : WebIso y y')

def stack : WebIso (x.stack y) (x'.stack y') := by
  refine form (fun s => glueColors (u.colorEquiv (WebSector.leftColors s))
      (v.colorEquiv (WebSector.rightColors s)) (by simp [seam]))
    (fun s => glueColors (u.symm.colorEquiv (WebSector.leftColors s)) (v.symm.colorEquiv (WebSector.rightColors s)) (by simp [seam]))
    ?_ ?_ ?_ ?_ ?_
  all_goals intros
  all_goals try apply stack_ext
  all_goals simp

theorem leftColors_stack (s : (x.stack y).Coloring X) :
    WebSector.leftColors ((u.stack v).colorEquiv s) = u.colorEquiv (WebSector.leftColors s) :=
      leftColors_glueColors _ _ (by simp [seam])

theorem rightColors_stack (s : (x.stack y).Coloring X) :
    WebSector.rightColors ((u.stack v).colorEquiv s) = v.colorEquiv (WebSector.rightColors s) :=
      rightColors_glueColors _ _ (by simp [seam])

theorem symm_stack : (u.stack v).symm = u.symm.stack v.symm := rfl

theorem mat_stack : (u.stack v).mat = stackMatrix u.mat v.mat := by
  ext t s
  rw [stackMatrix_entry, mat_entry, mat_entry, mat_entry, ← leftColors_stack u v s,
    ← rightColors_stack u v s]
  have :
      ∀ r, t = r ↔ WebSector.leftColors t = WebSector.leftColors r ∧ WebSector.rightColors t =
        WebSector.rightColors r :=
    fun _ => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => stack_ext h.1 h.2⟩
  simp [this, ite_and]
  split_ifs <;> rfl

end

variable {x x' : Web a b} {y y' : Web c d}
    (u : WebIso x x') (v : WebIso y y') (l : e = a+c) (r : f = b+d)

def side : WebIso (x.side y l r) (x'.side y' l r) := by
  refine form (fun s => pairColors l r (u.colorEquiv (lo s)) (v.colorEquiv (hi s)))
    (fun s => pairColors l r (u.symm.colorEquiv (lo s)) (v.symm.colorEquiv (hi s)))
    ?_ ?_ ?_ ?_ ?_
  all_goals intros
  all_goals try apply side_ext
  all_goals simp

theorem lo_side (s : (x.side y l r).Coloring X) :
    lo ((u.side v l r).colorEquiv s) = u.colorEquiv (lo s) := lo_pairColors ..

theorem hi_side (s : (x.side y l r).Coloring X) :
    hi ((u.side v l r).colorEquiv s) = v.colorEquiv (hi s) := hi_pairColors ..

theorem symm_side : (u.side v l r).symm = u.symm.side v.symm l r := rfl

theorem mat_side_tensorMatrix : (u.side v l r).mat = WebSector.tensorMatrix l r u.mat v.mat := by
  ext t s
  rw [tensorMatrix_entry, mat_entry, mat_entry, mat_entry, ← lo_side u v l r s,
    ← hi_side u v l r s]
  have : ∀ s, t = s ↔ lo t = lo s ∧ hi t = hi s :=
    fun _ => ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => side_ext h.1 h.2⟩
  simp [this, ite_and]
  split_ifs <;> rfl

theorem mat_side (h : y.phaseProfile = y'.phaseProfile) :
    (u.side v l r).mat = sideMatrix l r 0 u.mat v.mat := by
  rw [mat_side_tensorMatrix, sideMatrix_eq, h, phaseFactor_one, Units.val_one, one_smul]

end WebIso

namespace ColorSimp
attribute [scoped simp]
  WebIso.leftColors_stack WebIso.rightColors_stack WebIso.lo_side WebIso.hi_side
  WebIso.symm_stack WebIso.symm_side
end ColorSimp

end

end OAI.Geometry.Skein.SignedDisk.WebSector
