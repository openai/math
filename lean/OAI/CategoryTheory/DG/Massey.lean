import OAI.Geometry.ExoticSphere.JetBounds.Characterization

/-!
Primitives, indeterminacy and a module criterion for detecting a nonzero triple Massey product.
-/

/-! An enhanced map given by a bimodule/mark induces a map on triple Massey product values. Here
we do a direct calculation, lifting a target Massey datum, including its value, along an
arrow satisfying just `Morita.ConeBound 2`. No derived-algebra strictification needed. See
`pullback_nonzeroTriple` and `nonzero_class_of_triple`. -/

namespace OAI.CategoryTheory.DG.Massey

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG

abbrev complex (A : Morita.DGAlgebra) := A.homComplex () ()

abbrev product (A : Morita.DGAlgebra) : Pairing (complex A) (complex A) (complex A) :=
  A.compPair () () ()
local infixr:70 " ⊙ " => Pairing.e (Massey.product _)
abbrev NonzeroTriple (A : Morita.DGAlgebra) :=
  Geometry.ExoticSphere.JetBounds.MasseyWitness (complex A) (Massey.product A).braided

abbrev inputDegree : Degree := (-1, 2)

abbrev primitiveDegree : Degree := (-3, 4)

structure InputCycle (A : Morita.DGAlgebra) where
  val : complex A
  homogeneous : val ∈ (complex A).G inputDegree
  cycle : (complex A).d val = 0

variable {A B : Morita.DGAlgebra}

structure Primitive (x y : InputCycle A) where
  val : complex A
  homogeneous : val ∈ (complex A).G primitiveDegree
  diff : (complex A).d val = x.val ⊙ y.val

structure DefiningSystem (A : Morita.DGAlgebra) where
  x : InputCycle A
  y : InputCycle A
  squarePrimitive : Primitive x x
  mixedPrimitive : Primitive y x

private lemma assoc (x y z : complex A) : (x ⊙ y) ⊙ z = x ⊙ y ⊙ z :=
  (A.assoc ..).symm

private lemma sign_inputDegree : sign ℂ inputDegree = -1 := by norm_num [sign, inputDegree]

private lemma sign_primitiveDegree : sign ℂ primitiveDegree = -1 := by
  norm_num [sign, primitiveDegree]

namespace DefiningSystem

def representative (w : DefiningSystem A) : complex A :=
  w.mixedPrimitive.val ⊙ w.x.val + w.y.val ⊙ w.squarePrimitive.val

lemma representative_degree (w : DefiningSystem A) : w.representative ∈ (complex A).G (-4, 6) :=
  Submodule.add_mem _ ((Massey.product A).deg w.mixedPrimitive.homogeneous w.x.homogeneous)
    ((Massey.product A).deg w.y.homogeneous w.squarePrimitive.homogeneous)

lemma closed (w : DefiningSystem A) : (complex A).d w.representative = 0 := by
  rw [representative, map_add, (Massey.product A).diff w.mixedPrimitive.homogeneous,
      (Massey.product A).diff w.y.homogeneous,
    w.mixedPrimitive.diff, w.squarePrimitive.diff, w.x.cycle, w.y.cycle, sign_inputDegree, assoc]
  simp

def value (w : DefiningSystem A) := (complex A).cl _ w.closed

lemma value_degree (w : DefiningSystem A) : Morita.Homogeneous (-4, 6) w.value :=
  (complex A).cl_G _ w.representative_degree

private lemma opposite_product_odd {x y : complex A} (hx : x ∈ (complex A).G inputDegree)
    (hy : y ∈ (complex A).G inputDegree) :
    (Massey.product A).braided.e y x = -(x ⊙ y) := by
  rw [(Massey.product A).braided_apply hx hy, show koszulSign inputDegree inputDegree =
      -1 by norm_num [koszulSign, inputDegree], neg_one_smul]

private lemma opposite_triple_eq {x y f g : complex A} (hx : x ∈ (complex A).G inputDegree)
    (hy : y ∈ (complex A).G inputDegree)
    (hf : f ∈ (complex A).G primitiveDegree) (hg : g ∈ (complex A).G primitiveDegree) :
    (Massey.product A).braided.e x g + (Massey.product A).braided.e f y = (-g) ⊙ x + y ⊙ (-f) := by
  rw [(Massey.product A).braided_apply hg hx, (Massey.product A).braided_apply hy hf,
    show koszulSign inputDegree primitiveDegree = -1 by norm_num [koszulSign, inputDegree, primitiveDegree], show koszulSign primitiveDegree inputDegree = -1 by norm_num [koszulSign, primitiveDegree, inputDegree]]
  simp

theorem nonzeroTriple_iff : Nonempty (NonzeroTriple A) ↔ ∃ w : DefiningSystem A, w.value ≠ 0 := by
  constructor
  · rintro ⟨sp⟩
    let x : InputCycle A := ⟨sp.x, sp.x_degree, sp.dx⟩
    let y : InputCycle A := ⟨sp.y, sp.y_degree, sp.dy⟩
    let f : Primitive x x :=
      ⟨-sp.s, Submodule.neg_mem _ sp.s_degree,
        by rw [map_neg, sp.ds, opposite_product_odd sp.x_degree sp.x_degree, neg_neg]⟩
    let g : Primitive y x :=
      ⟨-sp.t, Submodule.neg_mem _ sp.t_degree,
        by rw [map_neg, sp.dt, opposite_product_odd sp.y_degree sp.x_degree, neg_neg]⟩
    refine ⟨⟨x, y, f, g⟩, fun e => ?_⟩
    obtain ⟨m, hm⟩ := ((complex A).cl_eq0 _).mp e
    exact sp.not_exact m (hm.trans (opposite_triple_eq sp.x_degree sp.y_degree sp.s_degree
          sp.t_degree).symm)
  · rintro ⟨w, hw⟩
    have f := Submodule.neg_mem _ w.squarePrimitive.homogeneous
    have g := Submodule.neg_mem _ w.mixedPrimitive.homogeneous
    refine ⟨⟨_, _, w.x.homogeneous, w.y.homogeneous, w.x.cycle, w.y.cycle, _, _, f, g, ?_, ?_, ?_⟩⟩
    · rw [opposite_product_odd w.x.homogeneous w.x.homogeneous, map_neg, w.squarePrimitive.diff]
    · rw [opposite_product_odd w.y.homogeneous w.x.homogeneous, map_neg, w.mixedPrimitive.diff]
    · rw [opposite_triple_eq w.x.homogeneous w.y.homogeneous f g, neg_neg, neg_neg]
      exact fun m hm => hw (((complex A).cl_eq0 _).mpr ⟨m, hm⟩)

end DefiningSystem

lemma nonzero_class_of_triple (sp : Nonempty (NonzeroTriple A)) :
    ∃ u : Morita.Cohomology (complex A), Morita.Homogeneous (-4, 6) u ∧ u ≠ 0 := by
  obtain ⟨w, hw⟩ := DefiningSystem.nonzeroTriple_iff.mp sp
  exact ⟨_, w.value_degree, hw⟩

/-- Solve a boundary problem in X compatibly with a given solution after mapping to Y. -/
theorem lift_boundary {X Y : Cochain} {n : ℤ} {g} (f : Hom X Y)
    (gap : Morita.ConeBound n (Morita.CohomologyMap.ofMap f)) (h : totalDegree g < n)
    {x} (xg : x ∈ X.G (g+step)) (dx : X.d x = 0)
    {y} (yg : y ∈ Y.G g) (dy : Y.d y = f x) :
    ∃ u ∈ X.G g, X.d u = x ∧ ∃ v ∈ Y.G (g-step), Y.d v = f u - y := by
  have hh : totalDegree (g+step) ≤ n := by rw [totalDegree_add, totalDegree_step]; omega
  have ex : X.cl x dx = 0 :=
    gap.inj hh (X.cl_G dx xg) ((Y.cl_eq0 (map_closed f dx)).mpr ⟨y, dy⟩)
  obtain ⟨a, ag, da⟩ :=
    Morita.primitiveOfEq xg (Submodule.zero_mem _) (ex.trans (X.cl_zero (map_zero _)).symm)
  rw [add_sub_cancel_right] at ag
  rw [sub_zero] at da
  have loc : y - f a ∈ Y.G g := Submodule.sub_mem _ yg (f.preservesDegree ag)
  have closed : Y.d (y - f a) = 0 := by rw [map_sub, dy, ← f.commute_d, da, sub_self]
  obtain ⟨t, tg, et⟩ := gap.surj h (Y.cl_G closed loc)
  obtain ⟨b, bg, db, rfl⟩ := tg.representative
  obtain ⟨v, vg, dv⟩ :=
    Morita.primitiveOfEq (f.preservesDegree bg) loc (show Y.cl (f b) (map_closed f db) = _ from et)
  change Y.d v = f b - (y - f a) at dv
  exact ⟨a + b, Submodule.add_mem _ ag bg, by rw [map_add, da, db, add_zero],
    v, vg, by rw [dv, f.map_add]; abel⟩

variable (F : Morita.AlgebraMorphism A B)

abbrev bimodule := F.bimodule.c () ()

abbrev rightAction : Pairing (bimodule F) (complex B) (bimodule F) := F.bimodule.pairRight () () ()

abbrev leftAction : Pairing (complex A) (bimodule F) (bimodule F) := F.bimodule.pairLeft () () ()

def mark : bimodule F := (F.degree_mark ()).representative.val

local infixr:70 " ≪ " => Pairing.e (rightAction _)
local infixr:70 " ≫ " => Pairing.e (leftAction _)

private def actOnMark : Hom (complex A) (bimodule F) where
  map := (leftAction F).e.flip (mark F)
  preservesDegree := @fun g _ xg => add_zero g ▸ (leftAction F).deg xg (F.degree_mark ()).representative.degree
  comm x := by
    have h : (bimodule F).d (mark F) = 0 := (F.degree_mark ()).representative.closed
    change _ = (bimodule F).d (x ≫ mark F)
    rw [(leftAction F).deriv, h, map_zero, add_zero]; rfl

abbrev HasGap : Prop := Morita.ConeBound 2 (F.mapCohomology (i := ()) (i' := ()))

private lemma mark_degree : mark F ∈ (bimodule F).G 0 := (F.degree_mark ()).representative.degree

private lemma mark_closed : (bimodule F).d (mark F) = 0 := (F.degree_mark ()).representative.closed

private lemma mark_class : (bimodule F).cl _ (mark_closed F) = F.mark () :=
  (F.degree_mark ()).representative.class_eq

private lemma actOnMark_gap (h : HasGap F) :
    Morita.ConeBound 2 (Morita.CohomologyMap.ofMap (actOnMark F)) := by
  let k := Morita.CohomologyMap.atLeft (rightAction F) (F.degree_mark ())
  apply Morita.ConeBound.post (g := k) h (.of_bij (F.universal ..))
  intro x
  rw [show k (F.mapCohomology x) = x ▷ F.mark () from F.lift_mark x]
  obtain ⟨x, dx, rfl⟩ := (complex A).surj x
  rw [← mark_class F]; rfl

structure CycleLift (x : InputCycle B) where
  src : InputCycle A
  path : bimodule F
  homogeneous : path ∈ (bimodule F).G (inputDegree-step)
  diff : (bimodule F).d path = src.val ≫ mark F - mark F ≪ x.val

lemma exists_cycleLift (h : HasGap F) (x : InputCycle B) : Nonempty (CycleLift F x) := by
  have dd : (bimodule F).d (mark F ≪ x.val) = actOnMark F 0 := by
    rw [(rightAction F).deriv_closed (mark_closed F) x.cycle, (actOnMark F).map_zero]
  obtain ⟨a, ag, da, u, ug, du⟩ :=
    lift_boundary (actOnMark F) (actOnMark_gap F h) (g := inputDegree) (by decide)
    (Submodule.zero_mem _) (map_zero _) ((rightAction F).deg (mark_degree F) x.homogeneous) dd
  exact ⟨⟨⟨a, ag, da⟩, u, ug, du⟩⟩

private lemma right_assoc (u : bimodule F) (x y : complex B) :
    (u ≪ x) ≪ y = u ≪ x ⊙ y := (F.bimodule.underlying.assocRight ..).symm

private lemma left_assoc (x y : complex A) (u : bimodule F) :
    (x ⊙ y) ≫ u = x ≫ y ≫ u := (F.bimodule.underlying.assocLeft ..).symm

private lemma actions_commute (x : complex A) (u : bimodule F) (y : complex B) :
    (x ≫ u) ≪ y = x ≫ u ≪ y := F.bimodule.underlying.assoc' ..

private lemma sign_path : sign ℂ (inputDegree-step) = 1 := by
  change (-1 : ℂ)^(-2 : ℤ) = 1; norm_num

variable {F} {x y : InputCycle B}

structure PrimitiveLift (a : CycleLift F x) (b : CycleLift F y) (f : Primitive x y) where
  src : Primitive a.src b.src
  path : bimodule F
  homogeneous : path ∈ (bimodule F).G (primitiveDegree-step)
  diff : (bimodule F).d path = src.val ≫ mark F -
    (mark F ≪ f.val - a.src.val ≫ b.path + a.path ≪ y.val)

lemma exists_primitiveLift (h : HasGap F) (a : CycleLift F x) (b : CycleLift F y)
    (f : Primitive x y) :
    Nonempty (PrimitiveLift a b f) := by
  let v := mark F ≪ f.val - a.src.val ≫ b.path + a.path ≪ y.val
  have vg : v ∈ (bimodule F).G primitiveDegree :=
    Submodule.add_mem _
      (Submodule.sub_mem _ ((rightAction F).deg (mark_degree F) f.homogeneous) ((leftAction F).deg a.src.homogeneous b.homogeneous))
      ((rightAction F).deg a.homogeneous y.homogeneous)
  have dv : (bimodule F).d v = (a.src.val ⊙ b.src.val) ≫ mark F := by
    unfold v
    rw [map_add, map_sub, (rightAction F).diff (mark_degree F),
        (leftAction F).diff a.src.homogeneous, (rightAction F).diff a.homogeneous,
      a.diff, b.diff, mark_closed F, f.diff, a.src.cycle, y.cycle, Algebra.BigradedComplex.sign_zero, sign_inputDegree]
    simp only [map_sub, LinearMap.sub_apply, map_zero, LinearMap.zero_apply, smul_zero,
      neg_one_smul, one_smul, right_assoc, left_assoc, actions_commute]
    abel
  obtain ⟨z, zg, dz, w, wg, dw⟩ :=
    lift_boundary (actOnMark F) (actOnMark_gap F h) (g := primitiveDegree) (by decide)
    ((Massey.product A).deg (i := inputDegree) (j := inputDegree) a.src.homogeneous b.src.homogeneous) ((Massey.product A).deriv_closed a.src.cycle b.src.cycle) vg dv
  exact ⟨⟨⟨z, zg, dz⟩, w, wg, dw⟩⟩

lemma map_value (w : DefiningSystem B) (a : CycleLift F w.x) (b : CycleLift F w.y)
    (t : PrimitiveLift a a w.squarePrimitive) (u : PrimitiveLift b a w.mixedPrimitive) :
    F.mapCohomology (DefiningSystem.mk _ _ t.src u.src).value = w.value := by
  apply (F.universal ..).injective
  dsimp only
  rw [F.lift_mark, ← mark_class F]
  let w' := DefiningSystem.mk _ _ t.src u.src
  change (leftAction F).H.e w'.value _ = (rightAction F).H.e _ w.value
  rw [DefiningSystem.value, DefiningSystem.value, Pairing.H_cl, Pairing.H_cl]
  apply ((bimodule F).cl_eq ..).mpr
  refine ⟨u.path ≪ w.x.val + b.path ≪ w.squarePrimitive.val -
    u.src.val ≫ a.path - b.src.val ≫ t.path, ?_⟩
  rw [map_sub, map_sub, map_add, (rightAction F).diff u.homogeneous,
      (rightAction F).diff b.homogeneous,
    (leftAction F).diff u.src.homogeneous, (leftAction F).diff b.src.homogeneous,
    u.diff, b.diff, a.diff, t.diff, w.squarePrimitive.diff, w.x.cycle, b.src.cycle,
    u.src.diff, sign_inputDegree, sign_primitiveDegree, sign_path]
  simp only [DefiningSystem.representative, w', map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
    map_zero, LinearMap.zero_apply, smul_zero, one_smul, neg_one_smul, right_assoc, left_assoc, actions_commute]
  abel

variable (F)

lemma lift_value (h : HasGap F) (w : DefiningSystem B) :
    ∃ w' : DefiningSystem A, F.mapCohomology w'.value = w.value := by
  obtain ⟨a⟩ := exists_cycleLift F h w.x
  obtain ⟨b⟩ := exists_cycleLift F h w.y
  obtain ⟨t⟩ := exists_primitiveLift h a a w.squarePrimitive
  obtain ⟨u⟩ := exists_primitiveLift h b a w.mixedPrimitive
  exact ⟨_, map_value w a b t u⟩

theorem pullback_nonzeroTriple (h : HasGap F) (sp : Nonempty (NonzeroTriple B)) :
    Nonempty (NonzeroTriple A) := by
  rw [DefiningSystem.nonzeroTriple_iff] at sp ⊢
  obtain ⟨w, hw⟩ := sp
  obtain ⟨v, hv⟩ := lift_value F h w
  exact ⟨v, fun e => hw (by rw [← hv, e, map_zero])⟩

end

end OAI.CategoryTheory.DG.Massey

/-! ## Arc -/

namespace OAI.CategoryTheory.DG.Massey

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG

local infixr:70 " ⊙ " => Pairing.e (Massey.product _)

structure ModuleAction (T : Morita.DGAlgebra) (N : Cochain) where
  mul : Pairing (complex T) N N
  assoc (x y z) : mul.e (x ⊙ y) z = mul.e x (mul.e y z)

variable {T : Morita.DGAlgebra} {N : Cochain}

def ModuleAction.FreeCohomology (a : ModuleAction T N) : Prop :=
  ∃ u : Morita.Cohomology N, Morita.Homogeneous 0 u ∧ Function.Bijective (a.mul.H.e.flip u)

structure NullSquare (N : Cochain) where
  oddOp : N →ₗ[ℂ] N
  squareHomotopy : N →ₗ[ℂ] N
  Jg {g z} : z ∈ N.G g → oddOp z ∈ N.G (inputDegree+g)
  Kg {g z} : z ∈ N.G g → squareHomotopy z ∈ N.G (primitiveDegree+g)
  anticommutes (z) : N.d (oddOp z) = - oddOp (N.d z)
  homotopy_square (z) : N.d (squareHomotopy z) = oddOp (oddOp z) - squareHomotopy (N.d z)

structure ModuleWitness (b : NullSquare N) where
  y : N
  yg : y ∈ N.G inputDegree
  dy : N.d y = 0
  t : N
  tg : t ∈ N.G primitiveDegree
  dt : N.d t = b.oddOp y
  not_exact (m) : N.d m ≠ b.oddOp t + b.squareHomotopy y

namespace ModuleAction

variable (a : ModuleAction T N) (b : NullSquare N)
local infixr:70 " ≫ " => Pairing.e a.mul

structure Supercommutes : Prop where
  j {g x} (h : x ∈ (complex T).G g) (z) : b.oddOp (x ≫ z) = sign ℂ g • (x ≫ b.oddOp z)
  k {g x} (h : x ∈ (complex T).G g) (z) : b.squareHomotopy (x ≫ z) = sign ℂ g • (x ≫ b.squareHomotopy z)

def evalAtCycle {u} (ug : u ∈ N.G 0) (du : N.d u = 0) :
    Hom (complex T) N where
  map := a.mul.e.flip u
  preservesDegree := @fun g _ h => add_zero g ▸ a.mul.deg h ug
  comm x := by change _ = N.d (x ≫ u); rw [a.mul.deriv, du, map_zero, add_zero]; rfl

structure GeneratorWithGap where
  val : N
  gr : val ∈ N.G 0
  cyc : N.d val = 0
  gap : Morita.ConeBound 2 (Morita.CohomologyMap.ofMap (a.evalAtCycle gr cyc))

lemma exists_generatorWithGap (f : a.FreeCohomology) : Nonempty a.GeneratorWithGap := by
  obtain ⟨u, hu, k⟩ := f
  obtain ⟨v, g, c, rfl⟩ := hu.representative
  refine ⟨⟨v, g, c, Morita.ConeBound.of_bij ?_⟩⟩
  have h :
      ⇑(Morita.CohomologyMap.ofMap (a.evalAtCycle g c)) = (a.mul.H.e.flip (N.cl v c) :
          Morita.Cohomology (complex T) → Morita.Cohomology N) := by
    funext x
    obtain ⟨_, _, rfl⟩ := (complex T).surj x
    rfl
  rw [h]
  exact k

lemma lift_cycle (u : a.GeneratorWithGap) {y} (yg : y ∈ N.G inputDegree) (dy : N.d y = 0) :
    ∃ x : InputCycle T, ∃ v ∈ N.G (inputDegree-step), N.d v = x.val ≫ u.val - y := by
  let f := a.evalAtCycle u.gr u.cyc
  obtain ⟨x, h, c, t, g, e⟩ := lift_boundary f u.gap (g := inputDegree) (by decide)
    (Submodule.zero_mem _) (map_zero _) yg (dy.trans f.map_zero.symm)
  exact ⟨⟨x, h, c⟩, t, g, e⟩

lemma lift_primitive (u : a.GeneratorWithGap) (x y : InputCycle T) {z}
    (zg : z ∈ N.G primitiveDegree) (dz : N.d z = (x.val ⊙ y.val) ≫ u.val) :
    ∃ f : Primitive x y, ∃ v, N.d v = f.val ≫ u.val - z := by
  obtain ⟨r, h, c, t, _, e⟩ := lift_boundary _ u.gap (g := primitiveDegree) (by decide)
    ((Massey.product T).deg (i := inputDegree) (j := inputDegree) x.homogeneous y.homogeneous)
    ((Massey.product T).deriv_closed x.cycle y.cycle) zg dz
  exact ⟨⟨r, h, c⟩, t, e⟩

private lemma neg_d : sign ℂ inputDegree = -1 := by norm_num [sign, inputDegree]

private lemma neg_s : sign ℂ primitiveDegree = -1 := by norm_num [sign, primitiveDegree]

lemma pair (c : a.Supercommutes b) (u : a.GeneratorWithGap)
    {x : InputCycle T} {v} (vg : v ∈ N.G (inputDegree-step))
    (dv : N.d v = x.val ≫ u.val - b.oddOp u.val)
    {y : InputCycle T} {w} (wg : w ∈ N.G (inputDegree-step))
    {r} (dw : N.d w = y.val ≫ u.val - r)
    {t} (tg : t ∈ N.G primitiveDegree) (dt : N.d t = b.oddOp r) :
    ∃ f : Primitive y x, ∃ l, N.d l =
      f.val ≫ u.val - (-(y.val ≫ v) + b.oddOp w - t) := by
  refine lift_primitive a u y x (Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.neg_mem _ (a.mul.deg y.homogeneous vg)) (b.Jg wg)) tg) ?_
  rw [map_sub, map_add, map_neg, a.mul.diff y.homogeneous, y.cycle, neg_d, b.anticommutes, dv, dw,
      dt,
    map_sub, map_sub, c.j y.homogeneous, neg_d, a.assoc]
  simp

theorem nonzeroTriple_of_moduleWitness (f : a.FreeCohomology) (c : a.Supercommutes b)
    (z : ModuleWitness b) : Nonempty (NonzeroTriple T) := by
  obtain ⟨u⟩ := a.exists_generatorWithGap f
  obtain ⟨x, v, vg, dv⟩ :=
    lift_cycle a u (show b.oddOp u.val ∈ N.G inputDegree by simpa using b.Jg u.gr)
    (by simp [b.anticommutes, u.cyc])
  obtain ⟨y, w, wg, dw⟩ := lift_cycle a u z.yg z.dy
  obtain ⟨ff, l, dl⟩ := pair a b c u vg dv vg dv
    (show b.squareHomotopy u.val ∈ N.G primitiveDegree by simpa using b.Kg u.gr)
    (by simp [b.homotopy_square, u.cyc])
  obtain ⟨gg, e, de⟩ := pair a b c u vg dv wg dw z.tg z.dt
  refine DefiningSystem.nonzeroTriple_iff.mpr ⟨⟨x, y, ff, gg⟩, fun eq => ?_⟩
  obtain ⟨m, dm⟩ := ((complex T).cl_eq0 _).mp eq
  change (complex T).d m = gg.val ⊙ x.val + y.val ⊙ ff.val at dm
  apply z.not_exact (m ≫ u.val - (b.oddOp e - gg.val ≫ v - y.val ≫ l - b.squareHomotopy w))
  rw [map_sub, map_sub, map_sub, map_sub, b.anticommutes, b.homotopy_square,
      a.mul.diff gg.homogeneous, a.mul.diff y.homogeneous,
    de, dl, dw, dv, y.cycle, gg.diff,
    a.mul.deriv, dm, u.cyc]
  simp only [map_sub, map_add, map_neg, map_zero, LinearMap.zero_apply, LinearMap.add_apply,
    a.assoc, c.j gg.homogeneous, c.j y.homogeneous, c.k y.homogeneous, neg_s, neg_d, neg_one_smul]
  abel

end ModuleAction

end

end OAI.CategoryTheory.DG.Massey
