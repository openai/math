import OAI.Geometry.ExoticSphere.MeridianTrace.CupCap
import OAI.Geometry.ExoticSphere.MeridianTrace.DiagonalResolution
import OAI.Geometry.ExoticSphere.MeridianTrace.TensorComparison

/-!
The two tensor slots carry central dot actions and transport the lifted cycle to the tensor
comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

variable {X Y Z : Cochain} {A B : DGCat}

lemma ConcentratedInZero.tensor (hx : ConcentratedInZero X) (hy : ConcentratedInZero Y) :
    ConcentratedInZero (X ⊗ Y) := by
  intro i hi z hz
  obtain ⟨z, rfl⟩ := hz
  induction z using Tensor.ind with
  | ha => simp [*]
  | hp x y j k xj yk =>
    by_cases e : j+k = i
    · by_cases h : j.1 = 0
      · rw [hy _ yk, map_zero, map_zero]
        cases e; simpa [h] using hi
      · rw [hx h xj, map_zero]; simp
    · obtain ⟨z, h⟩ := (product X Y).deg xj yk
      rw [← h]
      exact Grading.proj_orthogonal _ _ _ z (Ne.symm e)

lemma ConcentratedHoms.opp (ha : ConcentratedHoms A) : ConcentratedHoms (opp.obj A) :=
  fun a b => ha b a

lemma ConcentratedHoms.box (ha : ConcentratedHoms A) (hb : ConcentratedHoms B) :
    ConcentratedHoms (A ⊗ B) :=
  fun _ _ => (ha _ _).tensor (hb _ _)

lemma ConcentratedInZero.turn' (h : ConcentratedInZero Y) (p : Pairing X Y Z) (x y) :
    p.braided.e y x = p.e x y := by
  induction y using h.ind with
  | gr i gi y hy =>
    induction x using X.cx.toGrading.induction with
    | H _ _ hx => rw [p.braided_apply hx hy]; simp [gi,koszulSign]
    | A => simp [*]
  | add => simp [*]

/-- Plain vector composition. -/
abbrev composition {a b c : A.Obj} :
    A.homComplex b c →ₗ[ℂ] A.homComplex a b →ₗ[ℂ] A.homComplex a c :=
  (A.comp a b c).e

local infixr:70 " ◦ " => composition

lemma onc {a b c : A.Obj} (dry : ConcentratedHoms A) (x : A.homComplex b c) (y : A.homComplex a b) :
    composition (A := opp.obj A) y x = x ◦ y :=
  (dry _ _).turn (A.comp a b c) x y

variable {a a' : A.Obj} {b b' : B.Obj}

/-- Western edge (= first slot inclusion). -/
abbrev W (b : B.Obj) : Hom (A.homComplex a a') ((A ⊗ B).homComplex (a, b) (a', b)) :=
  (Grassmann.alongA A b).map a a'

abbrev E (a : A.Obj) : Hom (B.homComplex b b') ((A ⊗ B).homComplex (a, b) (a, b')) :=
  (Grassmann.alongB a B).map b b'

lemma we (x : A.homComplex a a') (y : B.homComplex b b') :
    tensorVec x y = W b' x ◦ E a y := by
  refine (Grassmann.pair_naturality_iff (product _ _) ((A ⊗ B).comp ..)
    (W b') (E a) (𝟙 _)).mp ?_ x y
  intro x y
  rw [Grassmann.map_id, Grassmann.bi_product]
  change Grassmann.tensorHom x y =
    Grassmann.mul (Grassmann.via (Grassmann.alongA A b') x) (Grassmann.via (Grassmann.alongB a B) y)
  rw [Grassmann.via_alongA, Grassmann.via_alongB, Grassmann.mul_tensorHom, Grassmann.mul_ident,
      Grassmann.ident_mul]

lemma actions_commute (dry : ConcentratedHoms A) (x : A.homComplex a a') (y : B.homComplex b b') :
    W b' x ◦ E a y = E a' y ◦ W b x := by
  refine (we x y).symm.trans (((dry _ _).turn (product _ _) x y).symm.trans ?_)
  refine (Grassmann.pair_naturality_iff _ ((A ⊗ B).comp ..)
    (E a') (W b) (𝟙 _)).mp ?_ y x
  intro y x
  rw [Grassmann.map_id, Grassmann.bi_transform, Grassmann.bi_product]
  change Grassmann.tensorHom x y =
    Grassmann.mul (Grassmann.via (Grassmann.alongB a' B) y) (Grassmann.via (Grassmann.alongA A b) x)
  rw [Grassmann.via_alongA, Grassmann.via_alongB, Grassmann.mul_tensorHom, Grassmann.mul_ident,
      Grassmann.ident_mul]

lemma tensor_induction (P : ∀ {s t}, (A ⊗ B).homComplex s t → Prop)
    (west : ∀ {i j : A.Obj} (k : B.Obj) (x : A.homComplex i j), P (W k x))
    (east : ∀ (k : A.Obj) {i j : B.Obj} (y : B.homComplex i j), P (E k y))
    (add : ∀ {s t} (x y : (A ⊗ B).homComplex s t), P x → P y → P (x+y))
    (mul : ∀ {s t u} (x : (A ⊗ B).homComplex t u) (y : (A ⊗ B).homComplex s t),
      P x → P y → P (x ◦ y))
    {s t} (z : (A ⊗ B).homComplex s t) : P z := by
  induction z using Tensor.ind with
  | ha _ _ hx hy => exact add _ _ hx hy
  | hp x y =>
    change P (tensorVec x y)
    rw [we x y]
    exact mul _ _ (west ..) (east ..)

/-- Vector action notation. -/
abbrev action (M : DGModule A) {i j} := (M.act i j).e

lemma action_prod (M : DGModule A) {i j k} (x : A.homComplex j k) (y : A.homComplex i j) (m) :
    action M (x ◦ y) m = action M x (action M y m) := (M.assoc' ..).symm

lemma linear_of_tensorFactors (M N : DGModule (A ⊗ B)) (f : ∀ i, M.C i →ₗ[ℂ] N.C i)
    (west : ∀ {i j} b (x : A.homComplex i j) m, f _ (action M (W b x) m) = action N (W b x) (f _ m))
    (east : ∀ a {i j} (x : B.homComplex i j) m, f _ (action M (E a x) m) = action N (E a x) (f _ m))
    {s t} (z : (A ⊗ B).homComplex s t) :
    ∀ m, f _ (action M z m) = action N z (f _ m) := by
  refine DotAction.tensor_induction (fun x => ∀ m, f _ (action M x m) = action N x (f _ m)) west
    east ?_ ?_ z
  · intro _ _ x y h k m; simp [h, k]
  · intro _ _ _ x y h k m; rw [action_prod, action_prod, h, k]

abbrev actOnModule (M : DGModule (opp.obj A)) {i j} :
    A.homComplex i j →ₗ[ℂ] M.C j →ₗ[ℂ] M.C i := action M

lemma actOnModule_prod (dry : ConcentratedHoms A) (M : DGModule (opp.obj A)) {i j k}
    (x : A.homComplex j k) (y : A.homComplex i j) (m) :
    actOnModule M (x ◦ y) m = actOnModule M y (actOnModule M x m) := by
  rw [← onc dry]; exact action_prod ..

lemma linear_grain' (dry : ConcentratedHoms (A ⊗ B)) (M N : DGModule (opp.obj (A ⊗ B)))
    (f : ∀ i, M.C i →ₗ[ℂ] N.C i)
    (west : ∀ {i j} b (x : A.homComplex i j) m, f _ (actOnModule M (W b x) m) =
        actOnModule N (W b x) (f _ m))
    (east : ∀ a {i j} (x : B.homComplex i j) m, f _ (actOnModule M (E a x) m) =
        actOnModule N (E a x) (f _ m))
    {s t} (z : (A ⊗ B).homComplex s t) :
    ∀ m, f _ (actOnModule M z m) = actOnModule N z (f _ m) := by
  refine DotAction.tensor_induction (fun x => ∀ m, f _ (actOnModule M x m) =
      actOnModule N x (f _ m)) west east ?_ ?_ z
  · intro _ _ x y h k m; simp [h, k]
  · intro _ _ _ x y h k m; rw [actOnModule_prod dry, actOnModule_prod dry, k, h]

lemma composition_assoc {a b c d : A.Obj} (x : A.homComplex c d) (y : A.homComplex b c)
    (z : A.homComplex a b) :
    (x ◦ y) ◦ z = x ◦ y ◦ z := (A.assoc' ..).symm

lemma central_of_tensorFactors (z : ∀ i, (A ⊗ B).homComplex i i)
    (west : ∀ {i j} b (x : A.homComplex i j), z _ ◦ W b x = W b x ◦ z _)
    (east : ∀ a {i j} (x : B.homComplex i j), z _ ◦ E a x = E a x ◦ z _)
    {s t} (x : (A ⊗ B).homComplex s t) : z _ ◦ x = x ◦ z _ := by
  refine DotAction.tensor_induction (fun x => z _ ◦ x = x ◦ z _) west east ?_ ?_ x
  · intro _ _ x y h k; simp [h, k]
  · intro _ _ _ x y h k
    rw [← composition_assoc, h, composition_assoc, k, ← composition_assoc]

namespace CentralElement

def sub (f g : CentralElement A) : CentralElement A where
  value i := f.value i - g.value i
  homogeneous i := Submodule.sub_mem _ (f.homogeneous i) (g.homogeneous i)
  central x := by simp [f.central,g.central]

def reverse (dry : ConcentratedHoms A) (f : CentralElement A) : CentralElement (opp.obj A) where
  value := f.value
  homogeneous := f.homogeneous
  central x := (onc dry _ _).trans ((f.central x).symm.trans (onc dry _ _).symm)

lemma slide_map (f : CentralElement A) (h : A ⟶ B) (x : A.homComplex a a') :
    h.map _ _ (f.value _) ◦ h.map _ _ x = h.map _ _ x ◦ h.map _ _ (f.value _) := by
  unfold composition; rw [← h.map_comp, f.central, h.map_comp]

def west (B : DGCat) (dry : ConcentratedHoms A) (f : CentralElement A) :
    CentralElement (A ⊗ B) where
  value i := W i.2 (f.value i.1)
  homogeneous i := (W i.2).preservesDegree (f.homogeneous i.1)
  central x := central_of_tensorFactors (fun i => W i.2 (f.value i.1)) (fun b y => f.slide_map (Grassmann.alongA A b) y)
    (fun a _ _ y => actions_commute dry (f.value a) y) x

def east (dry : ConcentratedHoms A) (f : CentralElement B) : CentralElement (A ⊗ B) where
  value i := E i.1 (f.value i.2)
  homogeneous i := (E i.1).preservesDegree (f.homogeneous i.2)
  central x := central_of_tensorFactors (fun i => E i.1 (f.value i.2)) (fun b x => (actions_commute dry x (f.value b)).symm)
    (fun a _ _ y => f.slide_map (Grassmann.alongB a B) y) x

end CentralElement

abbrev EnvelopingCategory (A : DGCat) := A ⊗ opp.obj A

def CentralElement.dotDifference (dry : ConcentratedHoms A) (f : CentralElement A) :
    CentralElement (EnvelopingCategory A) :=
  (f.west _ dry).sub ((f.reverse dry).east dry)

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open HochschildChains
variable {A : DGCat} {a a' b b' : A.Obj}

/-- W for the bark. -/
abbrev L (b : A.Obj) :
    Hom (A.homComplex a a') ((EnvelopingCategory A).homComplex (a, b) (a', b)) :=
  W (B := opp.obj A) b

/-- E for the bark. -/
abbrev R (a : A.Obj) :
    Hom (A.homComplex b' b) ((EnvelopingCategory A).homComplex (a, b) (a, b')) :=
  E (B := opp.obj A) a

lemma skin_L (x : A.homComplex a a') (y : A.homComplex b a) :
    action (diagonalModule A) (L b x) y = x ◦ y :=
  (Grassmann.bi_compare (((diagonalModule A).column b).act a a') (A.comp b a a')).mp
    (fun _ _ => TotalKernel.act_diagonal_column ..) x y

lemma skin_R (dry : ConcentratedHoms A) (x : A.homComplex b' b) (y : A.homComplex b a) :
    action (diagonalModule A) (R a x) y = y ◦ x := by
  refine ((Grassmann.bi_compare (((diagonalModule A).row a).act b b') (A.comp b' b a).braided).mp
    ?_ x y).trans ((dry _ _).turn' ..)
  intro x y
  rw [Grassmann.bi_transform]
  exact TotalKernel.act_diagonal_row ..

open OAI.CategoryTheory.DG.DGModule (revDiag)

lemma reverse_L (dry : ConcentratedHoms A) (x : A.homComplex a a') (y : A.homComplex a' b) :
    actOnModule (revDiag A) (L b x) y = y ◦ x := by
  symm
  refine ((dry _ _).turn' (A.comp a a' b) y x).symm.trans ?_
  refine (Grassmann.pair_naturality_iff (A.comp a a' b).braided ((revDiag A).act (a', b) (a, b))
    (L b) (𝟙 _) (𝟙 _)).mp ?_ x y
  intro x y
  rw [Grassmann.map_id, Grassmann.map_id, Grassmann.bi_transform]
  change Grassmann.mul y x = Grassmann.act (revDiag A)
    (Grassmann.op (Grassmann.via (Grassmann.alongA (B := opp.obj A) A b) x)) y
  rw [Grassmann.via_alongA, ← Grassmann.op_ident, Grassmann.act_revDiag, Grassmann.ident_mul]

lemma reverse_R (x : A.homComplex b' b) (y : A.homComplex a b') :
    actOnModule (revDiag A) (R a x) y = x ◦ y := by
  symm
  refine (Grassmann.pair_naturality_iff (A.comp a b' b) ((revDiag A).act (a, b') (a, b))
    (R a) (𝟙 _) (𝟙 _)).mp ?_ x y
  intro x y
  rw [Grassmann.map_id, Grassmann.map_id]
  change Grassmann.mul x y = Grassmann.act (revDiag A)
    (Grassmann.op (Grassmann.via (Grassmann.alongB a (opp.obj A)) (Grassmann.op x))) y
  rw [Grassmann.via_alongB, Grassmann.act_revDiag, Grassmann.mul_ident]

lemma CentralElement.rift_mapsToZero (dry : ConcentratedHoms A) (f : CentralElement A) :
    (f.dotDifference dry).MapsToZero (revDiag A) := by
  rintro ⟨i, j⟩ y
  change actOnModule (revDiag A) (L (A := A) j (f.value i) - R i (f.value j)) y = 0
  rw [map_sub, LinearMap.sub_apply, reverse_L dry, reverse_R]
  exact sub_eq_zero.mpr (f.central y).symm

variable {I : Type} {D : Morita.IndexedCategory I} (P : Morita.Bimodule D D) {i i' j j' : I}

lemma kernel_L (x : D.toCategory.homComplex i i') (y : P.c i j) :
    DotAction.action P.kernel (L j x) y = (P.pairLeft ..).e x y :=
  (Grassmann.bi_compare ((P.kernel.column j).act i i') (P.pairLeft ..)).mp
    (fun _ _ => P.kernel_column ..) x y

lemma kernel_R (dry : ConcentratedHoms D.toCategory) (x : D.toCategory.homComplex j' j)
    (y : P.c i j) :
    DotAction.action P.kernel (R i x) y = (P.pairRight ..).e y x := by
  refine ((Grassmann.bi_compare ((P.kernel.row i).act j j') (P.pairRight ..).braided).mp
    ?_ x y).trans ((dry _ _).turn' ..)
  intro x y
  rw [Grassmann.bi_transform]
  exact P.kernel_row ..

lemma concentratedInZero_cross {X Y U V Z : Cochain} (h : ConcentratedInZero Y) (p : Pairing X Y U)
    (q : Pairing Y X V)
    (f : U ⟶ Z) (g : V ⟶ Z)
    (comm : ∀ x y, Grassmann.map f (Grassmann.bi p x y) = Grassmann.map g (Grassmann.bi q y x))
    (x y) :
    chainHom f (p.e x y) = chainHom g (q.e y x) := by
  refine (h.turn' (p.post (chainHom f)) x y).symm.trans ?_
  refine (Grassmann.bi_compare _ (q.post (chainHom g))).mp ?_ y x
  intro y x
  rw [Grassmann.bi_transform, Grassmann.bi_post, Grassmann.bi_post, comm]

lemma cap_tensorPairing (dry : ConcentratedHoms A) (M : DGModule (EnvelopingCategory A))
    (x : A.homComplex a b) (m) :
    chainHom (balancedTensor.revDiagIso M).hom ((tensorPairing (revDiag A) M (a, b)).e m x) =
      chainHom (coend.leg M b) (DotAction.action M (L b x) m) := by
  refine concentratedInZero_cross (dry a b) (tensorPairing (revDiag A) M (a, b))
    ((M.column b).act a b)
    (balancedTensor.Trace.capTrace M) (coend.leg M b) ?_ m x
  intro m x
  rw [tensorPairing_bi]
  exact balancedTensor.Trace.capTrace_balancedPair M x m

end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open OAI.Algebra.Graded.KoszulDuality CupCap

variable {I : Type} {A : PositiveCategory I} {i j k l m : I}

structure CentralDots (A : PositiveCategory I) where
  dot : ∀ i, A.A i i
  degree_two (i : I) : A.q (dot i) = 2
  central {i j : I} (a : A.A i j) : A.comp (dot _) a = A.comp a (dot _)

namespace CentralDots
variable (c : CentralDots A)
open OAI.Algebra.Graded.KoszulDuality.Path

lemma square (p : Path A i j) :
    extend (insertDot c.dot p) (insertDot c.dot) = 0 := by
  induction p with
  | nil => simp [insertDot]
  | cons a p ih =>
    simp [insertDot, post% ih]

lemma insertion_innerDiff (p : Path A i j) :
    extend (insertDot c.dot p) μ = - extend p.μ (insertDot c.dot) := by
  induction p with
  | nil => simp [insertDot, μ]
  | cons a p ih =>
    simp [insertDot, μ, post% ih, c.central]
    cases p with
    | nil => simp [insertDot]
    | cons b p =>
      simp [insertDot]
      rw [swap (insertDot c.dot p) (A.comp a b)]
      abel

lemma snoc (p : Path A i j) (a : A.A j k) :
    insertDot c.dot (p.snoc a) =
      (⨍ₘ r ← insertDot c.dot p, ⌜r.snoc a⌝) + (p.snoc a).sign • ⌜(p.snoc a).snoc (c.dot _)⌝ := by
  induction p with
  | nil => simp [Path.snoc, insertDot, sub_eq_add_neg]
  | cons b p ih =>
    simp [cons_snoc, insertDot, ih]; abel

lemma length_degree_insertDot (p : Path A i j) :
    SupportedOn (insertDot c.dot p) (fun r => r.len = p.len + 1 ∧ r.intDegree = p.intDegree +
        2) := by
  induction p with
  | nil =>
    rw [insertDot]
    exact SupportedOn.basisVec (by simp [c.degree_two])
  | cons a p ih =>
    rw [insertDot]
    refine SupportedOn.sub (SupportedOn.basisVec (by simp [c.degree_two, add_comm]))
      (SupportedOn.extend fun r h => SupportedOn.basisVec ?_)
    obtain ⟨l, k⟩ := ih _ h
    simp [l, k, add_assoc]

lemma flip {V : Type} [AddCommGroup V] [Module ℂ V]
    (p : Path A i j) (f : Path A i j → V) :
    (⨍ₘ r ← insertDot c.dot p, r.sign • f r) =
      (-p.sign) • (⨍ₘ r ← insertDot c.dot p, f r) := by
  rw [← extend_fsmul]
  exact extend_congr fun r h => by simp [Path.sign, (c.length_degree_insertDot p r h).1, sign_add]

open OAI.Algebra.Graded.KoszulDuality.DiagonalResolution
variable (a : A.A i j) (p : Path A j k) (b : A.A k l)

abbrev ResolutionGrid (A : PositiveCategory I) (i j : I) := A.diagonalResolution.G i j

def insertDots : ResolutionGrid A i l → Coefficients (ResolutionGrid A i l)
  | doubleWord x q y => ⨍ₘ r ← insertDot c.dot q, ⌜doubleWord x r y⌝

lemma insertDots_eq :
    c.insertDots (doubleWord a p b) = ⨍ₘ r ← insertDot c.dot p, ⌜doubleWord a r b⌝ := rfl

lemma insertDots_sq (x : ResolutionGrid A i l) : extend (c.insertDots x) c.insertDots = 0 := by
  induction x using ind
  simp only [insertDots_eq, extend_extend, extend_basisVec]
  rw [post% (@square)]

lemma insertDots_l (x : ResolutionGrid A j k) :
    extend (A.diagonalResolution.L a x) c.insertDots = extend (c.insertDots x)
      (A.diagonalResolution.L a) := by
  induction x using ind
  rw [left]
  simp only [insertDots_eq, extend_extend, extend_basisVec]
  rw [swap]
  exact extend_congr fun _ _ => (left ..).symm

lemma insertDots_r (x : ResolutionGrid A j k) :
    extend (A.diagonalResolution.R x b) c.insertDots = ⨍ₘ u ← c.insertDots x,
      A.diagonalResolution.R u b := by
  induction x using ind
  rw [right]
  simp only [insertDots_eq, extend_extend, extend_basisVec]
  rw [swap]
  exact extend_congr fun _ _ => (right ..).symm

lemma weight :
    (ResolutionGrid A i l).degree (doubleWord a p b) = intShift (A.q b) + intShift (A.q a) +
      p.degree := rfl

lemma insertDots_gr (x : ResolutionGrid A i l) :
    (ResolutionGrid A i l).IsHomogeneous ((-1, 2)+(ResolutionGrid A i l).degree x)
      (c.insertDots x) := by
  induction x using ind
  rw [insertDots_eq]
  refine SupportedOn.extend fun r h => SupportedOn.basisVec ?_
  obtain ⟨l, k⟩ := c.length_degree_insertDot _ _ h
  erw [CentralDots.weight, CentralDots.weight]
  ext <;> simp [degree, l, k]
  abel

def bd : ResolutionGrid A i l → Coefficients (ResolutionGrid A i l) := (ResolutionGrid A i l).d

lemma bd_eq :
    bd (doubleWord a p b) = (⨍ₘ r ← p.μ, ⌜doubleWord a r b⌝) +
      Hochschild.left (doubleWord a p b) + Hochschild.right (doubleWord a p b) := by
  unfold bd doubleWord
  erw [BarResolution.diff_basisWord]
  simp

lemma homAt (x : A.A j k) (p : Path A k m) (b : A.A m l) :
    Hochschild.left (doubleWord a (cons x p) b) = ⨍ₘ u ← A.comp a x, ⌜doubleWord u p b⌝ :=
  BarResolution.consL (M := A.delta.rightModule i) ..

lemma trim (p : Path A j m) (x : A.A m k) :
    Hochschild.right (doubleWord a (p.snoc x) b) = -(p.sign • (⨍ₘ u ← A.comp x b,
          ⌜doubleWord a p u⌝)) :=
  BarResolution.snocR (M := A.delta.rightModule i) ..

lemma insertion_left :
    (⨍ₘ r ← insertDot c.dot p, Hochschild.left (doubleWord a r b)) =
      A.diagonalResolution.L (c.dot _) (doubleWord a p b) -
        extend (Hochschild.left (doubleWord a p b)) c.insertDots := by
  rw [left, c.central]
  cases p with
  | nil =>
    rw [show Hochschild.left (doubleWord a nil b) = 0 from rfl]
    simp [insertDot, homAt]
  | cons x p =>
    simp [insertDot, homAt, insertDots_eq]
    rw [swap]

lemma insertion_right :
    (⨍ₘ r ← insertDot c.dot p, Hochschild.right (doubleWord a r b)) =
      - A.diagonalResolution.R (doubleWord a p b) (c.dot _) -
        extend (Hochschild.right (doubleWord a p b)) c.insertDots := by
  rw [right, ← c.central]
  induction p using casesSnoc with
  | nil =>
    rw [insertDot, extend_basisVec]
    rw [show cons (c.dot j) nil = nil.snoc _ from rfl, trim]
    rw [show Hochschild.right (doubleWord a nil b) = 0 from rfl]
    simp
  | snoc p x =>
    rw [CentralDots.snoc]
    simp [trim, insertDots_eq, c.flip, smul_smul]
    rw [swap]
    abel

lemma insertDots_diff (x : ResolutionGrid A i l) :
    extend (c.insertDots x) bd =
      A.diagonalResolution.L (c.dot _) x - A.diagonalResolution.R x (c.dot _) -
        extend (bd x) c.insertDots := by
  induction x using ind
  simp only [insertDots_eq, bd_eq, extend_extend, extend_basisVec, extend_add, extend_fadd]
  erw [post% (@insertion_innerDiff), insertion_left, insertion_right]
  abel

lemma insertDots_eps (x : ResolutionGrid A i l) :
    extend (c.insertDots x) ((eps A).g i l).m = 0 := by
  induction x using ind with
  | rag a p b =>
    rw [insertDots_eq, extend_extend, ← extend_const_zero (insertDot c.dot p)]
    refine extend_congr fun r h => (extend_basisVec ..).trans ?_
    cases r with
    | nil => simpa using (c.length_degree_insertDot _ _ h).1
    | cons => exact BarResolution.eps_cons (M:=A.delta.rightModule i) ..

end CentralDots
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

local infixr:70 " ◦ " => composition

open OAI.Algebra.Graded.KoszulDuality CupCap
open DiagonalResolution (resolutionModule resolutionBimodule)
variable {I : Type} {A : PositiveCategory I} {i j k : I}

lemma concentratedHoms_positiveCategory (A : PositiveCategory I) : ConcentratedHoms A.dg.toCategory := by
  intro _ _ g h x hx
  exact SupportedOn.empty <| (BasedComplex.mem_grade.mp hx).mono fun a eq => h (by rw [← eq])

abbrev Enveloping (A : PositiveCategory I) := EnvelopingCategory A.dg.toCategory

lemma concentratedHoms_enveloping (A : PositiveCategory I) : ConcentratedHoms (Enveloping A) :=
  (concentratedHoms_positiveCategory A).box (concentratedHoms_positiveCategory A).opp

namespace CentralDots
variable (c : CentralDots A)

def centralElement : CentralElement A.dg.toCategory where
  value i := ⌜c.dot i⌝
  homogeneous i := by
    have h := DiagonalResolution.basis_gr (c.dot i)
    rw [c.degree_two] at h
    exact h
  central x := by
    induction x using coefficients_ind
    case ket a =>
      exact (DiagonalResolution.coef ..).trans ((c.central a).trans
          (DiagonalResolution.coef ..).symm)
    all_goals simp [*]

abbrev difference : CentralElement (Enveloping A) :=
  c.centralElement.dotDifference (concentratedHoms_positiveCategory A)

abbrev component (A : PositiveCategory I) (i j) := (resolutionModule A).C (i, j)

def insertionMap : component A i j →ₗ[ℂ] component A i j where
  toFun x := Algebra.Graded.KoszulDuality.extend x c.insertDots
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

lemma insertionMap_ket (x : ResolutionGrid A i j) : c.insertionMap ⌜x⌝ = c.insertDots x :=
  extend_basisVec ..

lemma insertionMap_L (x : A.dg.homComplex i j) (m : component A i k) :
    c.insertionMap (((resolutionBimodule A).pairLeft ..).e x m) =
      ((resolutionBimodule A).pairLeft ..).e x (c.insertionMap m) := by
  induction x using coefficients_ind
  case ket x =>
    induction m using coefficients_ind
    case ket m =>
      change c.insertionMap (DiagonalResolution.L (resolutionBimodule A) x ⌜m⌝) = _
      rw [DiagonalResolution.L_resolutionBimodule, c.insertionMap_ket]
      refine (c.insertDots_l x m).trans ?_
      change _ = DiagonalResolution.L (resolutionBimodule A) x (c.insertDots m)
      exact (extend_congr fun _ _ => (DiagonalResolution.L_resolutionBimodule ..).symm).trans
        (DiagonalResolution.extend_basis ..)
    all_goals simp [*]
  all_goals simp [*]

lemma insertionMap_R (x : A.dg.homComplex j i) (m : component A k i) :
    c.insertionMap (((resolutionBimodule A).pairRight k i j).e m x) =
      ((resolutionBimodule A).pairRight k i j).e (c.insertionMap m) x := by
  induction x using coefficients_ind
  case ket x =>
    induction m using coefficients_ind
    case ket m =>
      change c.insertionMap (DiagonalResolution.R (resolutionBimodule A) x ⌜m⌝) = _
      rw [DiagonalResolution.R_resolutionBimodule, c.insertionMap_ket]
      refine (c.insertDots_r x m).trans ?_
      change _ = DiagonalResolution.R (resolutionBimodule A) x (c.insertDots m)
      exact (extend_congr fun _ _ => (DiagonalResolution.R_resolutionBimodule ..).symm).trans
        (DiagonalResolution.extend_basis ..)
    all_goals simp [*]
  all_goals simp [*]

def liftedOperator : GradedOperator (resolutionModule A) Massey.inputDegree where
  app ij := c.insertionMap
  deg := by
    rintro ⟨i, j⟩ g x hx
    rw [add_comm]
    refine DiagonalResolution.roll_mem _ (fun a ha => ?_)
    rw [← BasedComplex.mem_grade.mp hx _ ha]
    exact BasedComplex.mem_grade.mpr (c.insertDots_gr a)
  linear x m := by
    refine linear_of_tensorFactors (resolutionModule A) (resolutionModule A)
      (fun ij => c.insertionMap) ?_ ?_ x m
    · intro _ _ _ y n
      exact (congrArg _ (kernel_L _ y n)).trans ((c.insertionMap_L y n).trans (kernel_L ..).symm)
    · intro _ _ _ y n
      exact (congrArg _ (kernel_R _ (concentratedHoms_positiveCategory A) y n)).trans
        ((c.insertionMap_R y n).trans (kernel_R _ (concentratedHoms_positiveCategory A) ..).symm)

lemma squareFree : c.liftedOperator.SquareFree := by
  rintro ⟨i, j⟩ x
  change c.insertionMap (c.insertionMap x) = _
  induction x using coefficients_ind
  case ket x => rw [c.insertionMap_ket]; exact c.insertDots_sq x
  all_goals simp [*]

lemma annihilatedBy : c.liftedOperator.AnnihilatedBy (DiagonalResolution.augment A) := by
  rintro ⟨i, j⟩ x
  change (DiagonalResolution.augment A).app (i, j) (c.insertionMap x) = _
  induction x using coefficients_ind
  case ket x => rw [c.insertionMap_ket]; exact c.insertDots_eps x
  all_goals simp [CochainMap.map_add, CochainMap.map_zero, CochainMap.map_smul, *]

lemma difference_act (x : component A i j) :
    action (resolutionModule A) (c.difference.value (i, j)) x =
      DiagonalResolution.L (resolutionBimodule A) (c.dot i) x - DiagonalResolution.R
        (resolutionBimodule A) (c.dot j) x := by
  change action (resolutionModule A) (DotAction.L (A := A.dg.toCategory) j ⌜c.dot i⌝ -
      DotAction.R (A := A.dg.toCategory) i ⌜c.dot j⌝) x = _
  rw [map_sub, LinearMap.sub_apply]
  exact congrArg₂ _ (kernel_L ..) (kernel_R _ (concentratedHoms_positiveCategory A) ..)

lemma bound : c.liftedOperator.Bound (c.difference.gradedOperator _) := by
  rintro ⟨i, j⟩ x
  change (component A i j).d (c.insertionMap x) = action (resolutionModule A)
    (c.difference.value (i, j)) x -
    c.insertionMap ((component A i j).d x)
  induction x using coefficients_ind
  case ket x =>
    rw [difference_act, insertionMap_ket, DiagonalResolution.L_resolutionBimodule,
        DiagonalResolution.R_resolutionBimodule,
      show (component A i j).d ⌜x⌝ = bd x from extend_basisVec ..]
    exact insertDots_diff ..
  case zero => simp
  case add => simp only [_root_.map_add, *]; exact sub_add_sub_comm ..
  case smul => simp only [_root_.map_smul, *, smul_sub]

end CentralDots
end MeridianTrace.DotAction
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace MeridianTrace.DotAction

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  MonoidalCategory
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
open OAI.CategoryTheory.DG.Grassmann (tensorVec chainHom)

open OAI.CategoryTheory.DG.Massey

lemma reflect_gr {X Y : Cochain} (f : X ⟶ Y) (h : Function.Bijective (chainHom f))
    {i x} (hx : chainHom f x ∈ Y.G i) :
    x ∈ X.G i := by
  have : IsIso f := (Chains.iso_iff _).mpr h
  have e : chainHom (inv f) (chainHom f x) = x :=
    congrArg (fun g => chainHom g x) (IsIso.hom_inv_id f)
  exact e ▸ (chainHom (inv f)).preservesDegree hx

lemma liftedCycle_of_bij {X Y : Cochain} {J : X →ₗ[ℂ] X}
    (diff : ∀ x, X.d (J x) = - J (X.d x))
    (sq : ∀ x, J (J x) = 0)
    (K : Y →ₗ[ℂ] Y)
    (f : Hom X Y) (h : Function.Bijective f)
    (nat : ∀ x, f (J x) = K (f x))
    {y t : Y} (gy : y ∈ Y.G inputDegree) (dy : Y.d y = 0)
    (gt : t ∈ Y.G primitiveDegree) (dt : Y.d t = K y)
    (nonzero : ∀ m, K t ≠ Y.d m) : LiftedCycle J := by
  obtain ⟨y, rfl⟩ := h.2 y
  obtain ⟨t, rfl⟩ := h.2 t
  have d' : X.d t = J y := h.1 (by rw [f.commute_d, dt, nat])
  refine ⟨y, reflect_gr f h gy, h.1 (by rw [f.commute_d, dy, f.map_zero]),
    t,reflect_gr f h gt,d',by rw [diff,d',sq,neg_zero],fun m e => ?_⟩
  exact nonzero (f m) (by rw [← f.commute_d, e, nat])

lemma gradedOperator_diff {D : DGCat} {P : DGModule D} {e : CentralElement D}
    (dry : ConcentratedHoms D) {J : GradedOperator P inputDegree} (h : J.Bound (e.gradedOperator P))
    {S} (mute : e.MapsToZero S) (x) :
    (balancedTensor S P).d (J.tensorOperator S dry x) = - J.tensorOperator S dry
      ((balancedTensor S P).d x) := by
  rw [GradedOperator.tensorOperator_bound _ dry (by norm_num [sign, inputDegree]) h,
      e.tensorOperator_mapsToZero dry mute, zero_sub]

lemma gradedOperator_sq {D : DGCat} {P : DGModule D}
    (dry : ConcentratedHoms D) {J : GradedOperator P inputDegree} (h : J.SquareFree)
    (S : DGModule (opp.obj D)) (x) :
    J.tensorOperator S dry (J.tensorOperator S dry x) = 0 := by
  induction x using tensorPairing_ind S P
  case gr => rw [GradedOperator.tensorOperator_tensorPairing,GradedOperator.tensorOperator_tensorPairing,h]; simp
  all_goals simp [*]

open OAI.Algebra.Graded.KoszulDuality CupCap DiagonalResolution
open OAI.CategoryTheory.DG.DGModule (revDiag)

variable {I : Type} {A : PositiveCategory I} {i j k : I}
namespace CentralDots

abbrev oppositeDiagonal (A : PositiveCategory I) := revDiag A.dg.toCategory

abbrev commutingRightModule (A : PositiveCategory I) :=
  balancedTensor (oppositeDiagonal A) (resolutionModule A)

def traceProjection (A : PositiveCategory I) : commutingRightModule A ⟶ hochschildComplex A :=
  (balancedTensor.revDiagIso (resolutionModule A)).hom ≫ barProjection A

lemma traceProjection_bij : Function.Bijective (chainHom (traceProjection A)) := by
  have : IsIso (barProjection A) := (Chains.iso_iff _).mpr (barProjection_bij A)
  unfold traceProjection
  exact (Chains.iso_iff _).mp (by infer_instance)

lemma traceProjection_tensorPairing (x : A.dg.homComplex i j) (m : component A i j) :
    chainHom (traceProjection A) ((tensorPairing (oppositeDiagonal A) (resolutionModule A) (i, j)).e
        m x) =
      mapBar A j (DotAction.action (resolutionModule A) (DotAction.L (A := A.dg.toCategory) j x)
          m) :=
  (congrArg (chainHom (barProjection A)) (cap_tensorPairing (concentratedHoms_positiveCategory A)
        (resolutionModule A) x m)).trans (barProjection_includeSlot ..)

variable (c : CentralDots A)

def hochschildAction : hochschildComplex A →ₗ[ℂ] hochschildComplex A where
  toFun x := Algebra.Graded.KoszulDuality.extend x (cyclicInsertDot c.dot)
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

lemma hochschildAction_ket (x : A.A i j) (p : Path A j i) :
    c.hochschildAction ⌜Hochschild.w (P := A.delta) x p⌝ =
      ⨍ₘ r ← insertDot c.dot p, ⌜Hochschild.w (P := A.delta) x r⌝ :=
  extend_basisVec (cyclicInsertDot c.dot) (Hochschild.w (P := A.delta) x p)

lemma slide_sip (m : component A i i) :
    mapBar A i (c.insertionMap m) = c.hochschildAction (mapBar A i m) := by
  induction m using coefficients_ind
  case ket x =>
    induction x using DiagonalResolution.ind
    erw [insertionMap_ket, insertDots_eq, contraction_generator, extend_post, extend_post]
    exact (extend_congr fun _ _ => contraction_generator ..).trans ((swap ..).trans
      (extend_congr fun _ _ => (hochschildAction_ket ..).symm))
  all_goals simp only [map_zero, _root_.map_add, _root_.map_smul, *]

abbrev tensorAction :=
  c.liftedOperator.tensorOperator (oppositeDiagonal A) (concentratedHoms_enveloping A)

lemma traceProjection_tensorAction (x : commutingRightModule A) :
    chainHom (traceProjection A) (c.tensorAction x) = c.hochschildAction
      (chainHom (traceProjection A) x) := by
  induction x using tensorPairing_ind (oppositeDiagonal A) (resolutionModule A)
  case gr a _ _ p _ r _ =>
    obtain ⟨i, j⟩ := a
    unfold tensorAction
    rw [GradedOperator.tensorOperator_tensorPairing, traceProjection_tensorPairing,
        traceProjection_tensorPairing]
    exact (congrArg (mapBar A j) (c.liftedOperator.linear (DotAction.L (A := A.dg.toCategory) j r)
          p).symm).trans (slide_sip ..)
  all_goals simp [CochainMap.map_zero, CochainMap.map_add, *]

lemma tensorAction_liftedCycle (loud : HasNonzeroSecondaryClass c.dot) :
    LiftedCycle c.tensorAction := by
  obtain ⟨y, t, gy, dy, gt, dt, n⟩ := loud
  exact liftedCycle_of_bij
    (gradedOperator_diff (concentratedHoms_enveloping A) c.bound (c.centralElement.rift_mapsToZero (concentratedHoms_positiveCategory A)))
    (gradedOperator_sq (concentratedHoms_enveloping A) c.squareFree (oppositeDiagonal A))
    c.hochschildAction (chainHom (traceProjection A)) traceProjection_bij c.traceProjection_tensorAction
    (BasedComplex.mem_grade.mpr gy) dy (BasedComplex.mem_grade.mpr gt) dt n

theorem admitsOperatorLift (loud : HasNonzeroSecondaryClass c.dot) :
    AdmitsOperatorLift (concentratedHoms_enveloping A) c.difference
      (HochschildChains.diagonalModule A.dg.toCategory) (oppositeDiagonal A) :=
  ⟨⟨resolutionModule A, DiagonalResolution.augment A, hp A, augment_we A⟩, c.liftedOperator,
      c.bound, c.annihilatedBy, c.squareFree, c.tensorAction_liftedCycle loud⟩

end CentralDots
end MeridianTrace.DotAction
end

end OAI.Geometry.ExoticSphere
