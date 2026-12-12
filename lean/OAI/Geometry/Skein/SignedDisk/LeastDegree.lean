import OAI.Geometry.Skein.SignedDisk.WebSector

/-!
Circle counts bound the degrees of morphisms on web generators and their images in the category of
complexes.
-/

/-! `leastDegree` = minimum q of the Hom between two web objects, `IsMinimal` = nonzero
homogeneous arrow right at the minimum. -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector.MinDegree

noncomputable section

open Lee Lee.Complexes Lee.Complexes.Matching
open TangleMovie TangleMovie.Foam
open scoped Matrix Classical
open OAI.CategoryTheory.TwistedComplex TracePairing

variable {S : WebModel} {x y : S.Obj} {k : Base} {q : ℤ}

def circleCount (x y : S.Obj) : ℕ := Nat.log 2 (Module.finrank ℂ (Hom x y))

def leastDegree (x y : S.Obj) : ℤ := Fintype.card S.Incoming - (circleCount x y : ℤ)

def IsMinimal (u : (S.category k).homComplex x y) : Prop :=
  Homogeneous (qDegree (leastDegree x y)) u ∧ u ≠ 0

variable {C : Type} [Fintype C]

lemma circleCount_eq (B : Round x y C) : circleCount x y = Fintype.card C := by
  rw [circleCount, TracePairing.size B, Nat.log_pow (by decide : 1 < 2)]

lemma rank_eq : Module.finrank ℂ (Hom x y) = 2 ^ circleCount x y := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  rw [circleCount_eq B, TracePairing.size B]

lemma leastDegree_eq (B : Round x y C) : leastDegree x y = minimalDegree S.Incoming C := by
  rw [leastDegree, circleCount_eq B]

lemma circleCount_via (e : Colors C ≃ (S.diagram x).CompatiblePair (S.diagram y) Bool) :
    circleCount x y = Fintype.card C := by
  obtain ⟨D, _, ⟨B⟩⟩ := round x y
  have h := Fintype.card_congr
    (show (C → Bool) ≃ (D → Bool) from e.trans (B.equiv Bool).symm)
  simp only [Fintype.card_fun, Fintype.card_bool] at h
  rw [circleCount, TracePairing.size B, ← h, Nat.log_pow (by decide : 1 < 2)]

variable {m : S.matrices x y}

lemma raw_degreeBound (h : IsPolynomialAt q m) (nz : m ≠ 0) :
    leastDegree x y ≤ q ∧ leastDegree x y % 2 = q % 2 := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  obtain ⟨a, ha⟩ : ∃ a, DiskBasis.coeff B a m ≠ 0 := by
    by_contra! n
    exact nz (DiskBasis.eq_zero_of_coeff_eq_zero B h.1 n)
  obtain ⟨n, e⟩ := h.2 C B a ha
  unfold DiskBasis.degree at e
  rw [leastDegree_eq B]; unfold minimalDegree
  let d i : ℤ := if a i then 1 else 0
  have w : degree a = 2 * ∑ i, d i - Fintype.card C := calc
    degree a = ∑ i, (2 * d i - 1) :=
      Finset.sum_congr rfl fun i _ => by unfold d; cases a i <;> rfl
    _ = _ := by simp [Finset.sum_sub_distrib,Finset.mul_sum]
  have : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => by unfold d; cases a i <;> decide
  omega

lemma raw_nz (h : IsPolynomialAt q m) (nz : ofMatrix k h ≠ 0) : m ≠ 0 := by
  intro z; subst m; exact nz (homClass_zero ..)

theorem degreeBound {d} {u : (S.category k).homComplex x y} (hu : Homogeneous d u) (nz : u ≠ 0) :
    d.1 = 0 ∧ leastDegree x y ≤ d.2 ∧ leastDegree x y % 2 = d.2 % 2 := by
  obtain ⟨p, m, h, rfl, rfl⟩ := (exists_homClass hu).resolve_left nz
  exact ⟨rfl, raw_degreeBound h (raw_nz h nz)⟩

theorem survives (k : Base) (h : IsPolynomialAt q m) (nz : m ≠ 0)
    (low : k = .special → q < leastDegree x y + 4) :
    ofMatrix k h ≠ 0 := by
  cases k with
  | formal =>
    intro e
    exact nz (by rw [← evaluate_ofMatrix h, e, map_zero])
  | special =>
    intro e
    exact (raw_degreeBound ((homClass_special h).mp e) nz).1.not_gt (by have := low rfl; omega)

lemma lowest_inDegree (B : Round x y C) : IsPolynomialAt (leastDegree x y) (minimalMap B) := by
  have h := DottedBasis.inDegree_cell B (undotted C) 0
  rw [leastDegree_eq B]
  rw [show minimalDegree S.Incoming C = DottedBasis.degree B (undotted C) 0 by
    unfold minimalDegree DottedBasis.degree DiskBasis.degree; rw [degree_undotted]; omega]
  exact h

theorem attained (k : Base) (x y : S.Obj) :
    ∃ u : (S.category k).homComplex x y, IsMinimal u := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  exact ⟨_, loc_ofMatrix (lowest_inDegree B),
    survives k _ (minimalMap_ne_zero B) (by omega)⟩

lemma multiple (B : Round x y C)
    {u : (S.category k).homComplex x y} (hu : Homogeneous (qDegree (leastDegree x y)) u) :
    ∃ c : ℂ, u = c • ofMatrix k (lowest_inDegree B) := by
  obtain ⟨m, h, rfl⟩ := homClass_of_qDegree hu
  have h' := h.mem_filtration
  rw [leastDegree_eq B] at h'
  obtain ⟨c, rfl⟩ := proportional_minimalMap B h'
  exact ⟨c, homClass_smul k c (lowest_inDegree B)⟩

theorem scale {u v : (S.category k).homComplex x y} (hu : IsMinimal u)
    (hv : Homogeneous (qDegree (leastDegree x y)) v) :
    ∃ c : ℂ, v = c • u := by
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  obtain ⟨c, rfl⟩ := multiple B hu.1
  obtain ⟨d, rfl⟩ := multiple B hv
  have nz : c ≠ 0 := fun h => hu.2 (by rw [h, zero_smul])
  exact ⟨d/c, by rw [smul_smul, div_mul_cancel₀ _ nz]⟩

theorem unit_nz (k : Base) (x : S.Obj) :
    CategoryTheory.TwistedComplex.unit (S.category k) x ≠ 0 := by
  intro z
  obtain ⟨u, hu⟩ := attained k x x
  exact hu.2 (by rw [← CategoryTheory.TwistedComplex.left u, z]; simp)

section
variable {A B : Type} {M N O : Complexes.Matching A B}

def constantColor (M : Complexes.Matching A B) : M.State where
  L _ := false
  R _ := false
  inside _ := false
  agrees := by
    intro i
    cases e : M.strands i <;> cases i <;> rfl

theorem constantColor_aligned : SameEnds (constantColor M) (constantColor N) := ⟨rfl, rfl⟩

def PositiveNonzero (m : M.StateMatrix N) := m (constantColor N) (constantColor M) ≠ 0

lemma PositiveNonzero.nz {m : M.StateMatrix N} (h : PositiveNonzero m) : m ≠ 0 := by
  intro z; exact h (by rw [z]; rfl)

def PositiveColumn (m : M.StateMatrix N) := ∀ i, m i (constantColor M) ≠ 0 → i = constantColor N

def PositiveRow (m : M.StateMatrix N) := ∀ i, m (constantColor N) i ≠ 0 → i = constantColor M

lemma positiveNonzero_one : PositiveNonzero (1 : M.StateMatrix M) := by simp [PositiveNonzero]

lemma positiveColumn_one : PositiveColumn (1 : M.StateMatrix M) := by
  simp [PositiveColumn, Matrix.one_apply]

lemma positiveRow_one : PositiveRow (1 : M.StateMatrix M) := by simp [PositiveRow, Matrix.one_apply]

variable [Fintype A] [Finite B]

lemma PositiveNonzero.mul {m : M.StateMatrix N} {n : N.StateMatrix O} (hn : PositiveNonzero n)
    (hm : PositiveNonzero m)
    (h : PositiveColumn m ∨ PositiveRow n) : PositiveNonzero (n*m) := by
  unfold PositiveNonzero
  rw [Matrix.mul_apply, Finset.sum_eq_single (constantColor N)]
  · exact mul_ne_zero hn hm
  · intro i _ ne
    by_contra nz
    obtain ⟨u, v⟩ := mul_ne_zero_iff.mp nz
    exact ne (h.elim (· i v) (· i u))
  · simp

end

lemma positiveNonzero_ofMatrix {u : (S.category k).homComplex x y} (h : IsMinimal u) :
    ∃ (m : S.matrices x y) (hm : IsPolynomialAt (leastDegree x y) m), PositiveNonzero m ∧ u =
      ofMatrix k hm := by
  obtain ⟨m, hm, rfl⟩ := homClass_of_qDegree h.1
  obtain ⟨C, _, ⟨B⟩⟩ := round x y
  have w := hm.mem_filtration
  rw [leastDegree_eq B] at w
  exact ⟨m, hm, entry_ne_zero_of_minimal B w (raw_nz hm h.2) _ _ constantColor_aligned, rfl⟩

variable {a b c : BoundaryDegree}

abbrev leastWebDegree (x y : Web a b) := leastDegree (S := webModel a b) x y

abbrev Arrow (k : Base) (x y : Web a b) := ((webModel a b).category k).homComplex x y

abbrev unit (k : Base) (x : Web a b) :=
  CategoryTheory.TwistedComplex.unit ((webModel a b).category k) x

section
variable {x y z : Web a b} {m : x.Matrix y}

lemma self (hx : CircleFree x) : leastWebDegree x x = 0 :=
  (leastDegree_eq (endomorphismCircles hx)).trans (sub_self _)

lemma isMinimal_unit (k : Base) (hx : CircleFree x) : IsMinimal (MinDegree.unit k x) := by
  refine ⟨?_, unit_nz k _⟩
  change Homogeneous (qDegree (leastWebDegree x x)) _
  rw [self hx]
  exact homogeneous_unit _ _

lemma positiveColumn (h : IsPolynomialAt q m) (hy : CircleFree y) : PositiveColumn m := by
  intro t nz
  have v : SameEnds (constantColor x.diagram) t := by
    by_contra na; exact nz (h.1 _ _ na)
  exact hy (v.symm.trans constantColor_aligned)

lemma positiveRow (h : IsPolynomialAt q m) (hx : CircleFree x) : PositiveRow m := by
  intro t nz
  have v : SameEnds t (constantColor y.diagram) := by
    by_contra na; exact nz (h.1 _ _ na)
  exact hx (v.trans constantColor_aligned)

theorem compose {u : Arrow k x y} {v : Arrow k y z}
    (hu : IsMinimal u) (hv : IsMinimal v) (hy : CircleFree y)
    (low : k = .special → leastWebDegree y z + leastWebDegree x y < leastWebDegree x z + 4) :
    v ⊚₀ u ≠ 0 := by
  obtain ⟨m, hm, bm, rfl⟩ := positiveNonzero_ofMatrix hu
  obtain ⟨n, hn, bn, rfl⟩ := positiveNonzero_ofMatrix hv
  erw [ofMatrix_mul hn hm]
  exact survives k _ (bn.mul bm (.inl (positiveColumn hm hy))).nz low

end

variable {x x' : Web a b} {y y' : Web b c}
    {m : x.Matrix x'} {n : y.Matrix y'}

lemma leftColors_constantColor :
    leftColors (constantColor (x.stack y).diagram) = constantColor x.diagram :=
  (leftColors_colorMap (constantColor _) (fun _ => false))

lemma rightColors_constantColor :
    rightColors (constantColor (x.stack y).diagram) = constantColor y.diagram :=
  (rightColors_colorMap (constantColor _) (fun _ => false))

lemma PositiveNonzero.pair (hm : PositiveNonzero m) (hn : PositiveNonzero n) :
    PositiveNonzero (stackMatrix m n) := by
  unfold PositiveNonzero
  rw [stackMatrix_entry, leftColors_constantColor, leftColors_constantColor,
      rightColors_constantColor, rightColors_constantColor]
  exact mul_ne_zero hm hn

lemma PositiveColumn.pair (hm : PositiveColumn m) (hn : PositiveColumn n) :
    PositiveColumn (stackMatrix m n) := by
  intro t nz
  rw [stackMatrix_entry, leftColors_constantColor, rightColors_constantColor, mul_ne_zero_iff] at nz
  apply stack_ext
  · rw [leftColors_constantColor]; exact hm _ nz.1
  · rw [rightColors_constantColor]; exact hn _ nz.2

lemma PositiveRow.pair (hm : PositiveRow m) (hn : PositiveRow n) :
    PositiveRow (stackMatrix m n) := by
  intro t nz
  rw [stackMatrix_entry, leftColors_constantColor, rightColors_constantColor, mul_ne_zero_iff] at nz
  apply stack_ext <;> simp [leftColors_constantColor, rightColors_constantColor, hm _ nz.1, hn _ nz.2]

variable {z : Web a c}

theorem leftBoundary {u : Arrow k y' y} {v : Arrow k (x.stack y) z}
    (hu : IsMinimal u) (hv : IsMinimal v) (hy : CircleFree y)
    (low : k = .special →
      leastWebDegree (x.stack y) z + leastWebDegree y' y < leastWebDegree (x.stack y') z + 4) :
    v ⊚₀ (stack a b c).onHom (MinDegree.unit k x ⊗₀ u) ≠ 0 := by
  obtain ⟨m, hm, bm, rfl⟩ := positiveNonzero_ofMatrix hu
  obtain ⟨n, hn, bn, rfl⟩ := positiveNonzero_ofMatrix hv
  unfold MinDegree.unit
  erw [e_ofMatrix, BinaryOp.onHom_ofMatrix, ofMatrix_mul]
  exact survives k _ (bn.mul (positiveNonzero_one.pair bm)
    (.inl (positiveColumn_one.pair (positiveColumn hm hy)))).nz (by rw [zero_add]; exact low)

/-- Positive-side bar coefficient. -/
theorem rightBoundary {u : Arrow k x x'} {v : Arrow k z (x.stack y)}
    (hu : IsMinimal u) (hv : IsMinimal v) (hx : CircleFree x)
    (low : k = .special →
      leastWebDegree x x' + leastWebDegree z (x.stack y) < leastWebDegree z (x'.stack y) + 4) :
    (stack a b c).onHom (u ⊗₀ MinDegree.unit k y) ⊚₀ v ≠ 0 := by
  obtain ⟨m, hm, bm, rfl⟩ := positiveNonzero_ofMatrix hu
  obtain ⟨n, hn, bn, rfl⟩ := positiveNonzero_ofMatrix hv
  unfold MinDegree.unit
  erw [e_ofMatrix, BinaryOp.onHom_ofMatrix, ofMatrix_mul]
  exact survives k _ ((bm.pair positiveNonzero_one).mul bn
    (.inr ((positiveRow hm hx).pair positiveRow_one))).nz (by rw [add_zero]; exact low)

end

end OAI.Geometry.Skein.SignedDisk.WebSector.MinDegree

/-! The dg halls over gauges. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d m n : BoundaryDegree} {t : Base}

abbrev WebCategory (t : Base) (a b : BoundaryDegree) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory :=
  { (webModel a b).category t with Obj := Web a b }

abbrev WebComplexes (t : Base) (a b : BoundaryDegree) : OAI.CategoryTheory.BigradedDG.Morita.BundledCategory :=
  twisted (WebCategory t a b)

abbrev webWorlds (t : Base) (a b : BoundaryDegree) : FullEmbedding :=
  fullEmbedding (WebCategory t a b)

abbrev webObject (t : Base) (x : Web a b) : WebComplexes t a b :=
  singleton (S := WebCategory t a b) x

abbrev unitComplex (t : Base) (a : BoundaryDegree) : WebComplexes t a a := webObject t (through a)

abbrev stackBase (t : Base) :
    (WebCategory t a b).tensorProduct (WebCategory t b c) ⥤₀ WebCategory t a c :=
  { (WebSector.stack a b c).gradedCategory t with obj := fun p => Web.stack p.1 p.2 }

abbrev sideBase (l : m = a+c) (r : n = b+d) (t : Base) :
    (WebCategory t a b).tensorProduct (WebCategory t c d) ⥤₀ WebCategory t m n :=
  { (beside l r).gradedCategory t with obj := fun p => Web.side p.1 p.2 l r }

abbrev reduceBase : WebCategory .formal a b ⥤₀ WebCategory .special a b :=
  { (webModel a b).reduction with obj := fun p => p }

abbrev stackFunctor (t : Base) :
    (WebComplexes t a b).tensorProduct (WebComplexes t b c) ⥤₀ WebComplexes t a c :=
  extendFunctor₂ (stackBase t)

abbrev sideFunctor (l : m = a+c) (r : n = b+d) (t : Base) :
    (WebComplexes t a b).tensorProduct (WebComplexes t c d) ⥤₀ WebComplexes t m n :=
  extendFunctor₂ (sideBase l r t)

abbrev reductionFunctor : WebComplexes .formal a b ⥤₀ WebComplexes .special a b :=
  extendFunctor reduceBase

abbrev stack (u : WebComplexes t a b) (v : WebComplexes t b c) : WebComplexes t a c :=
  (stackFunctor t).obj (u, v)

abbrev juxtapose (l : m = a+c) (r : n = b+d) (u : WebComplexes t a b) (v : WebComplexes t c d) :
    WebComplexes t m n :=
  (sideFunctor l r t).obj (u, v)

abbrev reduce (u : WebComplexes .formal a b) : WebComplexes .special a b := reductionFunctor.obj u

abbrev stackOp (t : Base) :
    ExtensionSquare ((webWorlds t a b).box (webWorlds t b c)) (webWorlds t a c) :=
  .binary (stackBase t)

abbrev sideOp (l : m = a+c) (r : n = b+d) (t : Base) :
    ExtensionSquare ((webWorlds t a b).box (webWorlds t c d)) (webWorlds t m n) :=
  .binary (sideBase l r t)

abbrev reductionOp : ExtensionSquare (webWorlds .formal a b) (webWorlds .special a b) :=
  .unary reduceBase

variable {x x' : Web a b} {y y' : Web b c} {z z' : Web c d}

abbrev stackWebIso {u : WebComplexes t a b} {v : WebComplexes t b c}
    (f : (WebComplexes t a b).homComplex (webObject t x) u)
    (g : (WebComplexes t b c).homComplex (webObject t y) v) :
    (WebComplexes t a c).homComplex (webObject t (x.stack y)) (ResolutionCube.stack u v) :=
  (stackOp t).compare (x := (x, y)) (f ⊗₀ g)

abbrev sideWebIso (l : m = a+c) (r : n = b+d)
    {u : WebComplexes t a b} {v : WebComplexes t c d}
    (f : (WebComplexes t a b).homComplex (webObject t x) u)
    (g : (WebComplexes t c d).homComplex (webObject t z) v) :
    (WebComplexes t m n).homComplex (webObject t (x.side z l r)) (juxtapose l r u v) :=
  (sideOp l r t).compare (x := (x, z)) (f ⊗₀ g)

abbrev reductionWebIso {u : WebComplexes .formal a b}
    (f : (WebComplexes .formal a b).homComplex (webObject .formal x) u) :
    (WebComplexes .special a b).homComplex (webObject .special x) (ResolutionCube.reduce u) :=
  reductionOp.compare f

open TangleMovie TangleMovie.Foam

def matrixClass (t : Base) {q} {F : x.Matrix x'} (h : IsPolynomialAt q F) :
    (WebCategory t a b).homComplex x x' :=
  ofMatrix (S := webModel a b) t h

lemma matrixClass_gr {q} {F : x.Matrix x'} (h : IsPolynomialAt q F) :
    Homogeneous (qDegree q) (matrixClass t h) :=
  loc_ofMatrix (S := webModel a b) h

lemma matrixClass_ind {P : (WebCategory t a b).homComplex x x' → Prop}
    (u : (WebCategory t a b).homComplex x x')
    (polynomialMatrixClass : ∀ q (F : x.Matrix x') (h : IsPolynomialAt q F), P (matrixClass t h))
    (add : ∀ u v, P u → P v → P (u+v)) : P u :=
  ofMatrix_ind (S := webModel a b) u polynomialMatrixClass add

lemma matrixClass_mul {x'' : Web a b} {p q} {F : x'.Matrix x''} {G : x.Matrix x'}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) :
    matrixClass t h ⊚₀ matrixClass t k = matrixClass t (k.mul h) :=
  ofMatrix_mul (S := webModel a b) h k

lemma e_matrixClass : unit (WebCategory t a b) x = matrixClass t x.one_inDegree := rfl

lemma matrixClass_congr {p q} {F G : x.Matrix x'}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) (e : p = q) (e' : F = G) :
    matrixClass t h = matrixClass t k := by subst e e'; rfl

lemma stackBase_matrixClass {p q} {F : x.Matrix x'} {G : y.Matrix y'}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) :
    map (stackBase t) (matrixClass t h ⊗₀ matrixClass t k) = matrixClass t
      (stackMatrix_inDegree h k) :=
  (WebSector.stack a b c).onHom_ofMatrix h k

lemma sideBase_matrixClass (l : m = a+c) (r : n = b+d)
    {p q} {F : x.Matrix x'} {G : z.Matrix z'}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) :
    map (sideBase l r t) (matrixClass t h ⊗₀ matrixClass t k) = matrixClass t
      (sideMatrix_inDegree l r h k) :=
  (beside l r).onHom_ofMatrix h k

lemma reduceBase_matrixClass {q} {F : x.Matrix x'} (h : IsPolynomialAt q F) :
    map reduceBase (matrixClass .formal h) = matrixClass .special h :=
  specialize_ofMatrix (S := webModel a b) h

def webLayout (t : Base) (p : WebIso x x') : ChainIso (WebCategory t a b) x x' :=
  .make (matrixClass t p.inDegree) (matrixClass t p.symm.inDegree)
    (matrixClass_gr _) (matrixClass_gr _)
    (d_gradedCategory (S := webModel a b) _) (d_gradedCategory (S := webModel a b) _)
    (by rw [matrixClass_mul, e_matrixClass]; exact matrixClass_congr _ _ rfl p.mat_cancel')
    (by rw [matrixClass_mul, e_matrixClass]; exact matrixClass_congr _ _ rfl p.mat_cancel)

lemma webLayout_val (t : Base) (p : WebIso x x') :
    (webLayout t p).val = matrixClass t p.inDegree := rfl

def label (t : Base) (p : WebIso x x') :
    ChainIso (WebComplexes t a b) (webObject t x) (webObject t x') :=
  (webLayout t p).map (inclusion (WebCategory t a b))

lemma label_val (t : Base) (p : WebIso x x') :
    (label t p).val = inclusionMap (matrixClass t p.inDegree) := rfl

lemma label_refl (t : Base) (x : Web a b) :
    (label t (.refl x)).val = unit _ _ := by
  rw [label_val, ← inclusionMap_unit (WebCategory t a b) x, e_matrixClass]
  exact congrArg inclusionMap (matrixClass_congr _ _ rfl (WebIso.mat_refl x))

lemma label_trans {x'' : Web a b} (p : WebIso x x') (q : WebIso x' x'') :
    (label t (p.trans q)).val = (label t q).val ⊚₀ (label t p).val := by
  rw [label_val, label_val, label_val, ← inclusionMap_mul, matrixClass_mul]
  exact congrArg inclusionMap (matrixClass_congr _ _ rfl (p.mat_trans q))

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

/-! Frames on web summands in halls. -/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {a b c d m n : BoundaryDegree} {t : Base}

abbrev TermFrame (u : WebComplexes t a b) {J : Type} [Fintype J]
    (x : J → Web a b) (fee : J → Degree) :=
  CategoryTheory.TwistedComplex.Decomposition u (fun j => webObject t (x j)) fee

def unitFrame (t : Base) (a : BoundaryDegree) :
    TermFrame (unitComplex t a) (fun _ : Unit => through a) (fun _ => 0) :=
  .single _ _

variable {J K : Type} [Fintype J] [Fintype K] {p : J → Degree} {q : K → Degree}

def stackFrame {u : WebComplexes t a b} {v : WebComplexes t b c}
    {x : J → Web a b} {y : K → Web b c}
    (A : TermFrame u x p) (B : TermFrame v y q) :
    TermFrame (ResolutionCube.stack u v) (fun w : J × K => (x w.1).stack (y w.2))
      (fun w => p w.1 + q w.2) :=
  ((A.box B).push (stackFunctor t)).rebase (fun _ => componentIso₂ (stackBase t) _ _)

def sideFrame (l : m = a+c) (r : n = b+d)
    {u : WebComplexes t a b} {v : WebComplexes t c d}
    {x : J → Web a b} {y : K → Web c d}
    (A : TermFrame u x p) (B : TermFrame v y q) :
    TermFrame (juxtapose l r u v) (fun w : J × K => (x w.1).side (y w.2) l r) (fun w => p w.1 +
        q w.2) :=
  ((A.box B).push (sideFunctor l r t)).rebase (fun _ => componentIso₂ (sideBase l r t) _ _)

def reduceFrame {u : WebComplexes .formal a b} {x : J → Web a b} (A : TermFrame u x p) :
    TermFrame (ResolutionCube.reduce u) x p :=
  (A.push reductionFunctor).rebase (fun _ => componentIso reduceBase _)

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open scoped Matrix Classical

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open OAI.CategoryTheory.TwistedComplex
open OAI.Geometry.Skein.SignedDisk.WebSector hiding interchange tensorMatrix

variable {S T : Morita.BundledCategory}

structure HomGenerators (S : Morita.BundledCategory) where
  isGenerator : ∀ {x y}, S.homComplex x y → Prop
  induction : ∀ {x y} {P : S.homComplex x y → Prop},
    (∀ f g, P f → P g → P (f+g)) → (∀ f, isGenerator f → P f) → ∀ f, P f

def HomGenerators.box (A : HomGenerators S) (B : HomGenerators T) :
    HomGenerators (S.tensorProduct T) where
  isGenerator {x y} w := ∃ (f : S.homComplex x.1 y.1) (g : T.homComplex x.2 y.2),
    A.isGenerator f ∧ B.isGenerator g ∧ w = f ⊗₀ g
  induction {x y P} add h w := by
    induction w using CategoryTheory.TwistedComplex.split with
    | add w w' i j => exact add _ _ i j
    | pure f g =>
      revert f
      refine A.induction (fun _ _ i j => ?_) ?_
      · rw [map_add, LinearMap.add_apply]; exact add _ _ i j
      intro f hf
      revert g
      refine B.induction (fun _ _ i j => ?_) ?_
      · rw [map_add]; exact add _ _ i j
      exact fun g hg => h _ ⟨f, g, hf, hg, rfl⟩

open TangleMovie.Foam

def matrixGenerators (t : Base) (a b : BoundaryDegree) : HomGenerators (WebCategory t a b) where
  isGenerator {x y} f := ∃ (q : ℤ) (F : x.Matrix y) (h : IsPolynomialAt q F), f = matrixClass t h
  induction add h f := matrixClass_ind f (fun q F k => h _ ⟨q, F, k, rfl⟩) add

def HomGenerators.layoutOfGenerators {F G : S ⥤₀ T} (A : HomGenerators S)
    (u : ∀ x, ChainIso T (F.obj x) (G.obj x))
    (nat : ∀ x y (f : S.homComplex x y), A.isGenerator f →
      (u y).val ⊚₀ map F f = map G f ⊚₀ (u x).val) : NatIso F G where
  atObj := u
  natural {x y} := by
    refine A.induction ?_ (nat x y)
    intro _ _ i j
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, i, j]

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube.Low

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk
  OAI.CategoryTheory.TwistedComplex
open WebSector WebSector.MinDegree

variable {a b : BoundaryDegree}
variable {x y z : Web a b} {t : Base}

abbrev WebHom (t : Base) (x y : Web a b) :=
  (WebComplexes t a b).cohomology (webObject t x) (webObject t y)

abbrev toHomology :
    MinDegree.Arrow t x y ≃ₗ[ℂ] WebHom t x y :=
  homologyEquiv (S := webModel a b)

lemma gr_iff {d} {f : MinDegree.Arrow t x y} :
    Morita.Homogeneous d (Low.toHomology f) ↔ Homogeneous d f := by
  refine ⟨fun h => ?_, gr_homologyEquiv (S := webModel a b)⟩
  obtain ⟨g, l, c, k⟩ := ((WebComplexes t a b).homComplex ..).surj_G h
  obtain ⟨g, rfl⟩ := inclusionMap_bij.2 g
  rw [← Low.toHomology.injective (a₁ := g) k]
  exact (homogeneous_inclusionMap_iff _).mp l

lemma toHomology_mul (f : MinDegree.Arrow t y z) (g : MinDegree.Arrow t x y) :
    Low.toHomology (f ⊚₀ g) = Low.toHomology f ⋄ Low.toHomology g :=
  homologyEquiv_mul (S := webModel a b) f g

lemma leastWebDegree_nonneg (hx : CircleFree x) (hy : CircleFree y) : 0 ≤ leastWebDegree x y := by
  obtain ⟨_, c⟩ := MinDegree.attained (S := webModel a b) .formal x y
  obtain ⟨m, h, b, _⟩ := positiveNonzero_ofMatrix c
  have b' : PositiveNonzero m.transpose := b
  have g := b'.mul b (.inl (MinDegree.positiveColumn (x := x) h hy))
  have k := (raw_degreeBound (S := webModel a _) (x := x) (y := x)
    (h.mul (inDegree_transpose h)) g.nz).1
  change leastWebDegree x x ≤ leastWebDegree x y + leastWebDegree x y at k
  rw [self hx] at k
  omega

lemma degree_bound {d} {f : WebHom t x y} (h : Morita.Homogeneous d f) (n : f ≠ 0) :
    d.1 = 0 ∧ leastWebDegree x y ≤ d.2 ∧ leastWebDegree x y % 2 = d.2 % 2 := by
  obtain ⟨g, rfl⟩ := Low.toHomology.surjective f
  exact MinDegree.degreeBound (gr_iff.mp h) (fun e => n (by rw [e, map_zero]))

def Minimal (f : WebHom t x y) : Prop :=
  Morita.Homogeneous (qDegree (leastWebDegree x y)) f ∧ f ≠ 0

lemma minimal_iff {f : MinDegree.Arrow t x y} :
    Minimal (Low.toHomology f) ↔ IsMinimal f := by
  rw [Minimal, IsMinimal, gr_iff, Ne, ← map_zero (Low.toHomology (x := x) (y := y) (t := t)),
      Low.toHomology.injective.eq_iff]

lemma minimal_one (t) (hx : CircleFree x) :
    Minimal ((WebComplexes t a b).one (webObject t x)) := by
  have h := minimal_iff.mpr (isMinimal_unit t hx)
  have e : Low.toHomology (MinDegree.unit t x) = (WebComplexes t a b).one (webObject t x) :=
    homologyEquiv_e (S := webModel a b) t x
  rwa [e] at h

lemma Minimal.scale {f g : WebHom t x y}
    (hf : Minimal f) (hg : Morita.Homogeneous (qDegree (leastWebDegree x y)) g) :
    ∃ c : ℂ, g = c • f := by
  obtain ⟨f, rfl⟩ := Low.toHomology.surjective f
  obtain ⟨g, rfl⟩ := Low.toHomology.surjective g
  obtain ⟨c, rfl⟩ := MinDegree.scale (minimal_iff.mp hf) (gr_iff.mp hg)
  exact ⟨c, map_smul _ _ _⟩

lemma Minimal.mul_ne {f : WebHom t x y} {g : WebHom t y z}
    (hf : Minimal f) (hg : Minimal g) (hy : CircleFree y)
    (low : leastWebDegree y z + leastWebDegree x y < leastWebDegree x z + 4) :
    g ⋄ f ≠ 0 := by
  obtain ⟨f, rfl⟩ := Low.toHomology.surjective f
  obtain ⟨g, rfl⟩ := Low.toHomology.surjective g
  rw [← toHomology_mul]
  exact (map_ne_zero_iff Low.toHomology Low.toHomology.injective).mpr
    (MinDegree.compose (minimal_iff.mp hf) (minimal_iff.mp hg) hy (fun _ => low))

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube.Low
