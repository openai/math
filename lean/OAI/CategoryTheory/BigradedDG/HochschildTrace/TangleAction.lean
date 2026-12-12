import OAI.CategoryTheory.BigradedDG.HochschildTrace.CupAdjunction
import OAI.CategoryTheory.BigradedDG.HochschildTrace.PointedEndofunctors

/-!
Retractions on generators extend to concentrated objects. The tangle action records the cancellation
and interchange relations of cups and caps.
-/

/-! Homotopy-natural reductions at static objects. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {w v : Degree} {x y z : C}

lemma d_comp (a : hom y z) (b : hom x y) :
    differential (a ◆ b) = differential a ◆ b + scaleDegrees paritySign a ◆ differential b := by
  induction a using hom_induction
  case add => simp [*]; abel
  case piece c => rw [differential_comp c,scaleDegrees_homogeneous _ c,smul_comp]

lemma d_scaleDegrees (a : hom x y) :
    differential (scaleDegrees paritySign a) = -scaleDegrees paritySign (differential a) := by
  induction a using hom_induction
  case add => simp [*]; abel
  case piece c =>
    rw [scaleDegrees_homogeneous _ c, scaleDegrees_homogeneous _ c.differential, differential_smul,
        paritySign_add, paritySign_up]
    simp

lemma scale_involutive (a : hom x y) : scaleDegrees paritySign (scaleDegrees paritySign a) = a := by
  induction a using hom_induction
  case add => simp [*]
  case piece c =>
    rw [scaleDegrees_homogeneous _ c, map_smul, scaleDegrees_homogeneous _ c, smul_smul,
        paritySign_sq, one_smul]

lemma closed_comp {a : hom y z} {b : hom x y} (ha : differential a = 0) (hb : differential b = 0) :
    differential (a ◆ b) = 0 := by simp [d_comp,ha,hb]

lemma ring_whiskerTarget {t : C} {m : hom y z} (h : Boundary w m)
    {a : hom z t} {b : hom x y} (ha : differential a = 0) (hb : differential b = 0)
    (hx : Concentrated x) (ht : Concentrated t) :
    a ◆ m ◆ b = 0 := by
  obtain ⟨k, c, rfl⟩ := h
  have e := hx.closed ht (scaleDegrees paritySign a ◆ k ◆ b)
  simpa only [d_comp, d_scaleDegrees, ha, hb, map_zero, neg_zero, zero_comp, comp_zero, zero_add,
      add_zero,
    scale_involutive] using e

lemma DeformationRetract.comp_proj_eq {u : C} (s : DeformationRetract w y u) (hx : Concentrated x)
    (hz : Concentrated z)
    {a : hom y z} {b : hom x y} (ha : differential a = 0) (hb : differential b = 0) :
    a ◆ s.i ◆ s.p ◆ b = a ◆ b := by
  have e := ring_whiskerTarget s.homotopy ha hb hx hz
  rw [sub_comp, comp_sub, id_comp, comp_assoc, sub_eq_zero] at e
  exact e.symm

lemma DeformationRetract.homotopic_proj (s : DeformationRetract w x y)
    {a : hom z x} (ha : ClosedHom v a) :
    Boundary v (a - s.i ◆ s.p ◆ a) := by
  have h := s.homotopy.comp ha
  simpa using h

lemma ClosedHom.smul {E : DGCategory} {x y : E} {a : hom x y} (h : ClosedHom w a) (k : ℂ) :
    ClosedHom w (k • a) :=
  ⟨h.homogeneous.smul _, by simp [h.closed]⟩

def DeformationRetract.scale (s : DeformationRetract w x y) {k : ℂ} (n : k ≠ 0) :
    DeformationRetract w x y where
  i := k • s.i
  p := k⁻¹ • s.p
  closed_i := s.closed_i.smul _
  closed_p := s.closed_p.smul _
  left_inv := by simp [smul_smul,s.left_inv,n]
  homotopy := by simpa [smul_smul,n] using s.homotopy

structure NaturalRetract (w : Degree) (F U : DGFunctor C D) where
  preservesConcentration : PreservesConcentration U
  retract : ∀ {x}, Concentrated x → DeformationRetract w (F x) (U x)
  natural : ∀ {x y} (hx : Concentrated x) (hy : Concentrated y) (a : hom x y),
    (retract hy).p ◆ F.map a ◆ (retract hx).i = U.map a

variable {F G U V : DGFunctor C D}

lemma Homogeneous.nat_concentrated {a : F ⇉ₛ G} (h : Homogeneous w a)
    (hx : Concentrated x) (hy : Concentrated y) (b : hom x y) :
    HochschildTrace.app a y ◆ F.map b = G.map b ◆ HochschildTrace.app a x := by
  induction b using hom_induction
  case add => simp [*]
  case piece q f c =>
    by_cases e : q.1 = 0
    · rw [h.comm c]
      simp [koszulSign, e]
    rw [hx.vanish hy e c]; simp

def DeformationRetract.app (s : FunctorRetract w F G) (x : C) : DeformationRetract w (F x) (G x) :=
  s.map (evaluation x)

namespace NaturalRetract
variable (s : NaturalRetract w F U)
include s

def onGenerator (i) : DeformationRetract w (F (C.generator i)) (U (C.generator i)) :=
  s.retract (C.concentrated i)

def reTag (e : w = v) : NaturalRetract v F U :=
  ⟨s.preservesConcentration, fun h => (s.retract h).reTag e, s.natural⟩

def pretrans (t : FunctorRetract v G F) : NaturalRetract (v+w) G U where
  preservesConcentration := s.preservesConcentration
  retract {x} hx := (t.app x).trans (s.retract hx)
  natural {x y} hx hy a := by
    have e : app t.p x ◆ app t.i x = id _ := (t.app x).left_inv
    change ((s.retract hy).p ◆ app t.p y) ◆ G.map a ◆ app t.i x ◆ (s.retract hx).i = _
    rw [comp_assoc, more% (t.closed_p.homogeneous.nat_concentrated hx hy a), more% e,
        s.natural hx hy]

def posttrans (t : ShiftedNatIso v U V) (h : PreservesConcentration V) :
    NaturalRetract (w+v) F V where
  preservesConcentration := h
  retract {x} hx := (s.retract hx).trans (t.app x).deformationRetract
  natural {x y} hx hy a := by
    have e : app t.p x ◆ app t.i x = id _ := (t.app x).left_inv
    change (app t.p y ◆ (s.retract hy).p) ◆ F.map a ◆ (s.retract hx).i ◆ app t.i x = _
    rw [comp_assoc, more% (s.natural hx hy a), more% (t.closed_p.homogeneous.nat_concentrated hx hy
          a), e, comp_id]

variable {L : Type} {R : PositiveCategory L} {E : BasedCompletion R}

def postcompose {K : DGFunctor D E} (h : PreservesConcentration K) :
    NaturalRetract w (K ◇ F) (K ◇ U) where
  preservesConcentration := h.compFunctor s.preservesConcentration
  retract hx := (s.retract hx).map K
  natural hx hy a := by
    have e := congrArg K.map (s.natural hx hy a)
    rw [map_comp, map_comp] at e
    exact e

def precompose {K : DGFunctor E C} (h : PreservesConcentration K) :
    NaturalRetract w (F ◇ K) (U ◇ K) where
  preservesConcentration := s.preservesConcentration.compFunctor h
  retract hx := s.retract (h.obj hx)
  natural hx hy a := s.natural (h.obj hx) (h.obj hy) (K.map a)

lemma proportional (t : NaturalRetract w F U) (tu : ScalarNatEnd U) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ i, (t.onGenerator i).p ◆ (s.onGenerator i).i = k • id _ := by
  obtain ⟨u, cu, e⟩ := install (q := 0) (F := U) (G := U)
    (fun i => (t.onGenerator i).p ◆ (s.onGenerator i).i)
    (fun i => ((t.onGenerator i).closed_p.homogeneous.comp (s.onGenerator i).closed_i.homogeneous).retag
      (by change -w+w=0; abel))
    (by
      intro i j a
      have ca : differential (F.map a) = 0 := by
        rw [differential_map, (C.concentrated i).closed (C.concentrated j), fmap_zero]
      have l : (s.onGenerator j).p ◆ F.map a ◆ (s.onGenerator i).i = U.map a := s.natural _ _ _
      have r : (t.onGenerator j).p ◆ F.map a ◆ (t.onGenerator i).i = U.map a := t.natural _ _ _
      conv => lhs; rw [←l]
      conv => rhs; rw [←r]
      rw [comp_assoc, (s.onGenerator j).comp_proj_eq (s.preservesConcentration i)
          (s.preservesConcentration j)
        (t.onGenerator j).closed_p.closed (closed_comp ca (s.onGenerator i).closed_i.closed)]
      simp only [comp_assoc]
      rw [←comp_assoc, ←comp_assoc (t.onGenerator j).p (F.map a),
        (t.onGenerator i).comp_proj_eq (s.preservesConcentration i) (s.preservesConcentration j) (closed_comp (t.onGenerator j).closed_p.closed ca)
          (s.onGenerator i).closed_i.closed])
  obtain ⟨k, -, eq⟩ := tu (by decide) cu
  have c i : (t.onGenerator i).p ◆ (s.onGenerator i).i = k • id _ := by
    rw [←e, eq]; rfl
  by_cases n : k = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    have id :=
      (t.onGenerator i).comp_proj_eq (s.preservesConcentration i) (s.preservesConcentration i)
      (s.onGenerator i).closed_p.closed (s.onGenerator i).closed_i.closed
    rw [c, n, zero_smul, comp_zero, comp_zero, (s.onGenerator i).left_inv] at id
    rw [c, n, zero_smul, one_smul, id]
  exact ⟨k, n, c⟩

end NaturalRetract

section
variable {E : DGCategory} {x y z : E} {ι : Type} [Fintype ι]

lemma ClosedHom.sum {a : ι → hom x y} (h : ∀ k, ClosedHom w (a k)) : ClosedHom w (∑ k, a k) :=
  ⟨Homogeneous.sum fun k => (h k).homogeneous,
   (map_sum (E.d _ _) _ _).trans (Finset.sum_eq_zero (fun k _ => (h k).closed))⟩

lemma Boundary.sum {a : ι → hom x y} (h : ∀ k, Boundary w (a k)) : Boundary w (∑ k, a k) := by
  choose u c v using h
  exact ⟨_, Homogeneous.sum c, (map_sum (E.d _ _) _ _).trans
    (Finset.sum_congr rfl fun k _ => v k)⟩

lemma Boundary.detect {a : ι → E} {fee} (m : Decomposition x a fee)
    (p : ∀ k, differential (m.p k) = 0)
    {f : hom x y} (h : ∀ k, Boundary (w+fee k) (f ◆ m.i k)) : Boundary w f := by
  rw [←m.openR f]
  apply Boundary.sum
  intro k
  rw [←comp_assoc]
  exact ((h k).comp ⟨m.deg_p k, p k⟩).retag (by abel)

end

lemma exists_naturalRetract (s : ∀ i, DeformationRetract w (F (C.generator i)) (U (C.generator i)))
    (law : ∀ {i j} (a : hom (C.generator i) (C.generator j)),
      (s j).p ◆ F.map a ◆ (s i).i = U.map a)
    (hu : PreservesConcentration U) : Nonempty (NaturalRetract w F U) := by
  have ex {z : C} (hz : Concentrated z) : ∃ r : DeformationRetract w (F z) (U z),
      (∀ k, r.i ◆ U.map ((C.presentation z).decomposition.i k) =
        F.map ((C.presentation z).decomposition.i k) ◆ (s _).i) ∧
      ∀ i (a : hom (C.generator i) z), r.p ◆ F.map a ◆ (s i).i = U.map a := by
    let m := (C.presentation z).decomposition
    let t := fun k => s ((C.presentation z).label k)
    let i := ∑ k, (F.map (m.i k) ◆ (t k).i) ◆ U.map (m.p k)
    let p := ∑ k, (U.map (m.i k) ◆ (t k).p) ◆ F.map (m.p k)
    have mi k : ClosedHom ((C.presentation z).degree k) (m.i k) :=
      ⟨m.deg_i k, (C.concentrated _).closed hz _⟩
    have mp k : ClosedHom (-((C.presentation z).degree k)) (m.p k) :=
      ⟨m.deg_p k, hz.closed (C.concentrated _) _⟩
    have ei k : i ◆ U.map (m.i k) = F.map (m.i k) ◆ (t k).i :=
      (m.map U).toEntries (fun l => F.map (m.i l) ◆ (t l).i) k
    have ep k : p ◆ F.map (m.i k) = U.map (m.i k) ◆ (t k).p :=
      (m.map F).toEntries (fun l => U.map (m.i l) ◆ (t l).p) k
    refine ⟨{
      i := i
      p := p
      closed_i := ClosedHom.sum fun k =>
        ((((mi k).map F).comp (t k).closed_i).comp ((mp k).map U)).retag (by abel)
      closed_p := ClosedHom.sum fun k =>
        ((((mi k).map U).comp (t k).closed_p).comp ((mp k).map F)).retag (by abel)
      left_inv := (m.map U).hom_ext fun k => by
        change _ ◆ U.map (m.i k) = _
        rw [comp_assoc, ei, more% ep, (t k).left_inv, comp_id, id_comp]
        rfl
      homotopy := Boundary.detect (m.map F) (fun k => ((mp k).map F).closed) fun k => by
        change Boundary _ (_ ◆ F.map (m.i k))
        rw [sub_comp, id_comp, comp_assoc, ep, more% ei]
        have a := ((mi k).map F).boundary (t k).homotopy
        rw [comp_sub, comp_id] at a
        exact a.retag (by abel)
    }, ei, ?_⟩
    intro j a
    change p ◆ _ = _
    unfold p
    rw [sum_comp]
    refine Eq.trans ?_ ((m.map U).openL _)
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : (t k).p ◆ F.map (m.p k ◆ a) ◆ (s j).i = _ := law _
    rw [comp_assoc, comp_assoc, ←comp_assoc (F.map _), ←map_comp, e, map_comp]
    rfl
  choose r enter exit using @ex
  refine ⟨⟨hu, fun hz => r hz, ?_⟩⟩
  intro x y hx hy a
  apply ((C.presentation x).decomposition.map U).hom_ext
  intro k
  change _ ◆ U.map ((C.presentation x).decomposition.i k) = _
  rw [comp_assoc, comp_assoc, enter, ←comp_assoc (F.map _), ←map_comp, exit, map_comp]
  rfl

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {w : Degree}

/-- Cyclic on each endpoint pair under dots starting at a unique minimum line. -/
def DotGenerated {ι : Type} (X : ι → CentralDot C.cat) :=
  ∀ i j, ∃ (k : ℤ) (a : hom (C.generator i) (C.generator j)), Homogeneous (intShift k) a ∧ a ≠ 0 ∧
    (∀ b : hom (C.generator i) (C.generator j), Homogeneous (intShift k) b → ∃ c : ℂ, b = c • a) ∧
    (∀ b : hom (C.generator i) (C.generator j), Homogeneous (-(intShift 2)+intShift k) b → b = 0) ∧
    ∀ P : hom (C.generator i) (C.generator j) → Prop,
      P a → (∀ {b b'}, P b → P b' → P (b+b')) →
      (∀ (c : ℂ) {b}, P b → P (c • b)) →
      (∀ d {b}, P b → P ((X d).dot (C.generator j) ◆ b)) →
      ∀ b, P b

/-- No holonomy on the product incidence pattern. -/
def ScalarCocyclesTrivial (C : BasedCompletion A) :=
  ∀ h : I → I → ℂ, (∀ i, h i i = 1) →
    (∀ {i j k} (a : hom (C.generator j) (C.generator k)) (b : hom (C.generator i) (C.generator j)),
        a ◆ b ≠ 0 →
      h i k = h j k * h i j) →
    ∃ c : I → ℂ, (∀ i, c i ≠ 0) ∧ ∀ i j, h i j * c i = c j

lemma ScalarCocyclesTrivial.trivial (C : BasedCompletion A) [Subsingleton I] :
    ScalarCocyclesTrivial C := by
  intro h l _
  exact ⟨fun _ => 1, fun _ => one_ne_zero, fun i j => by rw [Subsingleton.elim i j, l, mul_one]⟩

lemma DotGenerated.arrows {ι : Type} {X : ι → CentralDot C.cat}
    (m : DotGenerated X) (i j) : ∃ a : hom (C.generator i) (C.generator j), a ≠ 0 := by
  obtain ⟨_, a, _, h, _⟩ := m i j
  exact ⟨a, h⟩

lemma degreeIff_cancel {E : DGCategory} {x y : E} {a : hom x y} {k l : ℂ} (h : a ≠ 0)
    (t : k • a = l • a) : k = l := by
  by_contra! ne
  have nz := sub_ne_zero.mpr ne
  apply h
  rw [←one_smul ℂ a, ←inv_mul_cancel₀ nz, mul_smul, sub_smul, t, sub_self, smul_zero]

lemma DotGenerated.scalarEnd {ι : Type} {X : ι → CentralDot C.cat}
    (m : DotGenerated X) : ScalarNatEnd (idFunctor C) := by
  intro w l a h
  by_cases we : w = 0
  · subst w
    choose k e using fun i => C.dimensionLE (h.app (C.generator i))
    have same (i j) : k i = k j := by
      obtain ⟨b, n⟩ := m.arrows i j
      have t : app a (C.generator j) ◆ b = b ◆ app a (C.generator i) := h.natQ (q := 0) b
      rw [e, e, smul_comp, comp_smul] at t
      change k j • (id _ ◆ b) = k i • (b ◆ id _) at t
      rw [id_comp, comp_id] at t
      exact degreeIff_cancel n t.symm
    obtain hi | hi := isEmpty_or_nonempty I
    · exact ⟨1, fun ne => (ne rfl).elim, h.trans_ext ((Homogeneous.id _).smul 1) (by intro i; exact isEmptyElim i)⟩
    obtain ⟨i⟩ := hi
    exact ⟨k i, fun ne => (ne rfl).elim, h.trans_ext ((Homogeneous.id _).smul (k i))
      (fun j => by rw [same i j]; exact e j)⟩
  refine ⟨0, fun _ => rfl, ?_⟩
  rw [zero_smul]
  exact h.trans_ext Homogeneous.zero fun i => by
    change app a (C.generator i) = 0
    by_contra! ne
    exact we (C.homBasisExpansion l (h.app _) ne).2

lemma ScalarCocyclesTrivial.differential (K : TwistData C.cat D.cat)
    (p : I → J) (r : ∀ i, ShiftedIso 0 (D.generator (p i)) (K.cup (C.generator i)))
    (X Y : CentralDot D.cat) (sh : CupCriterion K.cup X Y)
    (alive : ∀ j l, ∃ a : hom (D.generator j) (D.generator l), (X.dot _ + Y.dot _) ◆ a ≠ 0)
    (ke : ScalarCocyclesTrivial C) : ScalarCocyclesTrivial D := by
  intro h e hit
  have reduce (j : J) :
      ∃ i, h (p i) j * h j (p i) = 1 ∧
      (∀ l, h l (p i) = h j (p i) * h l j) ∧
      (∀ l, h (p i) l = h j l * h (p i) j) := by
    rcases sh.generatorCases j with ⟨i,⟨v⟩⟩ | ⟨i,⟨s⟩⟩
    · have u := (r i).trans v.symm
      have nz : u.i ≠ 0 := by
        intro he
        apply D.nonnegative j
        rw [←u.left_inv, he, comp_zero]
      have eq := (D.homBasisExpansion (by decide) u.closed_i.homogeneous nz).1
      refine ⟨i, ?_⟩
      rw [eq]; simp [e]
    let a := s.forward ◆ (r i).p
    let b := (r i).i ◆ s.reverse
    have v : a ◆ b = X.dot _ + Y.dot _ := by
      simp [a, b, more% (r i).left_inv, s.forward_reverse]
    refine ⟨i, ?_, ?_, ?_⟩
    · obtain ⟨c, n⟩ := alive j j
      rw [←hit a b (by intro he; apply n; rw [←v, he, zero_comp]), e]
    · intro l
      obtain ⟨c, n⟩ := alive l j
      exact hit b c (by intro he; apply n; rw [←v, comp_assoc, he, comp_zero])
    · intro l
      obtain ⟨c, n⟩ := alive j l
      exact hit c a (by
        intro he; apply n
        rw [add_comp, X.dot_natural, Y.dot_natural, ←comp_add, ←v, more% he])
  choose π inv col row using reduce
  obtain ⟨c, n, t⟩ := ke (fun i j => h (p i) (p j)) (fun i => e _) (by
    intro i j l a b ne
    apply hit ((r l).i ◆ K.cup.map a ◆ (r j).p) ((r j).i ◆ K.cup.map b ◆ (r i).p)
    simp only [comp_assoc, more% (r j).left_inv]
    intro z
    have u := more% z (r i).i
    have u := congrArg (comp (r l).p) u
    rw [more% (r l).left_inv, (r i).left_inv, comp_id, ←map_comp, comp_zero] at u
    exact K.cup_nz ne u)
  refine ⟨fun j => h (p (π j)) j * c (π j),
    fun j => mul_ne_zero (left_ne_zero_of_mul (by rw [inv j]; exact one_ne_zero)) (n _),
    fun j l => ?_⟩
  beta_reduce
  rw [←mul_assoc, ←row, ← t (π j) (π l), col l,
    ←mul_assoc, ←mul_assoc, inv l, one_mul]

namespace TwistData

variable (K : TwistData C.cat D.cat)

lemma lift_minimalHom {k : ℤ} {i j : I}
    (h : ∀ b : hom (C.generator i) (C.generator j), Homogeneous (-(intShift 2)+intShift k) b → b =
        0)
    {f : hom (K.cup (C.generator i)) (K.cup (C.generator j))} (c : Homogeneous (intShift k) f) :
    ∃ b, Homogeneous (intShift k) b ∧ K.cup.map b = f := by
  let u := K.cupAdj.mate f
  have cu : Homogeneous (intShift k) u := (K.cupAdj.mate_homogeneous c).retag (by change _+0 = _; simp)
  let t := K.loopApp (C.generator j)
  have top := h _ (t.deg_q.comp cu)
  have low : t.i ◆ t.p ◆ u = u := by
    conv => rhs; rw [←id_comp u, ←t.span]
    simp [top]
  refine ⟨_, (t.deg_p.comp cu).retag (by abel), ?_⟩
  have e : K.cup.map (t.p ◆ u) =
      K.cupAdj.ε _ ◆ K.cup.map (t.i ◆ t.p ◆ u) := by
    rw [map_comp K.cup t.i, more% (K.counit_loop_inclusion (C.generator j))]
  rw [e, low]
  exact K.cupAdj.unmate f

variable {ι : Type} {X : ι → CentralDot C.cat}

/-- A dg functor F that sends a vertex overall to a cup up to shift, and respects through dots
up to homotopy. Conclusion is coherent on all vertex arrows (and extends to sums). -/
lemma normalize (mint : DotGenerated X) (ke : ScalarCocyclesTrivial C)
    (st : PreservesConcentration K.cup)
    {F : DGFunctor C D}
    (weave : ∀ d, ∃ Y : CentralDot D.cat, (X d).CommutesStrictly Y K.cup ∧
        (X d).CommutesUpToHomotopy Y F)
    (boxes : ∀ i, Nonempty (DeformationRetract w (F (C.generator i)) (K.cup (C.generator i)))) :
    Nonempty (NaturalRetract w F K.cup) := by
  let s (i) := (boxes i).some
  let v {i j} (a : hom (C.generator i) (C.generator j)) :=
    (s j).p ◆ F.map a ◆ (s i).i
  have cF {i j} (a : hom (C.generator i) (C.generator j)) : differential (F.map a) = 0 := by
    rw [differential_map, (C.concentrated _).closed (C.concentrated _), fmap_zero]
  have join {i j l} (a : hom (C.generator j) (C.generator l))
      (b : hom (C.generator i) (C.generator j)) :
      v a ◆ v b = v (a ◆ b) := by
    have e := (s j).comp_proj_eq (st i) (st l)
      (closed_comp (s l).closed_p.closed (cF a)) (closed_comp (cF b) (s i).closed_i.closed)
    unfold v
    simpa only [comp_assoc, map_comp] using e
  have cross (d i) : v ((X d).dot (C.generator i)) = K.cup.map ((X d).dot (C.generator i)) := by
    obtain ⟨Y, tr, t⟩ := weave d
    have n :
        Boundary (intShift 2) (F.map ((X d).dot (C.generator i)) - Y.dot (F (C.generator i))) :=
      t.map (evaluation (C.generator i))
    have e := ring_whiskerTarget n (s i).closed_p.closed (s i).closed_i.closed (st i) (st i)
    rw [sub_comp, comp_sub, Y.dot_natural, ←comp_assoc (s i).p (s i).i, (s i).left_inv,
      id_comp, sub_eq_zero] at e
    rw [tr]
    exact e
  have pay (i j) : ∃ c : ℂ, ∀ a : hom (C.generator i) (C.generator j), v a = c • K.cup.map a := by
    obtain ⟨k, g, cg, -, min, lo, span⟩ := mint i j
    have cv := (s j).closed_p.homogeneous.comp ((cg.map F).comp (s i).closed_i.homogeneous)
    obtain ⟨b, cb, e⟩ := K.lift_minimalHom lo (f := v g) (cv.retag (by abel))
    obtain ⟨c, rfl⟩ := min _ cb
    refine ⟨c, span _ ?_ ?_ ?_ ?_⟩
    · rw [←e, fmap_smul]
    · unfold v
      intro _ _ h l
      simp [h, l, smul_add]
    · unfold v
      intro r _ h
      simp [h, smul_comm r c]
    · intro d a h
      rw [←join, cross, h, comp_smul, map_comp]
  choose h p using pay
  obtain ⟨c, n, t⟩ := ke h
    (by
      intro i
      apply degreeIff_cancel (K.cup_nz (C.nonnegative i))
      rw [←p, one_smul]
      simp [v, (s i).left_inv])
    (by
      intro i j l a b ne
      apply degreeIff_cancel (K.cup_nz ne)
      rw [←p, ←join, p, p, map_comp, smul_comp, comp_smul, smul_smul])
  refine exists_naturalRetract (fun i => (s i).scale (n i)) ?_ st
  intro i j a
  change ((c j)⁻¹ • (s j).p) ◆ _ ◆ (c i • (s i).i) = _
  rw [smul_comp, comp_smul, comp_smul]
  change _ • _ • v a = _
  rw [p, smul_comm (c i), smul_smul (h i j), t, smul_smul,
    inv_mul_cancel₀ (n j), one_smul]

end TwistData

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

/-! Axiomatization of the arc-specific input to the trace computation. -/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

structure TangleAction {I : ℕ → Type} (A : ∀ n, PositiveCategory (I n)) where
  completion : ∀ n, BasedCompletion (A n)
  twist : ∀ n, ℕ → TwistData (completion n).cat (completion (n+1)).cat
  cup_concentrated : ∀ n i, PreservesConcentration (twist n i).cup
  cap_concentrated : ∀ n i, PreservesConcentration (twist n i).cap
  generatedByCups : ∀ n (j : I (n+1)), ∃ i, i ≤ 2*n ∧ (0 < n → 0 < i) ∧
    ∃ a : I n, Nonempty (ShiftedIso 0 ((completion (n+1)).generator j) ((twist n i).cup ((completion n).generator a)))
  adjacent : ∀ n i, i < 2*n →
    Nonempty (TwistData.Adjacent (twist n i) (twist n (i+1)))
  leftSquare : ∀ n i j, i ≤ j → j ≤ 2*n →
    Nonempty (BeckChevalley (twist n i) (twist (n+1) i)
      (twist n j).cup (twist (n+1) (j+2)).cup)
  rightSquare : ∀ n i j, i ≤ j → j ≤ 2*n →
    Nonempty (BeckChevalley (twist n j) (twist (n+1) (j+2))
      (twist n i).cup (twist (n+1) i).cup)

  strandDot : ∀ n, ℕ → CentralDot (completion n).cat
  dotGenerated : ∀ n, DotGenerated (strandDot n)
  scalarCocyclesTrivial : ∀ n, ScalarCocyclesTrivial (completion n)
  preservesDots : ∀ n i, i ≤ 2*n → ∀ j,
    (strandDot n j).CommutesStrictly (strandDot (n+1) (if j < i then j else j+2)) (twist n i).cup
  exchangesDots : ∀ n i, i ≤ 2*n →
    (strandDot (n+1) i).CommutesUpToHomotopy (strandDot (n+1) (i+1)).neg (twist n i).twist ∧
    (strandDot (n+1) (i+1)).CommutesUpToHomotopy (strandDot (n+1) i).neg (twist n i).twist

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
