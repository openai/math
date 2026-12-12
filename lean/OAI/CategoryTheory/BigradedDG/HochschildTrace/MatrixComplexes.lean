import Mathlib.Data.Fintype.BigOperators
import OAI.CategoryTheory.BigradedDG.HochschildTrace.CupCapTwists

/-!
Finite sums of shifted generators and matrices of differential degree realize the category of
complexes over a graded basis.
-/

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

section
variable {C : DGCategory} {x y z : C} {w v : Degree} {ι : Type} [Fintype ι] {D : DGCategory}

@[scoped simp] lemma sum_comp (a : ι → hom y z) (b : hom x y) :
    (∑ i, a i) ◆ b = ∑ i, a i ◆ b := by simp [comp]

@[scoped simp] lemma comp_sum (a : hom y z) (b : ι → hom x y) :
    a ◆ (∑ i, b i) = ∑ i, a ◆ b i := by simp [comp]

@[scoped simp] lemma fmap_sum (F : DGFunctor C D) (a : ι → hom x y) :
    F.map (∑ i, a i) = ∑ i, F.map (a i) := by simp [DGFunctor.map]

lemma Homogeneous.sum {a : ι → hom x y} (h : ∀ i, Homogeneous w (a i)) :
    Homogeneous w (∑ i, a i) := (C.gradedPiece ..).sum_mem (fun i _ => h i)

/-- A graded biproduct. -/
structure Decomposition (x : C) (a : ι → C) (fee : ι → Degree) where
  i : ∀ k, hom (a k) x
  p : ∀ k, hom x (a k)
  deg_i : ∀ k, Homogeneous (fee k) (i k)
  deg_p : ∀ k, Homogeneous (-(fee k)) (p k)
  proj_incl : ∀ k, p k ◆ i k = id _
  proj_incl_ne : ∀ {k l}, k ≠ l → p k ◆ i l = 0
  span : ∑ k, i k ◆ p k = id x

namespace Decomposition
variable {a : ι → C} {fee : ι → Degree} (f : Decomposition x a fee)
include f

def map (F : DGFunctor C D) : Decomposition (F x) (fun k => F (a k)) fee where
  i k := F.map (f.i k)
  p k := F.map (f.p k)
  deg_i k := (f.deg_i k).map F
  deg_p k := (f.deg_p k).map F
  proj_incl k := by rw [←map_comp,f.proj_incl,map_id]
  proj_incl_ne h := by rw [←map_comp,f.proj_incl_ne h,fmap_zero]
  span := by simpa using congrArg F.map f.span

lemma openL (u : hom y x) : ∑ k, f.i k ◆ f.p k ◆ u = u := by
  simp only [←comp_assoc, ←sum_comp, f.span, id_comp]

lemma openR (u : hom x y) : ∑ k, u ◆ f.i k ◆ f.p k = u := by
  rw [←comp_sum, f.span, comp_id]

lemma hom_ext {u v : hom x y} (h : ∀ k, u ◆ f.i k = v ◆ f.i k) : u = v := by
  rw [←f.openR u, ←f.openR v]
  simp_rw [more% h]

lemma ext_hom {u v : hom y x} (h : ∀ k, f.p k ◆ u = f.p k ◆ v) : u = v := by
  rw [←f.openL u, ←f.openL v]
  simp_rw [h]

lemma toEntries (u : ∀ k, hom (a k) y) (k : ι) :
    (∑ l, u l ◆ f.p l) ◆ f.i k = u k := by
  rw [sum_comp, Fintype.sum_eq_single k]
  · simp [f.proj_incl]
  intro b h
  simp [f.proj_incl_ne h]

lemma ofEntries (u : ∀ k, hom y (a k)) (k : ι) :
    f.p k ◆ (∑ l, f.i l ◆ u l) = u k := by
  rw [comp_sum, Fintype.sum_eq_single k]
  · rw [more% f.proj_incl]
  intro b h
  rw [more% (f.proj_incl_ne (Ne.symm h))]

def ofIso (i : hom x y) (p : hom y x) (ci : Homogeneous 0 i) (cp : Homogeneous 0 p)
    (pi : p ◆ i = id x) (ip : i ◆ p = id y) : Decomposition y a fee where
  i k := i ◆ f.i k
  p k := f.p k ◆ p
  deg_i k := (ci.comp (f.deg_i k)).retag (by abel)
  deg_p k := ((f.deg_p k).comp cp).retag (by abel)
  proj_incl k := by simp [more% pi,f.proj_incl]
  proj_incl_ne h := by simp [more% pi,f.proj_incl_ne h]
  span := by simp only [comp_assoc]; rw [←comp_sum,f.openL,ip]

end Decomposition

structure Presentation {I : Type} (v : I → C) (x : C) where
  slot : Type
  [fin : Fintype slot]
  label : slot → I
  degree : slot → Degree
  decomposition : Decomposition x (fun k => v (label k)) degree

attribute [instance] Presentation.fin

end

/-- Based arrows. -/
structure HomBasis {C : DGCategory.{_, 0}} (x y : C) where
  β : Type
  wt : β → Degree
  equiv : hom x y ≃ₗ[ℂ] Coefficients β
  degreeIff : ∀ {f w}, Homogeneous w f ↔ SupportedOn (equiv f) (fun t => wt t = w)

/-- A `PositiveCategory` embedded into its twisted complexes. -/
structure BasedCompletion {I : Type} (A : PositiveCategory I) where
  cat : DGCategory.{1, 0}
  generator : I → cat
  homEquiv : ∀ {i j}, Coefficients (A.A i j) ≃ₗ[ℂ] hom (generator j) (generator i)
  map_one : ∀ i, homEquiv ⌜A.one i⌝ = id _
  degreeIff : ∀ {i j w} {f : Coefficients (A.A i j)}, Homogeneous w (homEquiv f) ↔ SupportedOn f (fun a => intShift (A.q a) = w)
  map_comp : ∀ {i j k} (a : A.A i j) (b : A.A j k),
    homEquiv (A.comp a b) = homEquiv ⌜a⌝ ◆ homEquiv ⌜b⌝
  homBasis : ∀ x y : cat, HomBasis x y
  objD : ∀ x : cat, hom x x
  degree_objD : ∀ x, Homogeneous homShift (objD x)
  objD_sq : ∀ x, objD x ◆ objD x = 0
  commutator : ∀ {x y : cat} {w} {f : hom x y}, Homogeneous w f →
    differential f = objD y ◆ f - paritySign w • (f ◆ objD x)
  presentation : ∀ x, Presentation generator x
  hasFiniteSums : ∀ {ι : Type} [Fintype ι] (a : ι → I) (fee : ι → Degree),
    ∃ x, Nonempty (Decomposition x (fun k => generator (a k)) fee)
  changeDifferential : ∀ {x : cat} {d : hom x x}, Homogeneous homShift d → d ◆ d = 0 →
    ∃ (y : cat) (i : hom x y) (p : hom y x), Homogeneous 0 i ∧ Homogeneous 0 p ∧
      p ◆ i = id x ∧ i ◆ p = id y ∧ objD y ◆ i = i ◆ d

instance {I : Type} {A : PositiveCategory I} : CoeOut (BasedCompletion A) DGCategory :=
  ⟨BasedCompletion.cat⟩

instance {I : Type} {A : PositiveCategory I} : CoeSort (BasedCompletion A) (Type 1) :=
  ⟨fun C => C.cat.obj⟩

variable {I J : Type} {A : PositiveCategory I} {B : PositiveCategory J} {C : BasedCompletion A}
  {D : BasedCompletion B}
variable {w : Degree} {x y z : C}

@[elab_as_elim] lemma hom_induction {motive : hom x y → Prop} (a : hom x y)
    (add : ∀ u v, motive u → motive v → motive (u+v))
    (piece : ∀ {w u}, Homogeneous w u → motive u) : motive a := by
  obtain ⟨b, rfl⟩ := (C.homBasis x y).equiv.symm.surjective a
  induction b using Finsupp.induction_linear
  case zero => rw [map_zero]; exact piece (w:=0) Homogeneous.zero
  case add => rw [map_add]; apply add <;> assumption
  case single i c =>
    refine piece (w := (C.homBasis x y).wt i) ?_
    rw [(C.homBasis x y).degreeIff, LinearEquiv.apply_symm_apply]
    classical
    intro j hj
    simp only [Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hj
    obtain ⟨rfl, _⟩ := hj
    exact rfl

lemma Homogeneous.natQ {F G : DGFunctor C D} {u : F ⇉ₛ G} {q : ℤ}
    (h : Homogeneous (intShift q) u) (a : hom x y) :
    HochschildTrace.app u y ◆ F.map a = G.map a ◆ HochschildTrace.app u x := by
  induction a using hom_induction
  case add => simp [*]
  case piece ha => exact h.comm_q ha

def scaleDegrees (f : Degree → ℂ) : hom x y →ₗ[ℂ] hom x y :=
  let m := C.homBasis x y
  m.equiv.symm.toLinearMap ∘ₗ
    Finsupp.linearCombination ℂ (fun i => f (m.wt i) • ⌜i⌝) ∘ₗ m.equiv.toLinearMap

lemma scaleDegrees_homogeneous (f : Degree → ℂ) {a : hom x y} (ha : Homogeneous w a) :
    scaleDegrees f a = f w • a := by
  let m := C.homBasis x y
  apply m.equiv.injective
  change m.equiv (m.equiv.symm (Finsupp.linearCombination ℂ _ (m.equiv a))) = _
  rw [LinearEquiv.apply_symm_apply, ←extend_eq, map_smul]
  conv => rhs; rw [←extend_id (m.equiv a), ←extend_fsmul]
  exact extend_congr (fun i hi => by rw [m.degreeIff.mp ha i hi])

def component (w : Degree) : hom x y →ₗ[ℂ] hom x y :=
  scaleDegrees (fun v => if v = w then 1 else 0)

lemma component_homogeneous (w : Degree) (a : hom x y) : Homogeneous w (component w a) := by
  induction a using hom_induction
  case add x y hx hy => rw [map_add]; exact hx.add hy
  case piece v a ha =>
    by_cases h : v = w
    · simpa [component, scaleDegrees_homogeneous _ ha, h] using ha.retag h
    simp [component, scaleDegrees_homogeneous _ ha, h]
    exact Homogeneous.zero

lemma reflectsDegree_of_injective {x' y' : D} {f : hom x y → hom x' y'}
    (inj : Function.Injective f)
    (add : ∀ a b, f (a+b) = f a + f b)
    {s : Degree} (h : ∀ {v a}, Homogeneous v a → Homogeneous (s+v) (f a))
    {a : hom x y} (c : Homogeneous (s+w) (f a)) : Homogeneous w a := by
  have e (u : hom x y) : f (component w u) = component (s+w) (f u) := by
    induction u using hom_induction
    case add _ _ h k => simp [add,h,k]
    case piece v u hu =>
      have z : f 0 = 0 := by simpa using add 0 0
      by_cases eq : v = w <;>
        simp [component, scaleDegrees_homogeneous _ hu, scaleDegrees_homogeneous _ (h hu), eq, z]
  have eq : component w a = a := inj (by rw [e, component, scaleDegrees_homogeneous _ c]; simp)
  rw [←eq]
  exact component_homogeneous ..

lemma degree_unique {a : hom x y} {v : Degree} (ca : Homogeneous w a) (cb : Homogeneous v a)
    (ne : a ≠ 0) : w = v := by
  by_contra! h
  have :=
    (scaleDegrees_homogeneous (fun u => if w = u then 1 else 0) ca).symm.trans
      (scaleDegrees_homogeneous _ cb)
  simp [h, ne] at this

/-- Q-shifted sums of vertices. -/
def Concentrated (x : C) : Prop :=
  ∀ ⦃w : Degree⦄, w.1 ≠ 0 → ∀ {i} {f : hom (C.generator i) x}, Homogeneous w f → f = 0

lemma BasedCompletion.concentrated (C : BasedCompletion A) (i) : Concentrated (C.generator i) := by
  intro w hw j f hf
  obtain ⟨u, rfl⟩ := C.homEquiv.surjective f
  have h : u = 0 := SupportedOn.empty fun _ ha => hw
    (congrArg Prod.fst (C.degreeIff.mp hf _ ha).symm)
  rw [h, map_zero]

lemma BasedCompletion.nonnegative (C : BasedCompletion A) (i) : id (C.generator i) ≠ 0 := by
  rw [←C.map_one]
  intro h
  have e : ⌜A.one i⌝ = 0 := C.homEquiv.injective (by rw [map_zero, h])
  exact (one_ne_zero (α := ℂ)) (by simpa using DFunLike.congr_fun e (A.one i))

namespace Concentrated

lemma degree (h : Concentrated x) (k) : ((C.presentation x).degree k).1 = 0 := by
  by_contra ne
  apply C.nonnegative ((C.presentation x).label k)
  rw [←(C.presentation x).decomposition.proj_incl, h ne ((C.presentation x).decomposition.deg_i k),
      comp_zero]

lemma vanish (hx : Concentrated x) (hy : Concentrated y) (ne : w.1 ≠ 0)
    {f : hom x y} (cf : Homogeneous w f) : f = 0 := by
  apply (C.presentation x).decomposition.hom_ext
  intro k
  rw [zero_comp]
  exact hy (by simp [hx.degree k, ne]) (cf.comp ((C.presentation x).decomposition.deg_i k))

lemma objD (hx : Concentrated x) : C.objD x = 0 :=
  hx.vanish hx (by decide) (C.degree_objD x)

lemma closed (hx : Concentrated x) (hy : Concentrated y) (f : hom x y) : differential f = 0 := by
  induction f using hom_induction
  case add => simp [*]
  case piece c => simp [C.commutator c, hx.objD,hy.objD]

lemma decomposition {ι : Type} [Fintype ι] {a : ι → C} {v : ι → Degree} (m : Decomposition x a v)
    (h : ∀ k, Concentrated (a k)) (hv : ∀ k, (v k).1 = 0) : Concentrated x := by
  intro w ne i f cf
  apply m.ext_hom
  intro k
  rw [comp_zero]
  exact h k (by simp [ne, hv]) ((m.deg_p k).comp cf)

lemma onto (hx : Concentrated x) {p : hom y x} {q} (cp : Homogeneous (intShift q) p)
    {i : hom x y} (e : i ◆ p = id y) : Concentrated y := by
  intro w ne k f cf
  have van := hx (by simpa) (cp.comp cf)
  rw [←id_comp f, ←e, comp_assoc, van, comp_zero]

lemma agree (hx : Concentrated x) {q} (r : ShiftedIso (intShift q) y x) : Concentrated y :=
  hx.onto (r.closed_p.homogeneous.retag (v := intShift (-q)) (by ext <;> simp)) r.right_inv

lemma gradedSum (hx : Concentrated x) (hy : Concentrated y) {q} (b : GradedSum x y z (intShift q)) :
    Concentrated z := by
  intro w ne i f cf
  apply b.ext_hom <;> rw [comp_zero]
  · exact hx (by simpa) (b.deg_p.comp cf)
  · exact hy (by simpa) (b.deg_q.comp cf)

end Concentrated

def PreservesConcentration (F : DGFunctor C D) := ∀ i, Concentrated (F (C.generator i))

variable {F G : DGFunctor C D}

lemma PreservesConcentration.obj (h : PreservesConcentration F) (hx : Concentrated x) :
    Concentrated (F x) :=
  Concentrated.decomposition ((C.presentation x).decomposition.map F) (fun _ => h _) hx.degree

lemma PreservesConcentration.idFunctor (C : BasedCompletion A) :
    PreservesConcentration (idFunctor C) :=
  fun i => C.concentrated i

lemma PreservesConcentration.compFunctor {K : Type} {R : PositiveCategory K} {E : BasedCompletion R}
    {U : DGFunctor D E} (hu : PreservesConcentration U) (hf : PreservesConcentration F) :
    PreservesConcentration (U ◇ F) := fun _ => hu.obj (hf _)

/-- Vertex detection. -/
lemma Homogeneous.trans_ext {a b : F ⇉ₛ G} (ha : Homogeneous w a) (hb : Homogeneous w b)
    (e : ∀ i, HochschildTrace.app a (C.generator i) = HochschildTrace.app b (C.generator i)) : a = b := by
  apply app_ext
  intro x
  apply ((C.presentation x).decomposition.map F).hom_ext
  intro k
  change _ ◆ F.map ((C.presentation x).decomposition.i k) = _ ◆ F.map _
  rw [ha.comm ((C.presentation x).decomposition.deg_i k),
      hb.comm ((C.presentation x).decomposition.deg_i k), e]

lemma Homogeneous.closedHom {a : F ⇉ₛ G} (ha : Homogeneous w a)
    (hf : PreservesConcentration F) (hg : PreservesConcentration G) : ClosedHom w a :=
  ⟨ha, ha.differential.trans_ext Homogeneous.zero (fun i => (hf i).closed (hg i) _)⟩

/-- Extend q-graded natural transformations from vertices. -/
lemma install {q : ℤ} (m : ∀ i, hom (F (C.generator i)) (G (C.generator i)))
    (c : ∀ i, Homogeneous (intShift q) (m i))
    (nat : ∀ {i j} (a : hom (C.generator i) (C.generator j)), m j ◆ F.map a = G.map a ◆ m i) :
    ∃ u : F ⇉ₛ G, Homogeneous (intShift q) u ∧ ∀ i, app u (C.generator i) = m i := by
  have ex (x : C) : ∃ b : hom (F x) (G x), Homogeneous (intShift q) b ∧
      ∀ i (a : hom (C.generator i) x), b ◆ F.map a = G.map a ◆ m i := by
    let t := C.presentation x
    refine ⟨∑ k, G.map (t.decomposition.i k) ◆ m (t.label k) ◆ F.map (t.decomposition.p k),
      Homogeneous.sum (fun k =>
        (((t.decomposition.deg_i k).map G).comp ((c _).comp ((t.decomposition.deg_p k).map F))).retag (by abel)),?_⟩
    intro i a
    simp only [sum_comp, comp_assoc, ←map_comp, nat]
    simp only [←comp_assoc, ←map_comp]
    rw [←sum_comp, ←fmap_sum]
    simp only [comp_assoc, t.decomposition.openL]
  choose u cu nu using ex
  refine ⟨u, ⟨cu, ?_⟩, fun i => ?_⟩
  · intro x y _ a _
    rw [koszulSign_qp, one_smul]
    apply ((C.presentation x).decomposition.map F).hom_ext
    intro k
    change _ ◆ F.map ((C.presentation x).decomposition.i k) = _ ◆ F.map _
    rw [comp_assoc, comp_assoc, ←map_comp, nu, nu, map_comp, comp_assoc]
  · simpa using nu (C.generator i) i (id _)

lemma BasedCompletion.decomposition (C : BasedCompletion A) {ι : Type} [Fintype ι]
    (a : ι → C) (fee : ι → Degree) : ∃ z, Nonempty (Decomposition z a fee) := by
  classical
  let t k := C.presentation (a k)
  let slots := Σ k, (t k).slot
  obtain ⟨z, ⟨m⟩⟩ := C.hasFiniteSums (fun s : slots => (t s.1).label s.2)
    (fun s => fee s.1 + (t s.1).degree s.2)
  let i (k) := ∑ l, m.i ⟨k, l⟩ ◆ (t k).decomposition.p l
  let p (k) := ∑ l, (t k).decomposition.i l ◆ m.p ⟨k, l⟩
  have enter k (l) : i k ◆ (t k).decomposition.i l = m.i ⟨k, l⟩ :=
    (t k).decomposition.toEntries (fun j => m.i ⟨k, j⟩) l
  exact ⟨z, ⟨{
    i := i
    p := p
    deg_i k := Homogeneous.sum fun l =>
      ((m.deg_i ⟨k, l⟩).comp ((t k).decomposition.deg_p l)).retag (by dsimp;abel)
    deg_p k := Homogeneous.sum fun l =>
      (((t k).decomposition.deg_i l).comp (m.deg_p ⟨k, l⟩)).retag (by dsimp;abel)
    proj_incl k := (t k).decomposition.hom_ext fun l => by
      rw [comp_assoc, enter, id_comp]
      unfold p
      rw [sum_comp, Fintype.sum_eq_single l]
      · simp [m.proj_incl]
      intro b h
      rw [comp_assoc, m.proj_incl_ne (by intro e; cases e; contradiction), comp_zero]
    proj_incl_ne {k l} h := (t l).decomposition.hom_ext fun j => by
      rw [comp_assoc, enter, zero_comp]
      unfold p
      rw [sum_comp]
      exact Finset.sum_eq_zero fun b _ => by
        rw [comp_assoc, m.proj_incl_ne (by intro e; cases e; contradiction), comp_zero]
    span := by
      simp only [p, comp_sum, more% enter]
      exact (Fintype.sum_sigma _).symm.trans m.span
  }⟩⟩

lemma BasedCompletion.gradedSum (C : BasedCompletion A) (x y : C) (w : Degree) :
    ∃ z, Nonempty (GradedSum x y z w) := by
  obtain ⟨z, ⟨m⟩⟩ := C.decomposition (fun b : Bool => cond b x y) (fun b => cond b 0 w)
  exact ⟨z, ⟨⟨_, _, _, _, m.deg_i true, m.deg_i false,
    (m.deg_p true).retag (by simp), m.deg_p false, m.proj_incl true, m.proj_incl false,
    m.proj_incl_ne (show false ≠ true by decide), m.proj_incl_ne (show true ≠ false by decide),
    (Fintype.sum_bool _).symm.trans m.span⟩⟩⟩

lemma Concentrated.shift (hx : Concentrated x) (q : ℤ) :
    ∃ y, Concentrated y ∧ Nonempty (ShiftedIso (intShift q) y x) := by
  obtain ⟨y, ⟨m⟩⟩ := C.decomposition (fun _ : Unit => x) (fun _ => intShift q)
  have hy := Concentrated.decomposition m (fun _ => hx) (by intros; rfl)
  exact ⟨y, hy, ⟨⟨_, _, ⟨m.deg_i (), hx.closed hy _⟩, ⟨m.deg_p (), hy.closed hx _⟩,
    m.proj_incl (),by simpa using m.span⟩⟩⟩

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace

namespace OAI.CategoryTheory.BigradedDG.HochschildTrace

noncomputable section

open OAI.Algebra.Graded.KoszulDuality

namespace MatrixModel
open scoped Classical
variable {I : Type} {A : PositiveCategory I}

structure GradedSum (A : PositiveCategory I) where
  pos : Type
  [fin : Fintype pos]
  tag : pos → I
  shift : pos → Degree

attribute [instance] GradedSum.fin

structure MatrixUnit (x y : MatrixModel.GradedSum A) where
  row : y.pos
  col : x.pos
  key : A.A (y.tag row) (x.tag col)

abbrev MatrixSpace (x y : MatrixModel.GradedSum A) := Coefficients (MatrixUnit x y)

variable {x y z t : MatrixModel.GradedSum A} {v w : Degree}

def wt (c : MatrixUnit x y) := y.shift c.row - x.shift c.col + intShift (A.q c.key)

def gradedPiece (x y : MatrixModel.GradedSum A) (w : Degree) :=
  slice (fun c : MatrixUnit x y => wt c = w)

def multiplyUnits : MatrixUnit y z → MatrixUnit x y → MatrixSpace x z
  | ⟨i,j,a⟩, ⟨l,k,b⟩ =>
      if h : j = l then
        ⨍ₘ c ← A.comp a (h.symm ▸ b), ⌜(⟨i, k, c⟩ : MatrixUnit x z)⌝
      else 0

lemma charge_multiplyUnits (a : MatrixUnit y z) (b : MatrixUnit x y) :
    SupportedOn (multiplyUnits a b) (fun c => wt c = wt a + wt b) := by
  rcases a with ⟨i, j, a⟩
  rcases b with ⟨l, k, b⟩
  by_cases e : j = l
  · subst l
    simp only [multiplyUnits]
    exact SupportedOn.extend fun c hc => SupportedOn.basisVec (by
      dsimp only [wt]
      rw [A.qcomp a b c hc, intShift_add]; abel)
  simp only [multiplyUnits, dite_eq_right e]
  exact SupportedOn.zero

lemma join_multiplyUnits (a : MatrixUnit z t) (b : MatrixUnit y z) (c : MatrixUnit x y) :
    (⨍ₘ d ← multiplyUnits a b, multiplyUnits d c) = extend (multiplyUnits b c)
      (multiplyUnits a) := by
  rcases a with ⟨i, j, a⟩
  rcases b with ⟨j', k, b⟩
  rcases c with ⟨k', l, c⟩
  obtain rfl|h := eq_or_ne j j' <;> obtain rfl|h' := eq_or_ne k k'
  · simp [multiplyUnits, post% (@PositiveCategory.assoc)]
  · simp [multiplyUnits, h']
  · simp [multiplyUnits, h]
  · simp [multiplyUnits, h, h']

def multiply : MatrixSpace y z →ₗ[ℂ] MatrixSpace x y →ₗ[ℂ] MatrixSpace x z where
  toFun a := {
    toFun b := ⨍ₘ i ← a, extend b (multiplyUnits i)
    map_add' := by simp
    map_smul' := by simp
  }
  map_add' _ _ := LinearMap.ext fun _ => extend_add ..
  map_smul' _ _ := LinearMap.ext fun _ => extend_smul ..

lemma multiply_eq (a : MatrixSpace y z) (b : MatrixSpace x y) :
    multiply a b = ⨍ₘ i ← a, extend b (multiplyUnits i) := rfl

lemma multiply_at {a : MatrixSpace y z} {b : MatrixSpace x y} (ha : a ∈ gradedPiece y z w)
    (hb : b ∈ gradedPiece x y v) :
    multiply a b ∈ gradedPiece x z (w+v) :=
  SupportedOn.extend fun i hi => SupportedOn.extend fun j hj =>
    (charge_multiplyUnits i j).mono (fun _ h => h.trans (congrArg₂ _ (ha i hi) (hb j hj)))

lemma assoc (a : MatrixSpace z t) (b : MatrixSpace y z) (c : MatrixSpace x y) :
    multiply (multiply a b) c = multiply a (multiply b c) := by
  induction a using coefficients_ind
  case ket a =>
    induction b using coefficients_ind
    case ket b =>
      induction c using coefficients_ind
      case ket c => simp [multiply_eq,join_multiplyUnits]
      all_goals simp [*]
    all_goals simp [*]
  all_goals simp [*]

def unit (x : MatrixModel.GradedSum A) : MatrixSpace x x :=
  ∑ k, ⌜(⟨k, k, A.one _⟩ : MatrixUnit x x)⌝

lemma cu (x : MatrixModel.GradedSum A) : unit x ∈ gradedPiece x x 0 :=
  (gradedPiece _ _ _).sum_mem fun _ _ => SupportedOn.basisVec (by simp [wt])

lemma left (a : MatrixSpace x y) : multiply (unit y) a = a := by
  induction a using coefficients_ind
  case ket a =>
    rcases a with ⟨i, j, a⟩
    rw [unit, map_sum, LinearMap.sum_apply, Fintype.sum_eq_single i]
    · simp [multiply_eq, multiplyUnits]
    intro b h
    simp [multiply_eq, multiplyUnits, h]
  all_goals simp [*]

lemma right (a : MatrixSpace x y) : multiply a (unit x) = a := by
  induction a using coefficients_ind
  case ket a =>
    rcases a with ⟨i, j, a⟩
    rw [unit, map_sum, Fintype.sum_eq_single j]
    · simp [multiply_eq, multiplyUnits]
    intro b h
    simp [multiply_eq, multiplyUnits, Ne.symm h]
  all_goals simp [*]

structure Complex (A : PositiveCategory I) where
  shape : MatrixModel.GradedSum A
  d : MatrixSpace shape shape
  degree_d : d ∈ gradedPiece _ _ homShift
  d_sq : multiply d d = 0

abbrev HomMatrix (X Y : Complex A) := MatrixSpace X.shape Y.shape

def signL : MatrixSpace x y →ₗ[ℂ] MatrixSpace x y where
  toFun a := ⨍ₘ i ← a, paritySign (wt i) • ⌜i⌝
  map_add' := by simp
  map_smul' := by simp

lemma flip_at {a : MatrixSpace x y} (h : a ∈ gradedPiece _ _ w) : signL a = paritySign w • a := by
  conv => rhs; rw [←extend_id a, ←extend_fsmul]
  exact extend_congr fun i hi => by rw [h i hi]

variable (X Y Z : Complex A)

def differential : HomMatrix X Y →ₗ[ℂ] HomMatrix X Y where
  toFun a := multiply Y.d a - multiply (signL a) X.d
  map_add' := by simp; intros;abel
  map_smul' := by simp [smul_sub]

lemma differential_at {a : HomMatrix X Y} (h : a ∈ gradedPiece _ _ w) :
    MatrixModel.differential X Y a = multiply Y.d a - paritySign w • multiply a X.d := by
  change _ - multiply (signL a) X.d = _
  simp [flip_at h]

lemma differential_rate {a : HomMatrix X Y} (h : a ∈ gradedPiece _ _ w) :
    MatrixModel.differential X Y a ∈ gradedPiece _ _ (w+homShift) := by
  rw [differential_at X Y h]
  exact (gradedPiece _ _ _).sub_mem
    (by rw [add_comm]; exact multiply_at Y.degree_d h)
    ((gradedPiece _ _ _).smul_mem _ (multiply_at h X.degree_d))

lemma differential_sq (a : HomMatrix X Y) :
    MatrixModel.differential X Y (MatrixModel.differential X Y a) = 0 := by
  induction a using coefficients_ind
  case ket i =>
    have h : ⌜i⌝ ∈ gradedPiece _ _ (wt i) := SupportedOn.basisVec rfl
    rw [differential_at X Y (differential_rate X Y h), differential_at X Y h]
    have van : multiply Y.d (multiply Y.d ⌜i⌝) = 0 := by rw [←assoc,Y.d_sq]; simp
    simp [assoc, van, X.d_sq]
  all_goals simp [*]

lemma leibniz {a : HomMatrix Y Z} (ha : a ∈ gradedPiece _ _ w) (b : HomMatrix X Y) :
    MatrixModel.differential X Z (multiply a b) = multiply (MatrixModel.differential Y Z a) b +
      paritySign w • multiply a (MatrixModel.differential X Y b) := by
  induction b using coefficients_ind
  case ket i =>
    have h : ⌜i⌝ ∈ gradedPiece _ _ (wt i) := SupportedOn.basisVec rfl
    rw [differential_at X Z (multiply_at ha h), differential_at Y Z ha, differential_at X Y h]
    simp [assoc, smul_sub, smul_smul]
  case zero => simp
  case add => simp [*,smul_add]; abel
  case smul c b h => simp [*,smul_add,smul_comm (paritySign w) c]

abbrev dgCategory (A : PositiveCategory I) : DGCategory where
  obj := Complex A
  H := HomMatrix
  gradedPiece _ _ := gradedPiece _ _
  d := MatrixModel.differential
  compose _ _ _ := multiply
  identity _ := unit _
  d_degree {X Y} := differential_rate X Y
  comp_degree := multiply_at
  id_degree _ := cu _
  d_sq := differential_sq
  assoc _ _ _ _ := assoc
  id_comp _ _ := left
  comp_id _ _ := right
  d_id X := by rw [differential_at X X (cu _),right,left,paritySign_zero,one_smul,sub_self]
  leibniz {X Y Z} := leibniz X Y Z

abbrev zeroDifferential (x : MatrixModel.GradedSum A) : dgCategory A :=
  ⟨x, 0, (gradedPiece _ _ _).zero_mem, by simp⟩

abbrev generator (A : PositiveCategory I) (i : I) : dgCategory A :=
  zeroDifferential ⟨Unit, fun _ => i, fun _ => 0⟩

variable {i j : I}

abbrev keyType (A : PositiveCategory I) (i j) :=
  MatrixUnit (generator A j).shape (generator A i).shape

def generatorEquiv : Coefficients (A.A i j) ≃ₗ[ℂ] Coefficients (keyType A i j) where
  toFun a := ⨍ₘ b ← a, ⌜(⟨(), (), b⟩ : keyType A i j)⌝
  map_add' := by simp
  map_smul' := by simp
  invFun a := ⨍ₘ b ← a, ⌜b.key⌝
  left_inv _ := by simp
  right_inv _ := by
    simp only [extend_extend, extend_basisVec]
    exact extend_id _

lemma generatorEquiv_at {a : Coefficients (A.A i j)} :
    generatorEquiv a ∈ gradedPiece _ _ w ↔ SupportedOn a (fun b => intShift (A.q b) = w) := by
  constructor
  · intro h
    rw [←generatorEquiv.symm_apply_apply a]
    exact SupportedOn.extend fun b hb => SupportedOn.basisVec
      ((show wt b = _ from by
        change (0-0 + intShift (A.q b.key)) = intShift (A.q b.key)
        simp).symm.trans (h b hb))
  · intro h
    exact SupportedOn.extend fun b hb => SupportedOn.basisVec (by
      change (0-0 + intShift (A.q b)) = w
      simp [h b hb])

def decomposition (W : dgCategory A) :
    Decomposition W (fun k => generator A (W.shape.tag k)) W.shape.shift where
  i k := ⌜(⟨k, (), A.one _⟩ : MatrixUnit _ _)⌝
  p k := ⌜(⟨(), k, A.one _⟩ : MatrixUnit _ _)⌝
  deg_i k := SupportedOn.basisVec (by
    change W.shape.shift k - 0 + intShift (A.q (A.one _)) = _
    rw [A.qone, show intShift 0 = 0 from rfl, sub_zero, add_zero])
  deg_p k := SupportedOn.basisVec (by
    change 0 - W.shape.shift k + intShift (A.q (A.one _)) = _
    rw [A.qone, show intShift 0 = 0 from rfl, zero_sub, add_zero])
  proj_incl k := by
    change multiply _ _ = unit _
    simp [unit, multiply_eq, multiplyUnits, generator, zeroDifferential]
  proj_incl_ne h := by
    change multiply _ _ = 0
    simp [multiply_eq, multiplyUnits, h]
  span := by
    change (∑ _, multiply _ _) = unit _
    simp [unit, multiply_eq, multiplyUnits]

opaque model (A : PositiveCategory I) : BasedCompletion A := {
  cat := dgCategory A
  generator := generator A
  homEquiv := generatorEquiv
  degreeIff := generatorEquiv_at
  map_one i := by
    change generatorEquiv _ = unit _
    simp [generatorEquiv, generator, unit, zeroDifferential]
  map_comp _ _ := by
    change generatorEquiv _ = multiply _ _
    simp [generatorEquiv, multiply_eq, multiplyUnits]
  homBasis X Y := ⟨MatrixUnit X.shape Y.shape, wt, LinearEquiv.refl .., Iff.rfl⟩
  objD X := X.d
  degree_objD X := X.degree_d
  objD_sq X := X.d_sq
  commutator {X Y} := differential_at X Y
  presentation X := ⟨X.shape.pos, X.shape.tag, X.shape.shift, decomposition X⟩
  hasFiniteSums {ι} _ a fee :=
    ⟨zeroDifferential ⟨ι, a, fee⟩, ⟨decomposition _⟩⟩
  changeDifferential {X d} c h :=
    ⟨⟨X.shape, d, c, h⟩, _, _, cu _, cu _, left _, left _, (right d).trans (left d).symm⟩

}

end MatrixModel

end

end OAI.CategoryTheory.BigradedDG.HochschildTrace
