import OAI.Algebra.Graded.KoszulDuality.HomologyBasis
import OAI.Geometry.ExoticSphere.MeridianTrace.TraceInvariance

/-!
A homotopically projective resolution of the diagonal bimodule has trace complex isomorphic to the
Hochschild bar complex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace MeridianTrace

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.Algebra.Graded.KoszulDuality
open OAI.CategoryTheory.DG

section
variable {I J : Type} {C : PositiveCategory I} {D : PositiveCategory J}

def toBimodule (P : Algebra.Graded.KoszulDuality.Bimodule C D) : Morita.Bimodule C.dg D.dg where
  underlying := {
    C := fun j i => (P.G i j).chain
    rightAct := fun j j' i => rightModulePair (P.rightModule i) j' j
    leftAct := fun j i i' => leftModulePair (P.leftModule j) i' i
    assocLeft := fun j => (P.leftModule j).dgModule.underlying.assocLeft ()
    assocRight := fun _ => (P.rightModule _).dgModule.underlying.assocRight ()
    assoc' := fun x y z => by
      change extend₂ P.R (extend₂ P.L x y) z = extend₂ P.L x (extend₂ P.R y z)
      rw [seq]
      simp only [extend₂_apply, extend_extend, P.LR]
  }
  unital := ⟨fun i => (P.rightModule i).dgModule.unital.a (), fun j => (P.leftModule j).dgModule.unital.b ()⟩

def bimoduleMap {P Q : Algebra.Graded.KoszulDuality.Bimodule C D} (f : P.Map Q) :
    toBimodule P ⟶ toBimodule Q where
  underlying := {
    f := fun j i => (f.g i j).toHom
    right_natural := fun _ _ _ x a => by
      change extend (extend₂ P.R x a) _ = extend₂ Q.R (extend x _) a
      simp only [extend₂_apply, extend_extend, f.right]
      simp_rw [swap a ((f.g _ _).m _)]
    left_natural := fun _ _ _ a x => by
      change extend (extend₂ P.L a x) _ = extend₂ Q.L a (extend x _)
      simp only [extend₂_apply, extend_extend, f.left]
  }

end

namespace DiagonalResolution

variable {I : Type} {C : PositiveCategory I} {i j k l : I}
open OAI.Algebra.Graded.KoszulDuality.DiagonalResolution

abbrev Mat' (C : PositiveCategory I) := Morita.Bimodule C.dg C.dg

abbrev resolutionBimodule (C : PositiveCategory I) := toBimodule C.diagonalResolution

variable {N M : Mat' C}

abbrev d (N : Mat' C) : N.c i j →ₗ[ℂ] N.c i j := (N.c i j).d

def L (N : Mat' C) (a : C.A i j) : N.c j k →ₗ[ℂ] N.c i k :=
  (N.pairLeft ..).e ⌜a⌝

def R (N : Mat' C) (b : C.A j k) : N.c i j →ₗ[ℂ] N.c i k :=
  (N.pairRight ..).e.flip ⌜b⌝

theorem basis_gr (a : C.A i j) :
    ⌜a⌝ ∈ (C.dg.homComplex j i).G (intShift (C.q a)) :=
  BasedComplex.mem_grade.mpr (BasedComplex.IsHomogeneous.basisVec rfl)

lemma diff_eq_zero (u : C.dg.homComplex i j) : (C.dg.homComplex i j).d u = 0 :=
  (C.isDegreeZero _ _).closed _

theorem dL (a : C.A i j) (m : N.c j k) :
    d N (L N a m) = L N a (d N m) := by
  unfold L d
  erw [Pairing.diff _ (basis_gr a), diff_eq_zero]
  simp [Algebra.BigradedComplex.sign]

theorem dR (b : C.A j k) (m : N.c i j) :
    d N (R N b m) = R N b (d N m) := by
  induction m using (N.c i j).cx.toGrading.induction with
  | A => simp [*]
  | H g m hm =>
    unfold R d
    erw [LinearMap.flip_apply, Pairing.diff _ hm, diff_eq_zero]
    simp

lemma L_resolutionBimodule (a : C.A i j) (x : C.diagonalResolution.G j k) :
    L (resolutionBimodule C) a ⌜x⌝ = C.diagonalResolution.L a x := by
  change extend₂ C.diagonalResolution.L _ _ = _
  simp [extend₂_apply]

lemma R_resolutionBimodule (b : C.A j k) (x : C.diagonalResolution.G i j) :
    R (resolutionBimodule C) b ⌜x⌝ = C.diagonalResolution.R x b := by
  change extend₂ C.diagonalResolution.R _ _ = _
  simp [extend₂_apply]

abbrev wordGenerator (p : Path C i j) : C.diagonalResolution.G i j :=
  doubleWord (C.one _) p (C.one _)

lemma cell (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    L (resolutionBimodule C) a (R (resolutionBimodule C) b ⌜wordGenerator p⌝) =
      ⌜doubleWord a p b⌝ := by
  erw [R_resolutionBimodule, right, C.left, extend_basisVec, L_resolutionBimodule, left, C.right,
      extend_basisVec]

abbrev wordLength (x : C.diagonalResolution.G i j) := Hochschild.CyclicBasis.len x

lemma lower (x : C.diagonalResolution.G i j) :
    SupportedOn ((C.diagonalResolution.G i j).d x) (fun y => wordLength y < wordLength x) :=
  (semifree C).lower (i := (j, i)) x

abbrev GeneratorValues (N : Mat' C) := ∀ (i j : I), Path C i j → N.c i j

def extendWord (f : GeneratorValues N) : C.diagonalResolution.G i l → N.c i l
  | doubleWord a p b => L N a (R N b (f _ _ p))

def extendLinearly (f : GeneratorValues N) : (resolutionBimodule C).c i j →ₗ[ℂ] N.c i j where
  toFun x := extend x (extendWord f)
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

variable (f : GeneratorValues N)

lemma extendLinearly_rag (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    extendLinearly f ⌜doubleWord a p b⌝ = L N a (R N b (f _ _ p)) := extend_basisVec ..

lemma extendLinearly_compatibleLift (p : Path C i j) :
    extendLinearly f ⌜wordGenerator p⌝ = f _ _ p := by
  erw [extendLinearly_rag, show R N (C.one _) (f _ _ p) = _ from N.unital.a _ _ (f _ _ p)]
  exact N.unital.b ..

lemma coef (a : C.A i j) (b : C.A j k) :
    (C.dg.compPair ..).e ⌜a⌝ ⌜b⌝ = C.comp a b := by
  change extend₂ C.comp _ _ = _
  simp [extend₂_apply]

lemma extend_basis {X V : Type} [AddCommGroup V] [Module ℂ V] (g : Coefficients X →ₗ[ℂ] V) (x) :
    extend x (fun u => g ⌜u⌝) = g x := by rw [← extend_post, extend_id]

lemma ll (a : C.A i j) (b : C.A j k) (x : N.c k l) :
    (⨍ₘ u ← C.comp a b, L N u x) = L N a (L N b x) := by
  erw [← coef]
  exact (extend_basis ((N.pairLeft ..).e.flip x) _).trans (N.underlying.assocLeft ..).symm

lemma rr (a : C.A j k) (b : C.A k l) (x : N.c i j) :
    (⨍ₘ u ← C.comp a b, R N u x) = R N b (R N a x) := by
  erw [← coef]
  exact (extend_basis ((N.pairRight ..).e x) _).trans (N.underlying.assocRight ..)

lemma extendLinearly_L (a : C.A i j) (x : (resolutionBimodule C).c j k) :
    extendLinearly f (L _ a x) = L N a (extendLinearly f x) := by
  induction x using coefficients_ind
  case ket x =>
    induction x using ind
    erw [L_resolutionBimodule, left, extend_post]
    erw [extendLinearly_rag, ← ll]
    exact extend_congr fun _ _ => extendLinearly_rag ..
  all_goals simp [*]

lemma extendLinearly_R (b : C.A j k) (x : (resolutionBimodule C).c i j) :
    extendLinearly f (R _ b x) = R N b (extendLinearly f x) := by
  induction x using coefficients_ind
  case ket x =>
    induction x using ind with
    | rag a p c =>
      erw [R_resolutionBimodule, right, extend_post]
      erw [extendLinearly_rag]
      have h : ∀ x, L N a (R N b x) = R N b (L N a x) :=
        fun _ => (N.underlying.assoc' ..).symm
      erw [← h, ← rr, extend_post]
      exact extend_congr fun _ _ => extendLinearly_rag ..
  all_goals simp [*]

abbrev wt (x : C.diagonalResolution.G i j) := (C.diagonalResolution.G i j).degree x

lemma resolutionBimodule_gr (x : C.diagonalResolution.G i j) :
    ⌜x⌝ ∈ ((resolutionBimodule C).c i j).G (wt x) :=
  BasedComplex.mem_grade.mpr (BasedComplex.IsHomogeneous.basisVec rfl)

lemma wt_rag (a : C.A i j) (p : Path C j k) (b : C.A k l) :
    wt (doubleWord a p b) = intShift (C.q a) + (wt (wordGenerator p) + intShift (C.q b)) := by
  apply (BasedComplex.mem_grade (a:=⌜doubleWord a p b⌝)).mp _ _ (by simp)
  erw [← cell]
  exact Pairing.deg _ (basis_gr a) (((resolutionBimodule C).pairRight ..).deg
      (resolutionBimodule_gr (wordGenerator p)) (basis_gr b))

lemma roll_mem {X V : Type} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V)
    {x : Coefficients X} {f : X → V} (h : SupportedOn x (fun a => f a ∈ W)) :
    extend x f ∈ W := by
  rw [extend_eq, Finsupp.linearCombination_apply]
  exact W.sum_mem (fun a ha => W.smul_mem _ (h _ (Finsupp.mem_support_iff.mp ha)))

lemma mapL (s : Morita.BimoduleMap N M) (a : C.A i j) (x : N.c j k) :
    s.app _ _ (L N a x) = L M a (s.app _ _ x) :=
  s.underlying.left_natural ..

lemma mapR (s : Morita.BimoduleMap N M) (b : C.A j k) (x : N.c i j) :
    s.app _ _ (R N b x) = R M b (s.app _ _ x) :=
  s.underlying.right_natural ..

section
variable (s : Morita.BimoduleMap N M) (g : Morita.BimoduleMap (resolutionBimodule C) M)

def CompatibleLift (x : C.diagonalResolution.G i j) (δ v : N.c i j) : Prop :=
  v ∈ (N.c i j).G (wt x) ∧ d N v = δ ∧ s.app _ _ v = g.app _ _ ⌜x⌝

def CompatibleImages (w : Algebra.BigradedComplex.Degree) (x : (resolutionBimodule C).c i j) :
    Prop :=
  extendLinearly f x ∈ (N.c i j).G w ∧
  d N (extendLinearly f x) = extendLinearly f (d _ x) ∧ s.app _ _ (extendLinearly f x) = g.app _ _ x

abbrev CompatibleGenerator (x : C.diagonalResolution.G i j) := CompatibleImages f s g (wt x) ⌜x⌝

lemma compatibleGenerator_rag (a : C.A i j) (p : Path C j k) (b : C.A k l)
    (h : CompatibleGenerator f s g (wordGenerator p)) : CompatibleGenerator f s g
      (doubleWord a p b) := by
  unfold CompatibleGenerator CompatibleImages
  erw [← cell, extendLinearly_L, extendLinearly_R]
  refine ⟨?_, ?_, ?_⟩
  · rw [wt_rag]
    exact Pairing.deg _ (basis_gr a) (Pairing.deg _ h.1 (basis_gr b))
  · erw [dL, dR, dL, dR, extendLinearly_L, extendLinearly_R, h.2.1]
  · erw [mapL, mapR, mapL, mapR, h.2.2]

lemma on_compatibleImages {w : Algebra.BigradedComplex.Degree}
    {x : Coefficients (C.diagonalResolution.G i j)}
    (h : x ∈ ((resolutionBimodule C).c i j).G w)
    (good : SupportedOn x (CompatibleGenerator f s g)) :
    CompatibleImages f s g w x := by
  unfold CompatibleImages
  rw [← extend_id x]
  erw [extend_post]
  refine ⟨roll_mem _ (fun a ha => (BasedComplex.mem_grade.mp h a ha) ▸ (good a ha).1), ?_, ?_⟩
  · erw [extend_post, extend_post x basisVec (d (resolutionBimodule C)), extend_post]
    exact extend_congr fun a ha => (good a ha).2.1
  · erw [extend_post _ _ (s.app _ _).map, extend_post _ _ (g.app _ _).map]
    exact extend_congr fun a ha => (good a ha).2.2

lemma can_compatibleLift (thin : ∀ i j, SurjectiveQuasiIso (s.app i j))
    (x : C.diagonalResolution.G i j)
    (good : ∀ y : C.diagonalResolution.G i j, wordLength y < wordLength x →
        CompatibleGenerator f s g y) :
    ∃ v, CompatibleLift s g x (extendLinearly f (d _ ⌜x⌝)) v := by
  have t := on_compatibleImages f s g  (((resolutionBimodule C).c i j).cx.d_mem (resolutionBimodule_gr x)) <| by
    change SupportedOn (extend ⌜x⌝ _) _
    rw [extend_basisVec]
    exact (lower x).mono good
  apply exists_homogeneous_lift _ (thin i j) t.1 _ ((g.app i j).preservesDegree
      (resolutionBimodule_gr x))
  · exact (g.app i j).comm ⌜x⌝ |>.symm.trans t.2.2.symm
  · erw [t.2.1, ((resolutionBimodule C).c i j).dd, map_zero]

variable (feed : ∀ (i j : I) (_ : Path C i j), N.c i j → N.c i j)

def grow : ℕ → GeneratorValues N
  | 0 => fun _ _ _ => 0
  | n+1 => fun i j p => feed i j p (extendLinearly (grow n) (d _ ⌜wordGenerator p⌝))

lemma extendLinearly_congr (v v' : GeneratorValues N) (x : C.diagonalResolution.G i j)
    (h : ∀ (i j : I) (p : Path C i j), p.len < wordLength x → v i j p = v' i j p) :
    extendLinearly v (d _ ⌜x⌝) = extendLinearly v' (d _ ⌜x⌝) := by
  rw [show d (resolutionBimodule C) ⌜x⌝ = (C.diagonalResolution.G i j).d x from extend_basisVec ..]
  apply extend_congr
  intro y hy
  induction y using ind with
  | rag a p b =>
    change L _ _ (R _ _ (v _ _ p)) = L _ _ (R _ _ (v' _ _ p))
    rw [h _ _ p (lower _ _ hy)]

lemma grow_stable {n m : ℕ} (hm : n ≤ m)
    (p : Path C i j) (hp : p.len < n) :
    grow feed n i j p = grow feed m i j p := by
  induction n generalizing m i j with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n ih =>
    obtain _|m := m
    · omega
    rw [grow, grow]
    apply congrArg (feed i j p)
    exact extendLinearly_congr _ _ (wordGenerator p) (fun _ _ q hq =>
      ih (Nat.le_of_succ_le_succ hm) q (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ hp)))

lemma exists_pathMap :
    ∃ f : GeneratorValues N, ∀ i j (p : Path C i j),
    extendLinearly f ⌜wordGenerator p⌝ = feed i j p (extendLinearly f (d _ ⌜wordGenerator p⌝)) := by
  let f : GeneratorValues N := fun i j p => grow feed (p.len+1) i j p
  refine ⟨f, fun i j p => ?_⟩
  rw [extendLinearly_compatibleLift]
  unfold f
  rw [grow]
  apply congrArg (feed i j p)
  exact extendLinearly_congr _ _ (wordGenerator p) (fun _ _ q hq =>
    (grow_stable feed (Nat.succ_le_of_lt hq) _ (Nat.lt_succ_self _)).symm)

lemma exists_diagonalMap (thin : ∀ i j, SurjectiveQuasiIso (s.app i j)) :
    ∃ f : GeneratorValues N, ∀ i j (x : C.diagonalResolution.G i j),
      CompatibleGenerator f s g x := by
  classical
  obtain ⟨f, hf⟩ :=
    exists_pathMap (fun i j p δ => if h : ∃ v, CompatibleLift s g (wordGenerator p) δ v then
        h.choose else 0)
  refine ⟨f, fun i j x => ?_⟩
  induction n : wordLength x using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    induction x using ind with
    | rag a p b =>
      apply compatibleGenerator_rag
      have v :=
        can_compatibleLift f s g thin (wordGenerator p) (fun y hy => ih _ (n ▸ hy) _ _ _ rfl)
      change CompatibleLift _ _ _ _ (extendLinearly _ ⌜_⌝)
      rw [hf, dite_eq_left v]
      exact v.choose_spec

lemma ket_ext {X V : Type} [AddCommGroup V] [Module ℂ V]
    (p q : Coefficients X →ₗ[ℂ] V) (a) (h : ∀ x, p ⌜x⌝ = q ⌜x⌝) : p a = q a := by
  rw [← extend_basis p, ← extend_basis q]
  exact extend_congr fun x _ => h x

lemma exists_bimoduleLift (thin : ∀ i j, SurjectiveQuasiIso (s.app i j)) :
    ∃ h : Morita.BimoduleMap (resolutionBimodule C) N, ∀ i j (x : (resolutionBimodule C).c i j),
      s.app _ _ (h.app _ _ x) = g.app _ _ x := by
  obtain ⟨f, h⟩ := exists_diagonalMap s g thin
  have hf {i j : I} {w x} (hx : x ∈ ((resolutionBimodule C).c i j).G w) :
      CompatibleImages f s g w x :=
    on_compatibleImages _ _ _ hx (fun _ _ => h ..)
  let fn (j i : I) : Hom ((resolutionBimodule C).c i j) (N.c i j) := {
    map := extendLinearly f
    preservesDegree := fun _ _ hx => (hf hx).1
    comm := fun x => by
      induction x using ((resolutionBimodule C).c i j).cx.toGrading.induction with
      | H w x hx => exact (hf hx).2.1.symm
      | A => simp [*]
  }
  refine ⟨⟨⟨fn, ?_, ?_⟩⟩, ?_⟩
  · intro _ _ _ x a
    exact ket_ext ((extendLinearly f).comp (((resolutionBimodule C).pairRight ..).e x))
      ((N.pairRight ..).e (extendLinearly f x)) a (fun _ => extendLinearly_R ..)
  · intro _ _ _ a x
    exact ket_ext ((extendLinearly f).comp (((resolutionBimodule C).pairLeft ..).e.flip x))
      ((N.pairLeft ..).e.flip (extendLinearly f x)) a (fun _ => extendLinearly_L ..)
  · intro i j x
    change s.app _ _ (extendLinearly f x) = _
    induction x using ((resolutionBimodule C).c i j).cx.toGrading.induction with
    | H w x hx => exact (hf hx).2.2
    | A => simp [CochainMap.map_add, *]

end

abbrev resolutionModule (C : PositiveCategory I) : Kernel C.dg.toCategory C.dg.toCategory :=
  (resolutionBimodule C).kernel

theorem hp (C : PositiveCategory I) : DGModule.ProjectivelyCofibrant (resolutionModule C) := by
  intro N M p h g
  obtain ⟨j, hj⟩ := exists_bimoduleLift (C := C) (Kernel.bimoduleMap p)
    ((resolutionBimodule C).uncurrying.hom ≫ Kernel.bimoduleMap g)
    (fun i j => h (i, j))
  exact ⟨Morita.Bimodule.kernelMap j ≫ (Kernel.recurry N).hom,
      DGModule.hom_ext fun ij => hj ij.1 ij.2⟩

open HochschildChains

def diagonalIso (A : DGCat) :
    Morita.BimoduleMap A.bundled.underlying.diagonal (diagonalModule A).bimodule where
  underlying := {
    f := fun _ _ => .id _
    right_natural := fun _ _ _ _ _ => ((diagonalBimodule A).underlying.right_natural ..).symm
    left_natural := fun _ _ _ _ _ => ((diagonalBimodule A).underlying.left_natural ..).symm
  }

def augment (C : PositiveCategory I) : resolutionModule C ⟶ diagonalModule C.dg.toCategory :=
  Morita.Bimodule.kernelMap (bimoduleMap (eps C) ≫ diagonalIso C.dg.toCategory) ≫
    (Kernel.recurry _).hom

lemma augment_we (C : PositiveCategory I) : WeakEq (DiagonalResolution.augment C) :=
  fun _ => (quasi_iff_total _).mpr (eps_quasi C _ _)

lemma compatibleLift_closed (i : I) :
    ((resolutionModule C).C (i, i)).d ⌜wordGenerator Path.nil⌝ = 0 := by
  change extend _ _ = _
  rw [extend_basisVec]
  exact SupportedOn.empty ((lower _).mono fun _ => Nat.not_lt_zero _)

lemma augment_compatibleLift (i) :
    (DiagonalResolution.augment C).app (i, i) ⌜wordGenerator Path.nil⌝ = C.dg.id i := by
  change extend _ ((eps C).g i i).m = _
  erw [extend_basisVec, BarResolution.eps_nil]
  exact C.left _

end DiagonalResolution
end MeridianTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace MeridianTrace

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.Algebra.Graded.KoszulDuality
open OAI.CategoryTheory.DG
open OAI.CategoryTheory.DG.Grassmann (chainHom)
open OAI.Algebra.Graded.KoszulDuality.DiagonalResolution OAI.Algebra.Graded.KoszulDuality.Hochschild

lemma meridianProjection_lin_ext {A : DGCat} (M : Kernel A A) {V : Type} [AddCommGroup V]
    [Module ℂ V]
    (f g : coend M →ₗ[ℂ] V) (h : ∀ a x, f (chainHom (coend.leg M a) x) =
        g (chainHom (coend.leg M a) x))
    (x) : f x = g x := by
  let desc (u : coend M →ₗ[ℂ] V) :
      ((CoendDiagram.fork M).map Chains.vectors).pt ⟶ ModuleCat.of ℂ V :=
    ModuleCat.ofHom u
  have e : desc f = desc g := Limits.Multicofork.IsColimit.hom_ext
    ((CoendDiagram.fork M).isColimitMapOfPreserves Chains.vectors (CoendDiagram.colim M))
    (fun a => ModuleCat.hom_ext (LinearMap.ext (h a)))
  exact ConcreteCategory.congr_hom e x

namespace DiagonalResolution

variable {I : Type} {C : PositiveCategory I} {i j k l : I}

/-- Chain map from a leg of the shadow. -/
def barInclusion (C : PositiveCategory I) (i : I) :
    BasedComplex.Map (C.diagonalResolution.G i i) (bar C.delta) where
  m := contract (z := (i, i)) (C.one i)
  degreeM x := by
    have h := (gradedMap (contractWith (z := (i, i)) (C.one i))).degreeM x
    have e : intShift (C.q (C.one i)) = 0 := by rw [C.qone]; rfl
    erw [e, add_zero] at h
    exact h
  closed x := (gradedMap (contractWith (z := (i, i)) (C.one i))).closed x

abbrev hochschildComplex (C : PositiveCategory I) := (bar C.delta).chain

abbrev includeBar (C : PositiveCategory I) (i : I) :
    (resolutionBimodule C).c i i ⟶ hochschildComplex C :=
  (barInclusion C i).toHom

abbrev mapBar (C : PositiveCategory I) (i : I) :
    (resolutionBimodule C).c i i →ₗ[ℂ] hochschildComplex C :=
  (chainHom (includeBar C i)).map

lemma contraction_generator (a : C.A i j) (p : Path C j k) (b : C.A k i) :
    mapBar C i ⌜doubleWord a p b⌝ =
      ⨍ₘ u ← C.comp b a, ⌜w (P := C.delta) u p⌝ := by
  change Algebra.Graded.KoszulDuality.extend _ (contract (z := (i, i)) (C.one i)) = _
  erw [extend_basisVec, contract_eq, C.left, extend_basisVec]

lemma taste_flip (c : C.A i j) (x : C.diagonalResolution.G j i) :
    mapBar C i (L (resolutionBimodule C) c ⌜x⌝) = mapBar C j (R (resolutionBimodule C) c ⌜x⌝) := by
  induction x using ind with
  | rag a p b =>
    erw [L_resolutionBimodule, R_resolutionBimodule, DiagonalResolution.left,
        DiagonalResolution.right, extend_post, extend_post]
    refine (extend_congr fun _ _ => contraction_generator ..).trans
      (Eq.trans ?_ (extend_congr fun _ _ => contraction_generator ..).symm)
    erw [← extend_extend, ← extend_extend, C.assoc]

variable {X : Cochain}

private lemma rings_iff
    (p q : Pairing (C.dg.homComplex j i) ((resolutionBimodule C).c j i) X) :
    (∀ a b, Grassmann.bi p a b = Grassmann.bi q a b) ↔
    (∀ (a : C.A i j) (b : C.diagonalResolution.G j i), p.e ⌜a⌝ ⌜b⌝ = q.e ⌜a⌝ ⌜b⌝) := by
  rw [Grassmann.bi_compare]
  refine ⟨fun h _ _ => h _ _, fun h a b =>
    ket_ext (p.e.flip b) (q.e.flip b) a fun u => ?_⟩
  exact ket_ext (p.e ⌜u⌝) (q.e ⌜u⌝) b (h u)

private lemma bend_iff (f : ∀ i : I, (resolutionBimodule C).c i i ⟶ X) (i j : I) :
    (∀ (a : GrassmannHom C.dg.toCategory j i) (b : Grassmann.BimoduleFiber
          (resolutionBimodule C) j i),
     Grassmann.map (f j) (Grassmann.rightAct _ b a) = Grassmann.map (f i) (Grassmann.leftAct _ a b)) ↔
    (∀ (a : C.A i j) (b : C.diagonalResolution.G j i),
     chainHom (f j) (R _ a ⌜b⌝) = chainHom (f i) (L _ a ⌜b⌝)) := by
  let p := ((resolutionBimodule C).pairRight j i j).post (chainHom (f j))
  let q := ((resolutionBimodule C).pairLeft j i i).post (chainHom (f i))
  refine Iff.trans ?_ ((rings_iff p.braided q).trans ?_)
  · refine forall_congr' fun _ => forall_congr' fun _ => ?_
    rename_i a b
    have e := (Grassmann.bi_transform p b a).trans (Grassmann.bi_post _ (f j) b a)
    have e' : Grassmann.bi q a b = _ := Grassmann.bi_post _ (f i) a b
    exact iff_of_eq (congrArg₂ Eq e.symm e'.symm)
  · refine forall_congr' fun a => forall_congr' fun b => ?_
    erw [p.braided_apply (resolutionBimodule_gr b) (basis_gr a), show koszulSign (wt b)
        (intShift (C.q a)) = 1 by simp [koszulSign], one_smul]
    rfl

private lemma balanced_iff (f : ∀ i : I, (resolutionBimodule C).c i i ⟶ X) :
    coend.Balanced (resolutionModule C) (fun i => Grassmann.map (f i)) ↔
    (∀ (i j : I) (a : C.A i j) (b : C.diagonalResolution.G j i),
     chainHom (f j) (R _ a ⌜b⌝) = chainHom (f i) (L _ a ⌜b⌝)) := by
  unfold coend.Balanced
  constructor
  · intro h i j
    apply (bend_iff f _ _).mp
    intro a b
    specialize h a b
    exact Eq.trans (congrArg (Grassmann.map (f j))
        ((resolutionBimodule C).kernel_row _ (Grassmann.op (A:=C.dg.toCategory) a) b).symm) <|
      h.trans (congrArg (Grassmann.map (f i)) ((resolutionBimodule C).kernel_column _ a b))
  · intro h j i a b
    exact Eq.trans (congrArg (Grassmann.map (f j))
        ((resolutionBimodule C).kernel_row _ (Grassmann.op (A:=C.dg.toCategory) a) b)) <|
      ((bend_iff f _ _).mpr (h _ _) a b).trans
        (congrArg (Grassmann.map (f i)) ((resolutionBimodule C).kernel_column _ a b).symm)

def barProjection (C : PositiveCategory I) : coend (resolutionModule C) ⟶ hochschildComplex C :=
  coend.liftPairing _ (fun i => Grassmann.map (includeBar C i))
    (fun _ => Grassmann.evenLinear_map _)
    ((balanced_iff _).mpr fun _ _ a b => (taste_flip a b).symm)
    (fun _ _ _ => Grassmann.transform_map ..)

abbrev includeSlot (C : PositiveCategory I) (i : I) :
    (resolutionBimodule C).c i i →ₗ[ℂ] coend (resolutionModule C) :=
  (chainHom (coend.leg (resolutionModule C) i)).map

lemma barProjection_includeSlot (C : PositiveCategory I) (i : I) (x) :
    chainHom (barProjection C) (includeSlot C i x) = mapBar C i x := by
  have e : coend.leg (resolutionModule C) i ≫ barProjection C = includeBar C i := by
    apply Grassmann.faithful
    intro m
    exact (Grassmann.map_comp ..).trans (coend.liftPairing_coendι ..)
  exact congrArg (fun f => chainHom f x) e

lemma includeSlot_balance (a : C.A i j) (x : C.diagonalResolution.G j i) :
    includeSlot C j (R (resolutionBimodule C) a ⌜x⌝) = includeSlot C i
      (L (resolutionBimodule C) a ⌜x⌝) :=
  (balanced_iff (coend.leg (resolutionModule C))).mp (fun _ _ a x => Grassmann.coendι_balance
      (resolutionModule C) a x) i j a x

def cyclicWordClass : Hochschild.CyclicBasis C.delta → coend (resolutionModule C)
  | w x p => includeSlot C _ ⌜doubleWord (C.one _) p x⌝

def barSection (C : PositiveCategory I) : hochschildComplex C →ₗ[ℂ] coend (resolutionModule C) where
  toFun x := Algebra.Graded.KoszulDuality.extend x cyclicWordClass
  map_add' _ _ := extend_add ..
  map_smul' _ _ := extend_smul ..

lemma cyclicWordClass_eq (x : C.A i j) (p : Path C j i) :
    barSection C ⌜w (P := C.delta) x p⌝ =
      includeSlot C j ⌜doubleWord (C.one _) p x⌝ := extend_basisVec ..

lemma barSection_mapBar (a : C.A i j) (p : Path C j k) (b : C.A k i) :
    barSection C (mapBar C i ⌜doubleWord a p b⌝) = includeSlot C i ⌜doubleWord a p b⌝ := by
  have t := includeSlot_balance a (doubleWord (C.one _) p b)
  erw [L_resolutionBimodule, R_resolutionBimodule, DiagonalResolution.left,
      DiagonalResolution.right, C.right, extend_basisVec] at t
  refine Eq.trans ?_ t
  erw [contraction_generator, extend_post, extend_post]
  exact extend_congr fun _ _ => cyclicWordClass_eq ..

lemma barProjection_bij (C : PositiveCategory I) :
    Function.Bijective (chainHom (barProjection C)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨barSection C, ?_, ?_⟩
  · intro x
    refine meridianProjection_lin_ext _ ((barSection C).comp (chainHom (barProjection C)).map) .id
      (fun i y => ?_) x
    change barSection C (chainHom (barProjection C) (includeSlot C i y)) = includeSlot C i y
    rw [barProjection_includeSlot]
    exact ket_ext ((barSection C).comp (mapBar C i)) (includeSlot C i) y
      (ind (fun _ _ _ => barSection_mapBar ..))
  · intro x
    refine ket_ext ((chainHom (barProjection C)).map.comp (barSection C)) .id x ?_
    rintro ⟨a, p⟩
    change chainHom (barProjection C) (barSection C ⌜_⌝) = _
    erw [cyclicWordClass_eq, barProjection_includeSlot, contraction_generator, C.right,
        extend_basisVec]
    rfl

open HochschildChains

def generatorClass (C : PositiveCategory I) (i : I) :
    Morita.Cohomology (coend (resolutionModule C)) :=
  cohomologyMap (coend.leg (resolutionModule C) i) (((resolutionModule C).C _).cl _
      (compatibleLift_closed i))

lemma generatorClass_chime (C : PositiveCategory I) :
    IdentifiesClasses (generatorClass C) (HochschildChains.unitClass C.dg.toCategory) := by
  let U := 𝟙 C.dg.toCategory
  obtain ⟨p, b, c⟩ :=
    ordinary_map U (DiagonalResolution.augment C ≫ diagonalMap U) (WeakEq.id C.dg.toCategory)
    ((augment_we C).comp (fun z => WeakEq.id (C.dg.homComplex z.2 z.1))) (hp C)
  refine ⟨p, b, fun i => (c i _).trans (congrArg (includeClass C.dg.toCategory i) ?_)⟩
  exact Cochain.cl_congr _ (augment_compatibleLift i)

def unitCycle (C : PositiveCategory I) (i : I) : hochschildComplex C :=
  ⌜w (P := C.delta) (C.one i) Path.nil⌝

lemma mapBar_clear (C : PositiveCategory I) (i : I) :
    mapBar C i ⌜wordGenerator Path.nil⌝ = unitCycle C i := by
  erw [contraction_generator, C.left, extend_basisVec]
  rfl

lemma clear_closed (C : PositiveCategory I) (i : I) :
    (hochschildComplex C).d (unitCycle C i) = 0 := by
  rw [← mapBar_clear]
  exact map_closed (chainHom (includeBar C i)) (compatibleLift_closed i)

def unitClass (C : PositiveCategory I) (i : I) : Morita.Cohomology (hochschildComplex C) :=
  (hochschildComplex C).cl _ (clear_closed C i)

theorem unitClass_on_basis (C : PositiveCategory I) :
    IdentifiesClasses (HochschildChains.unitClass C.dg.toCategory)
      (DiagonalResolution.unitClass C) := by
  have : IsIso (barProjection C) := (Chains.iso_iff _).mpr (barProjection_bij _)
  exact (generatorClass_chime C).symm.trans ⟨cohomologyMap (barProjection C),
      cohomologyMap_bij _ (WeakEq.iso _),
    fun i => Cochain.cl_congr _ ((barProjection_includeSlot C i _).trans (mapBar_clear ..))⟩

end DiagonalResolution
end MeridianTrace

end

end OAI.Geometry.ExoticSphere
