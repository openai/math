import OAI.Geometry.Manifold.Gluing.BoundaryPairing
import OAI.Geometry.Manifold.Surface.BoundaryDegree
import OAI.Geometry.Manifold.TorusModel

/-!
Unimodular integer matrices act on angle coordinates of the two-torus. A map between parametrized
unions of tori consists of an index map and a matrix at each source component.
-/

/-!
## The matrices for torus slots (left target, right source)

Track literal angular coordinates along the products.
-/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Metric Function Gluing Surface Filter _root_.Topology TopologicalSpace _root_.Manifold
open scoped ContDiff
noncomputable section
@[ext] structure TorusMatrix where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_sq : (a*d-b*c)*(a*d-b*c) = 1

abbrev smoothTorus := smoothCircle.prod smoothCircle

abbrev torusAtlas := smoothTorus.atlas

namespace TorusMatrix
variable (P Q : TorusMatrix)

def det := P.a*P.d-P.b*P.c

def comp : TorusMatrix := ⟨P.a*Q.a+P.b*Q.c, P.a*Q.b+P.b*Q.d, P.c*Q.a+P.d*Q.c, P.c*Q.b+P.d*Q.d, by
  have k : (P.a*Q.a+P.b*Q.c)*(P.c*Q.b+P.d*Q.d) - (P.a*Q.b+P.b*Q.d)*(P.c*Q.a+P.d*Q.c) = P.det*Q.det := by unfold det; ring
  rw [k, mul_mul_mul_comm, show P.det*P.det = 1 from P.det_sq, show Q.det*Q.det = 1 from Q.det_sq, one_mul]⟩

instance : Mul TorusMatrix := ⟨comp⟩

instance : One TorusMatrix := ⟨⟨1, 0, 0, 1, rfl⟩⟩

instance : Inv TorusMatrix := ⟨fun P => ⟨P.det*P.d, P.det*(-P.b), P.det*(-P.c), P.det*P.a, by
  have E (p : ℤ) : p*P.d*(p*P.a)-(p*(-P.b))*(p*(-P.c))=p*p*P.det := by unfold det; ring
  have e : P.det*P.det = 1 := P.det_sq; rw [E, e, one_mul, e]⟩⟩

@[simp] lemma mul_a : (P*Q).a = P.a*Q.a+P.b*Q.c := rfl

@[simp] lemma one_a : (1 : TorusMatrix).a = 1 := rfl

@[simp] lemma inv_a : (P⁻¹).a = P.det*P.d := rfl

@[simp] lemma mul_b : (P*Q).b = P.a*Q.b+P.b*Q.d := rfl

@[simp] lemma one_b : (1 : TorusMatrix).b = 0 := rfl

@[simp] lemma inv_b : (P⁻¹).b = P.det*(-P.b) := rfl

@[simp] lemma mul_c : (P*Q).c = P.c*Q.a+P.d*Q.c := rfl

@[simp] lemma one_c : (1 : TorusMatrix).c = 0 := rfl

@[simp] lemma inv_c : (P⁻¹).c = P.det*(-P.c) := rfl

@[simp] lemma mul_d : (P*Q).d = P.c*Q.b+P.d*Q.d := rfl

@[simp] lemma one_d : (1 : TorusMatrix).d = 1 := rfl

@[simp] lemma inv_d : (P⁻¹).d = P.det*P.a := rfl

lemma mul_inv : P*P⁻¹ = 1 := by
  apply TorusMatrix.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d, det, one_a, one_b, one_c, one_d]; all_goals nlinarith only [P.det_sq]

lemma inv_mul : P⁻¹*P = 1 := by
  apply TorusMatrix.ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d, det, one_a, one_b, one_c, one_d]; all_goals nlinarith only [P.det_sq]

lemma assoc (R : TorusMatrix) : P*Q*R = P*(Q*R) := by ext <;> simp <;> ring

@[simp] lemma left_one : 1*P = P := by ext <;> simp

@[simp] lemma right_one : P*1 = P := by ext <;> simp

def act (x : TorusModel.Torus) : TorusModel.Torus := (x.1 ^ P.a * x.2 ^ P.b, x.1 ^ P.c * x.2 ^ P.d)

@[simp] theorem one_act (x : TorusModel.Torus) : (1 : TorusMatrix).act x = x := by simp [act]

lemma zpow_mul_expand {w y : Circle} {u v x z a b : ℤ} :
    (w^u*y^v)^a*(w^x*y^z)^b = w^(a*u+b*x)*y^(a*v+b*z) := by
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm u, mul_comm v, mul_comm x, mul_comm z, zpow_add, zpow_add]; exact mul_mul_mul_comm ..

theorem mul_act (x : TorusModel.Torus) : (P*Q).act x = P.act (Q.act x) :=
  Prod.ext zpow_mul_expand.symm zpow_mul_expand.symm

def diffeomorph : torusAtlas.Diffeo torusAtlas where
  toFun := P.act
  invFun := (P⁻¹).act
  left_inv x := by erw [← mul_act,inv_mul,one_act]
  right_inv x := by change P.act ((P⁻¹).act x) = x; erw [← mul_act,mul_inv,one_act]
  contMDiff_toFun x :=
    have l : ContMDiffAt (circleStructure.prod circleStructure).I circleStructure.I ∞ Prod.fst x :=
      contMDiffAt_fst
    have k : ContMDiffAt (circleStructure.prod circleStructure).I circleStructure.I ∞ Prod.snd x :=
      contMDiffAt_snd
    (ContMDiffAt.prodMk ((BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) l P.a).mul (BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) k P.b))
       ((BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) l P.c).mul (BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) k P.d)))
  contMDiff_invFun x :=
    have l : ContMDiffAt (circleStructure.prod circleStructure).I circleStructure.I ∞ Prod.fst x :=
      contMDiffAt_fst
    have k : ContMDiffAt (circleStructure.prod circleStructure).I circleStructure.I ∞ Prod.snd x :=
      contMDiffAt_snd
    (ContMDiffAt.prodMk ((BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) l (P⁻¹).a).mul (BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) k (P⁻¹).b))
       ((BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) l (P⁻¹).c).mul (BoundaryDegree.contMDiffAt_zpow (A := circleStructure.prod circleStructure) k (P⁻¹).d)))

lemma isLocalDiffeomorph : torusAtlas.LocalDiffeo torusAtlas P.act :=
  P.diffeomorph.isLocalDiffeomorph

lemma act_inv (x : TorusModel.Torus) : P.act ((P⁻¹).act x) = x := P.diffeomorph.right_inv x

lemma inv_act (x : TorusModel.Torus) : (P⁻¹).act (P.act x) = x := P.diffeomorph.left_inv x

-- Basic matrices. Sign-independent.
def shear (k : ℤ) : TorusMatrix := ⟨1, k, 0, 1, by simp⟩

lemma shear_act (k : ℤ) (x y : Circle) : (shear k).act (x, y) = (x*y^k, y) := by simp [act, shear]

def invertBoth : TorusMatrix := ⟨-1, 0, 0, -1, rfl⟩

def invertSecond : TorusMatrix := ⟨1, 0, 0, -1, rfl⟩

def invertFirst : TorusMatrix := ⟨-1, 0, 0, 1, rfl⟩

def swap : TorusMatrix := ⟨0, 1, 1, 0, rfl⟩

def midpointReflection : TorusMatrix := ⟨-1, 0, 2, 1, rfl⟩

end TorusMatrix
end

end OAI.Geometry.Manifold.TorusGluing

/-! ## Lens framing all torus slots -/

namespace OAI.Geometry.Manifold.TorusGluing

open Set Function TopologicalSpace _root_.Topology Filter _root_.Manifold Gluing Surface
open scoped ContDiff
noncomputable section
variable (B : OpenManifold 2) (I : Type) [TopologicalSpace I] [DiscreteTopology I]

abbrev tori := DiscreteProduct.manifold I smoothTorus

structure Parametrization where
  equiv : (DiscreteProduct.atlas I torusAtlas).Diffeo B.atlas

variable {B I} {T V E B' T' : OpenManifold 2} {J K R S : Type} [TopologicalSpace J]
  [DiscreteTopology J] [TopologicalSpace K]
 [DiscreteTopology K] [TopologicalSpace R] [DiscreteTopology R] [TopologicalSpace S]
   [DiscreteTopology S]
namespace Parametrization
variable (P : Parametrization B I) (Q : Parametrization T J)

def chart (i : I) (x : TorusModel.Torus) : B.X := P.equiv (i, x)

lemma chart_local (i : I) : torusAtlas.LocalDiffeo B.atlas (P.chart i) :=
  SmoothStructure.LocalDiffeo.comp (DiscreteProduct.includeFiber_local torusAtlas i)
    P.equiv.isLocalDiffeomorph

lemma chart_cover (x : B.X) : ∃ i w, P.chart i w = x := by
  obtain ⟨⟨i, w⟩, e⟩ := P.equiv.surjective x; exact ⟨i, w, e⟩

lemma chart_eq_iff {i j : I} {x y : TorusModel.Torus} : P.chart i x = P.chart j y ↔ i = j ∧ x = y :=
  P.equiv.injective.eq_iff.trans (iff_of_eq (Prod.mk.injEq _ _ _ _))

lemma chart_openEmbedding (i : I) : IsOpenEmbedding (P.chart i) :=
  SmoothStructure.LocalDiffeo.isOpenEmbedding (P.chart_local i)
    (fun {_ _} h => (P.chart_eq_iff.1 h).2)

lemma chart_closedEmbedding (i : I) : IsClosedEmbedding (P.chart i) :=
  P.equiv.toHomeomorph.isClosedEmbedding.comp (DiscreteProduct.isClosedEmbedding_includeFiber i)

def install (f : I → TorusModel.Torus → B.X) (h : ∀ i, torusAtlas.LocalDiffeo B.atlas (f i))
    (k : ∀ i j x y, f i x = f j y → (i, x) = (j, y)) (D : ∀ x, ∃ i w, f i w = x) :
      Parametrization B I := by
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (DiscreteProduct.local_of_fibers torusAtlas
        B.atlas (f := fun x : I × TorusModel.Torus => f x.1 x.2) h)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => k _ _ _ _ e, fun x => ?_⟩⟩; obtain ⟨i, w, e⟩ := D x; exact ⟨(i, w), e⟩

variable (I) in
def copies : Parametrization (tori I) I := ⟨Diffeomorph.refl ..⟩

def single : Parametrization smoothTorus Unit :=
  install (fun _ => id) (fun _ => torusAtlas.id_local)
  (fun _ _ _ _ e => Prod.ext (Subsingleton.elim _ _) e) (fun x => ⟨(), x, rfl⟩)

def empty : Parametrization (OpenManifold.empty 2) Empty :=
  install (Empty.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)

def sum : Parametrization (B.sum T) (I ⊕ J) := by
  refine install (I := I⊕J) (Sum.elim (fun i => Sum.inl ∘ P.chart i) (fun j => Sum.inr ∘ Q.chart j))
    ?_ ?_ ?_
  · rintro (x|x)
    · exact SmoothStructure.LocalDiffeo.comp (P.chart_local x)
        (SmoothStructure.localDiffeo_inl B.atlas T.atlas)
    exact SmoothStructure.LocalDiffeo.comp (Q.chart_local x)
      (SmoothStructure.localDiffeo_inr B.atlas T.atlas)
  · rintro (i|i) (j|j) x y e
    · obtain ⟨rfl, rfl⟩ := P.chart_eq_iff.mp (Sum.inl_injective e); rfl
    · cases e
    · cases e
    obtain ⟨rfl, rfl⟩ := Q.chart_eq_iff.mp (Sum.inr_injective e); rfl
  · rintro (x|y)
    · obtain ⟨i, w, rfl⟩ := P.chart_cover x; exact ⟨Sum.inl i, w, rfl⟩
    obtain ⟨j, w, rfl⟩ := Q.chart_cover y; exact ⟨Sum.inr j, w, rfl⟩

@[simp] lemma chart_sum_inl (i : I) (x) : (P.sum Q).chart (.inl i) x = Sum.inl (P.chart i x) := rfl

@[simp] lemma chart_sum_inr (j : J) (x) : (P.sum Q).chart (.inr j) x = Sum.inr (Q.chart j x) := rfl

variable (I) in
def meridian : Parametrization (smoothCircle.prod (DiskFamily.boundaryCircles I)) I := by
  refine install (fun i x => (x.1, (i, x.2))) (fun i => SmoothStructure.LocalDiffeo.prod
      circleStructure.id_local (DiscreteProduct.includeFiber_local circleStructure i)) ?_ ?_
  · intro i j x y e; obtain ⟨a, b⟩ := Prod.mk.inj e; obtain ⟨p, q⟩ := Prod.mk.inj b; exact Prod.ext p (Prod.ext a q)
  rintro ⟨x, i, y⟩; exact ⟨i, (x, y), rfl⟩

end Parametrization

structure ComponentMap (I J : Type) where
  index : I → J
  matrix : I → TorusMatrix

namespace ComponentMap
variable (A : ComponentMap I J) (Z : ComponentMap J K) (i : I)

def trans : ComponentMap I K := ⟨Z.index ∘ A.index, fun x => Z.matrix (A.index x)*A.matrix x⟩

def sum (W : ComponentMap K R) : ComponentMap (I ⊕ K) (J ⊕ R) :=
  ⟨Sum.map A.index W.index, Sum.elim A.matrix W.matrix⟩

variable (I) in
def id : ComponentMap I I := ⟨_root_.id, fun _ => 1⟩

def reindex (f : I → J) : ComponentMap I J := ⟨f, fun _ => 1⟩

def elim (W : ComponentMap K J) : ComponentMap (I ⊕ K) J :=
  ⟨Sum.elim A.index W.index, Sum.elim A.matrix W.matrix⟩

end ComponentMap

namespace Parametrization
variable (P : Parametrization B I) (Q : Parametrization T J) (A : ComponentMap I J)

def map : B.X → T.X := Q.equiv ∘ (fun x => (A.index x.1, (A.matrix x.1).act x.2)) ∘ P.equiv.symm

variable {P Q A}

structure Realizes (P : Parametrization B I) (Q : Parametrization T J) (A : ComponentMap I J)
    (f : B.X → T.X) :
    Prop where
  map_chart : ∀ i x, f (P.chart i x) = Q.chart (A.index i) ((A.matrix i).act x)

variable (P Q A) in
theorem realizes_map : Realizes P Q A (P.map Q A) := ⟨fun i x => by
  unfold chart map; simp only [comp_apply, Diffeomorph.symm_apply_apply]⟩

namespace Realizes
variable {f : B.X → T.X} (C : Realizes P Q A f)
include C
lemma comp_chart_local {x} : (torusAtlas.LocalDiffeo T.atlas (f ∘ P.chart x)) := by
  erw [show f ∘ P.chart x = Q.chart (A.index x) ∘ (A.matrix x).act from funext (C.map_chart x)]
  exact SmoothStructure.LocalDiffeo.comp (TorusMatrix.isLocalDiffeomorph _) (Q.chart_local _)

theorem isLocalDiffeomorph : B.atlas.LocalDiffeo T.atlas f := by
  intro x; obtain ⟨i, w, rfl⟩ := P.chart_cover x; exact SmoothStructure.LocalDiffeoAt.cancel_right (P.chart_local i w) (C.comp_chart_local w)

theorem injective (e : Injective A.index) : Injective f := by
  intro x y k; obtain ⟨i, x, rfl⟩ := P.chart_cover x; obtain ⟨j, y, rfl⟩ := P.chart_cover y
  rw [C.map_chart, C.map_chart] at k; obtain ⟨l, q⟩ := Q.chart_eq_iff.1 k; obtain rfl := e l
  exact congrArg _ ((A.matrix _).diffeomorph.injective q)

lemma chart_mem_range {j} {i} (h : A.index i = j) (x : TorusModel.Torus) : Q.chart j x ∈ range f :=
  ⟨P.chart i ((A.matrix i).diffeomorph.symm x),(C.map_chart ..).trans (by rw [show (A.matrix i).act _ = x from
    Diffeomorph.apply_symm_apply (A.matrix i).diffeomorph x, h]) ⟩

theorem surjective (e : Surjective A.index) : Surjective f := by
  intro x; obtain ⟨i, w, rfl⟩ := Q.chart_cover x; obtain ⟨u, rfl⟩ := e i; exact C.chart_mem_range (i := u) rfl w

def toEquiv (h : Bijective A.index) : B.atlas.Diffeo T.atlas :=
  IsLocalDiffeomorph.diffeomorphOfBijective C.isLocalDiffeomorph ⟨C.injective h.1, C.surjective h.2⟩

omit C in
lemma id (P : Parametrization B I) : Realizes P P (ComponentMap.id I) id :=
  ⟨fun i x => congrArg (P.chart i) (TorusMatrix.one_act x).symm⟩

lemma trans {D : ComponentMap J K} {S : Parametrization E K} {g : T.X → E.X}
    (W : Realizes Q S D g) :
    Realizes P S (A.trans D) (g ∘ f) :=
  ⟨fun i x => by rw [comp_apply, C.map_chart, W.map_chart, ComponentMap.trans]; simp only [comp_apply, TorusMatrix.mul_act]⟩

end Realizes
variable (P Q A)

def diffeomorph (h : Bijective A.index) : B.atlas.Diffeo T.atlas := (realizes_map P Q A).toEquiv h

lemma realizes_diffeomorph (h : Bijective A.index) : Realizes P Q A (P.diffeomorph Q A h) :=
  realizes_map P Q A

def reparametrize (f : I → TorusMatrix) : Parametrization B I := by
  refine install (fun i x => P.chart i ((f i).act x)) (fun i => SmoothStructure.LocalDiffeo.comp
      (TorusMatrix.isLocalDiffeomorph _) (P.chart_local _)) ?_ ?_
  · intro i j x y e; obtain ⟨rfl, k⟩ := P.chart_eq_iff.1 e; exact Prod.ext rfl ((f _).diffeomorph.injective k)
  intro x; obtain ⟨i, w, rfl⟩ := P.chart_cover x; exact ⟨i, (f i).diffeomorph.symm w, congrArg _ (Diffeomorph.apply_symm_apply (f i).diffeomorph w)⟩

end Parametrization
end

end OAI.Geometry.Manifold.TorusGluing
