module

public import Mathlib
import all OAI.MathematicalPhysics.NewtonianGravity.RegDefs
import all OAI.MathematicalPhysics.NewtonianGravity.AngularDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

open OAI.MathematicalPhysics.NewtonianGravity (Mode)

open OAI.MathematicalPhysics.NewtonianGravity.Triple (Split)

namespace OAI.MathematicalPhysics.ThreeBody

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)

open scoped RealInnerProductSpace

abbrev bivDim (d : ℕ) := d * (d - 1) / 2

abbrev Biv (d : ℕ) := V (bivDim d)

variable {d : ℕ}

def pairEnum (d : ℕ) : Fin (bivDim d) ≃ (Σ j : Fin d, Fin j.val) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range id d).trans (Finset.sum_range_id d))).symm

def bivPair : Fin (bivDim d) → (Fin d × Fin d) := match d with
  | 2 => fun _ => (0, 1)
  | 3 => ![(⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
           (⟨0, by decide⟩, ⟨1, by decide⟩)]
  | d => fun k =>
    let p := pairEnum d k
    (Fin.castLE p.1.isLt.le p.2, p.1)

def wedge : V d →L[ℝ] V d →L[ℝ] Biv d :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ (fun x y => WithLp.toLp 2 fun k =>
    x (bivPair k).1 * y (bivPair k).2 - x (bivPair k).2 * y (bivPair k).1)
    (by intros; ext; simp [add_mul, add_sub_add_comm])
    (by intros; ext; simp [mul_assoc, mul_sub])
    (by intros; ext; simp [mul_add, add_sub_add_comm])
    (by intros; ext; simp [mul_sub, mul_left_comm])

def spin : Biv d →L[ℝ] V d →L[ℝ] V d :=
  LinearMap.toContinuousLinearMap <|
  LinearMap.toContinuousLinearMap.toLinearMap.comp <|
  LinearMap.mk₂ ℝ (fun Ω x => WithLp.toLp 2 fun i =>
    ⟪Ω, wedge x (EuclideanSpace.single i 1)⟫)
    (by intros; ext; simp [inner_add_left])
    (by intros; ext; simp [real_inner_smul_left])
    (by intros; ext; simp [inner_add_right])
    (by intros; ext; simp [real_inner_smul_right])

structure IsRot (R : V d →L[ℝ] V d) : Prop where
  norm_map : ∀ x, ‖R x‖ = ‖x‖
  det : R.det = 1

def axis (d i : ℕ) : V d :=
  if h : i < d then EuclideanSpace.single (⟨i, h⟩ : Fin d) 1 else 0

def north (d : ℕ) : Biv d := wedge (axis d 0) (axis d 1)

def turn (a : Biv d) (θ : ℝ) : V d →L[ℝ] V d :=
  1 + Real.sin θ • spin a + (1 - Real.cos θ) • (spin a * spin a)

def azimuth (d : ℕ) := turn (north d)

end OAI.MathematicalPhysics.ThreeBody

section

open ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace OAI.MathematicalPhysics.ThreeBody.Symp

variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Bil (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E →L[ℝ] ℝ

def Preserves (Ω : Bil E) (σ : Bil F) (A : E →L[ℝ] F) : Prop :=
  ∀ x y, σ (A x) (A y) = Ω x y

def pull (σ : Bil F) (A : E →L[ℝ] F) : Bil E := σ.bilinearComp A A

def prodForm (Ω : Bil E) (σ : Bil F) : Bil (E × F) :=
  pull Ω (fst ℝ E F) + pull σ (snd ℝ E F)

def antisymmetrize2 (B : Bil E) : Bil E := B - B.flip

def ofPairing (B : E →L[ℝ] F →L[ℝ] ℝ) : Bil (E × F) :=
  antisymmetrize2 (B.bilinearComp (fst ℝ E F) (snd ℝ E F))

section

variable (Q : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

def canon : Bil (Q × Q) := ofPairing (innerSL ℝ)

end

end OAI.MathematicalPhysics.ThreeBody.Symp

end

namespace OAI.MathematicalPhysics.ThreeBody

open Set Filter Symp
open scoped RealInnerProductSpace Topology

/-! ## Regularized motion through isolated binary contacts -/

def Kepler.invert {d : ℕ} (x : V d × V d) : V d × V d :=
  (‖x.2‖ ^ 2 • x.1 - (2 * ⟪x.1, x.2⟫) • x.2, (‖x.2‖ ^ 2)⁻¹ • x.2)

structure RegSys (ι : Type) (d : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  proj : ι → (Z →L[ℝ] V d × V d)
  inj : ι → (V d × V d →L[ℝ] Z)
  k : ι → ℝ
  dom : Set Z
  h0 : Z → ℝ
  pois : (Z →L[ℝ] ℝ) →L[ℝ] Z

/-- Homogeneous coordinates in the ordinary chart and one chart per binary. -/
abbrev RegPoint (ι Z : Type) := Option ι → ℝ × Z

variable {ι Z : Type} {d : ℕ}

namespace RegPoint

def wt (c : Option ι) (x : RegPoint ι Z) : ℝ := (x c).1

def Has (c : Option ι) (x : RegPoint ι Z) : Prop := 0 < wt c x

def Ordinary (x : RegPoint ι Z) : Prop := x.Has none

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def read (c : Option ι) (x : RegPoint ι Z) : Z :=
  (wt c x)⁻¹ • (x c).2

variable [Fintype ι]

end RegPoint

namespace RegSys

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable (R : RegSys ι d Z)

def q (i : ι) (z : Z) : V d := (R.proj i z).1
def p (i : ι) (z : Z) : V d := (R.proj i z).2

def ordinary : Set Z := {z | z ∈ R.dom ∧ ∀ i, R.q i z ≠ 0}

def rest (i : ι) (z : Z) : Z := z - R.inj i (R.proj i z)

def put (i : ι) (z : Z) (x : V d × V d) : Z := R.rest i z + R.inj i x

def invert (i : ι) (z : Z) : Z := R.put i z (Kepler.invert (R.proj i z))

def base (i : ι) (z : Z) : Z :=
  R.put i z ((Kepler.invert (R.proj i z)).1, 0)

def chartDom : Option ι → Set Z
  | none => R.ordinary
  | some i => {z | R.q i z ≠ 0 ∧ R.base i z ∈ R.dom ∧
      ∀ j, j ≠ i → R.q j (R.base i z) ≠ 0}

def clock : Option ι → Z → ℝ
  | none, _ => 1
  | some i, z => ‖R.p i z‖ ^ 2 * ‖R.q i z‖

variable [Fintype ι]

def H (z : Z) : ℝ := R.h0 z - ∑ i, R.k i / ‖R.q i z‖

open Classical in
def Hrest (i : ι) (z : Z) : ℝ :=
  R.h0 z - ∑ j ∈ Finset.univ.erase i, R.k j / ‖R.q j z‖

def vec (z : Z) : Z := R.pois (fderiv ℝ R.H z)

def K : Option ι → ℝ → Z → ℝ
  | none, h, z => R.H z - h
  | some i, h, z => ‖R.q i z‖ / 2 - R.k i +
      R.clock (some i) z * (R.Hrest i (R.base i z) - h)

open Classical in
def prodRest (i : ι) (z : Z) : ℝ := ∏ j ∈ Finset.univ.erase i, ‖R.q j z‖

def ofOrd (z : Z) : RegPoint ι Z
  | none =>
    let w := ∏ i, ‖R.q i z‖
    (w, w • z)
  | some i =>
    let w := ‖R.q i z‖ * ‖R.p i z‖ ^ 2 * R.prodRest i z ^ 5
    (w, w • R.invert i z)

open Classical in
def ofInv (i : ι) (z : Z) : RegPoint ι Z :=
  if R.p i z = 0 then
    let w := ‖R.q i z‖ * R.prodRest i (R.base i z) ^ 5
    fun c => if c = some i then (w, w • z) else 0
  else R.ofOrd (R.invert i z)

def write : Option ι → Z → RegPoint ι Z
  | none => R.ofOrd
  | some i => R.ofInv i

def Good (h : ℝ) (x : RegPoint ι Z) : Prop :=
  ∃ c, ∃ z ∈ R.chartDom c, R.K c h z = 0 ∧ R.write c z = x

/-- Hamilton’s equations hold at ordinary times. At contacts the trajectory
is continuous in regularized coordinates and stays on the same energy level. -/
structure Arc (h : ℝ) (f : ℝ → RegPoint ι Z) (s : Set ℝ) : Prop where
  good ⦃t⦄ : t ∈ s → R.Good h (f t)
  continuous : ContinuousOn f s
  isolated ⦃t⦄ : t ∈ s → ∀ᶠ u in 𝓝[s] t, u ≠ t → (f u).Ordinary
  deriv ⦃t⦄ : t ∈ s → (f t).Ordinary →
    HasDerivWithinAt (fun u => (f u).read none) (R.vec ((f t).read none)) s t

def Pass (h : ℝ) (x y : RegPoint ι Z) (t : ℝ) : Prop :=
  ∃ f, R.Arc h f (uIcc 0 t) ∧ f 0 = x ∧ f t = y

def PassOrd (x y : Z) (t : ℝ) : Prop :=
  x ∈ R.ordinary ∧ y ∈ R.ordinary ∧ R.Pass (R.H x) (R.ofOrd x) (R.ofOrd y) t

end RegSys

/-! ## Newtonian Hamiltonian in mass-weighted Jacobi coordinates -/

abbrev Config (ι : Type) (d : ℕ) := ι → V d

abbrev Mass (ι : Type) := ι → ℝ

namespace Mass

variable {ι : Type} (m : Mass ι) {d : ℕ}

def Pos : Prop := ∀ i, 0 < m i

def weight (s : Finset ι) : ℝ := ∑ i ∈ s, m i

def center (s : Finset ι) : Config ι d →L[ℝ] V d :=
  (m.weight s)⁻¹ • ∑ i ∈ s, m i • ContinuousLinearMap.proj i

end Mass

open ContinuousLinearMap

variable {ι : Type} {d : ℕ} (a : Mode ι)

def red (m : Mass ι) : ℝ :=
  m.weight a.left * m.weight a.right / (m.weight a.left + m.weight a.right)

def disp (m : Mass ι) : Config ι d →L[ℝ] V d :=
  m.center a.right - m.center a.left

def read (m : Mass ι) : Config ι d →L[ℝ] V d :=
  Real.sqrt (red a m) • disp a m

def coeff (m : Mass ι) (i : ι) : ℝ := by
  classical
  exact Real.sqrt (red a m) *
    ((if i ∈ a.right then (m.weight a.right)⁻¹ else 0) -
      (if i ∈ a.left then (m.weight a.left)⁻¹ else 0))

def write (m : Mass ι) : V d →L[ℝ] Config ι d :=
  pi fun i => coeff a m i • ContinuousLinearMap.id ℝ _

namespace Triple

abbrev M := Mass (Fin 3)

abbrev Q (d : ℕ) := V d × V d

abbrev Pt (d : ℕ) := Q d × Q d

open ContinuousLinearMap

def pairing (d : ℕ) : Symp.Bil (Q d) :=
  Symp.prodForm (innerSL ℝ) (innerSL ℝ)

def form (d : ℕ) : Symp.Bil (Pt d) :=
  Symp.ofPairing (pairing d)

variable {d d' : ℕ}

def K (v : Q d) : ℝ := (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) / 2

def J (z : Pt d) : Biv d :=
  wedge z.1.1 z.2.1 + wedge z.1.2 z.2.2

def mapQ (f : V d →L[ℝ] V d') : Q d →L[ℝ] Q d' :=
  prodMap f f

def mapPt (f : V d →L[ℝ] V d') : Pt d →L[ℝ] Pt d' :=
  prodMap (mapQ f) (mapQ f)

def binary (d : ℕ) : Pt d →L[ℝ] (V d × V d) :=
  prodMap (snd ℝ _ _) (snd ℝ _ _)

namespace Split

variable (s : Split)

def k (m : M) : ℝ := m s.a * m s.b * Real.sqrt (red s.yMode m)

def readQ (m : M) : Config (Fin 3) d →L[ℝ] Q d :=
  ContinuousLinearMap.prod (read s.xMode m) (read s.yMode m)

def writeQ (m : M) : Q d →L[ℝ] Config (Fin 3) d :=
  (write s.xMode m).comp (fst ℝ _ _) + (write s.yMode m).comp (snd ℝ _ _)

def changeQ (t : Split) (m : M) : Q d →L[ℝ] Q d :=
  (readQ t m).comp (writeQ s m)

def change (t : Split) (m : M) : Pt d →L[ℝ] Pt d :=
  prodMap (changeQ s t m) (changeQ s t m)

def domQ (m : M) : Set (Q d) :=
  {q | ∀ t, (changeQ s t m q).2 ≠ 0}

def dom (m : M) : Set (Pt d) :=
  {z | z.1 ∈ domQ s m}

def U (m : M) (q : Q d) : ℝ :=
  ∑ t : Split, k t m / ‖(changeQ s t m q).2‖

def H (m : M) (z : Pt d) : ℝ := K z.2 - U s m z.1

def reg (m : M) (d : ℕ) : RegSys Split d (Pt d) where
  proj t := (binary d).comp (change s t m)
  inj t := (change t s m).comp (prodMap (inr ℝ _ _) (inr ℝ _ _))
  k t := k t m
  dom := Set.univ
  h0 z := K z.2
  pois := (form d).inverse

def Pass (m : M) (r : ℝ) (z z' : Pt d) : Prop :=
  (reg s m d).PassOrd z z' r

end Split

end Triple

end OAI.MathematicalPhysics.ThreeBody

section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.ThreeBody

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Approximation of symplectic embeddings -/

structure CBound (k : ℕ) (f : E → F) (x : E) (M : ℝ) : Prop where
  contDiffAt : ContDiffAt ℝ k f x
  bound : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ M

end OAI.MathematicalPhysics.ThreeBody

end

section

open scoped Topology ContDiff

namespace OAI.MathematicalPhysics.ThreeBody.Symp

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure PatchEmb (Ω : Bil E) (K : Set E) (f : E → E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  smooth : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x
  injOn : K.InjOn f
  preserves : ∀ᶠ x in 𝓝ˢ K, Preserves Ω Ω (fderiv ℝ f x)

structure Patches (Ω : Bil E) (K : ι → Set E) (f : ι → E → E) : Prop where
  patch (i) : PatchEmb Ω (K i) (f i)
  disjoint : Pairwise fun i j => Disjoint (f i '' K i) (f j '' K j)

end OAI.MathematicalPhysics.ThreeBody.Symp

end

namespace OAI.MathematicalPhysics.ThreeBody.Two

open Symp
open scoped ContDiff

abbrev Rn (d : ℕ) := Fin d → ℝ
abbrev PC (d : ℕ) := Rn d × Rn d

def pcIso (d : ℕ) :
    PC d ≃L[ℝ] EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv _ _).symm.prodCongr (EuclideanSpace.equiv _ _).symm

def std (d : ℕ) : Bil (PC d) :=
  pull (canon _) (pcIso d).toContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] in
def Small (k : ℕ) (K : Set E) (ε : ℝ) (f : E → F) : Prop :=
  ∃ δ < ε, ∀ᶠ x in 𝓝ˢ K, CBound k f x δ

open Triple

namespace SA

variable {d : ℕ}

structure Regular (m : M) (h : ℝ) (j : Biv d) (x : Pt d) : Prop where
  dom : x ∈ Triple.Split.dom .A m
  energy : Triple.Split.H .A m x = h
  mom : J x = j
  rank : Function.Surjective (fderiv ℝ (fun z => (Triple.Split.H .A m z, J z)) x)

structure Transversal (m : M) (h j : ℝ) (cut : Set (PC d)) (Ψ : PC d → Pt d) : Prop where
  regular : ∀ z ∈ cut, Regular m h (j • north d) (Ψ z)
  analytic : ∀ z ∈ cut, ContDiffAt ℝ ω Ψ z
  pull : ∃ c : ℝ, 0 < c ∧
    ∀ z ∈ cut, Preserves (c • std d) (form d) (fderiv ℝ Ψ z)
  freeInj : ∀ x ∈ cut, ∀ y ∈ cut, ∀ g : V d →L[ℝ] V d,
    IsRot g → mapPt g (Ψ x) = Ψ y → x = y ∧ g = 1

/-- Forward passage in physical time, up to rotation around the momentum axis. -/
def Travels (m : M) (src : Set (PC d)) (Ψ : PC d → Pt d) (R : PC d → PC d) : Prop :=
  ∃ δ : PC d → ℝ × ℝ, ∀ z ∈ src,
    ContDiffAt ℝ ω δ z ∧ 0 < (δ z).1 ∧
    Triple.Split.Pass .A m (δ z).1 (Ψ z) (mapPt (azimuth d (δ z).2) (Ψ (R z)))

structure ReturnBranch (m : M) (h j : ℝ) (cut src : Set (PC d)) (Ψ : PC d → Pt d)
    (R : PC d → PC d) : Prop where
  cut_open : IsOpen cut
  cut_conn : IsConnected cut
  cut_precompact : IsCompact (closure cut)
  trans : Transversal m h j (closure cut) Ψ
  src_open : IsOpen src
  src_conn : IsConnected src
  sub : src ⊆ cut
  maps : MapsTo R src cut
  injOn : InjOn R src
  analytic : ∀ z ∈ src, ContDiffAt ℝ ω R z
  symplectic : ∀ z ∈ src, Preserves (std d) (std d) (fderiv ℝ R z)
  travels : Travels m src Ψ R

def Approximates {ι : Type} (B : ι → Set (PC d)) (g : ι → PC d → PC d) (k : ℕ) (ε : ℝ)
    (src : Set (PC d)) (R : PC d → PC d) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ a,
    (∀ z ∈ B a, ∀ i < n, R^[i] z ∈ src) ∧ Small k (B a) ε (R^[n] - g a)

end SA

open SA

private theorem liftPass {ι Z : Type} {d : ℕ} [Fintype ι]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : RegSys ι d Z)
    {x y : Z} {t : ℝ}
    (h : (OAI.MathematicalPhysics.NewtonianGravity.RegSys.mk
      R.proj R.inj R.k R.dom R.h0 R.pois).PassOrd x y t) :
    R.PassOrd x y t := by
  obtain ⟨a, b, f, arc, hx, hy⟩ := h
  refine ⟨a, b, f, ⟨?_, arc.continuous, arc.isolated, arc.deriv⟩, hx, hy⟩
  intro u hu
  obtain ⟨c, z, hd, he, hw⟩ := arc.good hu
  refine ⟨c, z, ?_⟩
  cases c <;> exact ⟨hd, he, hw⟩

set_option maxHeartbeats 800000 in
/-- A single iterate of a forward return branch realizes the entire finite
prescription to C^k accuracy at negative energy and arbitrarily small positive
angular momentum. The branch need not give the first return. The trajectories
may pass through isolated regularized binary collisions. -/
theorem symplecticApproximation :
  ∀ {d : ℕ}, d = 2 ∨ d = 3 →
    ∀ {m : M} {h : ℝ}, m.Pos → Monotone m → h < 0 →
      ∀ {ι : Type} [Finite ι] (B : ι → Set (PC d)) (g : ι → PC d → PC d),
        (Pairwise fun a b => Disjoint (B a) (B b)) → Patches (std d) B g →
        ∀ (k : ℕ) (ε δ : ℝ), 0 < ε → 0 < δ →
          ∀ K : Set (PC d), IsCompact K →
            ∃ j ∈ Ioo 0 δ, ∃ cut src Ψ R,
              ReturnBranch m h j cut src Ψ R ∧ K ⊆ cut ∧ Approximates B g k ε src R := by
  intro d hd m h hm hmono hh ι _ B g hB hg k ε δ hε hδ K hK
  have patches : OAI.MathematicalPhysics.NewtonianGravity.Symp.Patches
      (OAI.MathematicalPhysics.NewtonianGravity.Two.std d) B g := by
    refine ⟨fun i => ?_, hg.disjoint⟩
    have a := hg.patch i
    exact ⟨a.compact, a.convex, a.smooth, a.injOn, a.preserves⟩
  obtain ⟨j, hj, cut, src, Ψ, R, b, hcut, n, hn, ha⟩ :=
    OAI.MathematicalPhysics.NewtonianGravity.Two.symplecticApproximation hd
      (m := m) (h := h) hm hmono hh B g hB patches k ε δ hε hδ K hK
  refine ⟨j, hj, cut, src, Ψ, R, ?_, hcut, n, hn, fun i => ⟨(ha i).1, ?_⟩⟩
  · refine ⟨b.cut_open, b.cut_conn, b.cut_precompact, ?_, b.src_open, b.src_conn,
      b.sub, b.maps, b.injOn, b.analytic, b.symplectic, ?_⟩
    · refine ⟨fun z hz => ?_, b.trans.analytic, b.trans.pull, ?_⟩
      · have r := b.trans.regular z hz
        exact ⟨r.dom, r.energy, r.mom, r.rank⟩
      · exact fun x hx y hy g hg => b.trans.freeInj x hx y hy g ⟨hg.norm_map, hg.det⟩
    · obtain ⟨δ, hδ⟩ := b.travels
      refine ⟨δ, fun z hz => ?_⟩
      obtain ⟨a, p, hp⟩ := hδ z hz
      exact ⟨a, p, liftPass (Triple.Split.reg .A m d) hp⟩
  · obtain ⟨r, hr, hb⟩ := (ha i).2
    exact ⟨r, hr, hb.mono fun _ hx => ⟨hx.contDiffAt, hx.bound⟩⟩

end OAI.MathematicalPhysics.ThreeBody.Two
