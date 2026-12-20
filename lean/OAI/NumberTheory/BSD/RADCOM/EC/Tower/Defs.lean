module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.ColorCurve
public import OAI.NumberTheory.BSD.RADCOM.KB

@[expose] public noncomputable section

open scoped TensorProduct

namespace OAI.NumberTheory.BSD.RADCOM

structure Tower where
  E : Curve
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra KB A]
  [nontrivial : Nontrivial A]
  [countable : Countable A]
  /-- Section spaces (zero if width not allowed). -/
  H : HMat ℕ → Submodule KB A
  /-- Subspaces from a given ordinary level, using standard lines at `n^2 • W`. -/
  «level» : ℕ → HMat ℕ → Submodule KB A
  pull : QMat ℕ ℕ → A →ₐ[KB] A
  pts : Set (A →ₐ[KB] KB)
  sx : ℕ → A
  sy : ℕ → A
  sz : ℕ → A

namespace Tower

attribute [instance] Tower.commRing Tower.algebra Tower.nontrivial Tower.countable

variable (T : Tower)

/-- No common zero. -/
def Bpf (s t : T.A) : Prop :=
  ∀ p ∈ T.pts, p s ≠ 0 ∨ p t ≠ 0

/-- Two sections with no common zero; no explicit width condition. -/
structure Pencil (W : HMat ℕ) (s t : T.A) : Prop where
  left : s ∈ T.H W
  right : t ∈ T.H W
  bpf : T.Bpf s t

/-- Multiplication, factored through the tensor product. -/
def tensorMul (W V : HMat ℕ) :
    ((T.H W) ⊗[KB] (T.H V)) →ₗ[KB] T.A :=
  (LinearMap.mul' KB T.A).comp (TensorProduct.map (T.H W).subtype (T.H V).subtype)

@[simp] lemma tensorMul_tmul {W V : HMat ℕ} (s : T.H W) (t : T.H V) :
    T.tensorMul W V (s ⊗ₜ t) = (s : T.A) * (t : T.A) := by
  simp [tensorMul]

abbrev curve (i : ℕ) := (color i).curve T.E

class BasicLaws : Prop where
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  H_zero : T.H 0 = 1
  mul_mem {W V} {s t} : s ∈ T.H W → t ∈ T.H V → s * t ∈ T.H (W+V)
  allowed {W} {s} : s ∈ T.H W → s ≠ 0 → W.Allowed
  pull_mem {P : QMat ℕ ℕ} {W} {s} : P.Allowed → s ∈ T.H W → T.pull P s ∈ T.H (W.pull P)

  pull_pts {P : QMat ℕ ℕ} {p} : P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} (hQ : Q.Allowed) (hP : P.Allowed) (s) :
    T.pull Q (T.pull P s) = T.pull (P * Q) s
  pull_diagId {W : HMat ℕ} {I} {s} : W.On I → s ∈ T.H W → T.pull (.diagId I) s = s

  sx_mem (i) : T.sx i ∈ T.H ((2:ℕ) • HMat.diagId {i})
  sy_mem (i) : T.sy i ∈ T.H ((3:ℕ) • HMat.diagId {i})
  sz_mem (i) : T.sz i ∈ T.H (.diagId {i})
  sx_bpf (i) : T.Bpf (T.sx i) (T.sz i)
  sy_bpf (i) : T.Bpf (T.sy i) (T.sz i)
  s_equation (i) : T.sy i ^ 2 =
    T.sx i ^ 3 + (T.curve i).a * T.sx i * T.sz i ^ 4 + (T.curve i).b * T.sz i ^ 6
  pull_coords {P : QMat ℕ ℕ} {i j} :
    P.Allowed → QMat.unitRow i * P = QMat.unitRow j →
    T.pull P (T.sx i) = T.sx j ∧ T.pull P (T.sy i) = T.sy j ∧ T.pull P (T.sz i) = T.sz j

  /-- Künneth surjectivity. -/
  tensorMul_range {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → (T.tensorMul W V).range = T.H (W+V)
  tensorMul_injective {W V : HMat ℕ} {I J} :
    W.Width I → V.Width J → Disjoint I J → Function.Injective (T.tensorMul W V)

export BasicLaws (pts_ext H_zero mul_mem allowed pull_mem pull_pts pull_pull pull_diagId
  sx_mem sy_mem sz_mem sx_bpf sy_bpf s_equation pull_coords tensorMul_range tensorMul_injective)

class Laws : Prop extends T.BasicLaws where
  nonneg {W} {s} : s ∈ T.H W → s ≠ 0 → 0 ≤ W
  pull_congr {P Q : QMat ℕ ℕ} {W} {s} :
    P.Allowed → Q.Allowed → s ∈ T.H W → W.mat * P = W.mat * Q → T.pull P s = T.pull Q s
  exists_pencil {W : HMat ℕ} : W.Step → ∃ s t, T.Pencil W s t
  /-- Exactness at the middle of the pencil Koszul complex. -/
  pencil_kernel {W V} {s t a b} : T.Pencil W s t → a ∈ T.H V → b ∈ T.H V →
    s*b = t*a → ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u
  /-- Exactness at the right under strict positivity in the pencil direction. -/
  pencil_lift {W V} {s t a} : T.Pencil W s t → W.Step → a ∈ T.H V →
    (∃ r : ℝ, 2 < r ∧ r • W ≤ V) →
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v

export Laws (nonneg pull_congr exists_pencil pencil_kernel pencil_lift)

end Tower
end OAI.NumberTheory.BSD.RADCOM
