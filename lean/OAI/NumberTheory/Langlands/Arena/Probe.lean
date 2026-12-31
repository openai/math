module

public import OAI.NumberTheory.Langlands.Arena.Relations
public import OAI.NumberTheory.Langlands.PTensor.Separates

/-!
# Probes on relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arena

open PTensor

variable (A : Arena) {B : Arena}

/-- Probing the multiplier gives an element of degree two. -/
abbrev probe : (A →L[ℂ] ℂ) →L[ℂ] A.Q →L[ℂ] A.gr.piece 2 := rightSlice

lemma probe_tmul (φ x y) : A.probe φ (x ⊗πₜ[ℂ] y) = φ y • x := rightSlice_tmul ..

lemma probe_same {φ ψ} {i q} (hq : A.gradQ.Homog i q)
    (h : ∀ x, A.gr.Homog i x → φ x = ψ x) : A.probe φ q = A.probe ψ q := by
  refine hq.twist_induction (isClosed_eq (by fun_prop) (by fun_prop)) ?_ ?_
  · intro x y hy; rw [probe_tmul,probe_tmul,h y hy]
  · intro x y hx hy; rw [map_add,map_add,hx,hy]

lemma probe_scale (φ t q) :
    A.probe φ (A.gradQ.scale t q) = A.probe (φ.comp (A.gr.scale t)) q :=
  rightSlice_map φ (.id _ _) (A.gr.scale t) q

lemma probe_proj (φ i q) :
    A.probe φ (A.gradQ.proj i q) = A.probe (φ.comp (A.gr.proj i)) q := by
  rw [CGrade.proj_twist]; exact rightSlice_map φ _ _ _

variable {A}

namespace SHom

lemma probe_mapQ (f : A.Hom B) (φ q) :
    B.probe φ (f.mapQ q) = f.grade 2 (A.probe (φ.comp f.L) q) :=
  rightSlice_map ..

lemma probe_mapQ_semi {σ : ℂ →+* ℂ} [RingHomIsometric σ] (f : SHom σ A B)
    {φ ψ} (h : ∀ x, ψ (f x) = σ (φ x)) (q) :
    B.probe ψ (f.mapQ q) = f.grade 2 (A.probe φ q) := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | tmul => rw [mapQ_tmul,probe_tmul,probe_tmul,map_smulₛₗ,h]
  | add _ _ hx hy => simp [hx,hy]

variable (p : A.Hom B)

lemma slice_test (φ q) :
    rightSlice φ (p.test q) = p (A.probe φ q).val :=
  rightSlice_map φ (p.L.comp (Submodule.subtypeL _)) (.id _ _) q

/-- Kernel criterion for probes. -/
lemma test_zero_iff (h : Separates ℂ B) (q) :
    p.test q = 0 ↔ ∀ φ, p (A.probe φ q).val = 0 :=
  ⟨fun e φ => by rw [← slice_test,e,map_zero],
    fun e => h.right fun φ => by rw [slice_test,e,map_zero]⟩

end SHom

variable (A)

/-- Single-generator inclusion (with unit multiplier). -/
def simpleQ : A.gr.piece 2 →L[ℂ] A.Q := (tmul ℂ).flip 1

lemma simpleQ_homog (x) : A.gradQ.Homog 0 (A.simpleQ x) :=
  A.homog_one.twist _

lemma probe_simpleQ (φ x) : A.probe φ (A.simpleQ x) = φ 1 • x := probe_tmul ..

lemma mu_simpleQ (x) : A.mu (A.simpleQ x) = x.val := by simp [simpleQ]

lemma SHom.mapQ_simpleQ {σ : ℂ →+* ℂ} [RingHomIsometric σ] {A : Arena}
    (f : SHom σ A B) (x) :
    f.mapQ (A.simpleQ x) = B.simpleQ (f.grade 2 x) := by simp [simpleQ]

/-- Connected augmentation. -/
structure Augmentation where
  p : A.Hom scalar
  proj (x) : scalarEquiv (p x) • (1 : A) = A.gr.proj 0 x

namespace Augmentation

variable {A} (a : Augmentation A)

def L : A →L[ℂ] ℂ := scalarEquiv.toContinuousLinearMap.comp a.p.L

lemma const (x) : a.L x • (1:A) = A.gr.proj 0 x := a.proj x

@[simp] lemma one : a.L 1 = 1 := by
  change scalarEquiv (a.p 1) = 1; rw [map_one]; rfl

@[simp] lemma mul (x y) : a.L (x*y) = a.L x * a.L y := a.p.mul' x y

lemma proj_L (x) : a.L (A.gr.proj 0 x) = a.L x := by rw [← const a]; simp

lemma kill {i x} (hx : A.gr.Homog i x) (hi : i ≠ 0) : a.L x = 0 := by
  rw [← proj_L,hx.proj,ite_eq_right (Ne.symm hi),map_zero]

lemma scale (t x) : a.L (A.gr.scale t x) = a.L x := by
  change scalarEquiv (a.p _) = _
  rw [← a.p.scale]
  rfl

lemma natural (b : Augmentation B) {σ : ℂ →+* ℂ} (f : SHom σ A B) (x) :
    b.L (f x) = σ (a.L x) := by
  rw [← proj_L, f.proj, ← const a, map_smulₛₗ, map_one,map_smul,one,smul_eq_mul,mul_one]

lemma probe_simple (x) : A.probe a.L (A.simpleQ x) = x := by simp [probe_simpleQ]

lemma simple_probe (q) : A.simpleQ (A.probe a.L q) = A.gradQ.proj 0 q := by
  induction q using PTensor.induction_on with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ hx hy => simp [hx,hy]
  | tmul x y => simp [simpleQ,CGrade.proj_twist,← a.const]

lemma probe_val (q) : (A.probe a.L q).val = A.gr.proj 2 (A.mu q) := by
  rw [← mu_simpleQ,simple_probe]
  exact Presentation.proj_mu 2 q

end Augmentation
end OAI.NumberTheory.Langlands.Arena
