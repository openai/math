module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RotatingShear.Decode.Sample
import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MaterialKernel.Aperture
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.RotatingShear.Decode

open Analysis.AsymptoticField MaterialKernel Set
open Real (exp)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

variable {a : Aperture} {x : AsymptoticVector3}

public theorem zero_core (a : Aperture) : 0 ∈ a.core := by
  simp [Aperture.core, Real.exp_pos, Real.exp_nonneg]

public theorem core_unit (hx : x ∈ a.core) : ‖x‖ ≤ 1 := by
  trop [hx.1, lin% a.w_pos]

public theorem core_mvt {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
      [ModelVectorSpace Y Y₀] {f : AsymptoticVector3 → Y} {A : ℝ}
    (hx : x ∈ a.core) (hf : RegularOn f a.core) (h : ∀ y ∈ a.core, ‖dirDerivWithin univ x f y‖ ≤ A) :
    ‖f x - f 0‖ ≤ A := by
  have hseg (t : 𝓡) (ht : t ∈ Icc (0 : 𝓡) 1) : (0 : AsymptoticVector3) + t • x ∈ a.core := by
    have ht' : ‖t‖ ≤ 1 := (norm_mono ht.1 ht.2).trans_eq (norm_one)
    rw [zero_add]
    exact ⟨by trop [ht', hx.1], by rw [Pi.smul_apply]; trop [ht', hx.2]⟩
  suffices ‖f (0 + x) - f 0‖ ≤ A by simpa only [zero_add] using this
  apply hf.ni.segment_le hf.diff hseg
  intro t ht
  have hy := hseg t ht
  change ‖cds a.core [x] f _‖ ≤ _
  rw [cds_of_mem_nhds (a.isOpen_core.mem_nhds hy)]
  exact h _ hy

namespace Rigidity

@[expose] public section

abbrev Potential := Pixel → AsymptoticVector3 → 𝓡
abbrev Table := Matrix (Pixel × Fin 3) (Fin 6) 𝓡

def grad (f : Potential) (x : AsymptoticVector3) : Forms :=
  fun s ↦ dirDerivWithin univ (asymptoticUnitVec s.2) (f s.1) x

def Smooth (a : Aperture) (f : Potential) : Prop :=
  ∀ i, RegularOn (f i) a.core ∧
    ∀ x ∈ a.core, JetBound (microDirs a) (f i) x (exp (10 * a.d))

def table (f : Fin 6 → Potential) (x : AsymptoticVector3) : Table :=
  Matrix.of fun s j ↦ grad (f j) x s

structure Data (a : Aperture) where
  basis : Fin 6 → Potential
  rhs : Potential
  smooth_basis : ∀ j, Smooth a (basis j)
  smooth_rhs : Smooth a rhs
  rank : ∀ x ∈ a.core, WedgeRank a ((table basis x) *ᵥ ·)

end

namespace Data
variable (D : Data a)

@[expose] public def A := table D.basis

@[expose] public def b := grad D.rhs

def G (x : AsymptoticVector3) := (D.A x)ᵀ * D.A x

def star (x : AsymptoticVector3) : Generator :=
  (D.G x)⁻¹ *ᵥ ((D.A x)ᵀ *ᵥ D.b x)

def error (x : AsymptoticVector3) : Forms :=
  D.b x - D.A x *ᵥ D.star x

/-! ### Least squares, pointwise -/

section

variable (hx : x ∈ a.core)
include hx

lemma lower (g : Generator) : ‖g‖ ≤ exp a.d * ‖D.A x *ᵥ g‖ := by
  let y := D.A x *ᵥ g
  refine (norm_le_pi_norm (fun _ ↦ g) 0).trans (D.rank _ hx _ ‖y‖ (norm_nonneg _) ?_)
  intro i j s
  change ‖y (s, j) - y (s, i)‖ ≤ ‖y‖
  trop [norm_le_pi_norm y (s, j), norm_le_pi_norm y (s, i)]

lemma lower_gram (g : Generator) : ‖g‖ ≤ exp a.d ^ 2 * ‖D.G x *ᵥ g‖ := by
  have e : ‖D.A x *ᵥ g‖ * ‖D.A x *ᵥ g‖ ≤ ‖g‖ * ‖D.G x *ᵥ g‖ := by
    rw [← norm_dot_self]
    refine le_trans ?_ (norm_dotProduct_ultra _ _)
    rw [G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec g, Matrix.vecMul_transpose]
  trop [D.lower hx g, e]

lemma unit : IsUnit (D.G x).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro g h e
  have k := D.lower_gram hx (g - h)
  rw [Matrix.mulVec_sub, e, sub_self, norm_zero, mul_zero, norm_le_zero_iff] at k
  exact sub_eq_zero.mp k

lemma norm_inv : ‖(D.G x)⁻¹‖ ≤ exp a.d ^ 2 := by
  refine (Matrix.norm_le_iff (sq_nonneg _)).mpr (fun i j ↦ ?_)
  have k := D.lower_gram hx ((D.G x)⁻¹ *ᵥ Pi.single j 1)
  rw [mulVec_inv _ (D.unit hx), Pi.norm_single, norm_one, mul_one, Matrix.mulVec_single_one] at k
  exact (norm_le_pi_norm ((D.G x)⁻¹.col j) i).trans k

lemma normal (g : Generator) : D.A x *ᵥ g ⬝ᵥ D.error x = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, error, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, ← G, star, mulVec_inv _ (D.unit hx), sub_self, dotProduct_zero]

lemma best (g : Generator) : ‖D.error x‖ ≤ ‖D.b x - D.A x *ᵥ g‖ := by
  have e : ‖D.error x‖ * ‖D.error x‖ ≤ ‖D.b x - D.A x *ᵥ g‖ * ‖D.error x‖ := by
    rw [← norm_dot_self]
    refine le_trans ?_ (norm_dotProduct_ultra _ _)
    nth_rw 1 [error]
    rw [sub_dotProduct, sub_dotProduct, D.normal hx, D.normal hx]
  trop [e]

lemma fit (g : Generator) :
    ‖g - D.star x‖ ≤ exp a.d * ‖D.b x - D.A x *ᵥ g‖ := by
  refine (D.lower hx _).trans ?_
  have : D.A x *ᵥ (g - D.star x) = D.error x - (D.b x - D.A x *ᵥ g) := by
    rw [error, Matrix.mulVec_sub]
    abel
  rw [this]
  trop [D.best hx g]

end

/-! ### Jets -/

def tiny (a : Aperture) : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ exp (-10 ^ 5 * a.q)}

lemma shrink : tiny a ⊆ microDirs a :=
  fun _ h ↦ le_trans h (show exp (-10 ^ 5 * a.q) ≤ exp (-1000 * a.q) by trop [lin% a.q_pos])

theorem grad_reg {f : Potential} (hf : Smooth a f) :
    RegularOn (grad f) a.core :=
  .pi fun i ↦ (hf i.1).1.cds_univ a.isOpen_core [asymptoticUnitVec i.2]

theorem grad_jet {f : Potential} (hf : Smooth a f) (hx : x ∈ a.core) :
    JetBound (microDirs a) (grad f) x (exp (2000 * a.q)) := by
  apply JetBound.pi (Real.exp_nonneg _)
  rintro ⟨s, k⟩
  refine (((hf s).2 x hx).dirDerivWithin_of_cost (asymptoticUnitVec k)
    (Real.exp_pos (1000 * a.q)) ?_).mono
    (by trop [a.budget])
  intro c hc
  change ‖_‖ ≤ _
  trop [hc, norm_asymptoticUnitVec k]

lemma A_reg : RegularOn D.A a.core :=
  .of_entry fun i j ↦ (grad_reg (D.smooth_basis j)).apply i

lemma b_reg : RegularOn D.b a.core := grad_reg D.smooth_rhs

lemma star_reg : RegularOn D.star a.core :=
  ((D.A_reg.transpose.matMul D.A_reg).matInv
    (fun _ hx ↦ (D.unit hx).ne_zero)).mulVec (D.A_reg.transpose.mulVec D.b_reg)

lemma error_reg : RegularOn D.error a.core :=
  D.b_reg.sub (D.A_reg.mulVec D.star_reg)

section

variable (hx : x ∈ a.core)
include hx

lemma A_jet : JetBound (microDirs a) D.A x (exp (2000 * a.q)) :=
  .of_entry (Real.exp_nonneg _) (fun i j ↦ (grad_jet (D.smooth_basis j) hx).apply i)

/-- Normalize at the point before inverting, working at tiny scale to
keep the higher derivatives under control. -/
lemma inv_jet : JetBound (tiny a) (fun y ↦ (D.G y)⁻¹) x (exp a.d ^ 2) := by
  let R := (D.G x)⁻¹
  let f y := R * D.G y
  have n : ‖R‖ ≤ exp a.d ^ 2 := D.norm_inv hx
  have e : f x = 1 := Matrix.nonsing_inv_mul _ (D.unit hx)
  have c : JetBound (tiny a) f x 1 := by
    let r := cpowN (10 ^ 4 * a.q)
    have sub : ∀ v ∈ tiny a, r • v ∈ microDirs a := by
      intro v hv
      change ‖cpowN _ • v‖ ≤ _
      trop [show ‖v‖ ≤ exp (-10 ^ 5 * a.q) from hv, lin% a.q_pos]
    have j := (JetBound.const R).matMul ((D.A_jet hx).transpose.matMul (D.A_jet hx))
    have k := j.toOffset.shrink (cpowN_pos _).ne' shrink sub
    exact (k.mono (by trop [n, a.budget])).cjet (show ‖f x‖ ≤ 1 by rw [e, norm_one])
  have z := c.matInv (by rw [e, Matrix.det_one]; exact one_ne_zero)
    (by rw [e, Matrix.det_one, norm_one, one_pow])
  simp only [one_pow, inv_one, mul_one] at z
  have e' (y) : (D.G y)⁻¹ = (f y)⁻¹ * R := by
    simp only [f, R, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (D.unit hx), mul_assoc,
      Matrix.mul_nonsing_inv _ (D.unit hx), mul_one]
  rw [funext e']
  exact (z.matMul (.const R)).mono ((one_mul _).le.trans n)

lemma error_jet : JetBound (tiny a) D.error x (exp (10 ^ 4 * a.q)) :=
  let m := (D.A_jet hx).mono_set shrink
  let t := (grad_jet D.smooth_rhs hx).mono_set shrink
  (t.sub (m.mulVec ((D.inv_jet hx).mulVec (m.transpose.mulVec t)))).mono
    (by trop [a.budget])

end

lemma thick : JetThick a.core (tiny a) := by
  intro x hx v hv t ht
  change ‖v‖ ≤ _ at hv
  constructor
  · trop [hv, ht, hx.1, a.budget]
  · rw [Pi.add_apply, Pi.smul_apply]
    trop [hv, ht, hx.2, norm_le_pi_norm v 1, lin% a.q_pos]

/-! ### Alternation -/

lemma alternate (hx : x ∈ a.core) (s : Pixel) (i j : Fin 3) :
    (D.A x *ᵥ dirDerivWithin univ (asymptoticUnitVec i) D.star x) (s, j) -
    (D.A x *ᵥ dirDerivWithin univ (asymptoticUnitVec j) D.star x) (s, i) =
      dirDerivWithin univ (asymptoticUnitVec j) D.error x (s, i) -
        dirDerivWithin univ (asymptoticUnitVec i) D.error x (s, j) := by
  have nx := a.isOpen_core.mem_nhds hx
  have hb := D.b_reg.regAt nx
  have hm := D.A_reg.regAt nx
  have h (v) : dirDerivWithin univ v D.error x = dirDerivWithin univ v D.b x -
      (dirDerivWithin univ v D.A x *ᵥ D.star x + D.A x *ᵥ dirDerivWithin univ v D.star x) :=
    ((hb.cdat v).sub ((hm.cdat v).mulVec ((D.star_reg.regAt nx).cdat v))).eqn
  have swap : dirDerivWithin univ (asymptoticUnitVec i) D.b x (s, j) =
    dirDerivWithin univ (asymptoticUnitVec j) D.b x (s, i) := by
    rw [← hb.cdr.dirDerivWithin_apply, ← hb.cdr.dirDerivWithin_apply]
    exact ((D.smooth_rhs s).1.regAt nx).dirDerivWithin_comm ..
  have rows : dirDerivWithin univ (asymptoticUnitVec i) D.A x (s, j) =
    dirDerivWithin univ (asymptoticUnitVec j) D.A x (s, i) := by
    funext k
    rw [← hm.cdr.dirDerivWithin_entry, ← hm.cdr.dirDerivWithin_entry]
    exact ((D.smooth_basis k s).1.regAt nx).dirDerivWithin_comm ..
  simp only [h, Pi.sub_apply, Pi.add_apply, swap, Matrix.mulVec, rows]
  abel

variable {m : ℝ} (hm : 0 ≤ m) (he : ∀ x ∈ a.core, ∃ g, ‖D.b x - D.A x *ᵥ g‖ ≤ m)
include he

lemma d_error (hx : x ∈ a.core) (i) :
    ‖dirDerivWithin univ (asymptoticUnitVec i) D.error x‖ ≤ m * exp (10 ^ 5 * a.q) := by
  have h (y) (hy : y ∈ a.core) : ‖D.error y‖ ≤ m :=
    let ⟨g, hg⟩ := he y hy
    (D.best hy g).trans hg
  have j := D.error_reg.interp a.isOpen_core subset_rfl thick.step
    (fun _ hy ↦ D.error_jet hy) h x hx
  refine (j.dirDerivWithin_of_cost (asymptoticUnitVec i) (Real.exp_pos (10 ^ 5 * a.q)) ?_).norm
  intro r hr
  change ‖_‖ ≤ _
  trop [hr, norm_asymptoticUnitVec i]

include hm

lemma d_star (hx : x ∈ a.core) (i) :
    ‖dirDerivWithin univ (asymptoticUnitVec i) D.star x‖ ≤ exp a.d * (m * exp (10 ^ 5 * a.q)) := by
  let u i := dirDerivWithin univ (asymptoticUnitVec i) D.star x
  refine (norm_le_pi_norm u i).trans (D.rank _ hx _ _ (by positivity) ?_)
  intro j k s
  change ‖(D.A x *ᵥ u j) _ - (D.A x *ᵥ u k) _‖ ≤ _
  dsimp [u]
  rw [D.alternate hx]
  trop [norm_le_pi_norm (dirDerivWithin univ (asymptoticUnitVec j) D.error x) (s, k),
    norm_le_pi_norm (dirDerivWithin univ (asymptoticUnitVec k) D.error x) (s, j),
    D.d_error he hx j, D.d_error he hx k]

lemma osc (hx : x ∈ a.core) :
    ‖D.star x - D.star 0‖ ≤ exp a.d * (m * exp (10 ^ 5 * a.q)) := by
  refine core_mvt hx D.star_reg fun y hy ↦ ?_
  rw [dirDerivWithin_eq_sum_asymptoticUnitVec]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  trop [D.d_star hm he hy i, norm_le_pi_norm x i, core_unit hx]

/-- If an accurate fit is available at each point, all fits are close.
Only the high quality error pays the micro-scale loss. -/
public theorem rigidity (hx : x ∈ a.core) {g₀ g : Generator} {n : ℝ}
    (h₀ : ‖D.b 0 - D.A 0 *ᵥ g₀‖ ≤ m)
    (h : ‖D.b x - D.A x *ᵥ g‖ ≤ n) :
    ‖g - g₀‖ ≤ exp a.d * max n (m * exp (10 ^ 5 * a.q)) := by
  rw [show g - g₀ = (g - D.star x) + (D.star x - D.star 0) - (g₀ - D.star 0) by abel]
  trop [D.fit (zero_core a) g₀, h₀, D.fit hx g, h, D.osc hm he hx, lin% a.q_pos]

end Data
end Rigidity

end StableCascade.RotatingShear.Decode

end

end OAI.MathematicalPhysics.NavierStokes
