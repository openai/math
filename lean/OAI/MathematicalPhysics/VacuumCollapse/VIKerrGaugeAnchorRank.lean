module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotations.ModelRotation
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.Anchor.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Evaluation of the compatibility matrix at the anchor

Rational calculation. The constants are model coefficients at the
anchor point in the principal frame. Their identification with actual
connection/curvature data follows below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Matrix SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
namespace BlackHoleFormation.Kerr.Gauge.Anchor
open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open SmoothBranching.CEFE Rotations

@[expose] public section

/-- Fiber: parameters plus infinitesimal gauge, in physical variables. -/
abbrev Fiber := V 4 × PA

def pbr (v w : PA) : PA :=
  (v.2.act w.1 - w.2.act v.1, v.2.br w.2)

def vertical (s : V 3) : PA := (0, Model.rotAlg s)

poly_compile [pbr, vertical]

lemma pbr_anti (v w : PA) : pbr v w = -pbr w v := by vring

lemma pbr_vertical (s : V 3) (w : PA) : pbr (vertical s) w = rotor s w := by vring

lemma pbr_r (R : Rotation) (v w : PA) : pbr (R.rp v) (R.rp w) = R.rp (pbr v w) := by
  simp only [pbr, Rotation.rp_apply, Rotation.act_r, Rotation.br_r, map_sub]

namespace Table

def n : V 3 := Pi.single 2 1
def r : ℝ := 1 / 4
def N : V 4 := (2:ℝ)⁻¹ • tx 1 (-n)
def L : V 4 := tx 1 n
def f : ℝ := 1 / 32
def f' : ℝ := 1 / 8
def k : ℝ := 1 / 2

def H := f • N - k • L

def time : PA :=
  (r⁻¹ • (f • N + k • L), r^2 • skew N L)

def quad (w : V 3) : V 3 := (3 * dot n w) • n - w

def weyl (u v : V 4) : LorAlg :=
  let b := skew u v
  r^3 • ((quad b.1, quad b.2) : LorAlg)

def b (s : V 3) : V 3 := s ⨯₃ n
def et (s : V 3) : V 4 := r⁻¹ • tx 0 (b s)

/-- Physical connection on the angular vector. -/
def rotVal (s : V 3) : PA :=
  (et s, Model.rotAlg (-(n ⨯₃ b s)) - skew (et s) H)

variable (s : V 3) (p : V 4)

def dμ := dot (sp p) n
def dv := sp p ⨯₃ n
def dθ := -dot (dv p) (b s)
def dH := (-2 * r^3 * p 0) • N
def dγ := (r * dμ p) • (n ⨯₃ b s)
def de := r⁻¹ • ((f * dθ s p) • N + (k * dθ s p) • L + tx 0 (dγ s p))
def dh := -f' * (k * dθ s p) - r * dot (dv p) (b s)
def dτ := -r * dot (n ⨯₃ dv p) (b s)
def dX := (k * dμ p) • (n ⨯₃ b s)
def dY := (f * dμ p) • (n ⨯₃ b s)

def dGammaLC : LorAlg :=
  dh s p • skew N L +
    skew L (tx 0 (dX s p)) +
    skew N (tx 0 (dY s p)) +
    Model.rotAlg (dτ s p • n)

/-- Variation on the same vector. -/
def rotDer : PA :=
  (de s p, dGammaLC s p - (skew (de s p) H + skew (et s) (dH p)))

def C (g : Fiber) : Fiber :=
  (rot4 s g.1,
    rotor s g.2 +
      (pbr (rotVal s) g.2 + (0, weyl g.2.1 (rotVal s).1) + rotDer s g.1))

def R (s t : V 3) (g : Fiber) : Fiber :=
  C s (C t g) - C t (C s g) - C (s ⨯₃ t) g

private def a1 : V 3 := Pi.single 0 1
private def a2 : V 3 := Pi.single 1 1

lemma kernel (g : Fiber) (h : ∀ s t, R s t g = 0)
    (hk : ∀ s t k, R s t (C k g) = 0) :
    ∃ (a : ℝ) (s : V 3), g = (0, a • time + rotVal s + vertical s) := by
  refine ⟨g.2.1 0 * 16 / 33,
    row3 (-g.2.1 2 / 4) (g.2.1 1 / 4) (g.2.2.2 2), ?_⟩
  vring_mod [h a1 a2, hk a1 a2 a1, hk a1 a2 a2]

end Table
end -- public

/-! ## Evaluation at the anchor -/

@[expose] public def v0 : V 4 := tx 0 y0

namespace Table

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Jet (u : ℝ → E) (a da : E) : Prop := u 0 = a ∧ HasDerivAt u da 0

lemma con (a : E) : Jet (fun _ => a) a 0 := ⟨rfl, hasDerivAt_const ..⟩

namespace Jet
open SmoothBranching.Extensions
variable {u v : ℝ → E} {a b da db : E}

lemma fit (h : Jet u a da) (e : (a, da) = (b, db)) : Jet u b db :=
  (congrArg (fun x => Jet u x.1 x.2) e).mp h

lemma add (h : Jet u a da) (j : Jet v b db) : Jet (fun t => u t + v t) (a+b) (da+db) :=
  ⟨congrArg₂ (·+·) h.1 j.1, h.2.add j.2⟩

lemma sub (h : Jet u a da) (j : Jet v b db) : Jet (fun t => u t - v t) (a-b) (da-db) :=
  ⟨congrArg₂ (·-·) h.1 j.1, h.2.sub j.2⟩

lemma neg (h : Jet u a da) : Jet (fun t => -u t) (-a) (-da) :=
  ⟨congrArg Neg.neg h.1, h.2.neg⟩

lemma smul {c : ℝ → ℝ} {d dd} (h : Jet c d dd) (j : Jet v b db) :
    Jet (fun t => c t • v t) (d • b) (d • db + dd • b) := by
  rw [← h.1, ← j.1]
  exact ⟨rfl, h.2.smul j.2⟩

lemma pair {v : ℝ → F} {b db : F} (h : Jet u a da) (j : Jet v b db) :
    Jet (fun t => (u t, v t)) (a, b) (da, db) :=
  ⟨congrArg₂ Prod.mk h.1 j.1, h.2.prodMk j.2⟩

lemma bil [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {v : ℝ → F} {b db : F} (h : Jet u a da) (j : Jet v b db)
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    Jet (fun t => B (u t) (v t)) (B a b) (B da b + B a db) := by
  rw [← h.1, ← j.1]
  exact ⟨rfl, deriv_bilin B h.2 j.2⟩

variable {c d : ℝ → ℝ} {q r dq dr}

lemma mul (h : Jet c q dq) (j : Jet d r dr) :
    Jet (fun t => c t * d t) (q*r) (q*dr + dq*r) := h.smul j

lemma div (h : Jet c q dq) (j : Jet d r dr) (nr : r ≠ 0) :
    Jet (fun t => c t / d t) (q/r) ((dq*r - q*dr)/r^2) := by
  rw [← j.1] at nr
  rw [← h.1, ← j.1]
  exact ⟨rfl, h.2.div j.2 nr⟩

lemma sq (h : Jet c q dq) : Jet (fun t => c t^2) (q*q) (q*dq + dq*q) := by
  simpa only [pow_two] using h.mul h

variable {x y : ℝ → V 3} {l m dl dm}

lemma dotp (h : Jet x l dl) (j : Jet y m dm) :
    Jet (fun t => x t ⬝ᵥ y t) (dot l m) (dot dl m + dot l dm) := by
  rw [dot_eq, dot_eq, dot_eq]
  exact h.bil j (dotProductBilin ℝ ℝ)

lemma cr (h : Jet x l dl) (j : Jet y m dm) :
    Jet (fun t => x t ⨯₃ y t) (l ⨯₃ m) (dl ⨯₃ m + l ⨯₃ dm) :=
  h.bil j crossProduct

lemma spatial (h : Jet x l dl) :
    Jet (fun t => tx 0 (x t)) (tx 0 l) (tx 0 dl) :=
  ⟨congrArg (tx 0) h.1, (hasDerivAt_const ..).tx h.2⟩

lemma alg (h : Jet x l dl) :
    Jet (fun t => Model.rotAlg (x t)) (Model.rotAlg l) (Model.rotAlg dl) :=
  (con (0 : V 3)).pair h

lemma sk {u v : ℝ → V 4} {a b da db} (h : Jet u a da) (j : Jet v b db) :
    Jet (fun t => skew (u t) (v t)) (skew a b) (skew da b + skew a db) :=
  h.bil j (show IsBilinearMap ℝ skew from by poly_fam).toLinearMap

end Jet
end

lemma x0 : x v0 = r := x_y0 0
lemma reg0 : x v0 < 2 := by rw [x0]; norm_num [r]

lemma ang0 : ang v0 = n := by
  rw [v0, ang_tx, y0, dir_smul (by norm_num), dir_eq]
  · rfl
  · norm_num [rad]

lemma N0 : Model.N v0 = N := by rw [Model.N, ang0, N]
lemma L0 : Model.L v0 = L := by rw [Model.L, ang0, L]

lemma blend0 : ∀ᶠ ρ in 𝓝 r, Model.blend ρ = 0 := by
  filter_upwards [Ioo_mem_nhds (show 6/25 < r by norm_num [r])
    (show r < 18/50 by norm_num [r])] with ρ h
  rcases h with ⟨hl, hu⟩
  rw [Model.blend, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma s0 (p) : Model.s p =ᶠ[𝓝 r] fun _ => 0 := by
  filter_upwards [blend0] with ρ h
  rw [Model.s, h, zero_mul]

lemma f0 (p) : Model.f p =ᶠ[𝓝 r] Model.P p := by
  filter_upwards [blend0] with ρ h
  simp [Model.f, Model.s, Model.b, h]

lemma df0 (p) : deriv (Model.f p) r =
    2*r * Model.D p r + r^2 * (2*r * Model.spinSq p - 2 * Model.mass p) := by
  rw [(f0 p).deriv_eq]
  have sq : HasDerivAt (fun t : ℝ => t^2) (2*r) r := by
    simpa using! (hasDerivAt_id' r).pow 2
  have hd : HasDerivAt (Model.D p) (2*r * Model.spinSq p - 2 * Model.mass p) r := by
    have h := ((sq.mul_const (Model.spinSq p)).const_add 1).sub
      ((hasDerivAt_id' r).const_mul (2 * Model.mass p))
    rw [mul_one] at h
    exact h
  exact (sq.mul hd).deriv

lemma formula (p u) :
    pproj (Model.I v0) (Model.conn p v0 u) =
      (r⁻¹ • Model.E p v0 u, Model.gammaLC p v0 u -
        skew (r⁻¹ • Model.E p v0 u) (Model.f p r • N - Model.k p v0 • L)) := by
  simp only [pproj, Model.I_Ω, Model.I_n, Model.conn_e, Model.conn_γ,
    Model.gamma, Model.shift, N0, L0, x0]
  generalize Model.f p r = a, Model.k p v0 = b, Model.E p v0 u = c, Model.gammaLC p v0 u = d
  vring

public lemma time_eq : pproj (Model.I v0) (Model.conn 0 v0 (e4 0)) = time := by
  have dx : fderiv ℝ x v0 (e4 0) = 0 := pd_zero_x reg0
  have dang : fderiv ℝ ang v0 (e4 0) = 0 := pd_zero_ang reg0
  have ds : deriv (Model.s 0) r = 0 := by rw [(s0 0).deriv_eq, deriv_const]
  rw [formula]
  simp only [Model.E, Model.α, Model.θ, Model.β, Model.γ, Model.gammaLC, Model.δ,
    Model.h, Model.k', Model.X, Model.Y, Model.τ, Model.tStar, Model.Uplus, Model.Uminus,
    Model.k, Model.q, Model.c, Model.J, Model.v, Model.μ, N0, L0, x0, ang0, dang, dx,
    (f0 0).eq_of_nhds, (s0 0).eq_of_nhds, ds, df0, Model.P, Model.D, Model.A, Model.spinSq,
    Model.spin, Model.mass, sp_zero, ← dot_eq, mul_zero]
  show _ = _
  vring

public lemma weyl_eq (u v : V 4) :
    x v0 ^ 3 • Model.psi 0 v0 (skew u v) = weyl u v := by
  simp only [x0, Model.psi, Model.psiRe, Model.psiIm, Model.q, Model.c, Model.μ,
    Model.spin, Model.mass, Model.quad, ang0, ← dot_eq]
  show _ = _
  vring

variable (s : V 3) (p : V 4)

lemma dx : fderiv ℝ x v0 (rot4 s v0) = 0 := by
  rw [fderiv_x reg0, ang0, ← dot_eq]; vring

lemma dang : fderiv ℝ ang v0 (rot4 s v0) = b s := by
  rw [fderiv_ang reg0, x0, ang0, ← dot_eq]; vring

lemma spin : Jet (fun t => Model.spin (t • p)) 0 (sp p) := by
  simp only [Model.spin, sp_smul]
  exact ((show Jet (fun t => t) 0 1 from ⟨rfl, hasDerivAt_id' _⟩).smul
    (con (sp p))).fit (by vring)

lemma mass : Jet (fun t => Model.mass (t • p)) 1 (p 0) :=
  ((con 1).add ((show Jet (fun t => t) 0 1 from ⟨rfl, hasDerivAt_id' _⟩).mul
    (con (p 0)))).fit (by vring)

lemma spinSq : Jet (fun t => Model.spinSq (t • p)) 0 0 :=
  ((spin p).dotp (spin p)).fit (by vring)

lemma D : Jet (fun t => Model.D (t • p) r) (1/2) (-2 * r * p 0) :=
  (((con 1).add ((con (r^2)).mul (spinSq p))).sub
    (((con 2).mul (mass p)).mul (con r))).fit (by vring)

lemma fj : Jet (fun t => Model.f (t • p) r) f (-2 * r^3 * p 0) := by
  simp only [(f0 _).eq_of_nhds]
  exact ((con (r^2)).mul (D p)).fit (by vring)

lemma f'j : Jet (fun t => deriv (Model.f (t • p)) r) f' (-6 * r^2 * p 0) := by
  simp only [df0]
  exact (((con (2*r)).mul (D p)).add ((con (r^2)).mul
    (((con (2*r)).mul (spinSq p)).sub ((con 2).mul (mass p))))).fit (by vring)

lemma μ : Jet (fun t => Model.μ (t • p) v0) 0 (dμ p) := by
  simp only [Model.μ, ang0]
  exact ((spin p).dotp (con n)).fit (by vring)

lemma v : Jet (fun t => Model.v (t • p) v0) 0 (dv p) := by
  simp only [Model.v, ang0]
  exact ((spin p).cr (con n)).fit (by vring)

lemma c : Jet (fun t => Model.c (t • p) v0) 0 (r * dμ p) := by
  simp only [Model.c, x0]
  exact ((con r).mul (μ p)).fit (by vring)

lemma q : Jet (fun t => Model.q (t • p) v0) 1 0 :=
  ((con 1).add (c p).sq).fit (by vring)

lemma kj : Jet (fun t => Model.k (t • p) v0) k 0 := by
  simp only [Model.k, x0, (s0 _).eq_of_nhds]
  exact ((con (1-0)).div ((con 2).mul (q p)) (by norm_num)).fit (by vring)

lemma tStar : Jet (fun t => Model.tStar (t • p) v0) 0 (dμ p) :=
  ((μ p).div (q p) one_ne_zero).fit (by vring)

lemma k' : Jet (fun t => Model.k' (t • p) v0) 0 0 := by
  simp only [Model.k', x0, (s0 _).deriv_eq, deriv_const, zero_div, neg_zero]
  exact ((con 0).sub ((((con 2).mul (c p)).mul (tStar p)).mul (kj p))).fit (by vring)

lemma θ : Jet (fun t => Model.θ (t • p) v0 (rot4 s v0)) 0 (dθ s p) := by
  simp only [Model.θ, dang]
  exact ((con 0).sub ((v p).dotp (con (b s)))).fit (by vring)

lemma δ : Jet (fun t => Model.δ (t • p) v0 (rot4 s v0)) (b s) 0 := by
  simp only [Model.δ, dang, x0]
  exact ((con (b s)).sub ((((con (r^2)).div (q p) one_ne_zero).mul
    (θ s p)).smul (v p))).fit (by vring)

lemma γ : Jet (fun t => Model.γ (t • p) v0 (rot4 s v0)) (b s) (dγ s p) := by
  simp only [Model.γ, Model.J, ang0]
  exact ((δ s p).add ((c p).smul ((con n).cr (δ s p)))).fit (by vring)

lemma α : Jet (fun t => Model.α (t • p) v0 (rot4 s v0)) 0 (f * dθ s p) := by
  simp only [Model.α, dx, mul_zero, add_zero, x0]
  exact ((fj p).mul (θ s p)).fit (by vring)

lemma β : Jet (fun t => Model.β (t • p) v0 (rot4 s v0)) 0 (k * dθ s p) := by
  simp only [Model.β, dx, mul_zero, sub_zero]
  exact ((kj p).mul (θ s p)).fit (by vring)

lemma Uminus : Jet (fun t => Model.Uminus (t • p) v0) 0 (dv p) := by
  simp only [Model.Uminus, ← one_div]
  exact (((con 1).div (q p) one_ne_zero).smul (v p)).fit (by vring)

lemma Uplus : Jet (fun t => Model.Uplus (t • p) v0) 0 (dv p) := by
  simp only [Model.Uplus, Model.J, ang0]
  exact (((((con 1).sub (c p).sq).div (q p) one_ne_zero).smul (Uminus p)).add
    ((((con 2).mul (c p)).div (q p) one_ne_zero).smul ((con n).cr (Uminus p)))).fit (by vring)

lemma h : Jet (fun t => Model.h (t • p) v0 (rot4 s v0)) 0 (dh s p) := by
  simp only [Model.h, x0]
  exact ((((k' p).neg.mul (α s p)).sub ((f'j p).mul (β s p))).sub
    ((con r).mul ((Uminus p).dotp (γ s p)))).fit (by vring)

lemma τ : Jet (fun t => Model.τ (t • p) v0 (rot4 s v0)) 0 (dτ s p) := by
  simp only [Model.τ, x0, Model.J, ang0]
  exact ((((((con 2).mul (fj p)).mul (tStar p)).mul (β s p)).sub
    ((con r).mul (((con n).cr (Uplus p)).dotp (γ s p)))).sub
      (((con (r^2)).mul (tStar p)).mul (θ s p))).fit (by vring)

lemma X : Jet (fun t => Model.X (t • p) v0 (rot4 s v0)) 0 (dX s p) := by
  simp only [Model.X, x0, Model.J, ang0]
  exact ((((kj p).mul (tStar p)).smul
    (((c p).smul (γ s p)).add ((con n).cr (γ s p)))).sub
      (((con r).mul (β s p)).smul (Uminus p))).fit (by vring)

lemma Y : Jet (fun t => Model.Y (t • p) v0 (rot4 s v0)) 0 (dY s p) := by
  simp only [Model.Y, x0, Model.J, ang0]
  exact ((((fj p).mul (tStar p)).smul
    (((c p).neg.smul (γ s p)).add ((con n).cr (γ s p)))).add
      (((con r).mul (α s p)).smul (Uplus p))).fit (by vring)

lemma etj : Jet (fun t => r⁻¹ • Model.E (t • p) v0 (rot4 s v0)) (et s) (de s p) := by
  simp only [Model.E, L0, N0]
  exact ((con r⁻¹).smul ((((α s p).smul (con N)).add
    ((β s p).smul (con L))).add (γ s p).spatial)).fit (by vring)

lemma gammaLC : Jet (fun t => Model.gammaLC (t • p) v0 (rot4 s v0))
    (Model.rotAlg (-(n ⨯₃ b s))) (dGammaLC s p) := by
  simp only [Model.gammaLC, L0, N0, Model.J, dang, ang0]
  exact (((((h s p).smul (con (skew N L))).add ((con L).sk (X s p).spatial)).add
    ((con N).sk (Y s p).spatial)).add
      (((τ s p).smul (con n)).sub (con (n ⨯₃ b s))).alg).fit (by vring)

lemma table :
    Jet (fun t => pproj (Model.I v0) (Model.conn (t • p) v0 (rot4 s v0)))
      (rotVal s) (rotDer s p) := by
  have d : Jet (fun t => Model.f (t • p) r • N - Model.k (t • p) v0 • L) H (dH p) :=
    (((fj p).smul (con N)).sub ((kj p).smul (con L))).fit (by vring)
  simp only [formula]
  exact (etj s p).pair ((gammaLC s p).sub ((etj s p).sk d))

public lemma rotVal_eq :
    pproj (Model.I v0) (Model.conn 0 v0 (rot4 s v0)) = rotVal s := by
  simpa only [zero_smul] using (table s 0).1

public lemma rotDer_eq :
    HasDerivAt (fun t : ℝ => pproj (Model.I v0) (Model.conn (t • p) v0 (rot4 s v0)))
      (rotDer s p) 0 :=
  (table s p).2

end Table
end BlackHoleFormation.Kerr.Gauge.Anchor

end

end OAI.MathematicalPhysics.VacuumCollapse
