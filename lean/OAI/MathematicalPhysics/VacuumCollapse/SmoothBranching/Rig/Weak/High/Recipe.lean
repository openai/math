module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High.Design
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# High recipes on trial (Nn)

Convergence of scaled high rows. Tools:

* The eikonal equation controls boosted phase jets in chamber coordinates,
  using physical metric increments. This lets us start with spatial
  momentum jets, then take phase jets in any of the charts used in readings.
* A three-level jet calculation (order 1, wavelength, dose) handles the
  physical metric in the logic chart. Its wavelength order cancels
  **exactly** thanks to the moving background connection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Hb Code _root_.Matrix _root_.Set _root_.Filter Taylor
open scoped Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ultra Function Hb.Knot Coord Bichar

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {n d : ℕ}

abbrev Jet (n : ℕ) (f : Hy (E → F)) (f₀ : E → F) := AtZero n uf @f f₀

structure Short (ε : Hy ℝ) : Prop where
  pos : Ev (0 < ε)
  small : Near (𝓝 0) ε

variable {ε : Hy ℝ}

lemma Short.ne (he : Short ε) : Ev (ε ≠ 0) := he.pos.mono fun h => h.ne'

section
variable {f : Hy (E → F)} {f₀}

lemma jc {g : Hy (E → F)} {g₀} (hf : Jet n f f₀)
    (h : Ev (∀ y, f y = g y)) (h₀ : ∀ y, f₀ y = g₀ y) :
    Jet n g g₀ :=
  hf.congr (Eventually.mono h fun _ => Eventually.of_forall) (.of_forall h₀)

lemma jid : Jet n (fun y : E => y) id := TendsJet.id tendsto_const_nhds

lemma jfixed {f : E → F} (hf : ContDiff ℝ ∞ f) : Jet n f f :=
  (cd_nat hf _ _).tendsJet tendsto_const_nhds

lemma constant {a : Hy F} {a₀} (ha : Near (𝓝 a₀) a) :
    Jet n (fun _ : E => a) (fun _ => a₀) := TendsJet.const ha

lemma chain {g : Hy (F → G)} {g₀} (hf : Jet n f f₀) (hg : Jet n g g₀)
    (h : Ev (f 0 = 0)) (h₀ : f₀ 0 = 0) :
    Jet n (fun y => g (f y)) (fun y => g₀ (f₀ y)) :=
  hf.andThen (hg.congr_point (Eventually.mono h fun _ e => e.symm) h₀.symm)

lemma slice {f : Hy (V 4 → F)} {f₀} (h : Jet n f f₀) :
    Jet n (fun y => f (tx 0 y)) (fun y => f₀ (tx 0 y)) :=
  chain (jfixed hor.contDiff) h (.of_forall (map_zero hor)) (map_zero hor)

end

lemma jetDot {u v : Hy (E → V d)} {u₀ v₀}
    (hu : Jet n u u₀) (hv : Jet n v v₀) :
    Jet n (fun y => u y ⬝ᵥ v y) (fun y => u₀ y ⬝ᵥ v₀ y) :=
  (hu.clm dotProductB).clm_apply hv

lemma weighted (he : Short ε) {q : Hy ℝ} (hq : Ev (q ≠ 0))
    {f : Hy (V d → ℝ)} {f₀} (hf : Jet n (fun y => f (ε • y) / q) f₀)
    {m : DKey d} (hm : m.card ≤ n) :
    Near (𝓝 (coeff f₀ m)) (ε ^ m.card / q * coeff f m) := by
  apply (hf.tendsto_coeff hm).congr'
  filter_upwards [he.ne, hq, hf.eventually_cd] with i he hq h
  have e := coeff_scale (s := m) (ε⁻¹) (h.of_le (by exact_mod_cast hm))
  simp only [smul_inv_smul₀ he] at e
  conv_lhs at e =>
    arg 1; ext; rw [div_eq_inv_mul, ← smul_eq_mul]
  rw [coeff_const_smul, inv_pow, smul_eq_mul, smul_eq_mul] at e
  rw [div_eq_inv_mul, mul_comm q⁻¹, mul_assoc, e,
    mul_inv_cancel_left₀ (pow_ne_zero _ he)]

/-! ## Phase stability -/

-- `q` is either ε (high parts) or 1 (write v).

def remainder (ε q : ℝ) (U : V 4 → ℝ) (x y : V 4) :=
  q⁻¹ * (ε⁻¹ * U (x + ε • y) - grad U x ⬝ᵥ y)

lemma txdot (k : V 4) (y : V 3) : k ⬝ᵥ tx 0 y = sp k ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ, sp]

section
variable {e q : ℝ} {U : V 4 → ℝ} {x y : V 4}

lemma approach (x : E) (e : ℝ) : Tendsto (fun y => x + e • y) (𝓝 0) (𝓝 x) := by
  simpa using (tendsto_const_nhds (x := x)).add ((tendsto_const_nhds (x := e)).smul
    (show Tendsto (fun y : E => y) (𝓝 0) (𝓝 0) from tendsto_id))

lemma rem_cd (h : ContDiffAt ℝ n U x) :
    ContDiffAt ℝ n (remainder e q U x) 0 := by
  have hc : ContDiffAt ℝ n U (x + e • 0) := by simpa
  exact contDiffAt_const.mul ((contDiffAt_const.mul
    (hc.comp 0 (f := fun y => x + e • y) (by fun_prop))).sub
      (dotProductB (grad U x)).contDiff.contDiffAt)

lemma rem_d (he : e ≠ 0) (h : DifferentiableAt ℝ U (x + e • y)) :
    HasFDerivAt (remainder e q U x)
      (dotProductB (q⁻¹ • (grad U (x + e • y) - grad U x))) y := by
  refine (((h.hasFDerivAt.comp y (((hasFDerivAt_id y).const_smul e).const_add x)).const_smul e⁻¹).sub
    (dotProductB (grad U x)).hasFDerivAt |>.const_smul q⁻¹).congr_fderiv ?_
  ext
  simp [dotProductB_apply, grad_dot, he]

lemma rem_grad {R : V 4 → ℝ} (he : e ≠ 0) (h : DifferentiableAt ℝ U (x + e • y))
    (dr : DifferentiableAt ℝ R y) :
    grad (fun z => remainder e q U x z - R z) y =
      q⁻¹ • (grad U (x + e • y) - grad U x) - grad R y := by
  have d := (rem_d (q := q) he h).sub dr.hasFDerivAt
  change HasFDerivAt (fun z => remainder e q U x z - R z) _ y at d
  ext i; unfold grad pd
  rw [d.fderiv, _root_.sub_apply, dotProductB_apply, dotProduct_single, mul_one]
  rfl

end

lemma evdiff (hn : 1 ≤ n) {f : E → F} {x} (h : ContDiffAt ℝ n f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (h.eventually (by simp)).mono fun _ d => d.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))

section
variable {q : Hy ℝ} {U : Hy (V 4 → ℝ)} {x : Hy (V 4)}

lemma spatial (hn : 1 ≤ n) (he : Short ε) (hu : Ev (ContDiffAt ℝ n U x))
    (hz : Ev (U x = 0)) {Q : V 3 → ℝ} (cd : ContDiff ℝ ∞ Q) (z : Q 0 = 0)
    (h : Jet (n-1) (fun y => q⁻¹ • (load U x (ε • y) - load U x 0)) (grad Q)) :
    Jet n (fun y => remainder ε q U x (tx 0 y)) Q := by
  obtain _|n := n
  · omega
  refine TendsJet.succ_of_hasFDerivAt ?_ ?_ ?_ (h.clm dotProductB)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz]; intros; simp_all [remainder]
  · filter_upwards [he.ne, hu] with i he hu
    filter_upwards [((approach x ε).comp (by simpa using hor.continuous.tendsto 0 :
      Tendsto hor (𝓝 0) (𝓝 0))).eventually (evdiff hn hu)] with y hy
    refine ((rem_d (q := q) he hy).comp y hor.hasFDerivAt).congr_fderiv ?_
    ext
    simp only [ContinuousLinearMap.comp_apply, dotProductB_apply, ← tx_smul, mul_zero,
      show ∀ z, hor z = tx 0 z from fun _ => rfl, txdot, sp_smul, sp_sub,
      load, tx_zero_zero, add_zero]
  · refine .of_forall fun y => (cd.differentiable (by simp) y).hasFDerivAt.congr_fderiv ?_
    ext; simp [dotProductB_apply, grad_dot]

def factor (x : V 4) := Real.exp (-2 * x 0)

lemma phy_slice {g : Met} {x} (h : Sliced (g x)) : Sliced (physical g x) :=
  h.smul (Real.exp_pos _)

lemma phy_null {g : Met} {U x} (h : Optical g U x) (hs : Sliced (g x)) :
    bil (physical g x)⁻¹ (grad U x) (grad U x) = 0 := by
  let := invertibleOfNonzero (Real.exp_pos (-2 * x 0)).ne'
  rw [physical, inv_smul _ _ (isUnit_iff_ne_zero.mpr hs.det_ne), smul_bil, h.1]; simp

-- Exact eikonal algebra. G=metric here, H=at center;
-- k=central covector, w=here; p=gradient of remainder minus a test
-- solution with gradient r. Right hand side: transport operator in p.

lemma flux {t : ℝ} (ht : t ≠ 0) {G H} (hg : Sliced G) (hh : Sliced H)
    {k w : V 4} (hk : bil H⁻¹ k k = 0) (hw : bil G⁻¹ w w = 0)
    (r p : V 4) (hp : p = t⁻¹ • (w-k) - r) :
    bil (t⁻¹ • (G-H)) (G⁻¹ *ᵥ k) (H⁻¹ *ᵥ k) -
        bil G⁻¹ r ((2:ℝ) • k + t • r) =
      ((2:ℝ) • (G⁻¹ *ᵥ (k + t • r)) + (t • G⁻¹) *ᵥ p) ⬝ᵥ p := by
  have e : bil (G-H) (G⁻¹ *ᵥ k) (H⁻¹ *ᵥ k) = -bil G⁻¹ k k := by
    rw [sub_bil, bil_comm hg.isSymm]
    simp only [bil, mulVec_mulVec,
      G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hg.det_ne),
      H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hh.det_ne)]
    unfold bil at hk
    rw [one_mulVec, dotProduct_comm, hk, zero_sub, dotProduct_comm]
  have we : w = k + t • (p + r) := by
    rw [hp, sub_add_cancel, smul_inv_smul₀ ht, add_sub_cancel]
  rw [we] at hw
  rw [smul_bil, e, dotProduct_comm, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  change _ = 2 * bil G⁻¹ p (k + t • r) + t * bil G⁻¹ p p
  apply mul_right_injective₀ ht
  beta_reduce
  rw [mul_sub, mul_inv_cancel_left₀ ht]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right] at hw ⊢
  simp only [bil_comm hg.isSymm.inv] at hw ⊢
  linear_combination -hw

lemma jetBil {A : Hy (E → Mat 4 4)} {u v : Hy (E → V 4)} {A₀ u₀ v₀}
    (ha : Jet n A A₀) (hu : Jet n u u₀) (hv : Jet n v v₀) :
    Jet n (fun y => bil (A y) (u y) (v y)) (fun y => bil (A₀ y) (u₀ y) (v₀ y)) :=
  jetDot hu (jet_mulVec ha hv)

-- Control remainder against the candidate R via phase_stability,
-- using the spatial estimate and the eikonal balance.

lemma spacetime (hn : 1 ≤ n) (he : Short ε)
    {R : V 4 → ℝ} (cd : ContDiff ℝ ∞ R) (dr : grad R 0 = 0)
    (hu : Ev (ContDiffAt ℝ n U x))
    (hs : Jet n (fun y => remainder ε q U x (tx 0 y)) (fun y => R (tx 0 y)))
    {g : Hy Met} (ho : Ev (∀ᶠ y in 𝓝 x, Sliced (g y) ∧ Optical g U y))
    {k : V 4} (hk : Near (𝓝 k) (grad U x))
    {q₀} (tq : Near (𝓝 q₀) q) (neq : Ev (q ≠ 0))
    {G} (hg : Sliced G) (vert : (G⁻¹ *ᵥ k) 0 ≠ 0)
    (tg : Jet n (fun y => physical g (x + ε • y)) (fun _ => G))
    {D} (td : Jet n (fun y => q⁻¹ • (physical g (x + ε • y) - physical g x)) D)
    (bal : ∀ y, bil (D y) (G⁻¹ *ᵥ k) (G⁻¹ *ᵥ k) = bil G⁻¹ (grad R y) ((2:ℝ) • k + q₀ • grad R y)) :
    Jet n (remainder ε q U x) R := by
  have b := tg.post (contDiffAt_id.matrix_inv hg.det_ne)
  have b0 : Near (𝓝 (G⁻¹)) (physical g x)⁻¹ := by simpa [Near] using b.tendsto
  have r := jfixed (n := n) cd
  have rc := (constant tq).smul (jet_grad (jfixed (n := n+1) cd) le_rfl)
  have two : Jet n (fun _ : V 4 => (2:ℝ)) (fun _ => 2) := TendsJet.fixed
  suffices Jet n (fun y => remainder ε q U x y - R y) (fun _ => 0) from by
    simpa using this.add r
  have hn' := Nat.sub_le n 1
  have df (y) := cd.differentiable (by simp) y
  refine phase_stability ?_ ?_ ?_
    ((two.smul (jet_mulVec b ((constant hk).add rc))).of_le hn') ?_
    (((constant tq).smul b).of_le hn') ?_
  · exact Eventually.mono hu fun _ h => (rem_cd h).sub r.cd
  · simpa using hs.sub (slice r)
  · filter_upwards [he.ne, hu] with i he hu
    have d := (evdiff hn hu).self_of_nhds
    rw [rem_grad he (by simpa) (df _)]
    simp [dr]
  · simp [dr, vert]
  · refine ((((jetBil td (jet_mulVec b (constant hk)) (jet_mulVec (constant b0) (constant hk))).sub
      (jetBil b (jet_grad (jfixed cd) le_rfl) ((two.smul (constant hk)).add rc))).of_le hn').congr ?_
      (.of_forall (fun y => sub_eq_zero.mpr (bal y))))
    filter_upwards [he.ne, hu, ho, neq] with i he hu ho hq
    filter_upwards [(approach x ε).eventually ((evdiff hn hu).and ho)] with y hy
    obtain ⟨s, o⟩ := ho.self_of_nhds
    exact flux hq (phy_slice hy.2.1) (phy_slice s)
      (phy_null o s) (phy_null hy.2.2 hy.2.1) _ _ (rem_grad he hy.1 (df _))

end

/-! ## Ambient solutions -/

structure FrameOK (G M : Mat 4 4) (c : ℝ) : Prop where
  sliced : Sliced G
  det : M.det ≠ 0
  ne : c ≠ 0
  pulls : pull G M = c • eta 4

namespace FrameOK
variable {G M : Mat 4 4} {c : ℝ} (f : FrameOK G M c)

lemma dual (k y) : k ⬝ᵥ M *ᵥ y = (Mᵀ *ᵥ k) ⬝ᵥ y := by
  rw [dotProduct_mulVec, mulVec_transpose]

include f

lemma undo (y) : M⁻¹ *ᵥ M *ᵥ y = y := by
  rw [mulVec_mulVec, M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr f.det), one_mulVec]

lemma raise (p) :
    G⁻¹ *ᵥ covector M p = M *ᵥ (c⁻¹ • (eta 4 *ᵥ p)) := by
  let v := c⁻¹ • (eta 4 *ᵥ p)
  have e : Mᵀ *ᵥ G *ᵥ M *ᵥ v = p := by
    have a := f.pulls
    unfold pull at a
    rw [mulVec_mulVec, mulVec_mulVec, a]
    unfold v
    rw [smul_mulVec, mulVec_smul, mulVec_mulVec, eta_mul_eta, one_mulVec, smul_inv_smul₀ f.ne]
  change G⁻¹ *ᵥ Mᵀ⁻¹ *ᵥ p = M *ᵥ v
  rw [← e, mulVec_mulVec _ Mᵀ⁻¹ Mᵀ,
    nonsing_inv_mul _ (by simpa [isUnit_iff_ne_zero] using f.det), one_mulVec,
    mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr f.sliced.det_ne), one_mulVec]

lemma vert {p} (hp : PastNull p) : (G⁻¹ *ᵥ covector M p) 0 ≠ 0 := by
  rw [f.raise]
  have n : bil (eta 4) (eta 4 *ᵥ p) (eta 4 *ᵥ p) = 0 := by
    rw [bil, mulVec_mulVec, eta_mul_eta, one_mulVec, dotProduct_comm]; exact hp.2
  intro h
  have z := f.sliced.spacelikeTime _ (by
    rw [← bil_pull, f.pulls, smul_bil, bil_smul_left, bil_smul_right, n]; simp) h
  apply hp.1.ne'
  have k : eta 4 *ᵥ p = 0 := by
    simpa [z, f.ne] using (f.undo (c⁻¹ • (eta 4 *ᵥ p))).symm
  have u := congrFun k 0
  simpa [eta_mulVec_apply] using u

end FrameOK

lemma balance [CurvatureAPI] {g : Met} {x M c p}
    (hg : IsMetricAt 1 g x) (f : FrameOK (g x) M c)
    {P : E → V 4 → ℝ} (hp : Generator p P) (h y) :
    let k := covector M p
    let G := g x
    let l := G⁻¹ *ᵥ k
    let R := ambient (christ g x) M p (P h)
    bil (fderiv ℝ g x y) l l = 2 * bil G⁻¹ (grad R y) k := by
  intro k G l R
  let B := bend (christ g x)
  have gl : g x *ᵥ l = k := by
    rw [show l = (g x)⁻¹ *ᵥ k from rfl, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne), one_mulVec]
  rw [hg.bil_fderiv, bil_comm hg.isSymm l, ← two_mul]
  congr 1
  rw [bil, gl, dotProduct_comm, bil, grad_dot, ← bend_deriv hg]
  have e : (fun t : ℝ => R (y + t • l)) =
      fun t => P h (M⁻¹ *ᵥ y) + k ⬝ᵥ B (y + t • l) := by
    ext
    unfold R ambient
    rw [mulVec_add, mulVec_smul, show l = _ from f.raise p, f.undo, smul_smul, hp.slide]
  have dl : HasDerivAt (fun t : ℝ => y + t • l) l 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const l).const_add y)
  have dr := ((hp.toHighPart.ambient (christ g x) M p).diff h y).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dl (by simp)
  change HasDerivAt (fun t => R (y + t • l)) _ _ at dr
  rw [e] at dr
  have db := (show ContDiff ℝ ∞ B from (bend_hom _).contDiff).differentiable (by simp) y
  exact (((dotProductB k).hasFDerivAt.comp_hasDerivAt _
    (db.hasFDerivAt.comp_hasDerivAt_of_eq _ dl (by simp))).const_add _).unique dr

/-! ## Three levels at a tiny site -/

-- Matrix jets of the form b + ε l + dose • (...). The three
-- coefficient jets have limits. We use a constant matrix at level zero.

structure Levels (n : ℕ) (ε : Hy ℝ) (x : Hy (V 4 → Mat 4 4)) (b : Hy (Mat 4 4))
    (b₀ : Mat 4 4) (l : Hy (V 4 → Mat 4 4)) (D : V 4 → Mat 4 4) : Prop where
  base : Near (𝓝 b₀) b
  lin : ∃ l₀, Jet n l l₀
  high : Jet n (fun y => (dose ε)⁻¹ • (x y - b - ε • l y)) D

lemma Short.dne (he : Short ε) : Ev (dose ε ≠ 0) :=
  he.pos.mono fun h => (Real.rpow_pos_of_pos h _).ne'

lemma Short.pow (he : Short ε) (p : ℝ) (hp : 0 < p) :
    Near (𝓝 0) (ε ^ p) := by
  simpa [Near, hp.ne'] using he.small.tendsto.rpow_const (p := p) (.inr hp.le)

lemma Short.ratio (he : Short ε) : Near (𝓝 0) (dose ε / ε) := by
  refine (he.pow (1.463 - 1) (by norm_num)).tendsto.congr' ?_
  filter_upwards [he.pos] with i h
  rw [Real.rpow_sub h, Real.rpow_one]; rfl

lemma Short.sq (he : Short ε) : Near (𝓝 0) (ε^2 / dose ε) := by
  refine (he.pow ((2:ℕ) - (1.463 : ℝ)) (by norm_num)).tendsto.congr' ?_
  filter_upwards [he.pos] with i h
  rw [Real.rpow_sub h, Real.rpow_natCast]; rfl

namespace Levels

variable {x y : Hy (V 4 → Mat 4 4)} {b c : Hy (Mat 4 4)} {b₀ c₀ : Mat 4 4}
  {l m : Hy (V 4 → Mat 4 4)} {D D' : V 4 → Mat 4 4}

lemma mm {x₀ y₀} (hx : Jet n x x₀) (hy : Jet n y y₀) :
    Jet n (fun z => x z * y z) (fun z => x₀ z * y₀ z) :=
  (hx.prodMk hy).post (contDiffAt_fst.matrix_mul contDiffAt_snd)

lemma mul (hx : Levels n ε x b b₀ l D) (hy : Levels n ε y c c₀ m D') (he : Short ε) :
    Levels n ε (fun z => x z * y z) (b*c) (b₀*c₀)
      (fun z => l z * c + b * m z) (fun z => D z * c₀ + b₀ * D' z) := by
  obtain ⟨l₀, tl⟩ := hx.lin
  obtain ⟨m₀, tm⟩ := hy.lin
  refine ⟨hx.base.tendsto.matrix_mul hy.base, ⟨_, (mm tl (constant hy.base)).add
    (mm (constant hx.base) tm)⟩, ?_⟩
  have a : Jet n (fun z => ε⁻¹ • (y z - c)) m₀ := by
    refine jc (tm.add ((constant he.ratio).smul hy.high)) ?_ (by simp)
    filter_upwards [he.ne, he.dne] with i h k z
    rw [div_eq_inv_mul, mul_smul, smul_inv_smul₀ k, smul_sub, inv_smul_smul₀ h]
    abel
  have ty : Jet n y (fun _ => c₀) := by
    refine jc (((constant he.small).smul a).add (constant hy.base)) ?_ (by simp)
    exact he.ne.mono fun h _ => by rw [smul_inv_smul₀ h, sub_add_cancel]
  refine jc (((mm hx.high ty).add (mm (constant hx.base) hy.high)).add
    ((constant he.sq).smul (mm tl a))) ?_ (by simp)
  filter_upwards [he.ne] with i h z
  rw [div_eq_inv_mul, pow_two, mul_smul, mul_smul, mul_smul_comm ε⁻¹, smul_inv_smul₀ h]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  abel

lemma trans (hx : Levels n ε x b b₀ l D) :
    Levels n ε (fun z => (x z)ᵀ) bᵀ b₀ᵀ (fun z => (l z)ᵀ) (fun z => (D z)ᵀ) := by
  obtain ⟨_, tl⟩ := hx.lin
  refine ⟨hx.base.tendsto.matrix_transpose, ⟨_, tl.post contDiffAt_id.matrix_transpose⟩, ?_⟩
  simpa using hx.high.post contDiffAt_id.matrix_transpose

end Levels

lemma zoom2 {f : Hy (V d → E)} {f₀} (hf : Jet n f f₀) (he : Short ε) (hn : 2 ≤ n) :
    Jet n (fun y => (ε^2)⁻¹ • (f (ε • y) - f 0 - ε • fderiv ℝ f 0 y)) (piece 2 f₀) := by
  have hn1 : 1 ≤ n := by omega
  have h := (hf.sub (.const hf.tendsto)).sub ((TendsJet.const
    (hf.tendsto_fderiv hn1)).clm_apply jid)
  refine jc (h.zoom_piece 2 ?_ he.small he.ne) (.of_forall (by simp)) ?_
  · filter_upwards [hf.eventually_cd] with i hi m hm
    rcases Nat.eq_zero_or_pos m.card with hz|hz
    · rw [Multiset.card_eq_zero.mp hz]; simp
    obtain ⟨j,rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
    have d := hi.differentiableAt (by exact_mod_cast Nat.ne_zero_of_lt hn1)
    rw [single_coeff, pd, ((d.hasFDerivAt.sub_const _).fun_sub
      (fderiv ℝ f 0).hasFDerivAt).fderiv]
    simp
  · suffices piece 2 (fun y => f₀ y - f₀ 0 - fderiv ℝ f₀ 0 y) = piece 2 f₀ from congrFun this
    refine isHom_piece.ext isHom_piece fun m hm => ?_
    replace hm := mem_layer.mp hm
    have c := hf.cd.of_le (show (↑m.card : ℕ∞ω) ≤ _ by rw [hm]; exact_mod_cast hn)
    have l := IsHom.id.clm (fderiv ℝ f₀ 0)
    rw [coeff_piece, coeff_piece, ite_eq_left hm, ite_eq_left hm,
      coeff_sub (c.sub contDiffAt_const) l.contDiffAt, coeff_sub c contDiffAt_const,
      l.coeff_zero (by omega), coeff_const, ite_eq_right (by rintro rfl; simp at hm)]
    simp

def curl (Γ : T3 4) (M : Mat 4 4) (y : V 4) :=
  - (jacmat (bend Γ) (M *ᵥ y) * M)

lemma jac_formula {e : ℝ} {Γ M X} {f : V 4 → V 4} {x y}
    (h : ∀ z, f (e • z) = x + e • ink e Γ M X z)
    (df : DifferentiableAt ℝ f (e • y)) (dx : DifferentiableAt ℝ X y) (he : e ≠ 0) :
    jacmat f (e • y) =
      M + e • curl Γ M y + dose e • (M * jacmat X y) := by
  have left := df.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul e)
  have db := (show ContDiff ℝ ∞ (bend Γ) from (bend_hom _).contDiff).differentiable
    (by simp) (mulVecB M y)
  have dm := (mulVecB M).hasFDerivAt (x := y)
  have right := (((dm.sub ((db.hasFDerivAt.comp y dm).const_smul e)).add
    (((mulVecB M).hasFDerivAt.comp y dx.hasFDerivAt).const_smul (dose e))).const_smul e).const_add x
  change HasFDerivAt (fun z => f (e • z)) _ _ at left
  rw [funext h] at left
  have eq := left.unique right
  refine ext_of_mulVec_single fun i => ?_
  have u := DFunLike.congr_fun eq (Pi.single i 1)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    _root_.smul_apply, map_smul, smul_right_inj he,
    _root_.add_apply, _root_.sub_apply, mulVecB_apply] at u
  simpa only [add_mulVec, smul_mulVec, curl, sub_mulVec, smul_neg, ← sub_eq_add_neg,
    ← mulVec_mulVec, jacmat_mulVec] using u

lemma jac_jet {f : Hy (V 4 → V 4)} {f₀} (hf : Jet (n+1) f f₀) :
    Jet n (jacmat f) (jacmat f₀) :=
  jet_matrix fun i k => (hf.pd_right k le_rfl).apply i

-- Cancellation at first order (metric compatibility).

lemma flat [CurvatureAPI] {g : Met} {x} (hg : IsMetricAt 1 g x) (M y) :
    let A := curl (christ g x) M y
    (Aᵀ * g x + Mᵀ * (fderiv ℝ g x (M *ᵥ y))) * M + Mᵀ * g x * A = 0 := by
  intro A
  have a (u) : A *ᵥ u = -christApply g x (M *ᵥ y) (M *ᵥ u) := by
    simp only [A, curl, neg_mulVec, ← mulVec_mulVec, jacmat_mulVec, bend_deriv hg]
  refine bil_ext fun v w => ?_
  have triple (B C D : Mat 4 4) : bil (Bᵀ * C * D) v w = bil C (B *ᵥ v) (D *ᵥ w) := by
    rw [bil, ← mulVec_mulVec, ← mulVec_mulVec, FrameOK.dual, transpose_transpose]; rfl
  rw [add_mul, add_bil, add_bil, triple, triple, triple, a, a, hg.bil_fderiv,
    bil_neg_left, bil_neg_right, zero_bil]
  abel

def weightG (s : Sample) (a : Gate) := factor (s.gate a) * s.scale a ^ 2

def detail (s : Sample) (a : Gate) (p : Profile) (z : V 4) :=
  factor (s.gate a) • pull (Cyl.met p.wave ((lamp s a).into z)) (lamp s a).E⁻¹

-- The three terms surviving in the metric at dose level.

lemma sharp {s : Sample} {a G} (f : FrameOK G (s.frame a) (weightG s a)) (p X y) :
    let M := s.frame a
    let J := M * jacmat X y
    (weightG s a)⁻¹ • ((Jᵀ * G + Mᵀ * detail s a p (M *ᵥ y)) * M + Mᵀ * G * J)
      = Gauge.response X p y := by
  intro M J
  let b := s.scale a
  have nb : b ≠ 0 := fun h => f.ne (by simp [weightG, show s.scale a = 0 from h])
  have e : (lamp s a).E⁻¹ * M = b • 1 := by
    change (b⁻¹ • M)⁻¹ * M = _
    have u := isUnit_iff_ne_zero.mpr f.det
    let := invertibleOfNonzero (inv_ne_zero nb)
    rw [inv_smul _ _ u, invOf_eq_inv, inv_inv, smul_mul_assoc, nonsing_inv_mul _ u]
  have z : (lamp s a).into (M *ᵥ y) = y := by
    rw [Vertex.into, mulVec_mulVec, e, smul_mulVec, one_mulVec]
    exact inv_smul_smul₀ nb _
  have q : pull (detail s a p (M *ᵥ y)) M =
      weightG s a • Cyl.met p.wave y := by
    rw [detail, z, smul_pull, ← pull_mul, e, pull_smul, pull_one, smul_smul]
    rfl
  have k : Mᵀ * G * M = weightG s a • eta 4 := f.pulls
  unfold pull at q
  rw [add_mul, q]
  unfold J
  rw [← mul_assoc _ M (jacmat X y), transpose_mul, mul_assoc _ Mᵀ G, mul_assoc, k,
    Gauge.response, lie]
  simp only [mul_smul_comm, smul_mul_assoc, smul_add, inv_smul_smul₀ f.ne]
  abel

/-! ## Scores on trial -/

structure Run (j : Job) (s₀ : Sample) (cross : Terminal → ℝ)
    (Q : Socket → H j → V 3 → ℝ) (P : Arm → H j → V 4 → ℝ)
    (b : Gate → H j → V 4 → ℝ) (r : ℝ) (t : Recipe j) (X : Gate → H j → V 4 → V 4)
    (ε : Hy ℝ) (h : Hy (H j)) (h₀ : H j) (bg : Hy Met) (s : Hy Sample) : Prop where
  seed : Seed j s₀ cross
  target : Target j s₀ cross Q
  score : Score j s₀ Q P b r
  paint : Palette t b r X
  trial : t.Trial s₀ Q ε h h₀ bg s

namespace Run
variable {j : Job} {s₀ : Sample} {cross : Terminal → ℝ}
  {Q : Socket → H j → V 3 → ℝ} {P : Arm → H j → V 4 → ℝ}
  {b : Gate → H j → V 4 → ℝ} {r : ℝ} {t : Recipe j} {X : Gate → H j → V 4 → V 4}
  {h : Hy (H j)} {h₀ : H j} {bg : Hy Met} {s : Hy Sample}
  (c : Run j s₀ cross Q P b r t X ε h h₀ bg s)

include c

lemma J : 2 ≤ j.d.J := c.seed.good.J
lemma one : 1 ≤ j.d.J := le_trans (by decide) c.J
lemma he : Short ε := ⟨c.trial.pos, c.trial.small⟩
lemma sq : Ev (ε^2 ≠ 0) := c.he.ne.mono fun h => pow_ne_zero _ h

variable {a : Gate}

omit c in
lemma slot (ha : a ∈ j.c.gates) (i) : Arm.into ⟨a, i⟩ ∈ j.c.arms :=
  j.c.into_mem_arms.mpr (j.c.mem_terms.mpr ha)

omit c in
lemma gate_reg {s : Sample} (hs : s.Regular j) (ha : a ∈ j.c.gates) :
    Bichar.Regular s.g (s.gate a) :=
  hs.metric _ (j.c.arm_mem_cords.mpr (slot ha 0))

omit c in
lemma cd_factor : ContDiff ℝ ∞ factor := by unfold factor; fun_prop

omit c in
lemma phys {g : Met} {x} (h : Bichar.Regular g x) : IsMetricAt 1 (physical g) x :=
  ⟨(cd_factor.contDiffAt.of_le (by simp)).smul (h.cd.of_le (by decide)),
    h.sliced_near.mono fun _ hy => (phy_slice hy).isSymm, (phy_slice h.sliced).det_ne⟩

lemma met (ha : a ∈ j.c.gates) : IsMetricAt 1 (physical s₀.g) (s₀.gate a) :=
  phys (gate_reg c.seed.regular ha)

lemma frame (ha : a ∈ j.c.gates) :
    FrameOK (physical s₀.g (s₀.gate a)) (s₀.frame a) (weightG s₀ a) := by
  have t := c.seed.regular.tetrad a ha
  refine ⟨phy_slice (gate_reg c.seed.regular ha).sliced, t.orient.ne',
    mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ t.scale.ne'), ?_⟩
  rw [physical, smul_pull, t.pull, smul_smul]
  rfl

/-! ### Boosting the chamber metric -/

lemma background (ha : a ∈ j.c.gates) :
    TendsCAt j.d.J uf (fun _ => physical bg) (physical s₀.g) (s₀.gate a) :=
  (cd_nat cd_factor _ _).tendsCAt.smul ((c.trial.background a ha).of_le (by simp))

lemma base (ha : a ∈ j.c.gates) :
    TendsJet j.d.J uf (fun _ => physical bg) (fun _ => s.gate a)
      (physical s₀.g) (s₀.gate a) :=
  (c.background ha).tendsJet (c.trial.gate a ha)

lemma Γ (ha : a ∈ j.c.gates) : Near (𝓝 (gamma s₀ a s₀.g)) (gamma s a bg) := by
  have t := (c.background ha).christ (k := ((0:ℕ):ℕ∞ω)) (by
    exact_mod_cast c.one) (c.met ha).det_ne
  exact (t.tendsJet (c.trial.gate a ha)).tendsto

lemma diff {q : Hy ℝ} (ha : a ∈ j.c.gates) {L}
    (tL : Jet j.d.J (fun y => q⁻¹ • (s.g (s.gate a + ε • y) - bg (s.gate a + ε • y))) L) :
    Jet j.d.J (fun y => q⁻¹ • (physical s.g (s.gate a + ε • y) -
      physical bg (s.gate a + ε • y))) (fun y => factor (s₀.gate a) • L y) := by
  have t := ((cd_nat cd_factor _ j.d.J).tendsJet (c.trial.gate a ha)).shrink c.he.small
  refine jc (t.smul tL) (.of_forall fun _ => ?_) (fun _ => rfl)
  rw [smul_comm, smul_sub (factor _)]
  rfl

-- First-order quantities: the actual physical metric in boosted
-- coordinates, still read against the moving background at center.

lemma smeared (ha : a ∈ j.c.gates) :
    Jet j.d.J (fun y => ε⁻¹ • (physical s.g (s.gate a + ε • y) -
      physical bg (s.gate a))) (fderiv ℝ (physical s₀.g) (s₀.gate a)) := by
  simpa [← smul_add] using
    (c.diff ha ((c.trial.away a ha).tendsJet tendsto_const_nhds)).add
      ((c.base ha).zoom c.he.small c.he.ne)

lemma total (ha : a ∈ j.c.gates) :
    Jet j.d.J (fun y => physical s.g (s.gate a + ε • y))
      (fun _ => physical s₀.g (s₀.gate a)) := by
  refine jc (((constant c.he.small).smul (c.smeared ha)).add (.const (c.base ha).tendsto)) ?_
    (by simp)
  exact c.he.ne.mono fun h _ => by rw [smul_inv_smul₀ h, sub_add_cancel]

lemma centered (ha : a ∈ j.c.gates) :
    Jet j.d.J (fun y => ε⁻¹ • (physical s.g (s.gate a + ε • y) - physical s.g (s.gate a)))
      (fderiv ℝ (physical s₀.g) (s₀.gate a)) := by
  simpa [← smul_sub] using (c.smeared ha).sub (.const (c.smeared ha).tendsto)

/-! ### Phase boosts -/

section
variable [ReadingAPI]

lemma reg : Ev (s.Regular j.base) :=
  c.trial.regular.mono (ReadingAPI.regular_base (j := topJob j) c.seed.good)

lemma zero {v} (hv : v ∈ j.c.sockets) : Ev (s.U v (s.event v.cord) = 0) :=
  c.trial.rows.mono fun h => ReadingAPI.socket_zero c.seed.good.base h hv

lemma boost {v} (hv : v ∈ j.c.sockets) :
    Jet j.d.J (fun y => remainder ε ε (s.U v) (s.event v.cord) (tx 0 y)) (Q v h₀) :=
  spatial c.one c.he (c.trial.regular.mono fun h => h.cd_U v hv) (c.zero hv)
    ((c.target.goal v hv).cd.comp (contDiff_const.prodMk contDiff_id))
    ((c.target.goal v hv).zero h₀) (c.trial.boost v hv)

lemma normal {a : Arm} (ha : a ∈ j.c.arms) :
    Ev ((s.frame a.gate)ᵀ *ᵥ grad (s.U (.arm a)) (s.gate a.gate) = j.d.normal a) := by
  exact (c.reg.and c.trial.rows).mono fun h =>
    ReadingAPI.phase_grad c.seed.good.base h.1 h.2 ha

end

lemma cov {k : Hy (V 4)} {p} (ha : a ∈ j.c.gates) (h : Ev ((s.frame a)ᵀ *ᵥ k = p)) :
    Near (𝓝 (covector (s₀.frame a) p)) k := by
  have ht := (c.trial.frame a ha).tendsto.matrix_transpose
  have hi := ht.matrix_inv (by rw [det_transpose]; exact (c.frame ha).det)
  apply (hi.matrix_mulVec (tendsto_const_nhds (x := p))).congr'
  filter_upwards [c.trial.regular, h] with i r h
  rw [← h, mulVec_mulVec, nonsing_inv_mul _ (by simpa [isUnit_iff_ne_zero] using
    (r.tetrad a ha).orient.ne'), one_mulVec]

omit c in
lemma past (hj : j.Good) {a : Arm} (ha : a ∈ j.c.arms) : PastNull (j.d.normal a) :=
  let ⟨_, d⟩ := hj.2
  let ⟨g, u⟩ := j.c.mem_arms.mp ha
  d.null _ g _ u

lemma arm [CurvatureAPI] [ReadingAPI] {a : Arm} (ha : a ∈ j.c.arms) :
    Jet j.d.J (remainder ε ε (s.U (.arm a)) (s.gate a.gate))
      (ambient (gamma s₀ a.gate s₀.g) (s₀.frame a.gate) (j.d.normal a) (P a h₀)) := by
  have p := c.score.gen a ha
  have g := (j.c.mem_arms.mp ha).1
  have f := c.frame g
  have v := j.c.arm_mem_sockets.mpr ha
  refine spacetime c.one c.he ((p.toHighPart.ambient ..).fiber h₀)
    ((p.toHighPart.ambient ..).grd h₀)
    (c.trial.regular.mono fun r => r.cd_U _ v) ?_
    (c.trial.regular.mono fun r => (gate_reg r g).sliced_near.and (r.optical _ v))
    (c.cov g (c.normal ha)) c.he.small c.he.ne
    f.sliced (f.vert (past c.seed.good ha)) (c.total g) (c.centered g) ?_
  · have t := c.boost v
    rw [c.score.arm _ ha] at t
    exact t
  · intro y
    rw [zero_smul, add_zero, bil_smul_right]
    exact balance (c.met g) f p h₀ y

lemma red_normal (ha : a ∈ j.c.writes) :
    Ev ((s.frame a)ᵀ *ᵥ grad (s.v a) (s.gate a) = red) :=
  c.trial.regular.mono fun r => (r.red rfl a ha).2.2

lemma red_phase (ha : a ∈ j.c.writes) :
    Jet j.d.J (remainder ε 1 (s.v a) (s.gate a)) (fun _ => 0) := by
  have g := (j.c.mem_writes.mp ha).1
  have f := c.frame g
  have cd : Ev (ContDiffAt ℝ j.d.J (s.v a) (s.gate a)) :=
    c.trial.regular.mono fun r => (r.red rfl a ha).1
  have p : PastNull red := by
    constructor
    · exact one_pos
    · norm_num [bil, dotProduct, Fin.sum_univ_succ, eta_mulVec_apply, red]
  have gz (n) : grad (fun _ : V n => (0:ℝ)) = fun _ => 0 := by ext; simp [grad, pd]
  refine spacetime c.one c.he contDiff_const (by simp [gz]) cd ?_
    ((c.trial.regular.and (c.trial.red a ha)).mono fun r =>
      (gate_reg r.1 g).sliced_near.and r.2)
    (c.cov g (c.red_normal ha)) (q₀ := 1) tendsto_const_nhds (.of_forall one_ne_zero)
    f.sliced (f.vert p) (c.total g) (D := fun _ => 0) ?_ ?_
  · refine spatial c.one c.he cd (c.trial.regular.mono fun r => (r.red rfl a ha).2.1)
      contDiff_const rfl ?_
    have t := c.trial.red_boost a ha
    simpa [gz] using t.sub (.const t.tendsto)
  · simpa using (c.total g).sub (.const (c.total g).tendsto)
  · simp [gz, bil]

lemma in_frame (ha : a ∈ j.c.gates) {u : Hy (V 4 → ℝ)} {v}
    (tu : Jet j.d.J u v) :
    Jet j.d.J (fun y => u (s.frame a *ᵥ y)) (fun y => v (s₀.frame a *ᵥ y)) :=
  chain (jet_mulVec (constant (c.trial.frame a ha)) jid) tu (.of_forall (by simp)) (by simp)

/-! ### Write -/

omit c in
lemma write_chart (s : Sample) (ha : a ∈ j.c.writes) (e : ℝ) (y) :
    s.chart j.d a (e • y) = s.gate a + e • (s.frame a *ᵥ y) := by
  rw [Sample.chart, ite_eq_left (j.c.mem_writes.mp ha).2, mulVec_smul]

section
variable [ReadingAPI] [CurvatureAPI]

lemma written_trial (ha : a ∈ j.c.writes) :
    Jet j.d.J (fun y => s.writeError j.d a (ε • y) / ε^2)
      (written (j.d.phase a (some 0)) (fun i => P (.into ⟨a,i⟩) h₀) (b a h₀)) := by
  have g := (j.c.mem_writes.mp ha).1
  let A i := Arm.into ⟨a,i⟩
  let p i := j.d.normal (A i)
  have redjet : Jet j.d.J (fun y => s.v a (s.chart j.d a (ε • y)) / ε)
      (fun y => red ⬝ᵥ y) := by
    refine jc ((c.in_frame g (c.red_phase ha)).add (jetDot (TendsJet.fixed (c := red)) jid)) ?_
      (by simp)
    filter_upwards [c.red_normal ha] with i hy y
    rw [remainder, FrameOK.dual, hy, write_chart _ ha]; simp [div_eq_inv_mul]
  let M := s₀.frame a
  let B (y : V 4) := M⁻¹ *ᵥ bend (gamma s₀ a s₀.g) (M *ᵥ y)
  have v (i) :
      Jet j.d.J (fun y => s.phase j.d (A i) (ε • y) / ε^2 - (p i ⬝ᵥ y)/ε)
        (fun y => P (A i) h₀ y + p i ⬝ᵥ B y) := by
    refine jc (c.in_frame g (c.arm (slot g i))) ?_ ?_
    · filter_upwards [c.he.ne, c.normal (slot g i)] with l he h y
      erw [remainder, FrameOK.dual, h, Sample.phase, Function.comp_apply, write_chart _ ha]
      change ε⁻¹ * (ε⁻¹ * s.U (.arm (A i)) (s.gate a + ε • s.frame a *ᵥ y) - p i ⬝ᵥ y) = _
      ring
    · intro y
      erw [ambient, (c.frame g).undo]
      unfold B; rw [FrameOK.dual (p i), transpose_nonsing_inv]; rfl
  have bal (y : V 4) : ∑ i, Hb.sign i * (p i ⬝ᵥ y) = 0 := by
    obtain ⟨_, d⟩ := c.seed.good.2
    have hp : ∑ i, Hb.sign i • p i = 0 := (d.write _ ha).balance
    simpa [sum_dotProduct, smul_dotProduct] using congrArg (· ⬝ᵥ y) hp
  have low : Jet j.d.J (fun y => s.phase j.d (A 0) (ε • y) / ε)
      (fun y => p 0 ⬝ᵥ y) := by
    refine jc (((constant c.he.small).mul (v 0)).add (jetDot (TendsJet.fixed (c := p 0)) jid)) ?_
      (by simp)
    exact c.he.ne.mono fun he _ => by field_simp; ring
  have tb : Jet j.d.J (b a h) (b a h₀) := ((constant c.trial.dial).prodMk jid).post
    (cd_nat (c.score.cd a) _ _)
  refine jc (((TendsJet.sum (s := Finset.univ) fun i _ => (TendsJet.fixed (c := Hb.sign i)).mul
    (v i)).sub (redjet.mul low)).sub ((redjet.pow 2).mul tb)) ?_ ?_
  · filter_upwards [c.he.ne, c.trial.fits] with l he h y
    simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, bal,
      Sample.writeError, c.paint.quot he h _ ha, A]
    ring
  · intro y
    simp only [mul_add, Finset.sum_add_distrib, bal, add_zero]
    rfl

end

/-! ### Link -/

section
variable [ReadingAPI] {e : Link}

lemma coords (he : e ∈ j.c.links) :
    Jet j.d.J (fun y => ε⁻¹ • s.linkCoords j.d e (ε • y))
      (fderiv ℝ (s₀.linkCoords j.d e) 0) := by
  let v := Socket.link e .stable
  have hv : v ∈ j.c.sockets := j.c.link_mem_sockets.mpr he
  have lat : Jet j.d.J (linkLat j.d s.z e) (linkLat j.d s₀.z e) := by
    refine (tendsCAt_poly ?_).tendsJet tendsto_const_nhds
    intro m hm
    obtain ⟨m1, m2⟩ := Finset.mem_filter.mp hm
    exact tendsto_pi_nhds.mpr fun i => c.trial.lat e he i m m2 (mem_through.mp m1)
  have phase : Jet j.d.J (fun y => ε⁻¹ * s.cutPhase e .stable (ε • y))
      (fun y => dU s₀ v 0 ⬝ᵥ y) := by
    refine jc (((constant c.he.small).mul (c.boost hv)).add
      (jetDot (constant (c.trial.momentum v hv)) jid)) ?_ (by simp)
    filter_upwards [c.he.ne] with i h y
    simp only [remainder, mul_inv_cancel_left₀ h, txdot, ← tx_smul, mul_zero,
      dU, load, tx_zero_zero, add_zero, sub_add_cancel]
    rfl
  refine jc ((phase.prodMk (lat.zoom c.he.small c.he.ne)).post (txCLE 2).contDiff.contDiffAt) ?_ ?_
  · filter_upwards [c.zero hv] with i h y
    have z : s.cutPhase e .stable 0 = 0 := by
      rw [Sample.cutPhase, Function.comp_apply, linkCut, tx_zero_zero, add_zero]
      exact h
    rw [Sample.linkCoords, z, sub_zero, ← tx_smul, zero_add, ReadingAPI.linkLat_zero, sub_zero]
    rfl
  · intro y
    change tx _ _ = fderiv ℝ (s₀.linkCoords j.base.d e) 0 y
    rw [ReadingAPI.fderiv_linkCoords c.seed.good.base c.seed.regular he]
    congr 1
    · simp only [dU, load, tx_zero_zero, add_zero]; rfl
    rw [fderiv_apply_eq_sum_pd]
    ext
    simp [← single_coeff, linkLat, coeff_poly, c.one, mulVec, dotProduct, mul_comm]

lemma offset (he : e ∈ j.c.links) :
    Jet j.d.J (fun y => targetLink j.d 0 e (s.linkCoords j.d e (ε • y)) / ε^2)
      (linkOffset j s₀ e) := by
  have low (m : DKey 3) (hm : m.card < 2) : coeff (targetLink j.d 0 e) m = 0 := by
    rw [ReadingAPI.targetLink_coeff _ _ _ ((Nat.le_of_lt hm).trans c.J), Pi.zero_apply, add_zero]
    obtain ⟨_, d⟩ := c.seed.good.2
    rcases Nat.eq_zero_or_pos m.card with h|h
    · rw [Multiset.card_eq_zero.mp h, coeff_empty]; exact (d.target e he).2.1
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
    rw [single_coeff, pd, (d.target e he).2.2]; rfl
  refine jc (chain (c.coords he)
    ((jfixed (ReadingAPI.cd_targetLink j.d 0 e)).zoom_piece 2 (.of_forall fun _ => low)
      c.he.small c.he.ne) (.of_forall (by simp [ReadingAPI.linkCoords_zero])) (map_zero _)) ?_
    (fun _ => rfl)
  exact c.he.ne.mono fun hn y => by rw [smul_inv_smul₀ hn, div_eq_inv_mul]; rfl

lemma link_trial (he : e ∈ j.c.links) :
    Jet j.d.J (fun y => s.linkError j.d e (targetLink j.d 0 e) (ε • y) / ε^2)
      (fun y => Q (.link e .unstable) h₀ y - Q (.link e .stable) h₀ y - linkOffset j s₀ e y) := by
  have v (side) := c.boost (v := .link e side) (j.c.link_mem_sockets.mpr he)
  refine jc (((v .unstable).sub (v .stable)).sub (c.offset he)) ?_ (fun _ => rfl)
  filter_upwards [c.reg, c.trial.rows] with i reg h y
  simp only [remainder, Sample.event, Socket.cord, Sample.linkError, Sample.cutPhase,
    Function.comp_apply, linkCut, ← tx_smul, mul_zero,
    ReadingAPI.link_grad c.seed.good.base reg h he]
  ring

end

/-! ### Boosted chart -/

lemma field (a) :
    Jet n (X a h) (X a h₀) :=
  ((constant c.trial.dial).prodMk jid).post (cd_nat (c.paint.high a).cd _ _)

local notation "Z[" a "]" => ink ε (gamma s a bg) (s.frame a) (X a h)

lemma chart (ha : a ∈ j.c.emitters) :
    Ev (∀ y, s.chart j.d a (ε • y) = s.gate a + ε • Z[a] y) :=
  (c.he.ne.and c.trial.fits).mono fun hy => c.paint.chart hy.1 hy.2 a ha

lemma drift (ha : a ∈ j.c.gates) :
    Jet j.d.J (fun y => ε⁻¹ • (Z[a] y - s.frame a *ᵥ y))
      (fun y => -bend (gamma s₀ a s₀.g) (s₀.frame a *ᵥ y)) := by
  have f := constant (n := j.d.J) (E := V 4) (c.trial.frame a ha)
  refine jc ((((constant (c.Γ ha)).prodMk (jet_mulVec f jid)).post
    (cd_nat bend_cd _ _)).neg.add ((constant c.he.ratio).smul (jet_mulVec f (c.field a)))) ?_ ?_
  · filter_upwards [c.he.ne] with i hn y
    simp only [uncurry, ink, div_eq_inv_mul, mul_smul, smul_sub, smul_add, inv_smul_smul₀ hn]
    abel
  · intro y; rw [zero_smul, add_zero]; rfl

lemma enter (ha : a ∈ j.c.gates) {u : Hy (V 4 → E)} {v} (tu : Jet j.d.J u v) :
    Jet j.d.J (fun y => u (Z[a] y)) (fun y => v (s₀.frame a *ᵥ y)) := by
  refine chain ?_ tu (.of_forall (by
    simp [ink, (c.paint.high a).z, (bend_hom _).at_zero (by decide)])) (by simp)
  refine jc (((constant c.he.small).smul (c.drift ha)).add
    (jet_mulVec (constant (c.trial.frame a ha)) jid)) ?_ (by simp)
  exact c.he.ne.mono fun hn y => by rw [smul_inv_smul₀ hn, sub_add_cancel]

section
variable [ReadingAPI] {a : Arm}

lemma logic_boost [CurvatureAPI] (ha : a ∈ j.c.arms) (he : a.gate ∈ j.c.emitters) :
    Jet j.d.J (fun y => (s.phase j.d a (ε • y) - ε * (j.d.normal a ⬝ᵥ y)) / ε^2)
      (P a h₀) := by
  have g := (j.c.mem_arms.mp ha).1
  refine jc ((c.enter g (c.arm ha)).add
    (jetDot (constant (c.cov g (c.normal ha))) (c.drift g))) ?_ ?_
  · filter_upwards [c.normal ha, c.chart he, c.he.ne] with i k z hn y
    rw [remainder, Sample.phase, Function.comp_apply, z, dotProduct_smul, dotProduct_sub,
      FrameOK.dual, k, smul_eq_mul]
    field_simp
    ring
  · intro y
    rw [ambient, (c.frame g).undo, dotProduct_neg, add_neg_cancel_right]

lemma template (he : a.gate ∈ j.c.emitters) :
    Jet j.d.J (fun y => (targetPhase j.d s.z a (ε • tx 0 y) -
        ε * (j.d.normal a ⬝ᵥ tx 0 y)) / ε^2)
      (bowl (j.d.normal a) r) := by
  let F := targetPhase j.d (fun _ => r) a
  have cd : ContDiffAt ℝ ∞ F (hor 0) := by rw [map_zero]; exact ReadingAPI.cd_targetPhase _ _ _
  have hs : ContDiffAt ℝ j.d.J (F ∘ hor) 0 :=
    (cd.comp 0 hor.contDiff.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  refine jc (zoom2 (hs.tendsJet tendsto_const_nhds) c.he c.J) ?_ ?_
  · filter_upwards [c.trial.fits] with i h y
    have e : targetPhase j.d s.z a = F := by
      ext
      simp only [targetPhase, F, h.special a.gate he, c.paint.special]
    rw [e, fderiv_comp _ (cd.differentiableAt (by simp)) hor.differentiableAt, hor.fderiv,
      map_zero, ContinuousLinearMap.comp_apply, ← grad_dot]
    simp only [F, ReadingAPI.targetPhase_grad, Function.comp_apply, map_smul, map_zero,
      ReadingAPI.targetPhase_zero, sub_zero, div_eq_inv_mul]
    rfl
  · exact ReadingAPI.targetPhase_piece j.d (fun _ => r) (a := a) (j.c.mem_emitters.mp he).2

lemma logic_trial [CurvatureAPI] (ha : a ∈ j.c.arms) (he : a.gate ∈ j.c.emitters) :
    Jet j.d.J (fun y => s.phaseError j.d a (tx 0 (ε • y)) / ε^2)
      (fun y => P a h₀ (tx 0 y) - bowl (j.d.normal a) r y) := by
  simpa [← tx_smul, ← sub_div, Sample.phaseError] using
    (slice (c.logic_boost ha he)).sub (c.template he)
end

/-! ### Logic metric -/

lemma tiny (ha : a ∈ j.c.emitters) :
    Jet j.d.J (fun y => (dose ε)⁻¹ • (physical s.g (s.gate a + ε • y) -
      physical bg (s.gate a + ε • y))) (detail s₀ a (t.tiny a h₀)) := by
  obtain ⟨v, hv, t⟩ := c.trial.tiny a ha
  refine c.diff (j.c.mem_emitters.mp ha).1 ?_
  refine jc ((t.rule 0).tendsJet tendsto_const_nhds) ?_ (fun _ => rfl)
  exact hv.mono fun h _ => by rw [h]; rfl

-- In boosted coordinates, subtract both constant and linear
-- background parts to resolve the dose from the tiny site.

lemma flash (ha : a ∈ j.c.emitters) :
    Jet j.d.J (fun y => (dose ε)⁻¹ • (physical s.g (s.gate a + ε • y) -
      physical bg (s.gate a) - ε • fderiv ℝ (physical bg) (s.gate a) y))
      (detail s₀ a (t.tiny a h₀)) := by
  have rest := zoom2 (c.base (j.c.mem_emitters.mp ha).1).centered c.he c.J
  refine jc ((c.tiny ha).add ((constant c.he.sq).smul rest)) ?_ (by simp)
  filter_upwards [c.sq] with i hn y
  rw [div_eq_inv_mul, mul_smul, smul_inv_smul₀ hn, ← smul_add, fderiv_comp_add_left,
    add_zero]
  congr 1
  abel

-- Insert the chart. We may use only its leading part in the
-- linear background subtraction.

lemma lens (ha : a ∈ j.c.emitters) :
    Levels j.d.J ε (fun y => physical s.g (s.chart j.d a (ε • y)))
      (physical bg (s.gate a)) (physical s₀.g (s₀.gate a))
      (fun y => fderiv ℝ (physical bg) (s.gate a) (s.frame a *ᵥ y))
      (fun y => detail s₀ a (t.tiny a h₀) (s₀.frame a *ᵥ y)) := by
  have g := (j.c.mem_emitters.mp ha).1
  have f := constant (E := V 4) (n := j.d.J) ((c.base g).tendsto_fderiv c.one)
  refine ⟨(c.base g).tendsto, ⟨_, f.clm_apply (jet_mulVec (constant (c.trial.frame a g)) jid)⟩,
    jc ((c.enter g (c.flash ha)).add ((constant c.he.sq).smul (f.clm_apply (c.drift g)))) ?_
      (by simp)⟩
  filter_upwards [c.he.ne, c.chart ha] with i hn z y
  rw [z, div_eq_inv_mul, pow_two, mul_smul, mul_smul, map_smul,
    smul_inv_smul₀ hn, map_sub, smul_sub ε, ← smul_add]
  congr 1
  abel

lemma jac [ReadingAPI] (ha : a ∈ j.c.emitters) :
    Levels j.d.J ε (fun y => jacmat (s.chart j.d a) (ε • y))
      (s.frame a) (s₀.frame a) (curl (gamma s a bg) (s.frame a))
      (fun y => s₀.frame a * jacmat (X a h₀) y) := by
  have g := (j.c.mem_emitters.mp ha).1
  have tm := constant (E := V 4) (n := j.d.J) (c.trial.frame a g)
  refine ⟨c.trial.frame a g, ?_, ?_⟩
  · have bendT : Jet (j.d.J+1) (bend (gamma s a bg)) (bend (gamma s₀ a s₀.g)) :=
      ((constant (c.Γ g)).prodMk jid).post (cd_nat bend_cd _ _)
    exact ⟨_, (Levels.mm (chain (jet_mulVec tm jid) (jac_jet bendT) (.of_forall (by simp))
      (by simp)) tm).neg⟩
  · refine jc (Levels.mm tm (jac_jet (c.field a))) ?_ (fun _ => rfl)
    filter_upwards [c.chart ha, c.he.ne, c.he.dne] with i z hn dn y
    rw [jac_formula z ((ReadingAPI.cd_chart _ _ _).differentiable (by simp) _)
        ((c.paint.high a).diff ..) hn,
      add_sub_right_comm, add_sub_cancel_left, add_sub_cancel_left, inv_smul_smul₀ dn]

variable [ReadingAPI] [CurvatureAPI]

-- Multiply with chart Jacobians. The trial metric up to an irrelevant
-- constant therefore resolves the Gauge.response at the dose scale.

lemma metric_trial (ha : a ∈ j.c.emitters) :
    ∃ D : Hy (Mat 4 4), Jet j.d.J (fun y => (dose ε)⁻¹ • (s.metric j.d a (ε • y) - D))
      (Gauge.response (X a h₀) (t.tiny a h₀)) := by
  have jx := c.jac ha
  have l := ((jx.trans.mul (c.lens ha) c.he).mul jx c.he).high
  have g := (j.c.mem_emitters.mp ha).1
  have w : Near (𝓝 (weightG s₀ a)⁻¹) (weightG s a)⁻¹ :=
    (((cd_factor.continuous.tendsto _).comp (c.trial.gate a g)).mul
      ((c.trial.scale a g).tendsto.pow 2)).inv₀ (c.frame g).ne
  refine ⟨(weightG s a)⁻¹ • pull (physical bg (s.gate a)) (s.frame a),
    jc ((constant w).smul l) ?_ (sharp (c.frame g) _ _)⟩
  filter_upwards [c.trial.bg_regular a g] with i reg y
  unfold gamma
  rw [flat (phys reg), smul_zero, sub_zero, smul_comm, smul_sub (weightG s a)⁻¹]
  rfl

/-! ### Reading dials -/

lemma response {u} (hu : u ∈ highs j) :
    Near (𝓝 (dial h₀ u)) (weight ε u * s.eval j.d 0 u) := by
  obtain ⟨a, b, z⟩ := mem_highs.mp hu
  have ht : Row.active j.c j.d .top u := mem_rows.mp a
  have hb : ¬Row.active j.c j.d .base u := mem_rows.not.mp b
  clear a b
  cases u <;> rw [Row.active] at ht hb
  case rate => exact (z (Finset.mem_image_of_mem _ ht.2)).elim
  case root => contradiction
  case link e m =>
    obtain ⟨h, r⟩ := ht
    have l : 2 ≤ m.card := Nat.lt_of_not_ge fun p => hb ⟨h, p⟩
    rw [← c.score.link _ h _ _ l r]
    exact weighted c.he c.sq (c.link_trial h) r
  case phase a m =>
    unfold phaseDepth at ht hb
    split at ht
    · rename_i w; rw [ite_eq_left w] at hb; contradiction
    rename_i w; rw [ite_eq_right w] at hb
    obtain ⟨h, r⟩ := ht
    have l : 2 ≤ m.card := Nat.lt_of_not_ge fun p => hb ⟨h, p⟩
    have g := j.c.mem_emitters.mpr ⟨(j.c.mem_arms.mp h).1, w⟩
    rw [← c.score.logic _ h g _ _ l r]
    exact weighted c.he c.sq (f := fun y => s.phaseError j.d a (tx 0 y))
      (c.logic_trial h g) r
  case write =>
    obtain ⟨-, h, l, r⟩ := ht
    rw [← c.score.write _ h _ _ l r]
    exact weighted c.he c.sq (c.written_trial h) r
  case metric a i k m =>
    obtain ⟨-, h, l, r, key⟩ := ht
    rw [← c.paint.metric _ h _ _ _ _ l r key]
    obtain ⟨D, v⟩ := c.metric_trial h
    refine (weighted (f := fun y => s.metric j.d a y i k - D i k)
      c.he c.he.dne (jc (jet_entry v i k) (.of_forall (by simp [div_eq_inv_mul])) (fun _ => rfl)) r
      ).tendsto.congr' ?_
    filter_upwards [c.trial.regular] with _ reg
    have cd : ContDiffAt ℝ j.d.J (s.metric j.d a) 0 :=
      ReadingAPI.cd_metric reg (j.c.mem_emitters.mp h).1
    rw [coeff_sub ((cd.matrix_elem i k).of_le (by exact_mod_cast r)) contDiffAt_const,
      coeff_const, ite_eq_right (by rintro rfl; simp at l), sub_zero]
    rfl

end Run

public lemma makeRecipeAPI [ReadingAPI] [CurvatureAPI] [Profile.WaveTheory]
    [Profile.WaveDesign] : RecipeAPI where
  recipe hs := by
    obtain ⟨Q, P, b, r, tar, sc⟩ := target hs
    refine ⟨Q, tar, fun A hA => ?_⟩
    obtain ⟨t, X, good, pal⟩ := palette hs.good sc hA
    refine ⟨t, good, ?_⟩
    intro ε h h₀ bg s trial
    refine tendsto_pi_nhds.mpr fun u => ?_
    have v := Run.response ⟨hs, tar, sc, pal, trial⟩ u.property
    rw [dial, dite_eq_left u.property] at v
    exact v

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Weak.High.makeRecipeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Weak.High
