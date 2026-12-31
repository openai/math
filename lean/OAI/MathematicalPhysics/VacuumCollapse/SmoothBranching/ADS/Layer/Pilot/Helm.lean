module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.LayerRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEParam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Shooting the rays

A time-parametrized Hamiltonian ODE, with a normalization of the covector.
Gauss orthogonality and a criterion for a family of straight rays.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

abbrev Phase := V 4 × V 4

def sea : Set (V 4) := {q | |q 0| < 3 ∧ radius q < 3}

structure Law (g : Rep) : Prop where
  cd {q} (hq : q ∈ sea) : ContDiffAt ℝ ∞ g q
  symm {q} (hq : q ∈ sea) : (g q).IsSymm
  det {q} (hq : q ∈ sea) : (g q).det ≠ 0
  center : g 0 = eta 4

section
variable (g : Rep)

def velocity (z : Phase) := (g z.1)⁻¹ *ᵥ z.2
def energy (z : Phase) := (z.2 ⬝ᵥ velocity g z) / 2
def force (z : Phase) : V 4 :=
  fun i => fderiv ℝ (energy g) z (Pi.single i 1, 0)
def lapse (z : Phase) := (velocity g z 0)⁻¹
def drag (z : Phase) := -(lapse g z * force g z 0)

def field (z : Phase) : Phase :=
  (lapse g z • velocity g z,
    -(lapse g z • force g z) + drag g z • z.2)

def fleet : Set (ℝ × Phase) := {p | p.2.1 ∈ sea ∧ velocity g p.2 0 ≠ 0}

def engine := ode (fleet g) (fun p => field g p.2)

/-- Model radial generators and outward conormals. -/
def out (θ : V 3) := tx 1 θ
def conormal (θ : V 3) := tx (-1) θ

def initial (y : V 3) : Phase := (0, conormal (dir y))
def row (y : V 3) (s : ℝ) := (engine g).flow 0 (initial y) s
def Afloat (y : V 3) (s : ℝ) := (engine g).Lives 0 (initial y) s

lemma row_zero (y : V 3) : row g y 0 = initial y := Evolution.flow_self ..

end

lemma open_sea : IsOpen sea :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt continuous_radius continuous_const)

lemma then_cd {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f : E → F} {g : F → G} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    ContDiffAt ℝ k (fun y => g (f y)) x := hg.comp x hf

variable {y : V 3} {s : ℝ} {g : Rep}

lemma cd_initial (hy : y ≠ 0) : ContDiffAt ℝ ∞ initial y :=
  contDiffAt_const.prodMk (contDiffAt_const.tx (contDiffAt_dir hy))

namespace Law

variable {z : Phase} (hg : Law g)
include hg

lemma cd_velocity (hz : z.1 ∈ sea) : ContDiffAt ℝ ∞ (velocity g) z :=
  (((hg.cd hz).matrix_inv (hg.det hz)).comp z contDiffAt_fst).matrix_mulVec contDiffAt_snd

lemma cd_energy (hz : z.1 ∈ sea) : ContDiffAt ℝ ∞ (energy g) z :=
  (contDiffAt_snd.dotProduct (hg.cd_velocity hz)).div_const 2

lemma cd_force (hz : z.1 ∈ sea) : ContDiffAt ℝ ∞ (force g) z :=
  contDiffAt_pi.mpr fun _ =>
    ((hg.cd_energy hz).fderiv_right le_rfl).clm_apply contDiffAt_const

lemma cd_lapse (hz : (s,z) ∈ fleet g) : ContDiffAt ℝ ∞ (lapse g) z :=
  (contDiffAt_pi.mp (hg.cd_velocity hz.1) 0).inv hz.2

lemma cd_drag (hz : (s,z) ∈ fleet g) : ContDiffAt ℝ ∞ (drag g) z :=
  ((hg.cd_lapse hz).mul (contDiffAt_pi.mp (hg.cd_force hz.1) 0)).neg

lemma cd_field (hz : (s,z) ∈ fleet g) : ContDiffAt ℝ ∞ (field g) z :=
  ((hg.cd_lapse hz).smul (hg.cd_velocity hz.1)).prodMk
    (((hg.cd_lapse hz).smul (hg.cd_force hz.1)).neg.add ((hg.cd_drag hz).smul contDiffAt_snd))

lemma open_fleet : IsOpen (fleet g) := by
  refine isOpen_iff_mem_nhds.mpr fun p hp => inter_mem
    (continuousAt_snd.fst (open_sea.mem_nhds hp.1))
    (((contDiffAt_pi.mp (hg.cd_velocity hp.1) 0).continuousAt.comp continuousAt_snd)
      (eventually_ne_nhds hp.2))

lemma good : (engine g).Good :=
  ode_good hg.open_fleet fun p hp =>
    .of_contDiffAt (((hg.cd_field hp).comp p contDiffAt_snd).of_le (by decide))

lemma dt (hs : Afloat g y s) : HasDerivAt (row g y) (field g (row g y s)) s :=
  hg.good.hasDerivAt hs

lemma mem (hs : Afloat g y s) : (s,row g y s) ∈ fleet g :=
  hg.good.finish hs

lemma afloat (hs : Afloat g y s) {t : ℝ} (ht : t ∈ uIcc 0 s) : Afloat g y t :=
  hg.good.uIcc_life hs ht

omit hg in
private lemma cd_init_time (hy : y ≠ 0) (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p => ((0 : ℝ), initial p.2, p.1)) (s,y) :=
  contDiffAt_const.prodMk (((cd_initial hy).comp (f := Prod.snd) (s,y) contDiffAt_snd).prodMk
    contDiffAt_fst)

lemma near (hy : y ≠ 0) (hs : Afloat g y s) :
    ∀ᶠ p in 𝓝 (s,y), Afloat g p.2 p.1 :=
  (cd_init_time hy s).continuousAt (hg.good.isOpen_flowSet.mem_nhds hs)

lemma cd_row (hy : y ≠ 0) (hs : Afloat g y s) :
    ContDiffAt ℝ ∞ (fun p => row g p.2 p.1) (s,y) :=
  then_cd (cd_init_time hy s)
    (hg.good.contDiffAt_flowMap (k := ∞) hs (by decide) (by decide) fun t ht =>
      (hg.cd_field (hg.mem (hg.afloat hs ht))).comp (f := Prod.snd) (t,_) contDiffAt_snd)

end Law

section
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ℝ → E} {v : E} {g : E → F}

lemma left_deriv {g : ℝ → E × F} {w : E × F} (h : HasDerivAt g w s) :
    HasDerivAt (fun t => (g t).1) w.1 s :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma right_deriv {g : ℝ → E × F} {w : E × F} (h : HasDerivAt g w s) :
    HasDerivAt (fun t => (g t).2) w.2 s :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt _ h

lemma along (hf : HasDerivAt f v s)
    (hg : DifferentiableAt ℝ g (f s)) :
    HasDerivAt (fun t => g (f t)) (fderiv ℝ g (f s) v) s :=
  hg.hasFDerivAt.comp_hasDerivAt _ hf

lemma along_eq (hf : HasDerivAt f v s) {x : E} (e : f s = x)
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t => g (f t)) (fderiv ℝ g x v) s := by
  subst x; exact along hf hg

lemma deriv_dot {n : ℕ} {x y : ℝ → V n} {x' y' : V n}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => x t ⬝ᵥ y t) (x' ⬝ᵥ y s + x s ⬝ᵥ y') s :=
  (dotProductB.hasFDerivAt.comp_hasDerivAt _ hx).clm_apply hy

lemma sym_dot {n : ℕ} {A : Mat n n} (hA : A.IsSymm) (v w : V n) :
    v ⬝ᵥ A *ᵥ w = A *ᵥ v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq]

lemma deriv_line (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

end

namespace Law

variable {z : Phase} (hg : Law g)
include hg

lemma d_energy (hz : z.1 ∈ sea) (w : Phase) :
    fderiv ℝ (energy g) z w = force g z ⬝ᵥ w.1 + velocity g z ⬝ᵥ w.2 := by
  rw [show w = (w.1, 0) + (0, w.2) by simp, map_add]
  simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  congr 1
  · have e : ((w.1,0) : Phase) = ∑ i, (w.1 i) • ((Pi.single i 1,0) : Phase) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [e, map_sum, dotProduct_comm]
    simp only [map_smul]
    rfl
  · have hv : HasDerivAt (fun t => (g z.1)⁻¹ *ᵥ (z.2 + t • w.2)) ((g z.1)⁻¹ *ᵥ w.2) (0 : ℝ) :=
      (mulVecB (g z.1)⁻¹).hasFDerivAt.comp_hasDerivAt _ (deriv_line z.2 w.2)
    have h := (along_eq ((hasDerivAt_const 0 z.1).prodMk (deriv_line z.2 w.2))
      (x := z) (by simp) ((hg.cd_energy hz).differentiableAt (by decide))).unique
      ((deriv_dot (deriv_line z.2 w.2) hv).div_const 2)
    rw [zero_smul, add_zero, dotProduct_comm w.2, sym_dot (hg.symm hz).inv] at h
    rw [h, velocity]
    ring

/-- Propagation of zero by a scalar linear ODE forced by the drag. -/
lemma propagate (hy : y ≠ 0) (hs : Afloat g y s) (a : ℝ) {f : ℝ → ℝ} (hf : f 0 = 0)
    (hd : ∀ t, Afloat g y t →
      HasDerivAt f (a * drag g (row g y t) * f t) t) :
    f s = 0 := by
  let I := {t | Afloat g y t}
  have hz : 0 ∈ I := hg.afloat hs left_mem_uIcc
  have op : IsOpen I := hg.good.isOpen_life 0 (initial y)
  have pc : IsPreconnected I := hg.good.isPreconnected_life 0 (initial y)
  have good : (ode (Prod.fst ⁻¹' I)
      (fun p : ℝ × ℝ => a * drag g (row g y p.1) * p.2)).Good := by
    refine ode_good (op.preimage continuous_fst) fun p hp => .of_contDiffAt ?_
    have hc := then_cd (show ContDiffAt ℝ ∞ (fun p => (p.1, y)) p from
      contDiffAt_fst.prodMk contDiffAt_const) (hg.cd_row hy hp)
    exact (contDiffAt_const.mul
      ((then_cd hc (hg.cd_drag (hg.mem hp))).of_le (by decide))).mul contDiffAt_snd
  refine good.unique (δ := fun _ => 0) pc ?_ ?_ hz hf hs
  · exact fun t ht => ⟨ht, (hd _ ht).hasDerivWithinAt⟩
  · exact fun t ht => ⟨ht, by simpa using hasDerivWithinAt_const t I 0⟩

end Law

lemma eta_tx (a : ℝ) (x : V 3) : eta 4 *ᵥ tx a x = tx (-a) x := by
  ext i
  cases i using Fin.cases <;> simp [eta, Matrix.mulVec_diagonal]

lemma conormal_dot {θ : V 3} (hθ : rad θ = 1) : conormal θ ⬝ᵥ out θ = 0 := by
  rw [conormal, Rig.tx_dot, out, tx_zero, sp_tx, ← rad_sq, hθ]
  ring

lemma sea_zero : 0 ∈ sea := ⟨by norm_num, by norm_num [radius]⟩

namespace Law

variable (hg : Law g)
include hg

lemma center_radial (θ : V 3) : g 0 *ᵥ out θ = conormal θ := by rw [hg.center, out, eta_tx]; rfl

lemma initial_null (hy : y ≠ 0) : energy g (initial y) = 0 := by
  have hv : (g 0)⁻¹ *ᵥ conormal (dir y) = out (dir y) := by
    rw [← hg.center_radial, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hg.det sea_zero)), Matrix.one_mulVec]
  simp only [energy, initial, velocity, hv, conormal_dot (rad_dir hy), zero_div]

lemma d_energy_field {z : Phase} (hz : z.1 ∈ sea) :
    fderiv ℝ (energy g) z (field g z) = 2 * drag g z * energy g z := by
  rw [hg.d_energy hz, field]
  dsimp only
  rw [dotProduct_smul, dotProduct_add, dotProduct_neg, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (force g z), dotProduct_comm _ z.2, energy]
  simp only [smul_eq_mul]
  ring

lemma null (hy : y ≠ 0) (hs : Afloat g y s) : energy g (row g y s) = 0 := by
  apply hg.propagate hy hs 2 (f := fun t => energy g (row g y t))
  · rw [row_zero, hg.initial_null hy]
  · intro t ht
    rw [← hg.d_energy_field (hg.mem ht).1]
    exact along (hg.dt ht) ((hg.cd_energy (hg.mem ht).1).differentiableAt (by decide))

lemma contact (hy : y ≠ 0) (hs : Afloat g y s) :
    (row g y s).2 ⬝ᵥ (field g (row g y s)).1 = 0 := by
  have h := hg.null hy hs
  rw [energy, div_eq_zero_iff] at h
  unfold field
  dsimp only
  rw [dotProduct_smul, h.resolve_right two_ne_zero, smul_zero]

end Law

/-! ### First variation -/

private lemma interchange {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × E → F} {x : E} (hf : ContDiffAt ℝ 1 f (s,x))
    (hg : ContDiffAt ℝ 1 g (s,x))
    (h : ∀ᶠ p in 𝓝 (s,x), HasDerivAt (fun u => f (u,p.2)) (g p) p.1)
    (v : ℝ × E) :
    HasDerivAt (fun u => fderiv ℝ f (u,x) v) (fderiv ℝ g (s,x) v) s := by
  let add (p : ℝ × (ℝ × E)) := (p.1,x) + p.2
  have he : add (s,0) = (s,x) := add_zero _
  have hc : Tendsto add (𝓝 (s,0)) (𝓝 (s,x)) :=
    he ▸ (continuousAt_fst.prodMk continuousAt_const).add continuousAt_snd
  have ht : HasDerivAt (fun u => fderiv ℝ f (u,x)) (fderiv ℝ g (add (s,0))) s := by
    refine mixed_deriv (x := 0) (f := f ∘ add) (g := g ∘ add)
      (A := fun p => fderiv ℝ g (add p)) ?_ ?_ ?_
    · filter_upwards [hc.eventually h, hc.eventually (hg.eventually (by decide))] with p hp hq
      exact ⟨hp.comp_add_const p.1 p.2.1, hq.differentiableAt_one.hasFDerivAt.comp
        (f := fun z => (p.1,x) + z) p.2 ((hasFDerivAt_id p.2).const_add _)⟩
    · exact (hg.continuousAt_fderiv one_ne_zero).comp_of_eq (by rwa [← he] at hc) he
    · have hi : Tendsto (fun u => (u,x)) (𝓝 s) (𝓝 (s,x)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [hi.eventually (hf.eventually (by decide))] with u hu
      rw [← add_zero (u,x)] at hu
      simpa only [add_zero] using! hu.differentiableAt_one.hasFDerivAt.comp
        (f := fun z => (u,x) + z) 0 ((hasFDerivAt_id (𝕜 := ℝ) 0).const_add _)
  simpa [he] using ht.clm_apply (hasDerivAt_const s v)

def state (g : Rep) (p : ℝ × V 3) := row g p.2 p.1

namespace Law

variable (hg : Law g)
include hg

lemma d_time (hy : y ≠ 0) (hs : Afloat g y s) (a : ℝ) :
    fderiv ℝ (state g) (s,y) (a,0) = a • field g (row g y s) := by
  rw [show ((a,0) : ℝ × V 3) = a • (1,0) by simp, map_smul,
    (along ((hasDerivAt_id' s).prodMk (hasDerivAt_const _ y))
      (g := state g) ((hg.cd_row hy hs).differentiableAt (by decide))).unique (hg.dt hs)]

lemma gauss_init (hy : y ≠ 0) (hs : Afloat g y 0) (v : ℝ × V 3) :
    (row g y 0).2 ⬝ᵥ (fderiv ℝ (state g) (0,y) v).1 = 0 := by
  have h := along_eq ((hasDerivAt_const 0 (0:ℝ)).prodMk (deriv_line y v.2))
    (x := (0,y)) (by simp) (g := state g) ((hg.cd_row hy hs).differentiableAt (by decide))
  have hzero : (fderiv ℝ (state g) (0,y) (0,v.2)).1 = 0 := by
    apply (left_deriv h).unique
    simpa [state, row_zero, initial] using hasDerivAt_const (0 : ℝ) (0 : V 4)
  rw [show v = (v.1,0) + (0,v.2) by simp, map_add, Prod.fst_add, hzero, add_zero,
    hg.d_time hy hs, Prod.smul_fst, dotProduct_smul, hg.contact hy hs, smul_zero]

lemma tangent_gauss {p q : ℝ → Phase} {P Q : Phase}
    (hp : HasDerivAt p P s) (hq : HasDerivAt q Q s)
    (hz : (p s).1 ∈ sea) (heq : q s = field g (p s))
    (he : ∀ᶠ t in 𝓝 s, energy g (p t) = 0 ∧ (p t).2 ⬝ᵥ (q t).1 = 0) :
    (field g (p s)).2 ⬝ᵥ P.1 + (p s).2 ⬝ᵥ Q.1 = drag g (p s) * ((p s).2 ⬝ᵥ P.1) := by
  have h₁ := (along hp ((hg.cd_energy hz).differentiableAt (by decide))).unique
    ((hasDerivAt_const s 0).congr_of_eventuallyEq (he.mono fun _ h => h.1))
  have h₂ := (deriv_dot (right_deriv hp) (left_deriv hq)).unique
    ((hasDerivAt_const s 0).congr_of_eventuallyEq (he.mono fun _ h => h.2))
  rw [hg.d_energy hz] at h₁
  rw [heq, dotProduct_comm P.2] at h₂
  simp only [field, add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul] at h₂ ⊢
  linear_combination h₂ - lapse g (p s) * h₁

/-- Gauss lemma on the family of rays: the momenta pair to zero with the
full variation of the position. -/
lemma gauss (hy : y ≠ 0) (hs : Afloat g y s) (v : ℝ × V 3) :
    (row g y s).2 ⬝ᵥ (fderiv ℝ (state g) (s,y) v).1 = 0 := by
  apply hg.propagate hy hs 1 (f := fun t => (row g y t).2 ⬝ᵥ (fderiv ℝ (state g) (t,y) v).1)
    (hg.gauss_init hy (hg.afloat hs left_mem_uIcc) v)
  intro t ht
  have hp : ContDiffAt ℝ 1 (state g) (t,y) := (hg.cd_row hy ht).of_le (by decide)
  have hq := then_cd hp ((hg.cd_field (hg.mem ht)).of_le (by decide))
  have hi := interchange hp hq ((hg.near hy ht).mono fun _ h => hg.dt h) v
  have hd := deriv_dot (right_deriv (hg.dt ht)) (left_deriv hi)
  let f (r : ℝ) := (t,y) + r • v
  have hf : HasDerivAt f v 0 := deriv_line _ _
  have h0 : f 0 = (t,y) := by simp [f]
  have h := hg.tangent_gauss (along_eq hf h0 hp.differentiableAt_one)
    (along_eq hf h0 hq.differentiableAt_one) (by rw [h0]; exact (hg.mem ht).1) rfl
  rw [h0, show state g (t,y) = row g y t from rfl] at h
  rw [one_mul, ← h]
  · exact hd
  have hm : Tendsto f (𝓝 0) (𝓝 (t,y)) := h0 ▸ hf.continuousAt
  filter_upwards [hm.eventually (hg.near hy ht),
    hm.snd_nhds.eventually (eventually_ne_nhds hy)] with r hr hn
  exact ⟨hg.null hn hr, hg.contact hn hr⟩

lemma orthogonal (hy : y ≠ 0) (hs : Afloat g y s) (a : ℝ) (v : ℝ × V 3) :
    bil (g (row g y s).1) (fderiv ℝ (state g) (s,y) (a,0)).1
      (fderiv ℝ (state g) (s,y) v).1 = 0 := by
  have hm := (hg.mem hs).1
  rw [hg.d_time hy hs, bil, sym_dot (hg.symm hm), Prod.smul_fst, field]
  dsimp only
  rw [velocity, smul_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.det hm)), Matrix.one_mulVec,
    smul_dotProduct, hg.gauss hy hs, smul_zero]

end Law

/-! ### Straight rays -/

/-- The straight model trajectory with momentum. -/
def trace (s : ℝ) (θ : V 3) : Phase := (s • out θ, conormal θ)

def Straight (g : Rep) (s : ℝ) : Prop :=
  |s| < 3 ∧ ∀ θ, rad θ = 1 →
    ∃ c : ℝ, g (s • out θ) *ᵥ out θ = c • conormal θ

variable {θ : V 3}

lemma trace_sea (hs : |s| < 3) (hθ : rad θ = 1) : (trace s θ).1 ∈ sea := by
  constructor
  · simpa [trace, out] using hs
  · simpa [trace, out, radius, sp_smul, rad_smul, hθ] using hs

namespace Law

variable (hg : Law g)
include hg

lemma trace_vel (hs : Straight g s) (hθ : rad θ = 1) :
    (s,trace s θ) ∈ fleet g ∧
      velocity g (trace s θ) = velocity g (trace s θ) 0 • out θ := by
  have hm : s • out θ ∈ sea := trace_sea hs.1 hθ
  let v := velocity g (trace s θ)
  obtain ⟨c,hc⟩ := hs.2 θ hθ
  have he : c • v = out θ := by
    unfold v velocity trace
    dsimp only
    rw [← Matrix.mulVec_smul, ← hc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (hg.det hm)), Matrix.one_mulVec]
  have h1 : c * v 0 = 1 := by simpa [out] using congrFun he 0
  refine ⟨⟨hm, right_ne_zero_of_mul (ne_zero_of_eq_one h1)⟩, ?_⟩
  rw [← he, smul_smul, mul_comm, h1, one_smul]

lemma trace_null (hs : Straight g s) (hθ : rad θ = 1) :
    energy g (trace s θ) = 0 := by
  rw [energy, (hg.trace_vel hs hθ).2, dotProduct_smul]
  simp [trace, conormal_dot hθ]

lemma force_tangent (hs : ∀ᶠ t in 𝓝 s, Straight g t) (hθ : rad θ = 1) (hs' : s ≠ 0)
    (w : V 3) :
    force g (trace s θ) ⬝ᵥ tx (θ ⬝ᵥ w) w = 0 := by
  have h := hs.self_of_nhds
  have hm := trace_sea h.1 hθ
  let y (t : ℝ) := θ + t • w
  have hd : HasDerivAt y w 0 := deriv_line θ w
  have hy : y 0 = θ := by simp [y]
  have hn : θ ≠ 0 := rad_pos_iff.mp (hθ.symm ▸ zero_lt_one)
  have hdir : dir θ = θ := by simp [dir, hθ]
  let f (t : ℝ) : Phase := (s • tx (rad (y t)) (y t), conormal (dir (y t)))
  have hz : f 0 = trace s θ := by simp [f, hy, hdir, hθ, trace, out]
  have hf : HasDerivAt f (s • tx (θ ⬝ᵥ w) w, tx 0 (w - (θ ⬝ᵥ w) • θ)) 0 := by
    have hr := along_eq hd hy ((contDiffAt_rad hn).differentiableAt one_ne_zero)
    have hd' := along_eq hd hy ((contDiffAt_dir hn).differentiableAt one_ne_zero)
    rw [fderiv_rad hn, hdir] at hr
    rw [fderiv_dir hn, hdir, hθ, inv_one, one_smul] at hd'
    exact ((hr.tx hd).const_smul s).prodMk ((hasDerivAt_const 0 (-1)).tx hd')

  have he : ∀ᶠ t in 𝓝 0, energy g (f t) = 0 := by
    have hy' : Tendsto y (𝓝 0) (𝓝 θ) := hy ▸ hd.continuousAt
    have hr : Tendsto (fun t => s * rad (y t)) (𝓝 0) (𝓝 s) := by
      simpa only [Function.comp_def, hθ, mul_one] using
        (tendsto_const_nhds (x := s)).mul ((continuous_rad.tendsto θ).comp hy')
    filter_upwards [hr.eventually hs, hy'.eventually (eventually_ne_nhds hn)] with t ht hnt
    have eq : f t = trace (s * rad (y t)) (dir (y t)) := by
      rw [trace, out, mul_smul, ← tx_smul _ _ (rad (y t)), rad_smul_dir, mul_one]
    rw [eq, hg.trace_null ht (rad_dir hnt)]
  have ee := (along_eq hf hz ((hg.cd_energy hm).differentiableAt (by decide))).unique
    ((hasDerivAt_const 0 0).congr_of_eventuallyEq he)
  rw [hg.d_energy hm, (hg.trace_vel h hθ).2] at ee
  have ort : out θ ⬝ᵥ tx 0 (w - (θ ⬝ᵥ w) • θ) = 0 := by
    rw [out, Rig.tx_dot, tx_zero, sp_tx, dotProduct_sub, dotProduct_smul, ← rad_sq, hθ]
    simp
  rw [smul_dotProduct, ort, smul_zero, add_zero, dotProduct_smul, smul_eq_mul] at ee
  exact (mul_eq_zero.mp ee).resolve_left hs'

lemma force_trace (hs : ∀ᶠ t in 𝓝 s, Straight g t) (hθ : rad θ = 1) :
    force g (trace s θ) = (-force g (trace s θ) 0) • conormal θ := by
  let f (t : ℝ) := force g (trace t θ)
  have hc : ContinuousAt f s :=
    (hg.cd_force (trace_sea hs.self_of_nhds.1 hθ)).continuousAt.comp
      (f := fun t => trace t θ) ((continuousAt_id.smul continuousAt_const).prodMk continuousAt_const)
  have hcf : ContinuousAt (fun t => (-f t 0) • conormal θ) s :=
    ((continuous_apply 0).continuousAt.comp hc).neg.smul continuousAt_const
  suffices he : ∀ᶠ t in 𝓝[≠] s, f t = (-f t 0) • conormal θ from
    tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt hcf.continuousWithinAt he
  have hn : ∀ᶠ t in 𝓝[≠] s, t ≠ 0 := by
    by_cases h : s = 0
    · rw [h]; exact self_mem_nhdsWithin
    exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn, hs.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t ht hs
  have hp : sp (f t) = (-f t 0) • θ := by
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero_iff.mp
    intro w
    have h : f t ⬝ᵥ tx (θ ⬝ᵥ w) w = 0 := hg.force_tangent hs hθ ht w
    rw [dotProduct_comm, Rig.tx_dot, dotProduct_comm w] at h
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination h
  rw [conormal, ← tx_smul, ← hp]
  simp

lemma field_trace (hs : ∀ᶠ t in 𝓝 s, Straight g t) (hθ : rad θ = 1) :
    field g (trace s θ) = (out θ, 0) := by
  obtain ⟨hm,hv⟩ := hg.trace_vel hs.self_of_nhds hθ
  rw [field]
  congr 1
  · rw [hv, lapse, smul_smul, inv_mul_cancel₀ hm.2, one_smul]
  · rw [hg.force_trace hs hθ, drag, show (trace s θ).2 = conormal θ from rfl, smul_smul, mul_neg]
    simp

lemma straight (hy : y ≠ 0) (hs : ∀ t ∈ uIcc 0 s, ∀ᶠ u in 𝓝 t, Straight g u) :
    Afloat g y s ∧ row g y s = trace s (dir y) := by
  have h : (engine g).Sol (fun t => trace t (dir y)) (uIcc 0 s) := by
    intro t ht
    refine ⟨(hg.trace_vel (hs t ht).self_of_nhds (rad_dir hy)).1, ?_⟩
    dsimp only
    rw [hg.field_trace (hs t ht) (rad_dir hy)]
    apply HasDerivAt.hasDerivWithinAt
    simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (out (dir y))).prodMk
      (hasDerivAt_const t (conormal (dir y))))
  have pc : IsPreconnected (uIcc 0 s) := isPreconnected_uIcc
  unfold Afloat row
  rw [show initial y = trace 0 (dir y) by simp [trace, initial]]
  exact ⟨hg.good.lives_of_sol pc h left_mem_uIcc right_mem_uIcc,
    hg.good.eq_of_sol pc h left_mem_uIcc right_mem_uIcc⟩

end Law

lemma abs_bound {t : ℝ} (ht : t ∈ uIcc 0 s) : |t| ≤ |s| := by
  rcases mem_uIcc.mp ht with ht|ht
  · rw [abs_of_nonneg ht.1]
    exact ht.2.trans (le_abs_self _)
  · rw [abs_of_nonpos ht.2]
    exact (neg_le_neg ht.1).trans (neg_le_abs _)

section
open Canvas
variable [Canvas.EmptyAPI]

lemma empty_law : Law emptyMetric where
  cd _ := EmptyAPI.smooth.contDiffAt
  symm h := (EmptyAPI.sliced (h.2.trans Real.pi_gt_three)).isSymm
  det h := (EmptyAPI.sliced (h.2.trans Real.pi_gt_three)).det_ne
  center := emptyMetric_zero

lemma empty_radial (s : ℝ) (θ : V 3) : emptyMetric (s • out θ) *ᵥ out θ = conormal θ := by
  by_cases h : s = 0
  · rw [h, zero_smul, empty_law.center_radial]
  apply smul_right_injective _ h
  dsimp only
  rw [← Matrix.mulVec_smul, EmptyAPI.gauss, Matrix.mulVec_smul, out, eta_tx]
  rfl

lemma empty_straight (hs : |s| < 3) : ∀ᶠ t in 𝓝 s, Straight emptyMetric t :=
  (continuousAt_id.abs.eventually (gt_mem_nhds hs)).mono fun t ht =>
    ⟨ht, fun θ _ => ⟨1, by rw [one_smul, empty_radial]⟩⟩

lemma empty_trace (hy : y ≠ 0) (hs : |s| < 3) :
    Afloat emptyMetric y s ∧ row emptyMetric y s = trace s (dir y) :=
  empty_law.straight hy fun _ ht => empty_straight ((abs_bound ht).trans_lt hs)

end

/-! ## Reparametrization by geodesic radius

Inverting the radius is sensitive near zero. Instead we invert the
signed radius, smooth also at zero.
-/

section
variable (g : Rep)

def breeze (s : ℝ) (y : V 3) := (field g (row g y s)).1

def average (s : ℝ) (y : V 3) : V 4 := ∫ t in (0:ℝ)..1, breeze g (t * s) y

def length (s : ℝ) (y : V 3) := s * radius (average g s y)

def sector (y : V 3) := rad y ∈ Ioo (1/2) 2

/-- Time of intersection with the sphere. -/
def etaTime (x : ℝ) (y : V 3) :=
  Function.invFunOn (fun t => length g t y) (Icc (-2) 2) x

def arc (x : ℝ) (y : V 3) := (row g y (etaTime g x y)).1

/-- Ray chart in Cartesian coordinates. -/
def bow (y : V 3) := arc g (rad y) (dir y)

-- junk at center; for spatial inverse use value 0 there

structure Steady (s : ℝ) (y : V 3) : Prop where
  afloat : Afloat g y s
  pos : 0 < radius (average g s y)
  growing : 0 < deriv (fun t => length g t y) s
  regular : (fderiv ℝ (fun z => (length g z.1 z.2,z.2)) (s,y)).IsInvertible
  close : |length g s y - s| < 0.1

structure Ready : Prop extends Law g where
  steady {s : ℝ} {y : V 3} (hs : s ∈ Icc (-2) 2) (hy : sector y) : Steady g s y

end

lemma segment (s : ℝ) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) : t * s ∈ uIcc 0 s := by
  rw [uIcc_of_le zero_le_one] at ht
  rcases le_total 0 s with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg ht.1 h, mul_le_of_le_one_left h ht.2⟩
  · rw [uIcc_of_ge h]
    exact ⟨by simpa using mul_le_mul_of_nonpos_right ht.2 h, mul_nonpos_of_nonneg_of_nonpos ht.1 h⟩

namespace Law
variable (hg : Law g)
include hg

lemma cd_breeze (hy : y ≠ 0) (hs : Afloat g y s) :
    ContDiffAt ℝ ∞ (fun p => breeze g p.1 p.2) (s,y) :=
  (then_cd (hg.cd_row hy hs) (hg.cd_field (hg.mem hs))).fst

lemma cd_average (hy : y ≠ 0) (hs : Afloat g y s) :
    ContDiffAt ℝ ∞ (fun p => average g p.1 p.2) (s,y) := by
  unfold average
  refine ContDiffAt.integral (x := (s, y)) (n := ∞) (a₀ := fun _ => 0) (b₀ := fun _ => 1)
    (r₀ := fun p => breeze g (p.2 * p.1.1) p.1.2)
    contDiffAt_const contDiffAt_const (fun t ht => ?_) (by decide)
  exact (hg.cd_breeze hy (hg.afloat hs (segment _ ht))).comp
    (f := fun p => (p.2 * p.1.1,p.1.2)) ((s,y),t)
    ((contDiffAt_snd.mul contDiffAt_fst.fst).prodMk contDiffAt_fst.snd)

lemma smul_average (hy : y ≠ 0) (hs : Afloat g y s) :
    s • average g s y = (row g y s).1 := by
  let f (t : ℝ) := (row g y (t * s)).1
  let f' (t : ℝ) := s • breeze g (t * s) y
  have h : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    exact (left_deriv (hg.dt (hg.afloat hs (segment _ ht)))).scomp t
      (by simpa only [one_mul] using (hasDerivAt_id' t).mul_const s)
  have hc : ContinuousOn f' (uIcc 0 1) := by
    intro t ht
    exact ((show ContinuousAt (fun _ => s) t from continuousAt_const).smul
      ((hg.cd_breeze hy (hg.afloat hs (segment _ ht))).continuousAt.comp
       (f := fun r => (r * s, y)) ((continuousAt_id.mul continuousAt_const).prodMk
         continuousAt_const))).continuousWithinAt
  rw [average, ← intervalIntegral.integral_smul]
  simpa only [f, one_mul, zero_mul, row_zero, initial, sub_zero] using!
    intervalIntegral.integral_eq_sub_of_hasDerivAt h hc.intervalIntegrable

lemma radius_row (hy : y ≠ 0) (hs : Afloat g y s) (hn : 0 ≤ s) :
    radius (row g y s).1 = length g s y := by
  rw [← hg.smul_average hy hs, radius, sp_smul, rad_smul, abs_of_nonneg hn]
  rfl

end Law

lemma sector.ne (hy : sector y) : y ≠ 0 :=
  rad_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans hy.1)

lemma sector.near (hy : sector y) : ∀ᶠ z in 𝓝 y, sector z :=
  (continuous_rad.tendsto y) (isOpen_Ioo.mem_nhds hy)

lemma sector_dir (hy : y ≠ 0) : sector (dir y) := by
  rw [sector, rad_dir hy]; constructor <;> norm_num

namespace Ready
open scoped DecArith

variable (hg : Ready g) {x : ℝ}
include hg

lemma cd_length (hs : s ∈ Icc (-2) 2) (hy : sector y) :
    ContDiffAt ℝ ∞ (fun p => length g p.1 p.2) (s,y) :=
  contDiffAt_fst.mul <| then_cd (hg.toLaw.cd_average hy.ne (hg.steady hs hy).afloat)
    (cd_radius (hg.steady hs hy).pos)

lemma cd_fixed (hs : s ∈ Icc (-2) 2) (hy : sector y) :
    ContDiffAt ℝ ∞ (fun t => length g t y) s :=
  (hg.cd_length hs hy).comp (f := fun t => (t,y)) s
    (contDiffAt_id.prodMk contDiffAt_const)

lemma continuousOn_fixed (hy : sector y) :
    ContinuousOn (fun t => length g t y) (Icc (-2) 2) :=
  fun _ ht => (hg.cd_fixed ht hy).continuousAt.continuousWithinAt

lemma strict (hy : sector y) :
    StrictMonoOn (fun t => length g t y) (Icc (-2) 2) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) (hg.continuousOn_fixed hy)
    fun _ ht => (hg.steady (interior_subset ht) hy).growing

lemma eta_left (hs : s ∈ Icc (-2) 2) (hy : sector y) :
    etaTime g (length g s y) y = s :=
  (hg.strict hy).injOn.leftInvOn_invFunOn hs

lemma eta_spec (hx : |x| < 1.9) (hy : sector y) :
    etaTime g x y ∈ Ioo (-2) 2 ∧ length g (etaTime g x y) y = x := by
  have h : (-2:ℝ) ≤ 2 := by norm_num
  have hx' : x ∈ Ioo (length g (-2) y) (length g 2 y) := by
    have hl := abs_lt.mp (hg.steady (left_mem_Icc.mpr h) hy).close
    have hr := abs_lt.mp (hg.steady (right_mem_Icc.mpr h) hy).close
    have := abs_lt.mp hx
    constructor
    · darith [hl.2, this.1]
    · darith [hr.1, this.2]
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo h (hg.continuousOn_fixed hy) hx'
  rw [hg.eta_left (Ioo_subset_Icc_self ht) hy]
  exact ⟨ht,rfl⟩

lemma cd_eta (hx : |x| < 1.9) (hy : sector y) :
    ContDiffAt ℝ ∞ (fun z => etaTime g z.1 z.2) (x,y) := by
  let F (z : ℝ × V 3) := (length g z.1 z.2,z.2)
  let G (z : ℝ × V 3) := (etaTime g z.1 z.2,z.2)
  let p := G (x,y)
  have hp : p.1 ∈ Ioo (-2) 2 := (hg.eta_spec hx hy).1
  have he : F p = (x,y) := Prod.ext (hg.eta_spec hx hy).2 rfl
  have hs := Ioo_subset_Icc_self hp
  have hl : ∀ᶠ z in 𝓝 p, G (F z) = z := by
    filter_upwards [(continuousAt_fst (p := p)).eventually (isOpen_Ioo.mem_nhds hp),
      (continuousAt_snd (p := p)).eventually hy.near] with z hz hz'
    exact Prod.ext (hg.eta_left (Ioo_subset_Icc_self hz) hz') rfl
  have hc : ContDiffAt ℝ ∞ F p := (hg.cd_length hs hy).prodMk contDiffAt_snd
  have hr := (hc.tendsCAt (l := pure ())).inverse (g := fun _ => G)
    (by decide) (hg.steady hs hy).regular (tendsto_snd.eventually hl) hl
  rw [← he]
  exact hr.contDiffAt.fst

lemma eta_ok (hx : |x| < 1.9) (hy : sector y) : Steady g (etaTime g x y) y :=
  hg.steady (Ioo_subset_Icc_self (hg.eta_spec hx hy).1) hy

lemma radius_arc (hx : |x| < 1.9) (hn : 0 ≤ x) (hy : sector y) :
    radius (arc g x y) = x := by
  have he := (hg.eta_spec hx hy).2
  have hs := hg.eta_ok hx hy
  have hpos : 0 ≤ etaTime g x y := nonneg_of_mul_nonneg_left (he.ge.trans' hn) hs.pos
  exact (hg.toLaw.radius_row hy.ne hs.afloat hpos).trans he

lemma radius_bow (hy : y ≠ 0) (hx : |rad y| < 1.9) : radius (bow g y) = rad y :=
  hg.radius_arc hx (rad_nonneg _) (sector_dir hy)

lemma cd_key (hy : y ≠ 0) (hx : |rad y| < 1.9) :
    ContDiffAt ℝ ∞ (fun z => (etaTime g (rad z) (dir z), dir z)) y := by
  have hk := then_cd ((contDiffAt_rad hy).prodMk (contDiffAt_dir hy))
    (hg.cd_eta hx (sector_dir hy))
  exact hk.prodMk (contDiffAt_dir hy)

lemma cd_bow (hy : y ≠ 0) (hx : |rad y| < 1.9) :
    ContDiffAt ℝ ∞ (bow g) y := by
  have hs := sector_dir hy
  exact (then_cd (hg.cd_key hy hx) (hg.toLaw.cd_row hs.ne (hg.eta_ok hx hs).afloat)).fst

lemma orthogonal_bow (hy : y ≠ 0) (hx : |rad y| < 1.9) (w : V 3) :
    bil (g (bow g y)) (fderiv ℝ (bow g) y (dir y)) (fderiv ℝ (bow g) y w) = 0 := by
  let k (z : V 3) := (etaTime g (rad z) (dir z), dir z)
  let D := fderiv ℝ k y
  have dk : HasFDerivAt k D y := ((hg.cd_key hy hx).differentiableAt (by decide)).hasFDerivAt
  have hd : (D (dir y)).2 = 0 := by
    have h := dk.snd.fderiv
    change fderiv ℝ dir y = _ at h
    change ((ContinuousLinearMap.snd ℝ ℝ (V 3)).comp D) (dir y) = 0
    rw [← h, fderiv_dir hy, ← rad_sq, rad_dir hy]
    simp
  have hs := sector_dir hy
  have ha := (hg.eta_ok hx hs).afloat
  have dc : DifferentiableAt ℝ (state g) (k y) :=
    (hg.toLaw.cd_row hs.ne ha).differentiableAt (by decide)
  have de (v : V 3) :
      fderiv ℝ (bow g) y v = (fderiv ℝ (state g) (k y) (D v)).1 := by
    have h := (dc.hasFDerivAt.comp y dk).fst.fderiv
    change fderiv ℝ (bow g) y = _ at h
    rw [h]
    rfl
  rw [de, de, show D (dir y) = ((D (dir y)).1,0) from Prod.ext rfl hd]
  exact hg.toLaw.orthogonal hs.ne ha _ _

lemma straight_bow (hy : y ≠ 0) (hx : rad y ∈ Icc (-2) 2)
    (hs : ∀ t ∈ uIcc 0 (rad y), ∀ᶠ u in 𝓝 t, Straight g u) :
    bow g y = tx (rad y) y := by
  have h := sector_dir hy
  obtain ⟨ha,he⟩ := hg.toLaw.straight h.ne hs
  have hrow : (row g (dir y) (rad y)).1 = tx (rad y) y := by
    have hd : dir (dir y) = dir y := by rw [dir, rad_dir hy, inv_one, one_smul]
    rw [he, hd, trace, out, ← tx_smul, mul_one, rad_smul_dir]
  have hl := hg.toLaw.radius_row h.ne ha (rad_nonneg _)
  rw [hrow, radius, sp_tx] at hl
  have heta : etaTime g (rad y) (dir y) = rad y := by
    nth_rw 1 [hl]
    exact hg.eta_left hx h
  rw [bow, arc, heta, hrow]

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Pilot
