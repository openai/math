module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Tip.Diamond
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManProd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsManMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Moving normal neighborhoods; an exponential device
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Lor
attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

@[expose] public section
open SmoothBranching.Extensions

def Exp (g : Lor (flat 4)) (U : Set X) (x v : X) : X := g.exp U ⟨x, v⟩
def Log (g : Lor (flat 4)) (U : Set X) (x y : X) : X := (g.log U x y).vec

section
variable {g h : Lor (flat 4)} {U W : Set X} {x y v : X}

lemma Exp_Log (n : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    Exp g U x (Log g U x y) = y := n.exp_log hx hy

lemma lives_Log (n : g.Normal U) (hx : x ∈ U) (hy : y ∈ U) :
    g.Lives U ⟨x, Log g U x y⟩ 1 := n.lives_log hx hy

lemma Log_Exp (n : g.Normal U) (h : g.Lives U ⟨x, v⟩ 1) :
    Log g U x (Exp g U x v) = v :=
  congrArg Tangent.vec (n.log_exp h)

variable [GeoCore]

lemma Exp_zero (r : g.Regular 2 U) (hx : x ∈ U) :
    Exp g U x 0 = x := r.exp_zero hx

lemma Log_self (n : g.Normal U) (hx : x ∈ U) :
    Log g U x x = 0 := congrArg Tangent.vec (n.log_self hx)

private lemma cdExp (r : g.Regular 2 U) (h : g.Lives U ⟨x, v⟩ 1) :
    ContDiffAt ℝ 1 (Exp g U x) v :=
  have a : ContDiffAt ℝ 1 (Function.uncurry (Exp g U)) (x, v) :=
    (cdAt_iff_contDiffAt (flat 4 ×ᵐ flat 4) (flat 4)).mp
      ((h.cdAt_exp (k := 1) r le_rfl (by decide)).comp _ (Tip.cdAt_phase (x,v)))
  a.comp v (contDiffAt_const.prodMk contDiffAt_id)

private lemma jac_radial (r : g.Regular 2 U) {t : ℝ} (h : g.Lives U ⟨x, v⟩ t) :
    jacmat (Exp g U x) (t • v) *ᵥ v = (g.flow U ⟨x, v⟩ t).vec := by
  have d : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id' t).smul_const v
  rw [jacmat_mulVec]
  refine HasDerivAt.unique ((cdExp r h.smul_one).differentiableAt one_ne_zero
    |>.hasFDerivAt.comp_hasDerivAt t d) ?_
  exact (Tip.deriv_flow r h).1.congr_of_eventuallyEq <|
    (h.eventually_time r).mono fun s hs => hs.exp_smul r

lemma jac_Exp (r : g.Regular 2 U) (hx : x ∈ U) : jacmat (Exp g U x) 0 = 1 := by
  refine ext_of_mulVec_single ?_
  intro v
  rw [one_mulVec]
  simpa using jac_radial (x := x) (v := Pi.single v 1) r (r.lives_zero hx)

lemma gauss_Exp [NormalAPI] (n : g.Normal U) (h : g.Lives U ⟨x, v⟩ 1) (w : X) :
    bil (Coord.pullback (Exp g U x) g.mat v) v w = bil (g.mat x) v w := by
  let E := Exp g U x
  let A := jacmat E v
  have log_rev : (g.log U (E v) x).vec = -(A *ᵥ v) := by
    have J : A *ᵥ v = (g.flow U ⟨x,v⟩ 1).vec := by simpa using jac_radial n.toRegular h
    rw [J]
    simpa [E, Exp, exp] using congrArg Tangent.vec (Tip.log_pos_pos n h h.zero)
  let a (t : ℝ) := v + t • w
  have da : HasDerivAt a w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v
  have az : a 0 = v := by simp [a]
  have d : HasDerivAt (E ∘ a) (A *ᵥ w) 0 :=
    by rw [show A = jacmat E _ from rfl, jacmat_mulVec, ← az]
       exact ((cdExp n.toRegular (az.symm ▸ h)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _ da
  have f := Tip.deriv_world_right n h.base_mem (by rw [Function.comp_apply, az]; exact h.pos_mem) d
  rw [Function.comp_apply, az, log_rev, bil_neg_left, neg_neg] at f
  rw [Coord.pullback, bil_pull]
  refine f.unique ?_
  have sym : (g.mat x).IsSymm := (n.good _ h.base_mem).isSymm
  have b := ((hasDerivAt_const _ (g.mat x)).bil da da).div_const 2
  rw [az, zero_bil, zero_add, bil_comm sym w, add_self_div_two] at b
  refine b.congr_of_eventuallyEq ?_
  have t : Tendsto a (𝓝 0) (𝓝 v) := az ▸ da.continuousAt
  have l := (Tip.continuous_phase.continuousAt.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds t)).eventually (h.eventually_phase n.toRegular)
  filter_upwards [l] with s hs
  change bil (g.mat x) (Log g U x (E (a s))) (Log g U x (E (a s))) / _ = _
  rw [Log_Exp n hs]

omit [GeoCore] in
private lemma exp_scale {M : Mfd 4} (k : Lor M) (U : Set M) {r : ℝ} (hr : r ≠ 0) :
    (k.scale r).exp U = k.exp U := by
  have a : M.HasCovWithinAt (k.scale r).mat = M.HasCovWithinAt k.mat := by
    have e : M.pchrist (k.scale r).mat = M.pchrist k.mat := by
      funext x v w
      rw [Mfd.pchrist, Mfd.pchrist, Lor.scale_mat, Mfd.inChart_smul, Coord.christApply_smul hr]
    funext c v u w s t
    exact propext ⟨fun h => ⟨h.1, e ▸ h.2⟩, fun h => ⟨h.1, e.symm ▸ h.2⟩⟩
  unfold exp pos flow geoEvolution GeoOn
  rw [a]

lemma Exp_map {r : ℝ} (hr : 0 < r) (rg : g.Regular 2 U) (rh : h.Regular 2 W) {f : X → X}
    (i : g.LocalIso (h.scale r) 1 U W f) (l : g.Lives U ⟨x, v⟩ 1) :
    f (Exp g U x v) = Exp h W (f x) (jacmat f x *ᵥ v) := by
  unfold Exp
  rw [i.map_exp rg (rh.scale hr) l, exp_scale _ _ hr.ne']
  rfl

end

/-- Family with local sliced limits and common normal region. -/
structure Region (l : Filter ℕ) (G : ℕ → Field) (g : Field) (U : Set X) : Prop extends
    Tip.NormalLimit l (fun i => ofSlice (G i)) (ofSlice g) U where
  slice {x} : x ∈ U → Sliced (g x)
  slices : ∀ᶠ i in l, ∀ x ∈ U, Sliced (G i x)

variable {l : Filter ℕ} {G : ℕ → Field} {g : Field} {U : Set X} {p : X}

namespace Region
variable [GeoAPI] [GeoConvergenceAPI]

lemma get (t : ∀ᶠ x in 𝓝 p, TendsCAt 5 l G g x ∧ Sliced (g x))
    (s : ∀ᶠ z in l ×ˢ 𝓝 p, Sliced (G z.1 z.2)) (u : U ∈ 𝓝 p) :
    ∃ W ⊆ U, Region l G g W ∧ p ∈ W := by
  obtain ⟨I, i, V, v, m⟩ := mem_prod_iff.mp <| s.and
    (t.self_of_nhds.1.eventually_contDiffAt (k := 2) (by decide) (by decide))
  obtain ⟨A, a, o, pA⟩ := mem_nhds_iff.mp (inter_mem u (inter_mem v t))
  have h : Tip.SmoothLimit l (fun i => ofSlice (G i)) (ofSlice g) A := {
    reg := regular_ofSlice (fun _ hx => (a hx).2.2.2) o <|
      fun _ hx => (a hx).2.2.1.contDiffAt.contDiffWithinAt
    tends := fun hx => (a hx).2.2.1
    eventually_reg := by
      filter_upwards [i] with j hj
      exact regular_ofSlice (fun x hx => (@m (j,x) ⟨hj, (a hx).2.1⟩).1) o <|
        fun x hx => (@m (j,x) ⟨hj, (a hx).2.1⟩).2.contDiffWithinAt }
  obtain ⟨W, w, n, hw⟩ := h.exists_normal pA
  refine ⟨W, fun _ hx => (a (w hx)).1, ⟨n, fun hx => (a (w hx)).2.2.2, ?_⟩, hw⟩
  filter_upwards [i] with j hj
  exact fun x hx => (@m (j,x) ⟨hj, (a (w hx)).2.1⟩).1

lemma log_tends (n : Region l G g U) (hp : p ∈ U) :
    TendsCAt 4 l (fun i => Function.uncurry (Log (ofSlice (G i)) U))
      (Function.uncurry (Log (ofSlice g) U)) (p, p) := n.log_vec hp hp

lemma exp_tends (n : Region l G g U) (hp : p ∈ U) :
    TendsCAt 4 l (fun i => Function.uncurry (Exp (ofSlice (G i)) U))
      (Function.uncurry (Exp (ofSlice g) U)) (p, (0 : X)) :=
  n.exp_coord (lives_zero_vec _ hp _)

lemma lives (n : Region l G g U) (hp : p ∈ U) :
    ∀ᶠ z in l ×ˢ 𝓝 (p, (0 : X)), (ofSlice (G z.1)).Lives U ⟨z.2.1, z.2.2⟩ 1 :=
  (tendsto_id.prodMap (Tip.continuous_phase.tendsto (p, 0))).eventually
    (n.exp (lives_zero_vec _ hp _)).1

omit [GeoAPI] in
lemma exp_more (n : Region l G g U) (t : ∀ x ∈ U, TendsCAt 9 l G g x)
    {x v} (h : (ofSlice g).Lives U ⟨x, v⟩ 1) :
    TendsCAt 8 l (fun i => Function.uncurry (Exp (ofSlice (G i)) U))
      (Function.uncurry (Exp (ofSlice g) U)) (x, v) := by
  have rg : (ofSlice g).Regular (8+1) U :=
    regular_ofSlice (fun _ hx => n.slice hx) n.reg.isOpen fun _ hx =>
      (t _ hx).contDiffAt.contDiffWithinAt
  have d := (h.flow_limit rg (by decide) (by decide) n.eventually_reg
    (fun _ hx => tendsto_snd.eventually (rg.isOpen.eventually_mem hx))
    (fun _ hx a _ => by
      simp only [Mfd.inChart_flat _ a]
      exact t _ hx)).2
  have c : CdAt (flat 4 ×ᵐ flat 4) line 8 (fun _ => 1) (x, v) := cdAt_const
  have a := (((Tip.cdAt_phase _).prodMk c).tendsMCAt.andThen d).post
    (Tangent.cd_base _ reg_flat _)
  exact (tendsMCAt_iff_tendsCAt (flat 4 ×ᵐ flat 4) (flat 4)).mp a

end Region

/-- Exponential coordinates for the device. Log uses a shortest velocity,
so once we're inside a uniform injectivity radius it is unambiguous even
when computed in a smaller region. No property is used if no minimum exists. -/
def Cell.device (c : Cell) : Device where
  exp := Exp c.lor c.U
  log x y := Classical.epsilon fun v => Exp c.lor c.U x v = y ∧
    ∀ w, Exp c.lor c.U x w = y → ‖v‖ ≤ ‖w‖
  δ := 1 / 16

structure Gallery (c : Cell) (l : Filter ℕ) (w : Window) (p : X) (U : Set X) : Prop extends
    Region l (w.localize c) w.g U where
  base : p ∈ U
  pos : ∀ᶠ i in l, 0 < w.L i
  into : ∀ᶠ i in l, MapsTo (w.shift i + ·) U c.U
  ok : c.Regular
  higher : ∀ x ∈ U, TendsCAt 9 l (w.localize c) w.g x

lemma Window.localize_apply (w : Window) (c : Cell) (i : ℕ) (x : X) :
    w.localize c i x = (w.L i ^ 2)⁻¹ • c.g (w.shift i + x) := rfl

lemma jac_const_add (f : X → X) (a x : X) :
    jacmat (fun y => a + f y) x = jacmat f x := by
  refine ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, jacmat_mulVec, fderiv_const_add]

namespace Gallery

variable {c : Cell} {w : Window}
variable [GeoAPI] [GeoConvergenceAPI]

lemma get (r : c.Regular) (h : w.Good c l p) :
    ∃ U, Gallery c l w p U := by
  obtain ⟨I, i, A, a, ma⟩ := mem_prod_iff.mp h.2.1
  have s : ∀ᶠ z in l ×ˢ 𝓝 p, Sliced (w.localize c z.1 z.2) := by
    filter_upwards [tendsto_fst.eventually h.1, h.2.1] with z L hz
    exact (r.2 _ hz).smul (inv_pos.mpr (pow_pos L 2))
  obtain ⟨U, u, n, hu⟩ := Region.get
    (h.2.2.mono fun _ hx => ⟨hx.1.of_le (by decide), hx.2⟩) s (inter_mem a h.2.2)
  exact ⟨U, n, hu, h.1, (eventually_mem_set.mpr i).mono fun j hj x hx => @ma (j,x) ⟨hj, (u hx).1⟩,
    r, fun x hx => (u hx).2.1.of_le (by decide)⟩

local notation "G" => fun i => ofSlice (w.localize c i)
local notation "S" => w.shift

lemma transport (n : Gallery c l w p U) :
    ∀ᶠ z in l ×ˢ 𝓝 (p, (0 : X)),
      c.device.exp (S z.1 + z.2.1) z.2.2 = S z.1 + Exp (G z.1) U z.2.1 z.2.2 := by
  filter_upwards [tendsto_fst.eventually n.pos, tendsto_fst.eventually n.into,
    tendsto_fst.eventually n.eventually_reg, n.lives n.base] with ⟨i,x,v⟩ L m r h
  have s := inv_pos.mpr (pow_pos L 2)
  have j (y : X) : jacmat (S i + ·) y = 1 := (jac_const_add id _ _).trans jacmat_id
  have J (y : X) : jac (flat 4) (flat 4) (S i + ·) y = 1 := j y
  have e : (G i).LocalIso (c.lor.scale ((w.L i ^ 2)⁻¹)) 1 U c.U (S i + ·) := {
    isOpen := r.isOpen
    mapsTo := m
    cd := (cdOn_iff_contDiffOn (flat 4) (flat 4)).mpr (contDiff_const.add contDiff_id).contDiffOn
    det := fun y _ => by rw [J y, det_one]; exact one_ne_zero
    cone := fun y _ => by rw [J y, Cone.pull_one]; exact (Cone.ofSlice_smul s _).symm }
  have h := Exp_map s r (n.ok.1.of_le (by decide)) e h
  rw [j, one_mulVec] at h
  exact h.symm

lemma unique (n : Gallery c l w p U) :
    ∀ᶠ z in l ×ˢ 𝓝 (p, (0 : X)), let x := S z.1 + z.2.1;
      c.device.log x (c.device.exp x z.2.2) = z.2.2 := by
  obtain ⟨I, i, K, k, h⟩ := mem_prod_iff.mp (n.transport.and (n.lives n.base))
  rw [nhds_prod_eq] at k
  obtain ⟨A, a, B, b, u⟩ := mem_prod_iff.mp k
  obtain ⟨r, rp, b⟩ := Metric.mem_nhds_iff.mp b
  rw [nhds_prod_eq]
  filter_upwards [tendsto_fst i, tendsto_fst.eventually n.eventually_normal,
    tendsto_snd (prod_mem_prod a (Metric.ball_mem_nhds _ rp))] with ⟨j,x,v⟩ hj N hx
  have inj : InjOn (c.device.exp (S j + x)) (Metric.ball 0 r) := by
    intro w hw z hz e
    have W := @h (j,x,w) ⟨hj, u ⟨hx.1, b hw⟩⟩
    have Z := @h (j,x,z) ⟨hj, u ⟨hx.1, b hz⟩⟩
    have q := add_left_cancel ((W.1.symm.trans e).trans Z.1)
    exact (Log_Exp N W.2).symm.trans ((congrArg _ q).trans (Log_Exp N Z.2))
  let f := c.device.exp (S j + x)
  let P w := f w = f v ∧ ∀ z, f z = f v → ‖w‖ ≤ ‖z‖
  have eq w (e : f w = f v) (l : ‖w‖ ≤ ‖v‖) : w = v :=
    inj (mem_ball_zero_iff.mpr (l.trans_lt (mem_ball_zero_iff.mp hx.2))) hx.2 e
  have hp : ∃ w, P w := ⟨v, rfl, fun z e =>
    (le_total ‖v‖ ‖z‖).elim id fun hz => le_of_eq (congrArg norm (eq z e hz).symm)⟩
  have H := Classical.epsilon_spec hp
  exact eq _ H.1 (H.2 _ rfl)

lemma short (n : Gallery c l w p U) :
    ∀ᶠ z in l ×ˢ 𝓝 (p, p), let x := S z.1 + z.2.1; let y := S z.1 + z.2.2;
      c.device.exp x (c.device.log x y) = y ∧
      c.device.log x y = Log (G z.1) U z.2.1 z.2.2 := by
  have t := (n.log_tends n.base).tendsto
  simp only [Function.uncurry, Log_self n.normal n.base] at t
  have a := tendsto_fst.prodMk (tendsto_snd.fst_nhds.prodMk_nhds t)
  have b := n.reg.isOpen.eventually_mem n.base
  filter_upwards [tendsto_fst.eventually n.eventually_normal, a.eventually n.unique,
    a.eventually n.transport, tendsto_snd.fst_nhds.eventually b, tendsto_snd.snd_nhds.eventually b]
    with z N q e x y
  dsimp at q e ⊢
  rw [Exp_Log N x y] at e
  rw [e] at q
  rw [q, e]
  exact ⟨rfl, rfl⟩

end Gallery

/-! ### First-order estimates -/
namespace Region
variable [GeoAPI] [GeoConvergenceAPI] (r : Region l G g U) (hp : p ∈ U)
include r hp

lemma jac_Log : jacmat (Log (ofSlice g) U p) p = 1 := by
  have d : DifferentiableAt ℝ (Log (ofSlice g) U p) p :=
    ((r.log_tends hp).contDiffAt.comp p (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by decide)
  have e : Exp (ofSlice g) U p ∘ Log (ofSlice g) U p =ᶠ[𝓝 p] id :=
    (r.reg.isOpen.eventually_mem hp).mono fun _ => Exp_Log r.normal hp
  have c := cdExp r.reg₂ (lives_Log r.normal hp hp)
  have J := e.jacmat_eq
  rwa [jacmat_comp (c.differentiableAt one_ne_zero) d,
    Log_self r.normal hp, jac_Exp r.reg₂ hp, one_mul, jacmat_id] at J

variable {ι : Type} {L : Filter ι} {n : ι → ℕ} {x y : ι → X}

private lemma log1 (hn : Tendsto n L l) (hx : Tendsto x L (𝓝 p)) :
    TendsCAt 1 L (fun i => Log (ofSlice (G (n i))) U (x i)) (Log (ofSlice g) U p) p :=
  ((tendsCAt_const hx).prodMk tendsCAt_id).andThen
    (((r.log_tends hp).reindex hn).of_le (by decide))

lemma log_error (hn : Tendsto n L l) (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 p))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in L, ‖Log (ofSlice (G (n i))) U (x i) (y i) - (y i - x i)‖ ≤ ε * ‖y i - x i‖ := by
  filter_upwards [hn.eventually r.eventually_normal, hx.eventually (r.reg.isOpen.eventually_mem hp),
    ((r.log1 hp hn hx).isLittleO hx hy).bound he] with i N xi h
  rwa [Log_self N xi, sub_zero, ← jacmat_mulVec, r.jac_Log hp, one_mulVec] at h

lemma log_slope (hn : Tendsto n L l) (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 p))
    {c : ι → ℝ} {v : X} (t : Tendsto (fun i => c i • (y i - x i)) L (𝓝 v)) :
    Tendsto (fun i => c i • Log (ofSlice (G (n i))) U (x i) (y i)) L (𝓝 v) := by
  have h := (r.log1 hp hn hx).tendsto_smul_sub hx hy t
  rw [← jacmat_mulVec, r.jac_Log hp, one_mulVec] at h
  apply h.congr'
  filter_upwards [hn.eventually r.eventually_normal, hx.eventually (r.reg.isOpen.eventually_mem hp)]
    with i N xi
  rw [Log_self N xi, sub_zero]

lemma exp_slope (hn : Tendsto n L l) (hx : Tendsto x L (𝓝 p)) (hy : Tendsto y L (𝓝 0))
    {c : ι → ℝ} {v : X} (t : Tendsto (fun i => c i • y i) L (𝓝 v)) :
    Tendsto (fun i => c i • (Exp (ofSlice (G (n i))) U (x i) (y i) - x i)) L (𝓝 v) := by
  have d : TendsCAt 1 L (fun i => Exp (ofSlice (G (n i))) U (x i)) (Exp (ofSlice g) U p) 0 :=
    ((tendsCAt_const hx).prodMk tendsCAt_id).andThen
      (((r.exp_tends hp).reindex hn).of_le (by decide))
  have h := d.tendsto_smul_sub (c := c) tendsto_const_nhds hy (by simpa using t)
  rw [← jacmat_mulVec, jac_Exp r.reg₂ hp, one_mulVec] at h
  apply h.congr'
  filter_upwards [hn.eventually r.eventually_reg, hx.eventually (r.reg.isOpen.eventually_mem hp)]
    with i N xi
  rw [Exp_zero N xi]

end Region

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
