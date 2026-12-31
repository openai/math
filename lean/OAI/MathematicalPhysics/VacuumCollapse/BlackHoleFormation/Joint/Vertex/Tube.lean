module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Region
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Boost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsTensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Moving normal tubes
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

def frameMetric (c : Cell) (b : ℕ → Frame) (i : ℕ) := (b i).metric c c.device
def project (c : Cell) (w : Window) (b : ℕ → Frame) (i : ℕ) (x : X) :=
  (b i).emit c.device x - w.shift i

structure Track (c : Cell) (l : Filter ℕ) (w : Window) (p : X) (b : ℕ → Frame) : Prop where
  valid : ∀ᶠ i in l, (b i).Valid c
  center : Tendsto (fun i => (b i).p - w.shift i) l (𝓝 p)

variable (c : Cell) (l : Filter ℕ) (w : Window) (p : X) (b : ℕ → Frame) (m : Field)
  (P : X → X) (U : Set X)

local notation "S" => w.shift
local notation "d" => c.device
local notation "M" => frameMetric c b
local notation "F" => project c w b
local notation "e" => fun i => Frame.emit d (b i)

structure Tube : Prop extends Track c l w p b, Region l M m U where
  mink : m 0 = eta 4
  dead : Tendsto (fun i => (b i).A) l (𝓝 0) → m = fun _ => eta 4
  zero : P 0 = p
  proj : ∀ᶠ x in 𝓝 0, TendsCAt 5 l F P x
  mem : (0 : X) ∈ U
  origin : ∀ᶠ i in l, e i 0 = (b i).p ∧ jacmat (e i) 0 = (b i).A
  iso : ∀ᶠ i in l,
    (ofSlice (M i)).IsoEmb (c.lor.scale (((b i).len ^ 2)⁻¹)) 1 U c.U (e i)
  left : ∀ᶠ i in l, LeftInvOn ((b i).read d) (e i) U

variable {c l w p b m P U} {u : Ultrafilter ℕ} {W : Set X}

lemma jac_mulVec (A : Matrix4) (x : X) : jacmat (A *ᵥ ·) x = A := by
  apply (matCL 4 4).injective
  rw [matCL_jacmat]
  exact (matCL 4 4 A).hasFDerivAt.fderiv

lemma Track.limit (t : Track c u w p b) : ∃ A, Tendsto (fun i => (b i).A) u (𝓝 A) :=
  Boost.limit (t.valid.mono fun _ h => h.height)

namespace Tube
open SmoothBranching.Extensions

section Velocity

variable [GeoAPI] [GeoConvergenceAPI]
variable (s : Gallery c u w p U) (t : Track c u w p b)
include s t

local notation "q" => (fun i => Frame.p (b i) - S i)
local notation "E" => (fun i => Exp (ofSlice (w.localize c i)) U (q i))
local notation "E₀" => Exp (ofSlice w.g) U p

omit [GeoAPI] [GeoConvergenceAPI] in
private lemma points : ∀ᶠ i in u, q i ∈ U :=
  t.center.eventually (s.reg.isOpen.eventually_mem s.base)

private lemma vel :
    ∀ᶠ v in 𝓝 0, TendsCAt 8 u E E₀ v ∧ E₀ v ∈ U := by
  have a := (lives_zero_vec (ofSlice w.g) s.base 1).eventually_phase s.reg₂
  have k : Continuous (fun v : X => (⟨p,v⟩ : Tangent (flat 4))) :=
    Tip.continuous_phase.comp (continuous_const.prodMk continuous_id)
  filter_upwards [(k.tendsto 0).eventually a] with v h
  exact ⟨((tendsCAt_const t.center).prodMk tendsCAt_id).andThen (s.exp_more s.higher h),
    h.pos_mem⟩

local notation "a" => fun i => Frame.A (b i)
local notation "g" => fun i => Coord.pullback (E i) (w.localize c i)
local notation "r" => fun i => Frame.len (b i) / w.L i

omit [GeoConvergenceAPI] in
private lemma vel_center :
    ∀ᶠ i in u, g i 0 = w.localize c i (q i) ∧ (a i).det ≠ 0 ∧ r i ≠ 0 ∧
      pull (g i 0) (a i) = r i ^ 2 • eta 4 := by
  filter_upwards [s.eventually_reg, points s t, s.pos, t.valid] with i N Q L B
  have z : g i 0 = w.localize c i (q i) := by
    dsimp only
    rw [Coord.pullback, Exp_zero N Q, jac_Exp N Q, pull_one]
  refine ⟨z, B.det, (div_pos B.positive L).ne', ?_⟩
  have h : pull (c.g (b i).p) (a i) = (b i).len ^ 2 • eta 4 :=
    congrArg Cone.g B.cone
  dsimp only at z h
  rw [z, Window.localize_apply, add_sub_cancel, smul_pull, h, smul_smul,
    mul_comm, div_pow, div_eq_mul_inv]

variable {A : Matrix4}

private lemma boosted [NormalAPI] (tA : Tendsto a u (𝓝 A)) :
    ∃ m : Field, m 0 = eta 4 ∧ (A = 0 → ∀ x, m x = eta 4) ∧
      ∀ᶠ x in 𝓝 0, TendsCAt 5 u
        (fun i y => (r i ^ 2)⁻¹ • pull (g i (a i *ᵥ y)) (a i)) m x := by
  refine Boost.stable (g₀ := Coord.pullback E₀ w.g) (by decide) ?_ ?_ ?_ tA
    ((vel_center s t).mono fun _ => And.right)
  · filter_upwards [vel s t] with v hv
    exact ((s.higher _ hv.2).of_le (by decide)).coord_pullback hv.1
  · rw [Coord.pullback, Exp_zero s.reg₂ s.base, jac_Exp s.reg₂ s.base, pull_one]
    exact s.slice s.base
  · have T : Tendsto _ _ (u ×ˢ 𝓝 (p, (0 : X))) :=
      tendsto_fst.prodMk ((t.center.comp tendsto_fst).prodMk_nhds tendsto_snd)
    filter_upwards [T.eventually (s.lives s.base), tendsto_fst.eventually (vel_center s t),
      tendsto_fst.eventually s.eventually_normal] with ⟨i,v⟩ h z n
    refine ⟨(n.good _ h.pos_mem).isSymm.pull _, fun w' => ?_⟩
    rw [z.1]
    exact gauss_Exp n h w'

private lemma bridge :
    ∀ᶠ z in u ×ˢ 𝓝 (0 : X), let i := z.1; let x := z.2;
      let v := a i *ᵥ x;
      e i x = S i + E i v ∧
      jacmat (e i) x = jacmat (E i) v * a i ∧
      (b i).read d (e i x) = x := by
  obtain ⟨_, tA⟩ := t.limit
  have V := (Boost.linear tA (n := 0) (x := 0)).tendsto
  rw [mulVec_zero] at V
  have T := tendsto_fst.prodMk ((t.center.comp tendsto_fst).prodMk_nhds V)
  have h : ∀ᶠ z in u ×ˢ 𝓝 (0 : X), e z.1 z.2 = S z.1 + E z.1 (a z.1 *ᵥ z.2) := by
    filter_upwards [T.eventually s.transport] with z hz
    dsimp at hz
    rw [add_sub_cancel] at hz
    exact hz
  have D := (vel s t).self_of_nhds.1.eventually_differentiableAt (by decide)
  filter_upwards [h.eventually_snd, T.eventually s.unique, tendsto_fst.eventually t.valid,
    (tendsto_fst.prodMk V).eventually D] with ⟨i,x⟩ H L B D
  have H : e i =ᶠ[𝓝 x] fun y => S i + ((E i) ∘ (a i *ᵥ ·)) y := H
  refine ⟨H.eq_of_nhds, ?_, ?_⟩
  · simpa only [H.jacmat_eq, jac_const_add, jac_mulVec] using
      jacmat_comp D ((matCL 4 4 (a i)).differentiableAt (x := x))
  · dsimp at L ⊢
    rw [add_sub_cancel] at L
    rw [Frame.read, Frame.emit, L, mulVec_mulVec, nonsing_inv_mul _ B.det.isUnit, one_mulVec]

private lemma at_origin :
    ∀ᶠ i in u, e i 0 = (b i).p ∧ jacmat (e i) 0 = (b i).A := by
  filter_upwards [(bridge s t).curry, s.eventually_reg, points s t] with i h n Q
  obtain ⟨h, j, -⟩ := h.self_of_nhds
  simpa only [mulVec_zero, Exp_zero n Q, add_sub_cancel, jac_Exp n Q, one_mul] using And.intro h j

private lemma projected :
    ∃ P : X → X, P 0 = p ∧ ∀ᶠ x in 𝓝 0, TendsCAt 5 u F P x := by
  obtain ⟨A, tA⟩ := t.limit
  refine ⟨E₀ ∘ (A *ᵥ ·), by rw [Function.comp_apply, mulVec_zero, Exp_zero s.reg₂ s.base], ?_⟩
  have V := (Boost.linear tA (n := 0) (x := 0)).contDiffAt.continuousAt.tendsto
  rw [mulVec_zero] at V
  filter_upwards [V.eventually (vel s t), spread (bridge s t)] with x h eq
  refine ((Boost.linear tA).andThen (h.1.of_le (by decide))).congr ?_ .rfl
  filter_upwards [eq] with z hz
  rw [project, hz.1, add_sub_cancel_left]

private lemma measured [NormalAPI] :
    ∃ m : Field, m 0 = eta 4 ∧
      (Tendsto a u (𝓝 0) → m = fun _ => eta 4) ∧
      ∀ᶠ x in 𝓝 0, TendsCAt 5 u M m x := by
  obtain ⟨A, tA⟩ := t.limit
  obtain ⟨m, z, h, k⟩ := boosted s t tA
  refine ⟨m, z, fun l => funext (h (tendsto_nhds_unique tA l)), ?_⟩
  filter_upwards [k, spread (bridge s t)] with x k b'
  refine k.congr ?_ .rfl
  filter_upwards [b', tendsto_fst.eventually s.pos] with ⟨i,y⟩ B L
  obtain ⟨h, j, -⟩ := B
  dsimp at h j L ⊢
  rw [frameMetric, Frame.metric, Pi.smul_apply, Coord.pullback, Window.localize_apply,
    smul_pull, smul_pull, Coord.pullback, h, j, pull_mul]
  rw [div_pow, div_eq_mul_inv, mul_inv, inv_inv, mul_smul, smul_inv_smul₀ (pow_ne_zero _ L.ne')]

end Velocity

private lemma connected [GeoCore] {g : Lor (flat 4)} (n : g.Normal U) (hp : p ∈ U) :
    IsPreconnected U := by
  refine isPreconnected_of_forall p fun x hx => ?_
  have h := n.lives_log hp hx
  refine ⟨g.pos U (g.log U p x) '' uIcc 0 1, ?_,
    ⟨0, left_mem_uIcc, g.pos_zero ..⟩, ⟨1, right_mem_uIcc, n.exp_log hp hx⟩,
    isPreconnected_uIcc.image _ ?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact (h.of_mem ht).pos_mem
  · exact fun _ ht => (((h.of_mem ht).continuousAt_pos n.toRegular).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

private lemma oriented [GeoCore] {i : ℕ}
    (r : c.Regular) (v : (b i).Valid c) (z : (0 : X) ∈ U)
    (o : e i 0 = (b i).p ∧ jacmat (e i) 0 = (b i).A)
    (n : (ofSlice (M i)).Normal U)
    (h : ∀ x ∈ U, ContDiffAt ℝ 2 (e i) x ∧ e i x ∈ c.U) :
    (ofSlice (M i)).LocalIso (c.lor.scale (((b i).len ^ 2)⁻¹)) 1 U c.U (e i) := by
  have p := pow_pos v.positive 2
  let k := c.lor.scale (((b i).len ^ 2)⁻¹)
  have a : ∀ x, pull (k.mat (e i x)) (jacmat (e i) x) = M i x := fun x => smul_pull _ _ _
  have f : CdOn (flat 4) (flat 4) (1+1) (e i) U :=
    (cdOn_iff_contDiffOn (flat 4) (flat 4)).mpr fun x hx => (h x hx).1.contDiffWithinAt
  refine (localIso_or_reverse n.toGoodOn (r.1.scale (inv_pos.mpr p)).toGoodOn n.isOpen
    (connected n z) (fun x hx => (h x hx).2) f (fun x _ => a x)).resolve_right fun j => ?_
  have g : (k.cone (e i 0)).pull (jacmat (e i) 0) = Cone.minkowski 4 := by
    change ((c.lor.cone _).scale _).pull (jacmat _ _) = _
    rw [o.1, o.2, Cone.pull_scale, v.cone, Cone.scale_scale, inv_mul_cancel₀ p.ne', Cone.scale_one]
  have m : M i 0 = eta 4 := (a 0).symm.trans (congrArg Cone.g g)
  have b : ((k.cone (e i 0)).reverse).pull (jacmat (e i) 0) = Cone.ofSlice (M i 0) := j.cone 0 z
  rw [Cone.pull_reverse, g, m] at b
  exact (sliced_eta 4).good.reverse_ne b

lemma emit_eq (i : ℕ) : (b i).emit d = fun x => S i + F i x := by
  funext x
  rw [project, add_sub_cancel]

lemma get [GeoAPI] [GeoConvergenceAPI] [NormalAPI]
    (s : Gallery c u w p U) (t : Track c u w p b) : ∃ m P W, Tube c u w p b m P W := by
  obtain ⟨m, z, flat', tM⟩ := measured s t
  obtain ⟨P, Z, tF⟩ := projected s t
  have tf := tF.self_of_nhds.tendsto
  rw [Z] at tf
  have good : ∀ᶠ y in u ×ˢ 𝓝 (0 : X), ContDiffAt ℝ 2 (e y.1) y.2 ∧ e y.1 y.2 ∈ c.U := by
    filter_upwards [tF.self_of_nhds.eventually_contDiffAt (k := 2) (by decide) (by decide),
      tendsto_fst.eventually s.into, tf.eventually (s.normal.isOpen.eventually_mem s.base)]
      with y cd maps h
    rw [emit_eq (w := w)]
    exact ⟨contDiffAt_const.add cd, maps h⟩
  have sym : ∀ᶠ y in u ×ˢ 𝓝 (0 : X), (M y.1 y.2).IsSymm :=
    good.mono fun y h => ((s.ok.1.good _ h.2).isSymm.pull (jacmat (e y.1) y.2)).smul
      (((b y.1).len ^ 2)⁻¹)
  have S₀ : Sliced (m 0) := z.symm ▸ sliced_eta 4
  have sl : ∀ᶠ y in u ×ˢ 𝓝 (0 : X), Sliced (M y.1 y.2) :=
    sym.mp (tM.self_of_nhds.tendsto.eventually S₀.eventually_symm)
  have slice : ∀ᶠ x in 𝓝 0, Sliced (m x) := by
    filter_upwards [tM, spread sym,
      tM.self_of_nhds.contDiffAt.continuousAt.eventually S₀.eventually_symm] with x t h r
    exact r (tendsto_nhds_unique_of_eventuallyEq t.tendsto.matrix_transpose t.tendsto h)
  obtain ⟨I, i, K, k, h⟩ := mem_prod_iff.mp (good.and (bridge s t))
  obtain ⟨V, v, n, nz⟩ := Region.get (tM.and slice) sl k
  have left : ∀ᶠ j in u, LeftInvOn ((b j).read d) (e j) V := by
    filter_upwards [i] with j hj x hx
    exact (@h (j,x) ⟨hj, v hx⟩).2.2.2
  refine ⟨m, P, V, t, n, z, flat', Z, tF, nz, at_origin s t, ?_, left⟩
  filter_upwards [n.eventually_normal, t.valid, at_origin s t, i, left] with j N B o hj L
  exact ⟨oriented s.ok B nz o N (fun x hx => (@h (j,x) ⟨hj, v hx⟩).1), L.injOn⟩

variable [GeoAPI]

lemma exp_map (r : c.Regular) (t : Tube c l w p b m P U) :
    ∀ᶠ i in l, ∀ x v, (ofSlice (M i)).Lives U ⟨x,v⟩ 1 →
      e i (Exp (ofSlice (M i)) U x v) = c.device.exp (e i x) (jacmat (e i) x *ᵥ v) := by
  filter_upwards [t.valid, t.iso, t.eventually_reg] with i B a N x v h
  exact Exp_map (inv_pos.mpr (pow_pos B.positive 2)) N (r.1.of_le (by decide)) a.toLocalIso h

variable [GeoConvergenceAPI]

lemma log_map (s : Gallery c l w p W) (t : Tube c l w p b m P U)
    {ι : Type} {L : Filter ι} {n : ι → ℕ} {x y : ι → X}
    (hn : Tendsto n L l) (hx : Tendsto x L (𝓝 0)) (hy : Tendsto y L (𝓝 0)) :
    ∀ᶠ j in L, let i := n j;
      c.device.log (e i (x j)) (e i (y j)) =
        jacmat (e i) (x j) *ᵥ Log (ofSlice (M i)) U (x j) (y j) := by
  have f := t.proj.self_of_nhds
  have J : TendsCAt 1 l (fun i => jacmat (F i)) (jacmat P) 0 :=
    (f.fderiv_right (by decide)).clm (matCL 4 4).symm.toContinuousLinearMap
  have a := f.tendsto.comp (hn.prodMk hx)
  rw [t.zero] at a
  have H := (t.log_tends t.mem).tendsto.comp (hn.prodMk (hx.prodMk_nhds hy))
  rw [Function.uncurry, Log_self t.normal t.mem] at H
  have V := (J.tendsto.comp (hn.prodMk hx)).matrix_mulVec H
  rw [mulVec_zero] at V
  have u := t.normal.isOpen.eventually_mem t.mem
  filter_upwards [hn.eventually t.eventually_normal, hn.eventually (t.exp_map s.ok),
    hx.eventually u, hy.eventually u, (hn.prodMk (a.prodMk_nhds V)).eventually s.unique]
    with j N T X Y h
  have g := T _ _ (lives_Log N X Y)
  rw [Exp_Log N X Y] at g
  dsimp
  rw [g, emit_eq (w := w), jac_const_add]
  exact h

end Tube
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
