module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.ControlSpec
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Two.R.Net.Access
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Jet
import OAI.MathematicalPhysics.NewtonianGravity.JoinConv
import OAI.MathematicalPhysics.NewtonianGravity.Reverse
import OAI.MathematicalPhysics.NewtonianGravity.Two.Cross.Extend

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.R

open Filter
open scoped Topology

namespace Transport

open Loss Pair
open scoped ContDiff Matrix.Norms.Operator FastNormed FastBox

abbrev Link := ℝ → Cross 2

/-- Endpoint center at specified (spin, starting center) and bindings b. -/
def move (F : Link) (b : Pair) (z : Hol.Tri) : Pair :=
  (F z.1 (z.2, b)).1

def jac (F : Link) (b : Pair) : Hol.Tri →L[ℝ] Pair :=
  fderiv ℝ (move F b) 0

/-- Transport matrix at zero. -/
def matrix (F : Link) (b : Pair) : End :=
  jac F b ∘L ContinuousLinearMap.inr ℝ ℝ Pair

/-- Transport through a pair with one free binding. -/
def dial (F G : Link) (a : ℝ) : End :=
  matrix G (a, 0) * matrix F (0, a)

def velocity (F G : Link) (v : Pair) : Pair :=
  deriv (fun a => dial F G a v) 0

/-- Scaled passage at scale s. -/
def zoom (F : Link) (b : Pair) (s : ℝ) (z : Hol.Tri) : Pair :=
  if s = 0 then jac F b z else s⁻¹ • move F b (s • z)

lemma zoom_zero (F : Link) (b : Pair) (z : Hol.Tri) :
    zoom F b 0 z = jac F b z :=
  ite_eq_left rfl

lemma zoom_matrix (F : Link) (b v : Pair) :
    zoom F b 0 (0, v) = matrix F b v :=
  zoom_zero ..

lemma scale_zoom (F : Link) (b : Pair) {s : ℝ} (hs : s ≠ 0) (z : Hol.Tri) :
    s • zoom F b s z = move F b (s • z) := by
  rw [zoom, ite_eq_right hs, smul_inv_smul₀ hs]

structure Solid (S : Station) (F : Link) : Prop where
  passes : S.SpinPass F (𝓝 0)
  fix : ∀ᶠ b in 𝓝 (0 : Pair), move F b 0 = 0
  det : (matrix F 0).det = 1

/-- Regularity for a family interpolating a join (parameter η). -/
structure Regular (K : Pair → Link) : Prop where
  smooth : ContDiffAt ℝ 2
    (fun p : (Pair × Pair) × Hol.Tri => move (K p.1.1) p.1.2 p.2) 0
  fix : ∀ᶠ p in 𝓝 (0 : Pair × Pair), move (K p.1) p.2 0 = 0

/-! ## The scaled family -/

variable {S : Station} {P : Hol.Dock} {F G : Link} {K : Pair → Link}

lemma Solid.regular (hf : Solid S F) : Regular (fun _ => F) := by
  refine ⟨?_, (continuousAt_snd (p := (0 : Pair × Pair))).eventually hf.fix⟩
  unfold move
  cd [hf.passes.smooth.self_of_nhds]
  all_goals rfl

lemma smooth_divided {A B C : Type} [FastBox A] [FastBox B] [FastBox C]
    {f : A × B → C} {a : A}
    (hf : ContDiffAt ℝ 2 f (a, 0))
    (hz : ∀ᶠ x in 𝓝 a, f (x, 0) = 0) (v : B) :
    ContDiffAt ℝ 1 (fun p : A × ℝ × B =>
      if p.2.1 = 0 then fderiv ℝ (fun y => f (p.1, y)) 0 p.2.2
      else p.2.1⁻¹ • f (p.1, p.2.1 • p.2.2)) (a, 0, v) := by
  let ϕ (p : A × ℝ × B) := (p.1, p.2.1 • p.2.2)
  have hϕ : ContDiffAt ℝ 1 ϕ (a, 0, v) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.smul contDiffAt_snd.snd)
  have he : ϕ (a, 0, v) = (a, 0) := Prod.ext rfl (zero_smul ℝ _)
  have hh : ContDiffAt ℝ 1 (hdmd f) (ϕ (a, 0, v)) := by
    rw [he]
    exact ContDiffAt.hdmd hf le_rfl
  apply ((hh.comp _ hϕ).clm_apply contDiffAt_snd.snd).congr_of_eventuallyEq
  have ht := hϕ.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [continuousAt_fst.eventually hz, ht.eventually (hf.eventually (by decide)),
    ht.eventually (ContDiffAt.eventually_hdmd_apply hf (by decide))]
  rintro ⟨x, s, y⟩
  dsimp only [ϕ, Function.comp_apply]
  intro hz hc hd
  split
  next hs =>
    subst s
    rw [zero_smul] at hc ⊢
    have hf' := (hc.differentiableAt (by decide)).hasFDerivAt.comp
      (f := fun y => (x, y)) 0 ((hasFDerivAt_const x 0).prodMk (hasFDerivAt_id 0))
    rw [hdmd_zero]
    exact DFunLike.congr_fun hf'.fderiv y
  next hs =>
    rw [hz, sub_zero, map_smul] at hd
    rw [← hd, inv_smul_smul₀ hs]

lemma Regular.eventually_smooth_zoom (hk : Regular K) :
    ∀ᶠ q in 𝓝 (0 : Pair × Pair), ∀ z,
      ContDiffAt ℝ 1 (fun p => zoom (K p.1.1) p.1.2 p.2.1 p.2.2) (q, (0 : ℝ), z) := by
  have ht : Tendsto (fun q : Pair × Pair => (q, (0 : Hol.Tri))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (hk.smooth.eventually (by decide)),
    hk.fix.eventually_nhds] with q hq hz z
  exact smooth_divided hq hz z

lemma Regular.smooth_zoom (hk : Regular K) (z : Hol.Tri) :
    ContDiffAt ℝ 1 (fun p : (Pair × Pair) × ℝ × Hol.Tri =>
      zoom (K p.1.1) p.1.2 p.2.1 p.2.2) (0, 0, z) :=
  hk.eventually_smooth_zoom.self_of_nhds z

lemma Solid.smooth_zoom (hf : Solid S F) (z : Hol.Tri) :
    ContDiffAt ℝ 1 (fun p : Pair × ℝ × Hol.Tri =>
      zoom F p.1 p.2.1 p.2.2) (0, 0, z) :=
  (hf.regular.smooth_zoom z).comp (f := fun p => ((0, p.1), p.2))
    (0, 0, z) ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

lemma Solid.smooth_matrix (hf : Solid S F) (v : Pair) :
    ContDiffAt ℝ 1 (fun p : Pair × Pair => matrix F p.1 p.2) (0, v) := by
  simp_rw [← zoom_matrix]
  cd [hf.smooth_zoom (0, v)]

lemma Solid.dial_diff (hf : Solid S F) (hg : Solid S G) (v : Pair) :
    DifferentiableAt ℝ (fun a => dial F G a v) 0 := by
  simp_rw [dial, mul_apply_pair]
  cd [hg.smooth_matrix (matrix F 0 v), hf.smooth_matrix v] <;> rfl

lemma Solid.matrix_ne (hf : Solid S F) {v : Pair} (hv : v ≠ 0) :
    matrix F 0 v ≠ 0 :=
  (map_ne_zero_iff _ ((isInvertible_iff _).mpr (hf.det.trans_ne one_ne_zero)).injective).mpr hv

/-! ## Choosing links -/

/-- Lift from a regular dock passage. -/
lemma from_dock (hc : S.Collinear P) {f : Hol.Passage} (hf : P.valid f 0) :
    ∃ F, Solid S F ∧ matrix F 0 = Hol.lin (f 0).2 ∧
      ∀ᶠ b in 𝓝 (0 : Pair), ∀ z, jac F b z = (Hol.act (f b).2 z).2 := by
  obtain ⟨F, h⟩ := hc.reads f hf
  have hm : matrix F 0 = Hol.lin (f 0).2 :=
    ContinuousLinearMap.ext fun v => h.reads.self_of_nhds (0, v)
  exact ⟨F, ⟨h.passes, h.fix, by rw [hm]; exact (hc.dock.special hf).lin_det⟩, hm, h.reads⟩

lemma large (hc : S.Collinear P) (T : ℝ) : ∃ F, Solid S F ∧ T < ‖matrix F 0‖ := by
  obtain ⟨_, ⟨f, hf, rfl⟩, hT⟩ := hc.rich.unbounded T
  obtain ⟨F, h, hm, -⟩ := from_dock hc hf
  exact ⟨F, h, by rwa [hm]⟩

lemma area_swap (v w : Pair) : area v w = -(area w v) := by
  rw [area_apply, area_apply, neg_sub]

lemma across {v t : Pair} (hv : v ≠ 0) (ht : t ≠ 0) :
    ∃ w, area t w ≠ 0 ∧ area v w ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_area_ne_zero ht
  obtain ⟨y, hy⟩ := exists_area_ne_zero hv
  by_cases hx' : area v x = 0
  · by_cases hy' : area t y = 0
    · exact ⟨x + y, by rwa [map_add, hy', add_zero], by rwa [map_add, hx', zero_add]⟩
    · exact ⟨y, hy', hy⟩
  · exact ⟨x, hx, hx'⟩

/-- Infinitesimal special affine matrices can move the vector transversely. -/
lemma lie_move {v t : Pair} {k : ℝ} (h : k ≠ 0 ∨ v ≠ 0) (ht : t ≠ 0) :
    ∃ d ∈ Hol.lieSpace, area t (Hol.act d (k, v)).2 ≠ 0 := by
  rcases h with hk|hv
  · obtain ⟨w, hw⟩ := exists_area_ne_zero ht
    have he : tr 0 = 0 := map_zero _
    refine ⟨Hol.pack (0, 0, w), (Hol.pack_mem_lieSpace ..).mpr he, ?_⟩
    rw [Hol.act_pack]
    change area t (0 + k • w) ≠ 0
    rw [zero_add, map_smul, smul_eq_mul]
    exact mul_ne_zero hk hw
  · obtain ⟨w, ht', hv'⟩ := across hv ht
    let X := (area w).smulRight w
    have he : tr X = 0 := by
      have h := map_expand (area w) w
      rw [area_self, smul_eq_mul, smul_eq_mul, mul_comm w.1, mul_comm w.2] at h
      exact h.symm
    refine ⟨Hol.pack (0, X, 0), (Hol.pack_mem_lieSpace ..).mpr he, ?_⟩
    rw [Hol.act_pack]
    change area t ((area w v) • w + k • 0) ≠ 0
    rw [smul_zero, add_zero, map_smul, smul_eq_mul, area_swap w v]
    exact mul_ne_zero (neg_ne_zero.mpr hv') ht'

lemma action_deriv {M : Pair → Hol.Mat} (hm : DifferentiableAt ℝ M 0)
    (hs : ∀ᶠ b in 𝓝 0, Hol.Special (M b))
    {u : ℝ → Pair} (hu : DifferentiableAt ℝ u 0) (k : ℝ) :
    HasDerivAt (fun a => (Hol.act (M (a, 0)) (k, u a)).2)
      (Hol.lin (M 0) ((Hol.act (Hol.vel M 0) (k, u 0)).2 + deriv u 0)) 0 := by
  have h0 := hs.self_of_nhds
  have hm' : HasDerivAt (fun a => M (a, 0)) (Hol.dx M 0) 0 := by
    have hd := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    exact hm.hasFDerivAt.comp_hasDerivAt (f := fun a => (a, 0)) 0 hd
  let inc := Hol.act (Hol.vel M 0) (k, u 0) + (0, deriv u 0)
  have he : HasDerivAt (fun a => Hol.act (M (a, 0)) (k, u a)) (Hol.act (M 0) inc) 0 := by
    rw [show inc = _ + _ from rfl, map_add, ← Hol.act_mul, Hol.vel, h0.unit.mul_inv_cancel]
    exact (Hol.act.hasFDerivAt.comp_hasDerivAt _ hm').clm_apply
      ((hasDerivAt_const (0 : ℝ) k).prodMk hu.hasDerivAt)
  have hz : inc.1 = 0 := by
    change (Hol.act _ _).1 + 0 = 0
    rw [(Hol.mem_lieSpace.mp (Hol.vel_mem hs)).2, zero_mul, add_zero]
  have heq : inc = (0, (Hol.act (Hol.vel M 0) (k, u 0)).2 + deriv u 0) := Prod.ext hz rfl
  rw [heq, h0.action, zero_smul, add_zero] at he
  exact (ContinuousLinearMap.snd ℝ ℝ Pair).hasFDerivAt.comp_hasDerivAt _ he

/-- Use richness to obtain a transverse velocity by varying the first
binding of a link, even if the input vector itself is varying. -/
lemma fresh (hc : S.Collinear P)
    {u : ℝ → Pair} (hu : DifferentiableAt ℝ u 0)
    {k : ℝ} (hne : k ≠ 0 ∨ u 0 ≠ 0) {t : Pair} (ht : t ≠ 0) :
    ∃ G, Solid S G ∧
      area (matrix G 0 t) (deriv (fun a => jac G (a, 0) (k, u a)) 0) ≠ 0 := by
  let L : Hol.Mat →L[ℝ] ℝ :=
    area t ∘L ContinuousLinearMap.snd .. ∘L
    ContinuousLinearMap.apply ℝ Hol.Tri (k, u 0) ∘L Hol.act.toContinuousLinearMap
  obtain ⟨f, hf, hv⟩ := hc.rich.moves L.toLinearMap (lie_move hne ht) (-area t (deriv u 0))
  obtain ⟨G, hg, hm, he⟩ := from_dock hc hf
  let M b := (f b).2
  have hs : ∀ᶠ b in 𝓝 0, Hol.Special (M b) :=
    (hc.dock.persists hf).mono fun _ => hc.dock.special
  have hder := action_deriv ((hc.dock.smooth hf).snd.differentiableAt (by decide)) hs hu k
  have ht' : Tendsto (fun a => (a, (0 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨G, hg, ?_⟩
  have he' : (fun a => jac G (a, 0) (k, u a)) =ᶠ[𝓝 0]
      (fun a => (Hol.act (M (a, 0)) (k, u a)).2) :=
    (ht'.eventually he).mono fun _ ha => ha _
  rw [(hder.congr_of_eventuallyEq he').deriv, ← hm, area_map, hg.det,
    one_mul, map_add]
  exact fun h => hv (eq_neg_of_add_eq_zero_left h)

lemma next_link (hc : S.Collinear P) (hf : Solid S F)
    {v t : Pair} (hv : v ≠ 0) (ht : t ≠ 0) :
    ∃ G, Solid S G ∧ area (matrix G 0 t) (velocity F G v) ≠ 0 := by
  have hu : DifferentiableAt ℝ (fun a => matrix F (0, a) v) 0 := by
    cd [hf.smooth_matrix v]
    all_goals rfl
  exact fresh hc hu (k := 0) (.inr (hf.matrix_ne hv)) ht

/-! ## Filling the join -/

/-- An interpolated family with gauge η. At zero gauge we have a chain
at zero bindings; on mesh gauges we have genuine passages. -/
structure Stock (S : Station) (K : Pair → Link) : Prop extends Regular K where
  chain0 : ∀ᶠ z in 𝓝 (0 : Hol.Tri), S.Chain z.1 z.2 (move (K 0) 0 z)
  mesh : ∀ᶠ p in 𝓝 (0 : Pair × Hol.Tri), Wind.IsMesh p.1 →
    S.SpinPass (K p.1) (𝓝 (p.2.1, p.2.2, 0))

lemma chain_single {z : Hol.Tri} (h : S.SpinPass F (𝓝 (z.1, z.2, 0))) :
    S.Chain z.1 z.2 (move F 0 z) :=
  .single ⟨F z.1, Cross.Realizes.passes h, rfl⟩

lemma Stock.chain (hk : Stock S K) :
    ∀ᶠ p in 𝓝 (0 : Pair × Hol.Tri), p.1 = 0 ∨ Wind.IsMesh p.1 →
      S.Chain p.2.1 p.2.2 (move (K p.1) 0 p.2) := by
  filter_upwards [hk.mesh, continuousAt_snd.eventually hk.chain0] with p hm hc hp
  rcases hp with hp | hp
  · rw [hp]; exact hc
  · exact chain_single (hm hp)

lemma attach : Tendsto (fun z : Hol.Tri => (z.1, z.2, (0 : Pair))) (𝓝 0) (𝓝 0) :=
  continuousAt_fst.tendsto.prodMk_nhds (continuousAt_snd.tendsto.prodMk_nhds tendsto_const_nhds)

lemma Solid.stock (hf : Solid S F) : Stock S (fun _ => F) := by
  have he := attach.eventually (Cross.Realizes.eventually hf.passes)
  exact ⟨hf.regular, he.mono (fun _ => chain_single),
    (continuousAt_snd.eventually he).mono (fun _ h _ => h)⟩

/-- Nominal binding for a degenerate gauge (a,0). -/
def nom (S : Station) (a : ℝ) := Wind.wb S.par (a, 0) 0

lemma nom_zero (S : Station) : nom S 0 = 0 := Wind.wb_zero ..

structure Fill (S : Station) (F G : Link) (K : Pair → Link) : Prop extends Stock S K where
  rule : ∀ᶠ p in 𝓝 (0 : ℝ × Pair), matrix (K (p.1, 0)) p.2 =
    matrix G (nom S p.1, p.2.2) * matrix F (p.2.1, nom S p.1)

lemma nom_deriv (hs : S.Good) : 0 < deriv (nom S) 0 := by
  let η (a : ℝ) : Pair := (a, 0)
  have he := Wind.fderiv_wb_zero (p := fun _ => S.par) (η := η) (Δ := fun _ => 0) (x := 0)
    (by cd) (by unfold η; cd) (by cd) hs.par_pos rfl 1
  change deriv (nom S) 0 = Wind.factor S.par 0 0 * (fderiv ℝ η 0 1).1 at he
  have hη : fderiv ℝ η 0 1 = (1, 0) := by unfold η; fd
  rw [he, hη]
  exact mul_pos hs.par_pos.regular_zero.factor_pos zero_lt_one

lemma nom_diff (hs : S.Good) : DifferentiableAt ℝ (nom S) 0 :=
  differentiableAt_of_deriv_ne_zero (nom_deriv hs).ne'

lemma Solid.moves (hf : Solid S F) :
    ∀ᶠ b in 𝓝 (0 : Pair), DifferentiableAt ℝ (move F b) 0 := by
  have ht : Tendsto (fun b => ((0 : ℝ), (0 : Pair), b)) (𝓝 (0 : Pair)) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)
  filter_upwards [ht.eventually hf.passes.smooth] with b hb
  unfold move
  cd [hb]
  all_goals rfl

def filled (S : Station) (F G : Link) (η : Pair) : Link :=
  fun j => (F j).join (G j) S.par η

lemma filled_deg (S : Station) (F G : Link) (a : ℝ) (b : Pair) :
    move (filled S F G (a, 0)) b =
      fun z => move G (nom S a, b.2) (z.1, move F (b.1, nom S a) z) := by
  funext z
  rw [move, filled, Cross.join_const _ _ _ (a, 0) rfl]
  rfl

lemma matrix_comp {b c d : Pair} {H : Link}
    (he : move H d = fun z => move G c (z.1, move F b z))
    (hf : DifferentiableAt ℝ (move F b) 0)
    (hg : DifferentiableAt ℝ (move G c) 0)
    (hz : move F b 0 = 0) :
    matrix H d = matrix G c * matrix F b := by
  refine ContinuousLinearMap.ext fun x => ?_
  change fderiv ℝ (move H d) 0 (0, x) = _
  rw [he]
  fd [hf, hg] <;> first | rfl | exact Prod.ext rfl hz

lemma toRight_zero {Q : Type} [Zero Q] (X : Q → Cross 2) (hz : (X 0 0).1 = 0) :
    Cross.toRight X 0 0 = 0 :=
  Prod.ext rfl (Prod.ext hz rfl)

lemma Solid.full (hf : Solid S F) :
    CAt 2 (Function.uncurry (fun x : Pair × ℝ => F x.2)) 0 := by
  apply ContDiffAt.cAt _ (by decide)
  cd [hf.passes.smooth.self_of_nhds]
  all_goals rfl

lemma filledRegular (hs : S.Good) (hf : Solid S F) (hg : Solid S G) :
    Regular (filled S F G) := by
  let X (x : Pair × ℝ) := F x.2
  let Y (x : Pair × ℝ) := G x.2
  have h : Cross.JoinNear 2 0 X Y (fun _ => S.par) Prod.fst :=
    Cross.joinNear (by decide) hf.full
      (by rw [toRight_zero X hf.fix.self_of_nhds]; exact hg.full)
      .const cAt_fst hs.par_pos rfl
  constructor
  · change ContDiffAt ℝ 2 (fun p : (Pair × Pair) × Hol.Tri =>
      (Cross.joinFam X Y (fun _ => S.par) Prod.fst (p.1.1, p.2.1) (p.2.2, p.1.2)).1) 0
    cd [h.join.contDiffAt]
    all_goals rfl
  · let c (p : Pair × Pair) :=
      Cross.linkFam X Y (fun _ => S.par) Prod.fst ((p.1, 0), 0, p.2)
    have hc : Tendsto c (𝓝 0) (𝓝 0) := by
      have ht := h.link.continuousAt.tendsto
      rw [h.center] at ht
      exact ht.comp ((continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto))
    have hl : Tendsto (fun p : Pair × Pair => (p.2.1, c p)) (𝓝 0) (𝓝 0) :=
      continuousAt_snd.fst.tendsto.prodMk_nhds hc
    have hr : Tendsto (fun p : Pair × Pair => (c p, p.2.2)) (𝓝 0) (𝓝 0) :=
      hc.prodMk_nhds continuousAt_snd.snd.tendsto
    filter_upwards [hl.eventually hf.fix, hr.eventually hg.fix] with p h₁ h₂
    change move G (c p, p.2.2) (0, move F (p.2.1, c p) 0) = 0
    rw [h₁]
    exact h₂

lemma filledStock (hs : S.Good) (hf : Solid S F) (hg : Solid S G) :
    Stock S (filled S F G) := by
  refine ⟨filledRegular hs hf hg, ?_, ?_⟩
  · have he : move (filled S F G 0) 0 = (fun z => move G 0 (z.1, move F 0 z)) := by
      have h := filled_deg S F G 0 0
      rw [nom_zero] at h
      exact h
    have ht := hf.moves.self_of_nhds.continuousAt.tendsto
    rw [hf.fix.self_of_nhds] at ht
    filter_upwards [hf.stock.chain0,
      (continuousAt_fst.tendsto.prodMk_nhds ht).eventually hg.stock.chain0]
      with z h₁ h₂
    rw [he]
    exact h₁.trans h₂
  · have h := Cross.Realizes.join_near (x := 0) hf.passes (G := G)
      (by rw [toRight_zero F hf.fix.self_of_nhds]; exact hg.passes) hs.seam
    have ht : Tendsto (fun p : Pair × Hol.Tri => (p.1, p.2.1, p.2.2, (0 : Pair)))
        (𝓝 0) (𝓝 0) :=
      continuousAt_fst.tendsto.prodMk_nhds (attach.comp continuousAt_snd.tendsto)
    exact ht.eventually h

/-- Join two links with wind interpolation. At zero gauge we have the
chain. When the second component of the gauge is zero, the join uses
the nominal binding without further correction; its linear transport is
given simply by multiplying at that binding. -/
theorem fill (hs : S.Good) (hf : Solid S F) (hg : Solid S G) :
    ∃ K, Fill S F G K := by
  refine ⟨_, filledStock hs hf hg, ?_⟩
  have ht := (nom_diff hs).continuousAt.tendsto
  rw [nom_zero] at ht
  have hl : Tendsto (fun p : ℝ × Pair => (p.2.1, nom S p.1)) (𝓝 0) (𝓝 0) :=
    continuousAt_snd.fst.tendsto.prodMk_nhds (ht.comp continuousAt_fst.tendsto)
  have hr : Tendsto (fun p : ℝ × Pair => (nom S p.1, p.2.2)) (𝓝 0) (𝓝 0) :=
    (ht.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.snd.tendsto
  filter_upwards [hl.eventually hf.moves, hr.eventually hg.moves, hl.eventually hf.fix]
    with p hl hr hz
  exact matrix_comp (filled_deg ..) hl hr hz

lemma Fill.rule0 (h : Fill S F G K) :
    ∀ᶠ b in 𝓝 (0 : Pair), matrix (K 0) b =
      matrix G (0, b.2) * matrix F (b.1, 0) := by
  have ht : Tendsto (fun b : Pair => ((0 : ℝ), b)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually h.rule] with b hb
  rw [nom_zero] at hb
  exact hb

section

/-! ## Operations for cone access -/

open Net

def family (K : Pair → Link) (η : Pair) : End :=
  matrix (K η) 0

def good (η : Pair) := η = 0 ∨ Wind.IsMesh η

lemma Stock.op (hk : Stock S K) : Op S.Chain good (family K) := by
  refine ⟨(fun p => zoom (K p.1) 0 p.2.1.1 (p.2.1.2, p.2.2)), ?_⟩
  have t₁ : Tendsto (fun η => (η, (0 : Pair))) (𝓝 (0 : Pair)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have t₂ : Tendsto (fun η => (η, (0 : Hol.Tri))) (𝓝 (0 : Pair)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  unfold Model
  filter_upwards [t₁.eventually hk.toRegular.eventually_smooth_zoom,
    t₂.eventually hk.chain.eventually_nhds]
    with η hz hc x
  refine ⟨?_, zoom_matrix _ 0 x, ?_⟩
  · cd [hz (0, x)]
    all_goals rfl
  · let z (p : Pair × Pair × Pair) := (p.1, p.2.1.1 • (p.2.1.2, p.2.2))
    have ht : Tendsto z (𝓝 (η, 0, x)) (𝓝 (η, 0)) := by
      have h : ContinuousAt z (η, 0, x) :=
        continuousAt_fst.prodMk (continuousAt_snd.fst.fst.smul
          (continuousAt_snd.fst.snd.prodMk continuousAt_snd.snd))
      have he : z (η, 0, x) = (η, 0) := Prod.ext rfl (zero_smul ℝ _)
      exact he ▸ h.tendsto
    filter_upwards [ht.eventually hc] with p hp hg
    by_cases he : p.2.1.1 = 0
    · rw [he, zero_smul, zero_smul]
    · rw [scale_zoom _ _ he]
      exact hp hg

lemma Solid.has (hf : Solid S F) : Has S.Chain (matrix F 0) :=
  hf.stock.op.freeze.self_of_nhds (.inl rfl)

/-- Now use the actual mesh gauge proportion (a, a^(3/2)).
At a=0 its derivative is the same as for (a,0). -/
def path (K : Pair → Link) (a : ℝ) := family K (gauge a)

def goodSetting (a : ℝ) := a = 0 ∨ ticks a

lemma gauge_zero : gauge 0 = 0 :=
  Prod.ext rfl (Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0))

lemma gauge_smooth : ContDiffAt ℝ 1 gauge 0 :=
  contDiffAt_id.prodMk (Real.contDiffAt_rpow_const_of_le (n := 1) (by norm_num))

lemma gauge_hasDeriv : HasDerivAt gauge e₁ 0 := by
  have h := Real.hasDerivAt_rpow_const (x := 0) (p := 3/2) (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num), mul_zero] at h
  exact (hasDerivAt_id (0 : ℝ)).prodMk h

lemma path_op (hk : Stock S K) : Op S.Chain goodSetting (path K) :=
  hk.op.reparam gauge_smooth gauge_zero fun _ h =>
    h.imp (fun he => (congrArg gauge he).trans gauge_zero) id

lemma gauge_deriv {f : Pair → Pair} (hf : DifferentiableAt ℝ f 0) :
    deriv (fun a => f (gauge a)) 0 = deriv (fun a => f (a, 0)) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f 0) (gauge 0) := by
    rw [gauge_zero]
    exact hf.hasFDerivAt
  have he := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact (hd.comp_hasDerivAt 0 gauge_hasDeriv).deriv.trans
    (hf.hasFDerivAt.comp_hasDerivAt (f := fun a => (a, 0)) 0 he).deriv.symm

def rate (A : ℝ → End) (v : Pair) : Pair :=
  deriv (fun a => A a v) 0

lemma path_rate (hs : S.Good) (hf : Solid S F) (hg : Solid S G)
    (hk : Fill S F G K) (v : Pair) :
    rate (path K) v = deriv (nom S) 0 • velocity F G v := by
  unfold rate path
  rw [gauge_deriv ((hk.toStock.op.eval v).differentiableAt one_ne_zero)]
  have hd : HasDerivAt (fun a => dial F G a v) (velocity F G v) (nom S 0) := by
    rw [nom_zero]
    exact (hf.dial_diff hg v).hasDerivAt
  refine ((hd.scomp 0 (nom_diff hs).hasDerivAt).congr_of_eventuallyEq ?_).deriv
  have ht : Tendsto (fun a => (a, (0 : Pair))) (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (ht.eventually hk.rule).mono fun _ ha => DFunLike.congr_fun ha v

/-- A one-parameter operation moving v transversely
to the transported t. -/
lemma transverse (hs : S.Good) (hc : S.Collinear P)
    {v t : Pair} (hv : v ≠ 0) (ht : t ≠ 0) :
    ∃ A : ℝ → End, Op S.Chain goodSetting A ∧ (A 0).det = 1 ∧
      area (A 0 t) (rate A v) ≠ 0 := by
  obtain ⟨F, hf, -⟩ := large hc 0
  obtain ⟨G, hg, hne⟩ := next_link hc hf hv (hf.matrix_ne ht)
  obtain ⟨K, hk⟩ := fill hs hf hg
  refine ⟨path K, path_op hk.toStock, ?_⟩
  have he : path K 0 = matrix G 0 * matrix F 0 := by
    rw [path, gauge_zero]
    exact hk.rule0.self_of_nhds
  rw [he, det_mul, hg.det, hf.det, mul_one, path_rate hs hf hg hk,
    map_smul, smul_eq_mul]
  exact ⟨rfl, mul_ne_zero (nom_deriv hs).ne' hne⟩

lemma axis_test {d : Pair → Pair} (hd : DifferentiableAt ℝ d 0)
    (hne : area (deriv (fun a => d (a, 0)) 0) (deriv (fun a => d (0, a)) 0) ≠ 0) :
    (fderiv ℝ d 0).det ≠ 0 := by
  have h₁ := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have h₂ := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))
  change area (deriv (d ∘ (fun a => (a, 0))) 0) (deriv (d ∘ (fun a => (0, a))) 0) ≠ 0 at hne
  rw [(hd.hasFDerivAt.comp_hasDerivAt (f := fun a => (a, 0)) 0 h₁).deriv,
    (hd.hasFDerivAt.comp_hasDerivAt (f := fun a => (0, a)) 0 h₂).deriv, area_map] at hne
  exact left_ne_zero_of_mul hne

lemma split {c : Pair} (h : tickPair c) : goodSetting c.1 ∧ goodSetting c.2 := by
  rcases h with rfl | ⟨ha, hb⟩
  · exact ⟨.inl rfl, .inl rfl⟩
  · exact ⟨.inr ha, .inr hb⟩

lemma supply (hs : S.Good) (hc : S.Collinear P) : Supply S.Chain := by
  have hr : Composes S.Chain := ⟨fun _ _ => .refl, Relation.ReflTransGen.trans⟩
  refine ⟨hr, ?_, ?_⟩
  · intro T
    obtain ⟨F, hf, hT⟩ := large hc T
    exact ⟨_, hf.has, hf.det, hT⟩
  intro v hv
  obtain ⟨A, ha, had, h₁⟩ := transverse hs hc hv hv
  have hw : A 0 v ≠ 0 := by
    intro h
    exact h₁ (by rw [h, map_zero]; rfl)
  have ht : rate A v ≠ 0 := by
    intro h
    exact h₁ (by rw [h, map_zero])
  obtain ⟨B, hb, hbd, h₂⟩ := transverse hs hc hw ht
  have h : Op S.Chain tickPair (fun c => B c.2 * A c.1) :=
    (hb.reparam contDiffAt_snd rfl (fun _ hc => (split hc).2)).mul
      (ha.reparam contDiffAt_fst rfl (fun _ hc => (split hc).1)) hr
  refine ⟨_, h, ?_, axis_test ((h.eval v).differentiableAt one_ne_zero) ?_⟩
  · change (B 0 * A 0).det ≠ 0
    rw [det_mul, had, hbd, mul_one]; exact one_ne_zero
  · change area (deriv (B 0 ∘ (fun a => A a v)) 0) (rate B (A 0 v)) ≠ 0
    rw [((B 0).hasFDerivAt.comp_hasDerivAt _
      ((ha.eval v).differentiableAt one_ne_zero).hasDerivAt).deriv]
    exact h₂

end

/-! ## Choosing a dial for peeling -/

def Provides (S : Station) (C : Set Pair) (y u : Pair) : Prop :=
  ∃ (F G : Link), ∃ x ∈ C,
    S.SpinPass F (𝓝 (0, x, 0)) ∧
    S.SpinPass G (𝓝 (0, (F 0 (x, 0)).1, 0)) ∧
    ((F 0).product (G 0) (x, 0) 0).1 = y ∧
    deriv (fun b => ((F 0).product (G 0) (x, 0) b).1) 0 = u

/-- Two passages with dial, reaching any point of a cone in direction
w; the dial velocity divided by the scale tends to u. -/
def Offer (S : Station) (C : Set Pair) (w u : Pair) : Prop :=
  ∃ U : ℝ × Pair → Pair, Tendsto U (𝓝[>] 0 ×ˢ 𝓝 w) (𝓝 u) ∧
    ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w, Provides S C (p.1 • p.2) (p.1 • U p)

lemma transverse_or {t u v : Pair} (ht : t ≠ 0) (hne : area u v ≠ 0) :
    area t u ≠ 0 ∨ area t v ≠ 0 := by
  by_cases h : area t u = 0
  · right
    obtain ⟨c, rfl⟩ := (area_eq_zero_iff ht).mp h
    intro he
    exact hne (by rw [map_smul, smul_apply, he, smul_zero])
  · left; exact h

variable {C : Set Pair}

lemma Offer.combine {w u v : Pair} (hw : w ≠ 0)
    (hu : Offer S C w u) (hv : Offer S C w v) (hne : area u v ≠ 0) :
    ∃ D, IsCone D ∧ ∀ y ∈ D, ∀ t : Pair, t ≠ 0 →
      ∃ a, Provides S C y a ∧ area t a ≠ 0 := by
  apply Net.find_cone hw
  obtain ⟨U, htu, hU⟩ := hu
  obtain ⟨V, htv, hV⟩ := hv
  have h := (area.continuous₂.tendsto (u, v)).comp (htu.prodMk_nhds htv)
  filter_upwards [hU, hV, h.eventually_ne hne, tendsto_fst self_mem_nhdsWithin]
    with p hu hv hp hs t ht
  have hs : p.1 ≠ 0 := (show 0 < p.1 from hs).ne'
  rcases transverse_or ht hp with h|h
  · exact ⟨_, hu, by rw [map_smul]; exact mul_ne_zero hs h⟩
  · exact ⟨_, hv, by rw [map_smul]; exact mul_ne_zero hs h⟩

variable {L : Pair → Link}

/-- Scaled composed center with dial a, depending on the mesh gauge,
scale and scaled input center. -/
def T (K L : Pair → Link) (p : Pair × ℝ × Pair) (a : ℝ) : Pair :=
  zoom (L p.1) (a, 0) p.2.1
    (0, zoom (K p.1) (0, a) p.2.1 (0, p.2.2))

lemma T_limit (K L : Pair → Link) (x : Pair) (a : ℝ) :
    T K L (0, 0, x) a = dial (K 0) (L 0) a x := by
  change zoom _ _ 0 (0, zoom _ _ 0 _) = _
  rw [zoom_matrix, zoom_matrix]
  rfl

lemma T_smooth (hk : Stock S K) (hl : Stock S L) (v : Pair) :
    ContDiffAt ℝ 1 (Function.uncurry (T K L)) ((0, 0, v), 0) := by
  unfold T
  cd [hk.toRegular.smooth_zoom (0, v),
      hl.toRegular.smooth_zoom (0, zoom (K 0) 0 0 (0, v))]
  all_goals rfl

lemma T_velocity (hk : Stock S K) (hl : Stock S L) (v : Pair) :
    Tendsto (fun p => deriv (T K L p) 0) (𝓝 (0, 0, v)) (𝓝 (velocity (K 0) (L 0) v)) := by
  have h : ContDiffAt ℝ 0 (fun p => deriv (T K L p) 0) (0, 0, v) := by
    cd [T_smooth hk hl v]
  rw [velocity, ← funext (T_limit K L v)]
  exact h.continuousAt

lemma scale_zoom_zero (F : Link) (b : Pair) {s : ℝ} (hs : s ≠ 0) (x : Pair) :
    s • zoom F b s (0, x) = (F 0 (s • x, b)).1 := by
  rw [scale_zoom _ _ hs,
    show s • ((0 : ℝ), x) = (0, s • x) from Prod.ext (smul_zero _) rfl]
  rfl

lemma T_provides (hk : Stock S K) (hl : Stock S L) (v : Pair) (C : Set Pair) :
    ∀ᶠ p in 𝓝 ((0 : Pair), (0 : ℝ), v),
      Wind.IsMesh p.1 → p.2.1 ≠ 0 → p.2.1 • p.2.2 ∈ C →
      Provides S C (p.2.1 • T K L p 0) (p.2.1 • deriv (T K L p) 0) := by
  let l := 𝓝 ((0 : Pair), (0 : ℝ), v)
  have hx : Tendsto (fun p => ((0 : ℝ), p.2.1 • p.2.2)) l (𝓝 0) := by
    refine tendsto_const_nhds.prodMk_nhds ?_
    rw [← zero_smul ℝ v]
    exact continuousAt_snd.fst.tendsto.smul continuousAt_snd.snd.tendsto
  have hm : Tendsto (fun p => move (K p.1) 0 (0, p.2.1 • p.2.2)) l (𝓝 0) := by
    have h := hk.smooth.continuousAt.tendsto
    change Tendsto _ _ (𝓝 (move (K 0) 0 0)) at h
    rw [show move (K 0) 0 0 = 0 from hk.fix.self_of_nhds] at h
    exact h.comp ((continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds).prodMk_nhds hx)
  filter_upwards [(continuousAt_fst.tendsto.prodMk_nhds hx).eventually hk.mesh,
    (continuousAt_fst.tendsto.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds hm)).eventually hl.mesh] with p h₁ h₂ hp hs hx
  have he : (fun a => ((K p.1 0).product (L p.1 0) (p.2.1 • p.2.2, 0) a).1) =
      p.2.1 • T K L p := by
    funext a
    rw [Pi.smul_apply, T, scale_zoom_zero _ _ hs, scale_zoom_zero _ _ hs]
    rfl
  refine ⟨K p.1, L p.1, _, hx, h₁ hp, h₂ hp, congrFun he 0, ?_⟩
  rw [he, deriv_const_smul_field]

/-- Obtain an offer by solving for the input center while aiming at the target.
This implicit function problem is regular in scaled units. -/
lemma offer (hk : Stock S K) (hl : Stock S L)
    {v : Pair} (hv : ∀ᶠ p in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 v, p.1 • p.2 ∈ C)
    {M : End} (he : dial (K 0) (L 0) 0 = M) (hd : M.det ≠ 0) :
    Offer S C (M v) (velocity (K 0) (L 0) v) := by
  let f (q : (Pair × ℝ × Pair) × Pair) :=
    T K L (q.1.1, q.1.2.1, q.2) 0 - q.1.2.2
  let p := ((0 : Pair), (0 : ℝ), M v)
  have hf : ContDiffAt ℝ 1 f (p, v) := by
    unfold f p
    cd [T_smooth hk hl v]
  have he' (x) : f (p, x) = M x - M v := by
    change T K L (0, 0, x) 0 - M v = _
    rw [T_limit, he]
  have hi : (fderiv ℝ (fun x => f (p, x)) v).IsInvertible := by
    simp_rw [he']
    rw [(M.hasFDerivAt.sub_const (M v)).fderiv, isInvertible_iff]
    exact hd
  obtain ⟨X, hxv, hX, hsol, -⟩ := exists_implicit hf one_ne_zero (by rw [he', sub_self]) hi
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (M v)
  let η (z : ℝ × Pair) := Wind.mesh ⌈z.1⁻¹⌉₊
  have hη : Tendsto η l (𝓝 0) :=
    Wind.tendsto_mesh.comp (tendsto_nat_ceil_atTop.comp
      (tendsto_inv_nhdsGT_zero.comp tendsto_fst))
  have hs : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  let x (z : ℝ × Pair) := X (η z, z)
  have hp : Tendsto (fun z => (η z, z)) l (𝓝 p) :=
    hη.prodMk_nhds (hs.prodMk_nhds tendsto_snd)
  have hx : Tendsto x l (𝓝 v) := by
    have h := hX.continuousAt.tendsto
    rw [hxv] at h
    exact h.comp hp
  have ht := hη.prodMk_nhds (hs.prodMk_nhds hx)
  refine ⟨_, (T_velocity hk hl v).comp ht, ?_⟩
  filter_upwards [hp.eventually hsol, ht.eventually (T_provides hk hl v C),
    (tendsto_fst.prodMk hx).eventually hv, tendsto_fst self_mem_nhdsWithin]
    with z he ht hv hs
  have hs : 0 < z.1 := hs
  have hm : Wind.IsMesh (η z) := Wind.isMesh_mesh (Nat.ceil_pos.mpr (inv_pos.mpr hs))
  have he : T K L (η z, z.1, x z) 0 = z.2 := sub_eq_zero.mp he
  rw [← he]
  exact ht hm hs.ne' hv

/-- Pick three links so the velocities in the two joining bindings
are independent. Use one binding as dial, filling the other, or vice versa.
For both options we reach the same target; the two dial velocities remain
independent. -/
lemma offers (hs : S.Good) (hc : S.Collinear P) (hC : IsCone C) :
    ∃ w u u', w ≠ 0 ∧ Offer S C w u ∧ Offer S C w u' ∧ area u u' ≠ 0 := by
  obtain ⟨v, hv, hcone⟩ := hC.2
  obtain ⟨F, hf, -⟩ := large hc 0
  obtain ⟨G, hg, h⟩ := next_link hc hf hv hv
  have hu : velocity F G v ≠ 0 := fun he => h (by rw [he, map_zero])
  obtain ⟨H, hh, hne⟩ := next_link hc hg (hf.matrix_ne hv) hu
  let M := matrix H 0 * matrix G 0 * matrix F 0
  have hd : M.det ≠ 0 := by
    unfold M
    rw [det_mul, det_mul, hf.det, hg.det, hh.det, mul_one, mul_one]
    exact one_ne_zero
  have hw : M v ≠ 0 := hh.matrix_ne (hg.matrix_ne (hf.matrix_ne hv))
  obtain ⟨K, hk⟩ := fill hs hf hg
  obtain ⟨L, hl⟩ := fill hs hg hh
  have hu := offer hf.stock hl.toStock hcone (by
    change matrix (L 0) 0 * matrix F 0 = M
    rw [hl.rule0.self_of_nhds]; rfl) hd
  have hu' := offer hk.toStock hh.stock hcone (by
    change matrix H 0 * matrix (K 0) 0 = M
    rw [hk.rule0.self_of_nhds]; rfl) hd
  refine ⟨_, _, _, hw, hu, hu', ?_⟩
  have e₁ : velocity F (L 0) v = matrix H 0 (velocity F G v) := by
    have ht : Tendsto (fun a => (a, (0 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have h := (matrix H 0).hasFDerivAt.comp_hasDerivAt _ (hf.dial_diff hg v).hasDerivAt
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [ht.eventually hl.rule0] with a ha
    rw [dial, ha]
    rfl
  have e₂ : velocity (K 0) H v = velocity G H (matrix F 0 v) := by
    have ht : Tendsto (fun a => ((0 : ℝ), a)) (𝓝 (0 : ℝ)) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [ht.eventually hk.rule0] with a ha
    rw [dial, ha]
    rfl
  rw [e₁, e₂]
  exact hne

/-! ## Detecting an east component -/

lemma detects_planar {U : Setup} (hσ : U.σ ≠ 0) {x : Pair} (hx : ‖x‖ < U.r)
    {G : Cross 2} (hg : U.toStation.Passes U.σ G (𝓝 (x, 0)))
    (hz : (G (x, 0)).1 = 0) (hne : (G.tangent (x, 0) (0, 0, 1)).1.1 ≠ 0) :
    U.Detect := by
  obtain ⟨H, hh, he⟩ := Cross.Passes.lift hg hσ
  rw [← U.spin_one] at hh he
  let F := H (U.m, U.h, U.spin 1)
  refine ⟨x, hx, _, Cross.Full.spin hh, ?_, ?_⟩
  · change (F (Port.incl (x, 0))).1 = 0
    rw [show F _ = _ from he.self_of_nhds]
    exact Prod.ext hz rfl
  · have hd : DifferentiableAt ℝ F (Port.incl (x, 0)) := hh.passes.diff
    have h₁ := hd.hasFDerivAt.comp (x, 0) Port.incl.hasFDerivAt
    have h₂ := Port.incl.hasFDerivAt.comp _ hg.diff.hasFDerivAt
    have e := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) (0, 0, 1)
    exact (congrArg (·.1.1.1) e).trans_ne hne

/-- Reverse a test on the first binding of a passage starting at center zero.
If binding variation and initial-momentum variation have independent effects
on final center, varying binding while keeping final center fixed can only be
compensated by changing initial position. In reverse this means a final binding
variation moves final position. -/
lemma detects_reverse {U : Setup} (hσ : U.σ ≠ 0)
    {F : Cross 2} (hf : U.toStation.Passes U.σ F (𝓝 0))
    (hy : ‖(F 0).1‖ < U.r)
    (hne : area (F.block 0 e₂) (F.tangent 0 (0, 1, 0)).1 ≠ 0) :
    U.Detect := by
  obtain ⟨G, hg, he, -⟩ := Cross.Passes.reverse hf
  have hz : (G (F.back 0)).1 = 0 :=
    (congrArg Prod.fst he.self_of_nhds).trans (map_zero (Center.back 2))
  refine detects_planar hσ (x := Center.back 2 (F 0).1)
    (by rw [Center.norm_back]; exact hy) hg hz ?_
  change (G.tangent (F.back 0) (0, 0, 1)).1.1 ≠ 0
  obtain ⟨⟨v, b, c⟩, e⟩ := Cross.surjective_tangent_back he hf.diff hg.diff (0, 0, 1)
  have hb : b = 1 := congrArg (·.2.2) e
  have hc : c = 0 := congrArg (·.2.1) e
  subst b c
  rw [← e, Cross.tangent_reverse he hf.diff hg.diff (v, 1, 0)]
  change -v.1 ≠ 0
  rw [neg_ne_zero]
  have h0 : (F.tangent 0 (v, 1, 0)).1 = 0 := by
    have h : Center.back 2 _ = 0 := congrArg Prod.fst e
    rw [← Center.back_back (F.tangent 0 (v, 1, 0)).1, h, map_zero]
  have hx : F.block 0 v + (F.tangent 0 (0, 1, 0)).1 = 0 := by
    have h : ((v, 0) : Port 2) + (0, 1, 0) = (v, 1, 0) := Prod.ext (add_zero _) (zero_add _)
    rw [← h, Cross.tangent, map_add] at h0
    exact h0
  have h : area e₂ v ≠ 0 := by
    rw [eq_neg_of_add_eq_zero_right hx, map_neg, area_map] at hne
    exact right_ne_zero_of_mul (neg_ne_zero.mp hne)
  simpa only [area_apply, fst_e₂, snd_e₂, zero_mul, mul_one, zero_sub, neg_ne_zero] using h

lemma Solid.block_limit (hf : Solid S F) (v : Pair) :
    Tendsto (fun s => (F s).block 0 v) (𝓝 0) (𝓝 (matrix F 0 v)) := by
  have h := hf.passes.smooth.self_of_nhds
  have hc : ContDiffAt ℝ 0 (fun s => (fderiv ℝ (F s) 0 (v, 0)).1) 0 := by
    cd [h]
    all_goals rfl
  have he : matrix F 0 v = (fderiv ℝ (F 0) 0 (v, 0)).1 := by
    change fderiv ℝ (move F 0) 0 (0, v) = _
    unfold move
    fd [h] <;> rfl
  rw [he]
  exact hc.continuousAt

/-- Scaled output center at zero input center. -/
def output (F : Link) (s a : ℝ) := zoom F (a, 0) s (1, 0)

lemma Solid.output_smooth (hf : Solid S F) :
    ContDiffAt ℝ 1 (Function.uncurry (output F)) 0 := by
  unfold output
  cd [hf.smooth_zoom (1, 0)]
  all_goals rfl

lemma scale_output {s : ℝ} (hs : s ≠ 0) (F : Link) (a : ℝ) :
    s • output F s a = (F s (0, a, 0)).1 := by
  have e : s • ((1 : ℝ), (0 : Pair)) = (s, 0) := Prod.ext (mul_one _) (smul_zero _)
  rw [output, scale_zoom _ _ hs, e]
  rfl

lemma scale_output_deriv {s : ℝ} (hs : s ≠ 0) (hd : DifferentiableAt ℝ (F s) 0) :
    s • deriv (output F s) 0 = ((F s).tangent 0 (0, 1, 0)).1 := by
  have he : s • output F s = (fun a => (F s (0, a, 0)).1) :=
    funext (scale_output hs F)
  rw [← deriv_const_smul_field, he]
  fd [hd]
  all_goals rfl

/-- Obtain detection for small positive spin. -/
lemma detector (hc : S.Collinear P) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ s in 𝓝 0, 0 < s → (S.setup s K).Detect := by
  obtain ⟨F, hf, hne⟩ := fresh hc (u := fun _ => 0) (k := 1)
    (t := e₂) (differentiableAt_const _) (.inl one_ne_zero)
    (norm_ne_zero_iff.mp (norm_e₂.trans_ne one_ne_zero))
  let B (s : ℝ) := (F s).block 0 e₂
  let D (s : ℝ) := deriv (output F s) 0
  have h : ∀ᶠ s in 𝓝 0, area (B s) (D s) ≠ 0 := by
    have hd : ContDiffAt ℝ 0 D 0 := by
      unfold D
      cd [hf.output_smooth]
      all_goals rfl
    have ha := ((area.continuous₂.tendsto _).comp
      ((hf.block_limit e₂).prodMk_nhds hd.continuousAt.tendsto))
    apply ha.eventually_ne
    change area _ (deriv (output F 0) 0) ≠ 0
    have he : output F 0 = (fun a => jac F (a, 0) (1, 0)) :=
      funext fun _ => zoom_zero ..
    rwa [he]
  have ho : Tendsto (fun s => ‖output F s 0‖) (𝓝 0) (𝓝 ‖output F 0 0‖) :=
    (hf.output_smooth.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).norm
  have ht : Tendsto (fun s => (s, (0 : Port 2))) (𝓝 (0 : ℝ)) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [eventually_gt_atTop ‖output F 0 0‖] with K hK
  filter_upwards [h, ho.eventually (gt_mem_nhds hK),
    ht.eventually (Cross.Realizes.eventually hf.passes)] with s hne hy hp hs
  have hf := Cross.Realizes.passes hp
  refine detects_reverse hs.ne' hf ?_ ?_
  · change ‖(F s (0, 0, 0)).1‖ < K * s
    rw [← scale_output hs.ne', norm_smul, Real.norm_of_nonneg hs.le, mul_comm K s]
    exact mul_lt_mul_of_pos_left hy hs
  · rw [← scale_output_deriv hs.ne' hf.diff, map_smul]
    exact mul_ne_zero hs.ne' hne

end Transport

/-! ## Assembly -/

open Transport

/-- From collinear holonomy: cone access and a transverse dial. -/
public theorem control {S : Station} {P : Loss.Hol.Dock}
    (hs : S.Good) (hc : S.Collinear P) : Control S := by
  refine ⟨(supply hs hc).access, fun C hC => ?_⟩
  obtain ⟨_, _, _, hw, hu, hv, hne⟩ := offers hs hc hC
  obtain ⟨D, hD, h⟩ := hu.combine hw hv hne
  refine ⟨D, hD, fun y hy t ht => ?_⟩
  obtain ⟨a, ⟨F, G, x, hx, hf, hg, he, rfl⟩, ha⟩ := h y hy t ht
  exact ⟨F, G, x, hx, hf, hg, he, ha⟩

/-- From collinear holonomy: regular passage with binding sensitivity
for small spin. -/
public theorem detect {S : Station} {P : Loss.Hol.Dock}
    (hc : S.Collinear P) {σs : ℕ → ℝ} (hσ : SmallSpin σs) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ n in atTop, (S.setup (σs n) K).Detect := by
  filter_upwards [detector hc] with K h
  exact (hσ.tendsto.eventually h).mono fun n hn => hn (hσ.pos n)

end OAI.MathematicalPhysics.NewtonianGravity.Two.R
