module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Bridge.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Metric

/-!
# Families of lenses

We verify `API` (families and seed), using the single-lens geometry
and stability results of `Geometry`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

public section
noncomputable section
section
namespace Optics.Bridge
open SmoothBranching

open Set Filter Topology Kerr
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## First variation for families with edge variation spanning jets

Verification of the abstract fine family hypotheses. The angular and parameter
variations have parallel formulas: pull back the tautological identity at a normal
launch; the source term is the normal momentum evaluated on launch position motion,
which equals edge variation (hence zero for angular variations).
-/

section Fine
open SmoothBranching.Extensions
open scoped SmoothBranching.TangentTactic

variable {c : Cyl} {M : ℕ} {s t : Bool} {a : V 2}

private def lift (f : V 3 → ℝ) (s : Bool) (a : V 2) := launch f (sph.param s a)

section Pullback

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [RayAPI] {f : D → V 3 → ℝ} {x : D → V 2} {d : D}

/-- For any differentiable variation through successful launches at the edge. -/
private lemma pullback
    (h : Live c M t (lift (f d) s (x d)))
    (hq : DifferentiableAt ℝ (fun z => lift (f z) s (x z)) d)
    (v : D) :
    let q z := lift (f z) s (x z)
    let n := (q d).2 ⬝ᵥ (fderiv ℝ q d v).1
    let L z := c.lens (f z)
    let X z := (L z).X s t (x z)
    let T z := (L z).T s (x z)
    let P z := (L z).P s t (x z)
    fderiv ℝ T d v - P d ⬝ᵥ fderiv ℝ X d v = (weight c t (q d))⁻¹ * n ∧
    (n = 0 → fderiv ℝ X d v = 0 → fderiv ℝ P d v = 0 → (fderiv ℝ q d v).1 = 0) := by
  intro q n L X T P
  have eq : X =ᶠ[𝓝 d] Y c t ∘ q :=
    (hq.continuousAt.eventually h.eventually).mono fun _ hh => X_eq hh.good hh.hit
  have C := h.contact
  rw [eq.fderiv_eq,
    show T = c.time ∘ q from rfl,
    show P = slope c t ∘ q from rfl,
    fderiv_comp d (C.angle.differentiableAt (by decide)) hq,
    fderiv_comp d (C.time.differentiableAt (by decide)) hq,
    fderiv_comp d (C.slope.differentiableAt (by decide)) hq]
  exact ⟨(eq_inv_mul_iff_mul_eq₀ C.positive.ne').mpr (h.identity _), C.immersion _⟩

end Pullback

/-- Angular variations are tangent to the edge, with injective position variation. -/
private lemma angular [RayAPI] {f : V 3 → ℝ} (g : c.HasLens f M)
    (h : Live c M t (lift f s a)) (v : V 2) :
    let L := c.lens f
    let dX := fderiv ℝ (L.X s t) a v
    fderiv ℝ (L.T s) a v = L.P s t a ⬝ᵥ dX ∧
      (dX = 0 → fderiv ℝ (L.P s t) a v = 0 → v = 0) := by
  let q := lift f s
  have A (a) := g.edge.valid g.good.w_lt (unit_param s a)
  have A' := (A a).of_le (l := 1) (by decide)
  have dq : DifferentiableAt ℝ q a :=
    (((A a).launch_smooth (l := 1) (by decide)).comp _
      (sph.contDiff_param ..).contDiffAt).differentiableAt one_ne_zero
  have dn : (q a).2 ⬝ᵥ (fderiv ℝ q a v).1 = 0 := by
    have e := DFunLike.congr_fun (congrArg (fun f => fderiv ℝ f a)
      (show (fun x => slack f (q x).1) = (fun _ => (0 : ℝ)) from funext fun x => (A x).level)) v
    tangent_deriv at e
    · exact (A'.pairing _).symm.trans e
    · exact dq
    · exact A'.slack_smooth.differentiableAt one_ne_zero
  obtain ⟨v1, v2⟩ := pullback (x := fun x => x) (f := fun _ => f) h dq v
  refine ⟨sub_eq_zero.mp (v1.trans ?_), fun hx hp => ?_⟩
  · exact mul_eq_zero_of_right _ dn
  · have dz : (fderiv ℝ q a v).1 = 0 := v2 dn hx hp
    have eq (x) : tx 0 (q x).1 = _ := tx_launch f (sph.param s x)
    have left : (fun x => sph.proj s (ang (tx 0 (q x).1))) = (fun x => x) := by
      funext x
      rw [eq, (A x).ang_eq, sph.proj_param]
    have e := DFunLike.congr_fun (congrArg (fun f => fderiv ℝ f a) left) v
    tangent_deriv at e
    · rw [dz, tx_zero_zero, map_zero, map_zero] at e
      exact e.symm
    · exact dq
    · rw [eq]
      exact differentiableAt_ang (A a).x_lt
    · rw [eq, (A a).ang_eq]
      have hn := ne_of_eq_of_ne (sph.denom_param s a) (sph.factor_pos a).ne'
      exact (sph.contDiffAt_proj _ 1 hn).differentiableAt one_ne_zero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : (ℝ × E) × V 3 → ℝ} {p : ℝ × E}

private def edge (F : (ℝ × E) × V 3 → ℝ) (p : ℝ × E) (n : V 3) := F (p, n)
private def family (c : Cyl) (F : (ℝ × E) × V 3 → ℝ) (p : ℝ × E) :=
  c.lens (edge F p)
private def R (F : (ℝ × E) × V 3 → ℝ) (p : ℝ × E) (v : E) (n : V 3) :=
  fderiv ℝ F (p, n) ((0, v), 0)

/-- For parameter variations, normal component is graph variation. -/
private lemma parameter (g : c.HasLens (edge F p) M)
    (hF : ContDiffAt ℝ 6 F (p, sph.param s a))
    (dq : DifferentiableAt ℝ (fun p => lift (edge F p) s a) p)
    (v : E) :
    let q z := lift (edge F z) s a
    (q p).2 ⬝ᵥ (fderiv ℝ q p (0, v)).1 = R F p v (sph.param s a) := by
  intro q
  let n := sph.param s a
  have A := (g.edge.valid g.good.w_lt (unit_param s a)).of_le (l := 1) (by decide)
  have pos : (fun z => (q z).1) = (fun z => (2 - F (z, n)) • n) :=
    funext fun z => launch_pos (edge F z) n
  have e := DFunLike.congr_fun (congrArg (fun f => fderiv ℝ f p) pos) (0, v)
  tangent_deriv at e
  · have en : (q p).2 ⬝ᵥ (-n) = 1 := A.radial
    rw [e, smul_zero, add_zero, zero_sub, neg_smul, ← smul_neg,
      dotProduct_smul, en, smul_eq_mul, mul_one]
    rfl
  · exact dq
  · exact hF.differentiableAt (by decide)

private lemma rich (hF : ∀ n, rad n = 1 → ContDiffAt ℝ 6 F (p, n))
    (h : JetControl.OnSphere 4 3 (R F p)) :
    Lens.Rich (JetControl.view (R F p)) := by
  constructor
  · intro s v x
    exact (((hF _ (unit_param s x)).fderiv_right (m := 4) (by decide)).comp x
      (contDiffAt_const.prodMk (sph.contDiff_param ..).contDiffAt)).clm_apply contDiffAt_const
  · intro s x f hf
    obtain ⟨v, hv⟩ := h.single s x f hf
    exact ⟨v, hv.eq⟩
  · intro s t x y ne f g hf hg
    obtain ⟨v, hv, hv'⟩ := h.paired s x t y (fun e => ne (Subtype.ext e)) f hf g hg
    exact ⟨v, hv.eq, hv'.eq⟩

variable [Cyl.API] [RayAPI]

private lemma wave
    (g : ∀ᶠ p' in 𝓝 p, c.HasLens (edge F p') M)
    (hF : ∀ n, rad n = 1 → ContDiffAt ℝ 6 F (p, n))
    (h : (family c F p).Winner s t a) :
    Lens.WaveAt (family c F) p (JetControl.view (R F p) s) s t a := by
  have gp := g.self_of_nhds
  let q (z : (ℝ × E) × V 2) := lift (edge F z.1) s z.2
  have dq (a) : ContDiffAt ℝ 5 q (p, a) :=
    let A := gp.edge.valid gp.good.w_lt (unit_param s a)
    (A.launch_smooth_family (l := 5) (by decide) (hF _ A.unit)).comp (p, a)
      (contDiffAt_fst.prodMk ((sph.contDiff_param ..).contDiffAt.comp _ contDiffAt_snd))
  have L : Live c M t (q (p, a)) := live_of_winner gp h
  have lives := (dq a).continuousAt.eventually L.eventually
  have shot := L.shot.comp _ (dq a)
  refine ⟨shot.fst.snd.congr_of_eventuallyEq ?_, shot.fst.fst, shot.snd.snd,
    fun v => (angular gp L v).2, ?_, ?_⟩
  · exact lives.mono fun _ h' => X_eq gp.good h'.hit
  · filter_upwards [lives, continuousAt_fst.eventually g] with z hz gz u
    exact (angular gz hz u).1
  · have ne := L.contact.positive.ne'
    have slice : ContDiffAt ℝ 5 (fun x => (p, x)) a :=
      contDiffAt_const.prodMk contDiffAt_id
    refine ⟨_, ((shot.snd.fst.comp _ slice).inv ne).of_le (by decide), inv_ne_zero ne, ?_⟩
    intro v
    filter_upwards [slice.continuousAt.eventually lives] with y hy
    have dq' := ((dq y).comp p
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide)
    exact (pullback (f := edge F) (x := fun _ => y) hy dq' (0, v)).1.trans
      (congrArg (_ * ·) (parameter gp (hF _ (unit_param s y)) dq' v))

private theorem fine {U : Set (ℝ × E)}
    (hU : IsOpen U)
    (g : ∀ p ∈ U, c.HasLens (fun n => F (p, n)) M)
    (hF : ∀ p ∈ U, ∀ n, rad n = 1 → ContDiffAt ℝ 6 F (p, n))
    (h : ∀ p ∈ U, JetControl.OnSphere 4 3
      (fun (v : E) n => fderiv ℝ F (p, n) ((0, v), 0))) :
    Lens.Fine (fun p => c.lens (fun n => F (p, n))) U := by
  have ge (p) (hp : p ∈ U) : ∀ᶠ p' in 𝓝 p, c.HasLens (edge F p') M :=
    eventually_mem_set.mpr (hU.mem_nhds hp) |>.mono g
  refine ⟨hU, fun _ hp => sound (g _ hp), ?_, ?_⟩
  · intro p hp
    have gp := g _ hp
    refine near gp (.const gp.good)
      ⟨gp.edge, (ge _ hp).mono fun _ hh => hh.edge, fun _ hn => ?_⟩
    exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen (hF _ hp _ hn).tendsCAt
  · intro p hp
    exact ⟨_, rich (hF _ hp) (h _ hp), fun _ _ _ => wave (ge _ hp) (hF _ hp)⟩

end Fine

/-!
## Regular seed lens

In the exact Schwarzschild cylinder with constant-depth edge, arrivals
freeze radially: the causal relation is preserved when both endpoints
are reset to any common angle. Thus the cut is constant, and one winning
source for each label is the raw angle of the endpoint. By forward lens
consistency this completely determines winners and shots.
-/

section Seed

/-- Criterion using a smooth inverse to the hit map. -/
private theorem clear {L : Lens} {R : V 3 → V 3}
    (S : L.Sound)
    (hR : ∀ y : sph 2, DifferentiableAt ℝ R (sph.incl y))
    (e : ∀ z, R (sph.incl (L.hit z)) = sph.incl z) :
    L.Clear := by
  constructor
  · intro y z hz z' hz'
    have he := congrArg (fun y => R (sph.incl y)) ((S.hit y z hz).trans (S.hit y z' hz').symm)
    exact Subtype.ext ((e z).symm.trans (he.trans (e z')))
  intro y z hw
  have chart (x : sph 2) : ∃ b, x ∈ (sph.stereo b).source :=
    ⟨_, (zero_lt_one.trans_le (sph.denom_side x)).ne'⟩
  obtain ⟨s, hz⟩ := chart z
  obtain ⟨t, hy⟩ := chart y
  refine ⟨s, t, hz, hy, ?_⟩
  let a := sph.stereo s z
  have ea : (sph.stereo s).symm a = z := (sph.stereo s).left_inv hz
  have hX : DifferentiableAt ℝ (L.X s t) a :=
    (S.near.X _ _ _ ⟨y, hy, ea.symm ▸ hw⟩).contDiffAt.differentiableAt (by decide)
  have tz := (sph.continuous_stereo_symm s).tendsto a
  rw [ea] at tz
  have th := (S.near.hit _ _ hw).comp (tendsto_const_pure.prodMk tz)
  rw [S.hit _ _ hw] at th
  have ee : ∀ᶠ x in 𝓝 a, R (sph.param t (L.X s t x)) = sph.param s x := by
    filter_upwards [th.eventually ((sph.stereo t).open_source.mem_nhds hy)] with x hx
    exact (congrArg (fun y => R (sph.incl y)) ((sph.stereo t).left_inv hx)).trans (e _)
  let A := sph.proj s ∘ R ∘ sph.param t
  have hA : DifferentiableAt ℝ A (L.X s t a) := by
    apply DifferentiableAt.comp
    · dsimp only [Function.comp_apply]
      rw [ee.self_of_nhds, show sph.param s a = sph.incl z from congrArg sph.incl ea]
      exact (sph.contDiffAt_proj s 1 hz).differentiableAt one_ne_zero
    · apply DifferentiableAt.comp
      · exact hR ((sph.stereo t).symm (L.X s t a))
      · exact (sph.contDiff_param t 1).differentiable one_ne_zero _
  have he : A ∘ L.X s t =ᶠ[𝓝 a] id :=
    ee.mono fun _ e' => (congrArg _ e').trans (sph.proj_param ..)
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp a hA hX, fderiv_id] at hd
  exact Function.LeftInverse.injective (g := fderiv ℝ A (L.X s t a)) (DFunLike.congr_fun hd)

private def freeze (n : V 3) (z : V 4) := polar (z 0) (x z) n

variable {n : V 3} {z : V 4}

private lemma freeze_c (hz : x z < 2) : ContDiffAt ℝ 1 (freeze n) z :=
  contDiffAt_polar (contDiffAt_apply ..) (contDiffAt_x hz) contDiffAt_const

private lemma freeze_dx (hn : rad n = 1) (hz : x z < 2) (v : V 4) :
    let u := fderiv ℝ (freeze n) z v
    u 0 = v 0 ∧
    fderiv ℝ x (freeze n z) u = fderiv ℝ x z v ∧
    fderiv ℝ ang (freeze n z) u = 0 := by
  have H := (freeze_c (n := n) hz).differentiableAt one_ne_zero
  have hz' : x (freeze n z) < 2 := (x_polar _ hz hn).trans_lt hz
  have near := (continuous_x.tendsto z).eventually (gt_mem_nhds hz)
  refine ⟨?_, ?_, ?_⟩
  · refine (DFunLike.congr_fun (fderiv_apply H 0).symm v).trans ?_
    exact DFunLike.congr_fun ((ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.fderiv) v
  · have he : x ∘ freeze n =ᶠ[𝓝 z] x := near.mono fun _ h => x_polar _ h hn
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (differentiableAt_x hz') H] at hd
    exact DFunLike.congr_fun hd v
  · have he : ang ∘ freeze n =ᶠ[𝓝 z] fun _ => n := near.mono fun _ h => ang_polar _ h hn
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z (differentiableAt_ang hz') H, fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd v

variable [Lor.PathTheory]
  {c : Cyl} {M : ℕ}
  (hg : ∀ z ∈ c.dom, c.g z = Model.g 0 z)

include hg

private lemma freeze_causal (g : c.Good 6 M)
    (hn : rad n = 1) {P Q : V 4} (h : c.Causal P Q) :
    c.Causal (freeze n P) (freeze n Q) := by
  have eq {z} (hz : z ∈ c.dom) : x (freeze n z) = x z := x_polar _ (g.depth_lt hz) hn
  have maps : MapsTo (freeze n) c.dom c.dom :=
    fun _ hz => ⟨hz.1, by rw [eq hz]; exact hz.2⟩
  refine h.map maps (fun _ hz => cdAt_flat_iff.mpr (freeze_c (g.depth_lt hz))) ?_
  intro z hz v hv
  rw [jac_flat_mulVec]
  obtain ⟨h₁, h₂⟩ := (g.sliced hz).causal_iff.mp hv
  obtain ⟨ht, hx, ha⟩ := freeze_dx hn (g.depth_lt hz) v
  refine (g.sliced (maps hz)).causal_iff.mpr ⟨le_trans ?_ h₁, ht.symm ▸ h₂⟩
  rw [hg _ (maps hz), hg _ hz, Model.bil_g_zero, Model.bil_g_zero, ht, hx, ha,
    zero_dotProduct, eq hz]
  exact add_le_add le_rfl (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

variable [Cyl.API] {f : V 3 → ℝ} {r : ℝ}
  (hf : ∀ n, rad n = 1 → f n = r)
  (g : c.HasLens f M)

include hf g

/-- Every raw angle at a winning time is reachable from the edge
at that angle. -/
private lemma reaches (y : sph 2) (hn : rad n = 1) :
    c.Causal (edgePt f n) (polar (cut c f y) 0 n) := by
  obtain ⟨z, h⟩ := exists_win g y
  have hc := freeze_causal hg g.good hn ((wins_iff_causal g).mp h)
  rw [freeze, g.edge.x_edgePt g.good (unit z), hf _ (unit z), ← hf _ hn,
    freeze, (front g y).x_eq] at hc
  exact hc

private lemma cut_le (y y' : sph 2) :
    cut c f y ≤ cut c f y' := by
  have hn := Scri.fly_unit (g := c.g) (s := 0) (t := cut c f y') (unit y)
  refine ((g.good.future_face (source g) g.edge.time (unit y)).mp
    ⟨_, g.edge.mem_cap g.good hn, ?_⟩).2
  rw [Cyl.face, Scri.toFace, dir_eq (unit y)]
  exact reaches hg hf g y' hn

private theorem seed [RayAPI] : (c.lens f).Clear := by
  obtain ⟨o⟩ := (inferInstance : Nonempty (sph 2))
  let T := cut c f o
  have ht : T ∈ c.times := cut_mem g o
  have const (y) : cut c f y = T := le_antisymm (cut_le hg hf g y o) (cut_le hg hf g o y)
  have S := sound g
  refine clear (R := Scri.fly c.g 0 T) S ?_ ?_
  · intro y
    have h := g.good.air.fly_c g.edge.time ht (Scri.ne_of_unit (unit y))
    exact (h.comp (sph.incl y) (f := fun n => (0, T, n))
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))).differentiableAt (by decide)
  · intro z
    let y : sph 2 := ⟨Scri.fly c.g T 0 (sph.incl z), rad_eq_one.mp (Scri.fly_unit (unit z))⟩
    have e : Scri.fly c.g 0 T (sph.incl y) = sph.incl z :=
      g.good.air.fly_back ht g.edge.time _
    have hw : (c.lens f).wins y z := by
      apply (wins_iff_causal g).mpr
      rw [point, const y, Cyl.face, Scri.toFace, dir_eq (unit y), e]
      exact reaches hg hf g o (unit z)
    rw [S.hit y z hw, e]

end Seed

/-! ## Second contract -/

theorem api [Cyl.API] [RayAPI] [Lor.PathTheory] : API where
  fine := fine
  seed g hg hf := seed hg hf g

end Optics.Bridge
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Optics.Bridge.api

end Assembly.Main
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
