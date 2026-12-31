module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.Setup.Gear
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Graph.ExactEquationForGraphState
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.GraphOp.BandsLaw

/-!
# Proof of the spectral propagation and comparison laws

For comparison, we put both the physical state and the
comparator in the framework of the graph equation solver, on the
same operator with a small residual. For the comparator the residual
contains a term due to mismatch of viscosity and of input velocity
(the latter reduces to just far velocity for Euler launch comparison).
We estimate this term by taking advantage of the larger vertical
derivative units available on the comparator.

The spectrum conclusion just applies the band theorem with the now
verified hypotheses. See the end for assembly of all three results.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff FastVector

namespace VorticityPreparation.VortexLayer.Graph

open Spec

namespace Setup

/-!
## The graph operator on a window

Continuity of the coefficients; the solver input hypotheses;
accuracy on the physical fields.

At this point the exact physical velocity (and source) is replaced by
the far + near operator, at the cost of an exponentially small residual.
The state itself is still the **exact** one. This solves the solver
input problem at the level of such states; it does not require, say,
a spectral approximation with controlled time derivative as input.
-/

section

open scoped Principal.Fast

variable {p : Setup} {t σ : ℝ}

lemma nhds_right (ht : t ∈ Ico p.t₀ p.t₁) : p.I ∩ Ici t ∈ 𝓝[≥] t :=
  inter_mem (Icc_mem_nhdsGE_of_mem ht) self_mem_nhdsWithin

/-! ### Right continuity of coefficients -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma mapC (L : E →L[ℝ] F) {s : Set ℝ} {f : ℝ → E} (hf : ContinuousWithinAt f s t) :
    ContinuousWithinAt (fun a => L (f a)) s t :=
  L.continuous.continuousAt.comp_continuousWithinAt hf

private lemma zC {s : Set ℝ} {f : ℝ → R3} (hf : ContinuousWithinAt f s t) :
    ContinuousWithinAt (fun a => f a 2) s t :=
  mapC (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ) hf

private lemma putC {s : Set ℝ} {f : ℝ → R3} {g : ℝ → ℝ}
    (hf : ContinuousWithinAt f s t) (hg : ContinuousWithinAt g s t) :
    ContinuousWithinAt (fun a => put (hor (f a)) (g a)) s t :=
  mapC putCLM (f := fun a => (hor (f a), g a)) ((mapC hor hf).prodMk hg)

private lemma flipC {s : Set ℝ} {f : ℝ → R3 →L[ℝ] Mat 3 3} (hf : ContinuousWithinAt f s t) :
    ContinuousWithinAt (fun a => (f a).flip) s t :=
  (ContinuousLinearMap.flipₗᵢ ℝ R3 R3 R3).continuous.continuousAt.comp_continuousWithinAt hf

end

local notation "ct " f:arg => ContinuousWithinAt f (p.I ∩ Ici t) t

namespace Basic

variable (hp : p.Basic)
include hp

lemma rate_cont : ContinuousOn (fun a => (p.slice a).rate) p.I :=
  (continuousOn_const.mul hp.b_cont).inv₀ fun _ ht =>
    mul_ne_zero (hp.scales _ ht).V_pos.ne' (hp.scales _ ht).b_pos.ne'

lemma A_cont : ContinuousOn (fun a => (p.slice a).A) p.I :=
  hp.b_cont.smul (hp.R_cont.smul (continuous_vertScale.comp_continuousOn
    (((hp.R_cont.pow 3).mul hp.k_cont).inv₀ fun _ ht => (hp.scales _ ht).aspect_pos.ne')))

lemma inv_c_cont (ht : t ∈ p.I) : ct (fun a => (p.c a)⁻¹) :=
  ((hp.c_cont t ht).mono inter_subset_left).inv₀ (hp.scales _ ht).c_pos.ne'

lemma cx_D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} (hf : SpatialContDiffOn ∞ f (p.I ×ˢ p.dom)) :
    SpatialContDiffOn ∞ (fun a => (p.slice a).D (f a)) (p.I ×ˢ p.dom) := by
  have hk : SpatialContDiffOn ∞ (fun a _ => (p.slice a).K) (p.I ×ˢ p.dom) :=
    cxOn_param ((continuous_vertScale.comp_continuousOn hp.k_cont).comp
      continuousOn_fst fun _ h => h.1)
  exact ((hf.fderiv (by simp)).prodMk hk).postcomp (fun z => z.1.comp z.2)
    (contDiff_fst.clm_comp contDiff_snd)

lemma cx_ray (i : Fin 3) :
    SpatialContDiffOn ∞ (fun a => (p.slice a).ray i) (p.I ×ˢ p.dom) :=
  hp.cx_inverse_L.clm_apply (cxOn_const _)

end Basic

/-- A path of continuous inputs for the coefficients. -/
structure Track (p : Setup) (t : ℝ) (y : ℝ → R3) (r : ℝ → ℝ)
    (u : ℝ → GS) (β : ℝ → Vel) : Prop extends p.Basic where
  mem : t ∈ p.I
  inside : MapsTo y (p.I ∩ Ici t) p.dom
  pos : ContinuousWithinAt y (p.I ∩ Ici t) t
  root : ContinuousWithinAt r (p.I ∩ Ici t) t
  state : ContinuousWithinAt u (p.I ∩ Ici t) t
  vel : ContinuousWithinAt β (p.I ∩ Ici t) t

namespace Track

variable {y : ℝ → R3} {r : ℝ → ℝ} {u : ℝ → GS} {β : ℝ → Vel}
  (h : p.Track t y r u β) (i : Fin 3)

include h

lemma geo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → R3 → E} (hf : SpatialContDiffOn ∞ f (p.I ×ˢ p.dom)) :
    ct (fun a => f a (y a)) :=
  (hf.continuousOn _ ⟨h.mem, h.inside ⟨h.mem, self_mem_Ici⟩⟩).comp
    (continuousWithinAt_id.prodMk h.pos) (fun _ ha => ⟨ha.1, h.inside ha⟩)

lemma A : ct (fun a => (p.slice a).A) :=
  (h.A_cont _ h.mem).mono inter_subset_left

lemma C : ct (fun a => (p.slice a).C (y a)) := h.geo h.cx_inverse_L

lemma rate : ct (fun a => r a * (p.slice a).rate) :=
  h.root.mul ((h.rate_cont _ h.mem).mono inter_subset_left)

lemma Y : ct (fun a => (p.slice a).Y (r a) (y a) i) :=
  h.A.clm_apply (h.rate.fun_smul (h.geo (h.cx_ray i)))

lemma D : ct (fun a => (p.slice a).D ((p.slice a).noise (r a) i) (y a)) := by
  simp_rw [Slice.D_noise]
  exact h.rate.fun_smul (h.geo (h.cx_D (h.cx_ray i)))

lemma DD : ct (fun a => (p.slice a).D ((p.slice a).D ((p.slice a).noise (r a) i)) (y a)) := by
  simp_rw [Slice.DD_noise]
  have h₁ := h.geo (h.cx_D (h.cx_D (h.cx_ray i)))
  exact h.rate.fun_smul h₁

lemma noiseStretch : ct (fun a => (p.slice a).noiseStretch (r a) (y a) i) :=
  mapC stretch (h.A.clm_comp (h.D i))

lemma sq : ct (fun a => (p.slice a).driftSq (r a) (y a) i) := by
  have ha := ((flipC (h.DD i)).clm_apply (h.Y i)).add ((h.D i).clm_comp (h.A.clm_comp (h.D i)))
  have hb := (mapC stretch (h.A.clm_comp ((h.DD i).clm_apply (h.Y i)))).add
    ((h.noiseStretch i).clm_comp (h.noiseStretch i))
  exact ((h.D i).clm_apply (h.Y i)).prodMk (ha.prodMk hb)

lemma driftVel : ct (fun a => (p.slice a).driftVel (y a) (β a)) := by
  have ha := ((flipC (h.geo (h.cx_D h.cx_inverse_L))).clm_apply h.vel.fst).add
    (h.C.clm_comp h.vel.snd)
  exact (h.C.clm_apply h.vel.fst).prodMk (ha.prodMk (mapC stretch (h.A.clm_comp ha)))

local notation "a₀" => (fun z => Slice.drift (p.slice z) (r z) (y z) (β z))

lemma drift : ct a₀ := by
  simp only [Slice.drift, Fin.sum_univ_three]
  exact (((h.sq _).add (h.sq _)).add (h.sq _)).sub h.driftVel

lemma speed : ct (fun a => (p.slice a).speed (a₀ a)) := by
  have ha : ct (fun a => if p.fast then (a₀ a).1 2 else (0 : ℝ)) := by
    cases p.fast
    · exact continuousWithinAt_const
    exact zC h.drift.fst
  exact putC (h.A.clm_apply h.drift.fst) ha

lemma lonTerm : ct (fun a => (p.slice a).lonTerm (a₀ a)) := by
  have ha := zC (h.A.clm_apply h.drift.fst)
  have hb := (mapC (transpCLM ℝ) (h.A.clm_comp h.drift.snd.fst)).clm_apply
    (continuousWithinAt_const (b := ez))
  cases hf : p.fast <;> simp only [Slice.lonTerm, slice, hf, Bool.false_eq_true, ↓reduceIte]
  · have hw := mapC GS.packL ((continuousWithinAt_const (b := 0)).prodMk
      ((continuousWithinAt_const (b := 0)).prodMk (ha.prodMk hb)))
    exact ((h.c_cont _ h.mem).mono inter_subset_left).smul hw
  exact continuousWithinAt_const

lemma J : ct (fun a => p.J a (u a)) := by
  unfold Frame.J
  cases p.fast
  · have hj := mapC GS.j h.state
    have ho := mapC (outerCLM ℝ ez : R3 →L[ℝ] Mat 3 3) hj
    simp only [outerCLM_apply] at ho
    exact continuousWithinAt_const.add ((h.inv_c_cont h.mem).smul ho)
  exact continuousWithinAt_const

lemma dir : ct (fun a => (p.slice a).dir (r a) (y a) (u a) i) :=
  putC (h.Y i) (h.root.mul (zC (h.J.clm_apply (h.geo (h.cx_ray i)))))

lemma coeff : ct (fun a => (p.slice a).coeff (r a) (y a) (u a) (β a)) :=
  ((h.drift.snd.snd.clm_apply h.state).add h.lonTerm).prodMk
    (h.speed.prodMk (continuousWithinAt_pi.mpr fun i =>
      (h.dir i).prodMk (continuousWithinAt_const.fun_smul (h.noiseStretch i))))

end Track

variable {m : Input} {v : Bool} {w : Weight} {q : ℕ}

lemma Good.rhs (hm : p.Good σ v m) (he : v = false → p.fast = false)
    (ht : t ∈ p.I) (i : Bool) (f : R3 → GS) (x : R3) :
    (p.op v m).rhs t i f x =
      p.spatial t (m.root t i) (p.velocity m t i f x) f x - p.damp t (f x) := by
  change (p.field m t i f x).act (p.σ v t) f x - p.damp t (f x) = _
  cases v
  · rw [field, spatial, hm.inviscid rfl t ht, Pi.zero_apply,
      Slice.act_euler (p.slice t) (he rfl) _ _ _ (p.d t)]
    rfl
  · rfl

lemma Basic.field_cont [KernelTheory] (hp : p.Basic) (hm : p.Good σ v m)
    {f : ℝ → R3 → GS} (hf : ContinuousOn (Function.uncurry f) (p.I ×ˢ univ))
    (hb : ∀ t ∈ p.I, ∀ x, ‖f t x‖ ≤ p.M ^ 2)
    (ht : t ∈ p.I) (i : Bool) (x : R3) :
    ct (fun a => p.field m a i (f a) x) := by
  let y a := p.arg a x (f a x)
  have hin {a : ℝ} (ha : a ∈ p.I) : y a ∈ p.win 8 :=
    hp.arg_mem ha x (hb a ha x)
  have hu : ct (fun a => f a x) :=
    (hf.uncurry_right x (mem_univ x) _ ht).mono inter_subset_left
  have hy : ct y := (hp.arg_cont x (t, _) ⟨ht, trivial⟩).comp
    (f := fun a => (a, f a x)) (continuousWithinAt_id.prodMk hu) (fun _ h => ⟨h.1, trivial⟩)
  have hfar : ct (fun a => m.far a i (y a)) :=
    (hm.far_cont i t ht _ (hin ht)).comp (f := fun a => (a, y a))
      (continuousWithinAt_id.prodMk hy) (fun _ h => ⟨h, hin h.1⟩)
  have hnear : ct (fun a => p.near p.ρ p.E a (f a) x) :=
    (Near.continuous_near hp.toWinBounds hf hp.ρ_ok (t, x) ⟨ht, trivial⟩).comp
      (f := fun a => (a, x))
      (continuousWithinAt_id.prodMk continuousWithinAt_const) (fun _ h => ⟨h.1, trivial⟩)
  have h : p.Track t y (fun a => m.root a i) (fun a => f a x)
      (fun a => p.velocity m a i (f a) x) :=
    ⟨hp, ht, fun _ he => hp.sub (hin he.1), hy, hm.root_cont i t ht, hu, hfar.add hnear⟩
  exact h.coeff

/-! ### Operator hypotheses -/

namespace Ready

variable (hp : p.Ready σ Weight.trivial 0)
  (he : ∀ t ∈ p.I, EulerScales p.toFrame v t p.M)
  (hm : p.Good σ v m)

include hp he hm

lemma op_local {K : ℝ} (hk : p.Z ≤ K) (gap : K ^ 512 ≤ p.M) :
    (p.op v m).Prep p.G K p.M p.E where
  toWinBounds := hp.toWinBounds
  time := hp.time
  G_le := hp.Z_G.trans hk
  E_le := hp.Z_E.trans hk
  E_min := by pay [hp.E_big]
  V_exp := hp.V_exp
  gap := gap
  reader := hp.read_le.trans hp.fee_M
  small_trivial := hp.op_small he hm
  locality _ ht b _ _ _ := hp.field_local ht m b
  euler := he

lemma op_good [KernelTheory] (hw : p.Ready σ w q) (hcap : w.cap = p.E)
    (gap : max p.Z w.size ^ 512 ≤ p.M) :
    (p.op v m).Good p.G (max p.Z w.size) p.M w q where
  toPrep := by rw [hcap]; exact hp.op_local he hm (le_max_left ..) gap
  size := le_max_right ..
  small := hw.op_small he hm
  cont _ hf hb _ ht i x :=
    (hp.field_cont hm hf hb (Ico_subset_Icc_self ht) i x).mono_of_mem_nhdsWithin (nhds_right ht)

end Ready

/-! ### Exponential costs -/

lemma Basic.cash (hp : p.Basic) : 2 ≤ p.M ∧ p.M ≤ Real.exp (p.E / 1000) :=
  ⟨hp.M_two, hp.M_exp⟩

lemma Basic.state_source
    (hp : p.Basic) (ht : t ∈ p.I) {x : R3} (hx : x ∈ p.dom)
    {v w : R3} (h : ‖v‖ + ‖w‖ ≤ p.m t * Real.exp (-4 * p.E)) :
    ‖p.state t x v w 0 0‖ ≤ Real.exp (-3 * p.E) := by
  have hs := hp.scales _ ht
  have hG : p.G ≤ p.M := (hp.Z_G.trans hp.Z_fee).trans hp.fee_M
  have hcol : ‖transp (p.col t x)‖ ≤ p.M ^ 2 := by
    rw [norm_transp, p.col_eq hs.R_pos.ne']
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (by pay [hp.norm_L ht hx, hp.one, hG, hs.norm_down_one])
  have hinv : ‖(p.col t x).inverse‖ ≤ p.V * (10 * p.M ^ 4) := by
    rw [p.inverse_col hs.R_pos.ne' hs.k_pos.ne']
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (by pay [hp.norm_inverse_L ht hx, hp.one, hG, hs.norm_up.trans hs.unit_le])
  rw [Frame.state, map_zero, mul_zero, smul_zero]
  change ‖GS.packL (p.pullM t x v, p.pullW t x w, 0, 0)‖ ≤ _
  unfold Frame.pullM Frame.pullW
  pay [hp.cash, GS.norm_packL_le, hcol, hinv, hs.m_pos, h, hs.V_one, hp.V_exp,
    hs.k_pos, hs.R_one, hs.k_small]

namespace Ready

variable (hp : p.Ready σ Weight.trivial 0) (ht : t ∈ p.I)

include hp ht

lemma spatial_tiny {x : R3} {β : Vel} (hβ : ‖β‖ ≤ Real.exp (-3.9 * p.E))
    {f : R3 → GS} (hu : ‖f x‖ ≤ p.M) (hf : JetBoundAt 2 1 1 f x (Real.exp p.E)) :
    ‖p.spatial t 0 β f x‖ ≤ Real.exp (-2.2 * p.E) := by
  have hs : ‖Principal.sample 1 1 f x‖ ≤ Real.exp p.E * 2 :=
    (Principal.sample_norm 1 hf.smooth (dJetAt_one.mpr hf)).trans (by pay [hp.cash])
  have hb : ‖β‖ ≤ Real.exp (-3.5 * p.E) / p.c t := hβ.trans
    (by pay [hp.cash, (hp.scales _ ht).c_one, hp.c_le ht, hp.V_exp])
  exact (hp.spatial_norm ht (r := 0) (hp.d_one ht) hu norm_zero.le (by norm_num)
    (by rw [mul_zero]; exact (Real.exp_pos _).le) (by pay [(hp.scales _ ht).c_one])
    hb (by pay [hp.cash]) hs).trans (by pay [hp.cash])

variable {i : Bool} {b : Body} {f : ℝ → R3 → GS}
  (h : b.Local p.toWindow p.I p.ρ p.E p.M (fun t => m.root t i) (fun t => m.far t i) f)
  {x : R3} (hx : x ∈ p.win 3)

include h hx

local notation "y" => p.flat t x (f t x)

lemma flat_mem : y ∈ p.win 6 :=
  box_mono (by norm_num) (h.flat5 hp.toWinBounds ht hp.M_two (box_mono (by norm_num) hx))

lemma velocity_error [ImpulseTheory] :
    ‖b.beta p.toWindow t y - p.velocity m t i (f t) x‖ ≤ Real.exp (-3.9 * p.E) := by
  have hn := (h.trueOn hp.toWinBounds ht hp.M_two).accuracy hp.toWinBounds hp.ρ_ok ht
    hp.accurate (h.reg_m.contDiff ht) (h.curl_eq _ ht) (h.vort_bound _ ht)
    (box_mono (by norm_num) hx)
  have hf := h.velocity _ ht _ (hp.flat_mem ht h hx)
  have hsum := (norm_add_le ..).trans (add_le_add hf hn)
  rw [velocity, Window.arg_eq hp.B_pos t hx]
  rw [sub_right_comm, sub_add_sub_cancel, sub_sub] at hsum
  exact hsum.trans (by pay [hp.cash, (hp.scales _ ht).b_pos, hp.b_large ht, hp.V_exp])

/-- Equation residual: action from the velocity error, plus sources. -/
lemma deriv [ImpulseTheory] (he : v = false → p.fast = false) (hm : p.Good σ v m) :
    ∃ e : GS, ‖e‖ ≤ Real.exp (-2 * p.E) ∧
      HasDerivWithinAt (fun a => f a x) ((p.op v m).rhs t i (f t) x + e)
        (p.I ∩ Ici t) t := by
  have hs : ‖b.src p.toWindow t y‖ ≤ Real.exp (-3 * p.E) :=
    hp.state_source ht (hp.sub (box_mono (by norm_num) (hp.flat_mem ht h hx)))
      (h.source _ ht _ (hp.flat_mem ht h hx))
  have hx5 : x ∈ p.win 5 := box_mono (by norm_num) hx
  have herr := hp.spatial_tiny ht (hp.velocity_error ht h hx)
    (h.sup _ ht _ hx5) (h.crude _ ht _ hx5)
  refine ⟨_, (norm_add_le ..).trans ((add_le_add herr hs).trans (by pay [hp.cash])), ?_⟩
  rw [hm.rhs he ht, sub_add_eq_add_sub, ← add_assoc, ← spatial_add,
    add_sub_cancel, Setup.spatial, Window.arg_eq hp.B_pos t hx,
    show p.slice t = Graph.slice p.toWindow t from rfl]
  exact h.deriv hp.toWinBounds ht hp.M_two (box_mono (by norm_num) hx)

end Ready

/-- Exact state as an approximate solution. -/
theorem Ready.op_actual [ImpulseTheory] {g : History} (hp : p.Ready σ Weight.trivial 0)
    (he : v = false → p.fast = false) (hm : p.Good σ v m) (hg : p.Actual m g)
    {ε : ℝ} (hε : Real.exp (-2 * p.E) ≤ ε) :
    (p.op v m).Actual g 3 p.M ε where
  smooth i := by
    obtain ⟨_, h⟩ := hg i
    exact h.regular.mono (prod_mono Subset.rfl (box_mono (by norm_num)))
  bound _ ht i _ hx := by
    obtain ⟨_, h⟩ := hg i
    exact h.sup _ ht _ (box_mono (by norm_num) hx)
  deriv _ ht i _ hx := by
    obtain ⟨_, h⟩ := hg i
    obtain ⟨e, hb, hd⟩ := hp.deriv (Ico_subset_Icc_self ht) h hx he hm
    exact ⟨e, hb.trans hε, hd.mono_of_mem_nhdsWithin (nhds_right ht)⟩

end

/-! ## Comparison -/

variable {p : Setup} {σ d Δ : ℝ} {f : Bool → R3 → GS}
  {u : Input} {g h : History}

/-! ### Paired accuracy budget -/

/-- The two solver residual budgets. The estimate for the difference may
accrue a loss of square-root of the base error, so we use quadratic scaling
of that error. -/
abbrev Pair (p : Setup) (u : Input) (Δ : ℝ) (h : History) :=
  (p.op true u).Pair h 2.5 p.M (Δ ^ 2 / p.M ^ 9) (Δ / p.M ^ 6)

lemma core : p.win 2.5 ⊆ p.win 3 :=
  box_mono (by norm_num)

lemma pair_mk (hp : p.Basic) (hs : ∀ i, SpatialContDiffOn 2 (fun t => h t i) (p.I ×ˢ p.win 3))
    (hj : ∀ t ∈ p.I, p.PairJet (p.d t) (h t))
    (hd : ∀ t ∈ Ico p.t₀ p.t₁, ∀ x ∈ p.win 2.5, ∃ e : Bool → GS,
      Both p.s e (Δ ^ 2 / p.M ^ 9) (Δ / p.M ^ 6) ∧
      ∀ i, HasDerivWithinAt (fun a => h a i x)
        ((p.op true u).rhs t i (h t i) x + e i) (Ici t) t) :
    p.Pair u Δ h where
  smooth i := (hs i).mono (prod_mono Subset.rfl core)
  jet t ht := (hj t ht).subset core
  sig_pos t ht := (hp.scales t ht).d_pos
  deriv := hd

/-- Common setup for comparison against an object with vertical units `d`. -/
structure Match (p : Setup) (σ : ℝ) (u : Input) (d Δ : ℝ) : Prop
    extends p.Ready σ Weight.trivial 0 where
  good : p.Good σ true u
  range : Real.exp (-p.E / 10) ≤ Δ ∧ Δ ≤ p.M ^ 2
  vert : ∀ t ∈ p.I, p.d t ≤ Δ ^ 2 / p.M ^ 20 * d
  slow : ∀ t ∈ p.I, p.c t * p.τ t ≤ Δ ^ 2 / p.M ^ 20

namespace Match

variable (hp : p.Match σ u d Δ)

include hp

lemma d_pos : 0 < d := by
  pay [hp.vert _ hp.start, (hp.scales _ hp.start).d_pos, hp.cash, hp.range]

lemma d_le {t : ℝ} (ht : t ∈ p.I) : |p.d t| ≤ d := by
  pay [hp.vert _ ht, (hp.scales _ ht).d_pos, hp.cash, hp.range, hp.d_pos]

lemma tiny {e : Bool → GS} (he : ∀ i, ‖e i‖ ≤ Real.exp (-2 * p.E)) :
    Both p.s e (Δ ^ 2 / p.M ^ 10) (Δ / p.M ^ 10) :=
  ⟨fun i => (he i).trans (by pay [hp.cash, hp.range]),
   by pay [hp.cash, hp.range, hp.secant, he true, he false]⟩

lemma upgrade {e : Bool → GS}
    (he : Both p.s e (Δ ^ 2 / p.M ^ 10) (Δ / p.M ^ 10)) :
    Both p.s e (Δ ^ 2 / p.M ^ 9) (Δ / p.M ^ 6) :=
  he.mono (by pay [hp.cash, hp.range]) (by pay [hp.cash, hp.range])

lemma actual [ImpulseTheory] (ha : p.Actual u g) (hj : ∀ t ∈ p.I, p.PairJet (p.d t) (g t)) :
    p.Pair u Δ g := by
  have hs := hp.op_actual (by simp) hp.good ha le_rfl
  apply pair_mk hp.toBasic hs.smooth hj
  intro t ht x hx
  choose e hb hd using fun i => hs.deriv t ht i x (core hx)
  exact ⟨e, hp.upgrade (hp.tiny hb), hd⟩

/-! ### Action of extra terms on the comparator -/

lemma extra {t : ℝ} (ht : t ∈ p.I) (hf : p.PairJet d f) {x : R3} (hx : x ∈ p.win 3)
    {β : Bool → Vel}
    (hβ : Both p.s β (Δ ^ 2 / (p.c t * p.M ^ 20)) (Δ / (p.c t * p.M ^ 20))) :
    Both p.s (fun i => p.spatial t (u.root t i) (β i) (f i) x)
      (Δ ^ 2 / p.M ^ 10) (Δ / p.M ^ 10) := by
  have hu := hf.state hx
  have hr := hp.good.root_pair hp.toBasic ht
  have hs := hf.samples hp.d_pos hp.M_two hx
  have hd := (le_abs_self _).trans (hp.d_le ht)
  have hc := (hp.scales _ ht).c_one
  have hv : p.d t / d * 2 ≤ Δ ^ 2 / p.M ^ 19 := by
    pay [hp.vert _ ht, hp.d_pos, hp.cash, hp.range]
  have hk : 2 * p.τ t ≤ Δ ^ 2 / p.M ^ 19 / p.c t := by
    pay [hp.slow _ ht, hp.cash, hp.range, hc]
  constructor
  · intro i
    exact (hp.spatial_norm ht hd (hu.1 i) (hr.1 i) le_rfl hv hk
      ((hβ.1 i).trans (by pay [hp.cash, hp.range, hc])) (by pay [hp.cash, hp.range])
      (hs.1 i)).trans (by pay [hp.cash, hp.range])
  · have hη : Δ ^ 2 / p.M ^ 19 ≤ Δ / p.M ^ 17 := by pay [hp.cash, hp.range]
    have ha := hp.spatial ht hd hu hr le_rfl (hv.trans hη)
      (hk.trans (div_le_div_of_nonneg_right hη (by pay [hc])))
      (hβ.mono (by pay [hp.cash, hp.range, hc]) (by pay [hp.cash, hp.range, hc]))
      (by pay [hp.cash, hp.range]) hs
    exact ha.2.trans (by pay [hp.cash, hp.range])

/-! ### Euler comparator -/

omit hp in
lemma mismatch {v : Input} (hg : p.fast = false) (hv : p.Good σ false v)
    {t : ℝ} (ht : t ∈ p.I) (x : R3) (i : Bool) (f : R3 → GS) :
    (p.op true u).rhs t i f x =
      p.spatial t (u.root t i) (p.velocity u t i f x - p.velocity v t i f x) f x +
      (p.op false v).rhs t i f x := by
  rw [hv.rhs (fun _ => hg) ht, hv.inviscid rfl t ht, Pi.zero_apply, ← add_sub_assoc,
    ← spatial_add, sub_add_cancel]
  rfl

lemma euler [ImpulseTheory] {v : Input} (hg : p.fast = false) (hv : p.Good σ false v)
    (ha : p.Actual v h) (hj : ∀ t ∈ p.I, p.PairJet d (h t)) (hd : p.FarDiff Δ u v h) :
    p.Pair u Δ h := by
  have hs := hp.op_actual (fun _ => hg) hv ha le_rfl
  apply pair_mk hp.toBasic hs.smooth (fun t ht => (hj t ht).resize (hp.d_le ht))
  intro t hto x hx
  have ht : t ∈ p.I := Ico_subset_Icc_self hto
  choose e he he' using fun i => hs.deriv t hto i x (core hx)
  let β i := p.velocity u t i (h t i) x - p.velocity v t i (h t i) x
  have hb : Both p.s β (Δ ^ 2 / (p.c t * p.M ^ 20)) (Δ / (p.c t * p.M ^ 20)) :=
    -- At common graph state, near parts cancel exactly
    (hd t ht x (core hx)).congr fun i => by
      dsimp only [β, velocity]
      rw [add_sub_add_right_eq_sub, Window.arg_eq hp.B_pos t (core hx)]
  have hext := hp.extra ht (hj t ht) (core hx) hb
  refine ⟨_, (hext.neg.add (hp.tiny he)).mono
    (by pay [hp.cash, hp.range]) (by pay [hp.cash, hp.range]), ?_⟩
  intro i
  dsimp only [β]
  rw [mismatch hg hv ht, add_add_add_comm, add_neg_cancel, zero_add]
  exact he' i

/-! ### Frozen comparator -/

lemma frozen (hΔ : Δ = 1) (hf : p.PairJet d f)
    (hz : ∀ t ∈ p.I, ∀ i, ∀ x ∈ p.win 3, ∀ j, p.damping t j * f i x j = 0) :
    p.Pair u Δ (fun _ => f) := by
  subst Δ
  refine pair_mk hp.toBasic (fun i => cxOn_space fun _ _ h => hf.smooth hp.d_pos i h.2)
    (fun _ ht => hf.resize (hp.d_le ht)) ?_
  intro t hto x hx
  have ht : t ∈ p.I := Ico_subset_Icc_self hto
  have hc (i : Bool) : ContinuousOn (f i) (p.win 3) :=
    fun _ hy => (hf.smooth hp.d_pos i hy).continuousAt.continuousWithinAt
  have hb := hp.velocity_point ht hp.good hc (fun _ hy => hf.state hy) hx
  have hext := hp.extra ht hf (core hx)
    (hb.mono (by pay [hp.cash, (hp.scales _ ht).c_one])
      (by pay [hp.cash, (hp.scales _ ht).c_one]))
  refine ⟨_, hp.upgrade hext.neg, ?_⟩
  intro i
  have hdamp : p.damp t (f i x) = 0 := by
    ext j; exact hz t ht i x (core hx) j
  rw [hp.good.rhs (by simp) ht, hdamp, sub_zero, add_neg_cancel]
  exact hasDerivWithinAt_const ..

/-! ### Applying solver comparison -/

theorem compare [ImpulseTheory]
    (ha : p.Actual u g) (hj : ∀ t ∈ p.I, p.PairJet (p.d t) (g t))
    (hb : p.Pair u Δ h)
    (h₀ : p.Close 3 (g p.t₀) (h p.t₀) (Δ ^ 2 / p.M ^ 10) (Δ / p.M ^ 10))
    (t : ℝ) (ht : t ∈ p.I) :
    p.Close 2 (g t) (h t) (Δ ^ 2 / p.M) (Δ / p.M) := by
  intro x hx
  have hx' : x ∈ p.win (2.5 - 0.5) := box_mono (by norm_num) hx
  have hc := GraphOp.Prep.comparison
    (hp.op_local (fun _ _ => by simp [EulerScales]) hp.good le_rfl (hp.toOK.mono (by decide)).sep)
    (by pay [hp.cash, hp.range]) (by pay [hp.cash, hp.range]) (hp.actual ha hj) hb
    (fun _ hy => hp.upgrade (h₀ _ (core hy))) t ht x hx'
  exact Both.mono hc (by pay [hp.cash, hp.range]) (by pay [hp.cash, hp.range])

end Match

/-! ### Fixing exponents -/

lemma Ready.for_frozen (hp : p.Ready σ Weight.trivial 0) (hu : p.Good σ true u)
    (hd : ∀ t ∈ p.I, p.M ^ 20 * p.d t ≤ d) :
    p.Match σ u d 1 where
  toReady := hp
  good := hu
  range := by constructor <;> pay [hp.cash]
  vert t ht := by pay [hp.cash, (hp.scales _ ht).d_pos, hd t ht]
  slow t ht := by pay [hp.cash, (hp.scales _ ht).c_one, hp.τ_range ht]

end Setup

/-! ## Assembly -/

theorem law [ImpulseTheory] : Law where
  spectrum σ q hq := by
    obtain ⟨N, hN', hN⟩ := GraphOp.bands q hq
    obtain ⟨C, hR, hS, hC⟩ := ((Setup.eventually_trivial σ).and
      ((Setup.eventually_ready σ q).and (eventually_ge_atTop N))).exists
    use C
    intro p v w u g hok he hcap hall hsize hu hg f hf h₀ t ht
    have hp := hR hok
    have hw := hS hok (hcap.trans_le hp.Z_E) hall
    have hs := hp.op_actual (fun h => (he _ hp.start h).1) hu hg
      (ε := Real.exp (-w.cap / 2)) (by rw [hcap]; pay [hp.cash])
    have hsep : max p.Z w.size ^ N ≤ p.M := by
      refine (pow_le_pow_right₀ (le_max_of_le_left (one_le_two.trans hok.Z_two)) hC).trans ?_
      rcases max_choice p.Z w.size with h | h
      · rw [h]; exact hok.sep
      · rw [h]; exact hsize
    have hgap : max p.Z w.size ^ 512 ≤ p.M :=
      (pow_le_pow_right₀ (le_max_of_le_left (one_le_two.trans hok.Z_two)) hN').trans hsep
    rw [← hcap] at h₀ ⊢
    obtain ⟨f', hf', hd⟩ := hN (hp.op_good he hu hw hcap hgap) hsep hs f hf h₀
    exact ⟨f' t, hf'.bounds _ ht, fun i => ⟨hf'.low _ ht i, (hf'.smooth i).contDiff ht⟩,
      fun i x hx => hd t ht i x (box_mono (by norm_num) hx)⟩
  frozen σ := by
    obtain ⟨C, hC⟩ := (Setup.eventually_trivial σ).exists
    use C
    intro p u g hok hu hg hj f d hf hd hz h₀ t ht
    have hp := hC hok
    have hm := hp.for_frozen hu hd
    have h := hm.compare hg hj (hm.frozen rfl hf hz)
    simp only [one_pow, one_div] at h
    exact h h₀ t ht
  compare σ := by
    obtain ⟨C, hC⟩ := (Setup.eventually_trivial σ).exists
    use C
    intro p u v g h d Δ hok hf hu hg hv hh hj hk hΔ hd hs hfar
    have hp := hC hok
    have hm : p.Match σ u d Δ := ⟨hp, hu, hΔ, hd, fun t ht => by
      rw [Setup.τ, (hp.scales _ ht).unit_graph hf, ← mul_div_assoc]
      exact hs t ht⟩
    exact hm.compare hg hj (hm.euler hf hv hh hk hfar)

end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
