module

public import OAI.Analysis.AsymptoticField.Stress.Bounds
public import OAI.Analysis.AsymptoticField.KSet

import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Stress.Raw.Proof

open Set Metric Filter Function Matrix
open scoped Topology Matrix.Norms.Elementwise FastCol

variable [Scale]

/-- Flow chart; need not be initialized at identity. -/
public structure Chart (S : Set 𝓡) (Z : Set AsymptoticVector3)
    (u X : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (D : ℝ) : Prop where
  time : IsOpen S
  zone : IsOpen Z
  space (t) : t ∈ S → Regular (u t)
  map : RegularOn (uncurry X) (S ×ˢ Z)
  ode {t x} : t ∈ S → x ∈ Z → dirDerivWithin univ 1 (fun s => X s x) t = u t (X t x)
  det {t x} : t ∈ S → x ∈ Z → (jacobianWithin univ (X t) x).det = 1
  jacobian {t x} : t ∈ S → x ∈ Z → ‖jacobianWithin univ (X t) x‖ ≤ D

variable {S : Set 𝓡} {Z : Set AsymptoticVector3} {s t : 𝓡}
variable {D C : ℝ} {u v X : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

/-- Action on tiles (used with unimodular Jacobian and its inverse). -/
@[expose] public def warp (M : AsymptoticMatrix3) (w : Tile) : Tile :=
  (M *ᵥ w.1, M *ᵥ w.2.1, w.2.2)

/-- Through an incompressible chart. Uses adjugate to pull two-forms and vectors. -/
@[expose] public def pull (Y : AsymptoticVector3 → AsymptoticVector3)
    (f : Raw) (x : AsymptoticVector3) : Tile :=
  warp (jacobianWithin univ Y x).adjugate (f (Y x))

public theorem warp_sub (M : AsymptoticMatrix3) (w z : Tile) :
    warp M (w - z) = warp M w - warp M z := by
  simp [warp, mulVec_sub]

public theorem warp_warp (M N : AsymptoticMatrix3) (w : Tile) :
    warp M (warp N w) = warp (M * N) w := by
  simp [warp, mulVec_mulVec]

public theorem warp_one (w : Tile) : warp 1 w = w := by simp [warp]

public theorem warp_pull {Y : AsymptoticVector3 → AsymptoticVector3}
    {x} (h : (jacobianWithin univ Y x).det = 1) (f : Raw) :
    warp (jacobianWithin univ Y x) (pull Y f x) = f (Y x) := by
  rw [pull, warp_warp, mul_adjugate, h, one_smul, warp_one]

public theorem warp_le {M : AsymptoticMatrix3} (hD : 1 ≤ D) (hM : ‖M‖ ≤ D) (w : Tile) :
    ‖warp M w‖ ≤ D * ‖w‖ := by
  obtain ⟨h₁, h₂, h₃⟩ := tile_norm_le.mp (le_refl ‖w‖)
  have h (v : AsymptoticVector3) (hv : ‖v‖ ≤ ‖w‖) := (norm_mulVec_le M v).trans
    (mul_le_mul hM hv (norm_nonneg _) (one_pos.trans_le hD).le)
  exact tile_norm_le.mpr ⟨h _ h₁, h _ h₂, h₃.trans (le_mul_of_one_le_left (norm_nonneg _) hD)⟩

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : 𝓡 → AsymptoticVector3 → E}

public theorem spot (hf : RegularOn (uncurry f) (S ×ˢ univ)) (hs : IsOpen S) (ht : t ∈ S) (x) :
    RegularAt (uncurry f) (t, x) :=
  hf.regAt ((hs.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)

public theorem still {x} (hf : RegularAt (uncurry f) (t, x)) :
    Material.rate t (fun _ => 0) f x = dirDerivWithin univ 1 (fun s => f s x) t :=
  (hf.dirDerivWithin_left _).symm

end

namespace Chart

variable {x : AsymptoticVector3} (c : Chart S Z u X D)
include c

public theorem zone_nhds (ht : t ∈ S) (hx : x ∈ Z) : S ×ˢ Z ∈ 𝓝 (t, x) :=
  (c.time.prod c.zone).mem_nhds ⟨ht, hx⟩

public theorem reg_jacobian : RegularOn (uncurry (fun t => jacobianWithin univ (X t))) (S ×ˢ Z) :=
  c.map.jacobianWithin_slice (c.time.prod c.zone)

public theorem reg_through {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] {f : 𝓡 → AsymptoticVector3 → E}
    (hf : RegularOn (uncurry f) (S ×ˢ univ)) :
    RegularOn (uncurry (fun s y => f s (X s y))) (S ×ˢ Z) :=
  hf.comp (RegularOn.id.fst.prod c.map) (fun _ h => ⟨h.1, trivial⟩)

public theorem reg_pull {f : 𝓡 → Raw} (hf : RegularOn (uncurry f) (S ×ˢ univ)) :
    RegularOn (uncurry (fun s => pull (X s) (f s))) (S ×ˢ Z) := by
  have h := c.reg_through hf
  have m := c.reg_jacobian.adjugate
  exact (m.mulVec h.fst).prod ((m.mulVec h.snd.fst).prod h.snd.snd)

public theorem adj_le (ht : t ∈ S) (hx : x ∈ Z) :
    ‖(jacobianWithin univ (X t) x).adjugate‖ ≤ D ^ 2 :=
  (norm_adjugate_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (c.jacobian ht hx) 2)

public theorem warp_adj_le (ht : t ∈ S) (hx : x ∈ Z) (hD : 1 ≤ D) (w : Tile) :
    ‖warp (jacobianWithin univ (X t) x).adjugate w‖ ≤ D ^ 2 * ‖w‖ :=
  warp_le (one_le_pow₀ hD) (c.adj_le ht hx) w

open Material

public theorem change (ht : t ∈ S) (hx : x ∈ Z) :
    Change t (fun _ => 0) (u t) X x where
  base := .const _
  space := (c.space t ht).atPoint
  chart := c.map.regAt (c.zone_nhds ht hx)
  drives := (c.zone.eventually_mem hx).mono fun _ hy =>
    (still (c.map.regAt (c.zone_nhds ht hy))).trans (c.ode ht hy)

private theorem div (ht : t ∈ S) (hx : x ∈ Z) :
    cdiv univ (u t) (X t x) = 0 := by
  have h : uncurry (fun s y => (jacobianWithin univ (X s) y).det) =ᶠ[𝓝 (t, x)] uncurry
    (fun _ _ => 1) :=
    eventually_of_mem (c.zone_nhds ht hx) fun _ hp => c.det hp.1 hp.2
  have d := (c.change ht hx).rate_det
  rw [cdiv_const, c.det ht hx, sub_zero, one_mul, rate_congr h] at d
  exact d.symm.trans (dirDerivWithin_const ..)

private theorem vector (ht : t ∈ S) (hx : x ∈ Z)
    {w : 𝓡 → AsymptoticVector3 → AsymptoticVector3} (hw : RegularAt (uncurry w) (t, X t x)) :
    rate t (fun _ => 0)
      (fun s y => (jacobianWithin univ (X s) y).adjugate *ᵥ w s (X s y)) x =
    (jacobianWithin univ (X t) x).adjugate *ᵥ
      (rate t (u t) w (X t x) - jacobianWithin univ (u t) (X t x) *ᵥ w t (X t x)) := by
  have h := (c.change ht hx).rateTwo_pull (by rw [c.det ht hx]; exact one_ne_zero)
    (Z := fun s y => (jacobianWithin univ (X s) y).adjugate *ᵥ w s (X s y)) hw
      (.of_forall fun _ => rfl)
  simpa only [rateTwo, dirDerivWithin_const, cdiv_const, c.div ht hx, sub_zero, zero_smul, add_zero,
    jacobianWithin_mulVec] using h

variable {f : 𝓡 → Raw}

/-- Time derivative of the pullback along the chart. -/
private theorem pull_dt (ht : t ∈ S) (hx : x ∈ Z) (hr : RegularOn (uncurry f) (S ×ˢ univ)) :
    dirDerivWithin univ 1 (fun s => pull (X s) (f s) x) t =
    warp (jacobianWithin univ (X t) x).adjugate
      (dirDerivWithin univ 1 (fun s => f s (X t x)) t - act (u t) (f t) (X t x)) := by
  have hf := spot hr c.time ht (X t x)
  have hp := (c.reg_pull hr).regAt (c.zone_nhds ht hx)
  have h := c.change ht hx
  rw [act, sub_sub_eq_add_sub, ← rate_eq hf, ← still hp, rate, dirDerivWithin_tile hp,
    rate, dirDerivWithin_tile hf, stretch, trace_jacobianWithin, c.div ht hx, zero_smul, sub_zero,
    Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero]
  exact Prod.ext
    (c.vector ht hx (w := fun s y => (f s y).1) hf.fst)
    (Prod.ext (c.vector ht hx (w := fun s y => (f s y).2.1) hf.snd.fst)
      (rate_change (u := u t) (f := fun s y => (f s y).2.2)
        h.chart h.drives.eq_of_nhds hf.snd.snd))

/-- Pulling through the chart adjusts incident field by the carrier velocity. -/
public theorem deriv [NearlyInternal.ColKernelTheory] (ht : t ∈ S) (hx : x ∈ Z)
    (hr : RegularOn (uncurry f) (S ×ˢ univ)) {v : AsymptoticVector3 → AsymptoticVector3} {μ τ : 𝓡}
    (hf : Window C (f t)) (hv : Regular v) (he : Shader v μ τ t f) :
    HasDerivAt (fun s => pull (X s) (f s) x)
      (warp (jacobianWithin univ (X t) x).adjugate
        (rhs ((f t).vel v μ - u t) (μ * τ) (f t) (X t x))) t := by
  have ht' : RegularAt (fun s => pull (X s) (f s) x) t :=
    ((c.reg_pull hr).regAt (c.zone_nhds ht hx)).holdRight
  have h := hasDerivAt_dirDerivWithin ht'.diff
  have hv' := hv.atPoint (x := X t x)
  rw [c.pull_dt ht hx hr, evolution hf (spot hr c.time ht _).holdRight hv' he,
    rhs, add_sub_right_comm, act_sub_u (velocity_regularAt hf hv' μ) (c.change ht hx).space] at h
  exact h

end Chart

/-! ## Short-time comparison -/

omit [Scale] in
/-- To prove a uniform bound, it suffices to start with some bound
and strictly improve any bound above target. -/
public theorem by_improvement {α β : Type}
    {A : Set α} {B : Set β} {p : α → β → ℝ} {C N : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ B, p a b ≤ C)
    (step : ∀ M, N < M → (∀ a ∈ A, ∀ b ∈ B, p a b ≤ M) →
      ∃ K < M, ∀ a ∈ A, ∀ b ∈ B, p a b ≤ K) :
    ∀ a ∈ A, ∀ b ∈ B, p a b ≤ N := by
  let U := {M | ∀ a ∈ A, ∀ b ∈ B, p a b ≤ M}
  have best : sInf U ∈ U := fun a ha b hb =>
    le_csInf ⟨C, h⟩ fun _ bound => bound a ha b hb
  intro a ha b hb
  refine (best a ha b hb).trans (le_of_not_gt fun bad => ?_)
  obtain ⟨_, hk, k⟩ := step _ bad best
  exact hk.not_ge (csInf_le ⟨_, fun _ bound => bound a ha b hb⟩ k)

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable [ModelVectorSpace E E₀]

public theorem increment {p : 𝓡 → E} {A : ℝ}
    (h : NearlyInternalOn p (uIcc s t))
    (hd : ∀ r ∈ uIcc s t, ∃ y, HasDerivAt p y r ∧ ‖y‖ ≤ A) :
    ‖p t - p s‖ ≤ ‖t - s‖ * A := by
  choose! y hy b using hd
  exact h.norm_sub_le' (fun r hr => (hy r hr).hasDerivWithinAt) b

/-- Contract in sup over labels and time, retaining the elapsed time on the right. -/
private theorem short_mvt {p : 𝓡 → AsymptoticVector3 → E} {A L M : ℝ}
    (hb : ∀ r ∈ uIcc s t, ∀ x ∈ Z, ‖p r x‖ ≤ A)
    (hi : ∀ x ∈ Z, NearlyInternalOn (fun r => p r x) (uIcc s t))
    (hd : ∀ r ∈ uIcc s t, ∀ B : ℝ, (∀ x ∈ Z, ‖p r x‖ ≤ B) →
      ∀ x ∈ Z, ∃ y, HasDerivAt (fun s => p s x) y r ∧ ‖y‖ ≤ L * B)
    (hL : 0 ≤ L) (ht : ‖t - s‖ * L < 1) (hs : ∀ x ∈ Z, ‖p s x‖ ≤ M) :
    ∀ x ∈ Z, ‖p t x - p s x‖ ≤ ‖t - s‖ * L * M := by
  intro x hx
  have d (B) (b : ∀ r ∈ uIcc s t, ∀ x ∈ Z, ‖p r x‖ ≤ B) (r) (hr : r ∈ uIcc s t)
      (x) (hx : x ∈ Z) : ‖p r x - p s x‖ ≤ ‖t - s‖ * L * B := by
    have B₀ := (norm_nonneg _).trans (b _ hr x hx)
    have sub := uIcc_subset_uIcc_left hr
    rw [mul_assoc]
    exact (increment ((hi x hx).mono sub)
      (fun _ h => hd _ (sub h) B (b _ (sub h)) _ hx)).trans
      (mul_le_mul_of_nonneg_right (col_step hr) (mul_nonneg hL B₀))
  refine d _ (by_improvement hb ?_) t right_mem_uIcc x hx
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  intro B bad b
  refine ⟨max (‖t - s‖ * L * B) M, by trop [bad, ht, hs x hx], fun r hr y hy => ?_⟩
  rw [← sub_add_cancel (p r y) (p s y)]
  exact um_add' (d B b r hr y hy) (hs y hy)

end

variable {μ τ : 𝓡 → 𝓡} {v' : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {f g : 𝓡 → Raw}

@[expose] public def gap (Y : AsymptoticVector3 → AsymptoticVector3)
    (f g : Raw) (x : AsymptoticVector3) :=
  pull Y f x - pull Y g x

/-- Stability in pulled coordinates in terms of residual velocities and
clocks. Note commands need only agree on the comparison interval. -/
public theorem short [NearlyInternal.ColKernelTheory] (c : Chart S Z u X C)
    (hst : uIcc s t ⊆ S)
    (hv : ∀ r ∈ S, Regular (v r)) (he : EqOn v' v (uIcc s t))
    (hf : Picture S v μ τ C f) (hg : Picture S v' μ τ C g)
    (cover : ∀ r ∈ S, support (f r) ∪ support (g r) ⊆ X r '' Z)
    {L M : ℝ}
    (residual : ∀ r ∈ uIcc s t, ∀ x ∈ Z,
      ‖(v r - u r) (X r x)‖ ≤ L ∧ ‖jacobianWithin univ (v r - u r) (X r x)‖ ≤ L)
    (clocks : ∀ r ∈ uIcc s t, ‖μ r‖ ≤ L ∧ ‖μ r * τ r‖ ≤ L)
    (ht : ‖t - s‖ * (L * C ^ 16) < 1)
    (hs : ∀ x ∈ Z, ‖gap (X s) (f s) (g s) x‖ ≤ M) :
    ∀ x ∈ Z, ‖gap (X t) (f t) (g t) x - gap (X s) (f s) (g s) x‖ ≤
      ‖t - s‖ * (L * C ^ 16) * M := by
  have hC := (hf.window t (hst right_mem_uIcc)).large
  have hL := (norm_nonneg _).trans (clocks t right_mem_uIcc).1
  let p (r) := gap (X r) (f r) (g r)
  refine short_mvt (p := p) (A := C ^ 3) ?_ ?_ ?_ (by trop [hC, hL]) ht hs
  · intro r h x hx
    have hr := hst h
    unfold p
    rw [gap, pull, pull, ← warp_sub]
    exact (c.warp_adj_le hr hx hC _).trans (by trop [hC,
      ((hf.window r hr).jetNorm (X r x)).norm, ((hg.window r hr).jetNorm (X r x)).norm])
  · exact fun _ hx => (((c.reg_pull hf.reg).holdRight hx).sub
      ((c.reg_pull hg.reg).holdRight hx)).ni.mono hst
  intro r h B b x hx
  have hr := hst h
  have hB := (norm_nonneg _).trans (b x hx)
  -- Given a gap bound on this slice, push through the chart to estimate the physical difference.
  have b' (y) : ‖f r y - g r y‖ ≤ C * B := by
    by_cases hy : y ∈ X r '' Z
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [← warp_pull (c.det hr hz) (f r), ← warp_pull (c.det hr hz) (g r), ← warp_sub]
      exact (warp_le hC (c.jacobian hr hz) _).trans
        (mul_le_mul_of_nonneg_left (b z hz) (one_pos.trans_le hC).le)
    have e₁ : f r y = 0 := of_not_not fun h => hy (cover r hr (.inl h))
    have e₂ : g r y = 0 := of_not_not fun h => hy (cover r hr (.inr h))
    rw [e₁, e₂, sub_zero, norm_zero]
    trop [hB, hC]
  have fw := hf.window r hr
  have gw := hg.window r hr
  have eg := hg.eqn r hr
  rw [he h] at eg
  have vr := hv r hr
  -- Then control derivative of gap via the residual RHS in physical space.
  refine ⟨_, (c.deriv hr hx hf.reg fw vr (hf.eqn r hr)).sub
    (c.deriv hr hx hg.reg gw vr eg), ?_⟩
  have iden (a : Raw) : a.vel (v r) (μ r) - u r = a.vel (v r - u r) (μ r) :=
    funext fun _ => add_sub_right_comm ..
  rw [← warp_sub, iden, iden]
  apply (c.warp_adj_le hr hx hC _).trans
  obtain ⟨v₀, v₁⟩ := residual r h x hx
  obtain ⟨hμ, hτ⟩ := clocks r h
  refine (mul_le_mul_of_nonneg_left (rhs_le fw gw b'
    (vr.sub (c.space r hr)).atPoint v₀ v₁ hμ hτ) (sq_nonneg _)).trans ?_
  trop [hC, hL, hB]

/-! ## Jet-scale uniqueness -/

private theorem static (hs : IsOpen S) (hz : IsOpen Z) (hC : 1 ≤ C) :
    Chart S Z (fun _ => 0) (fun _ => id) C where
  time := hs
  zone := hz
  space _ _ := .const _
  map := RegularOn.id.snd
  ode _ _ := dirDerivWithin_const ..
  det _ _ := by rw [jacobianWithin_id, det_one]
  jacobian _ _ := by rw [jacobianWithin_id, norm_one]; exact hC

private theorem gap_static (f g : Raw) (x) : gap id f g x = f x - g x := by
  simp only [gap, pull, jacobianWithin_id, adjugate_one, warp_one, id]

variable [NearlyInternal.ColKernelTheory]

private theorem local_germ (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ)) (hμ : NearlyInternalOn μ S) (hτ : NearlyInternalOn τ S)
    (hf : Picture S v μ τ C f) (hg : Picture S v μ τ C g)
    (hs' : s ∈ S) (h : f s = g s) : f =ᶠ[𝓝 s] g := by
  have hC := (hf.window s hs').large
  obtain ⟨a, b, hsI, hnb, sub⟩ := exists_Icc_mem_subset_of_mem_nhds (hs.mem_nhds hs')
  have ni : NearlyInternalOn
    (uncurry (fun r x => ((v r x, jacobianWithin univ (v r) x), (μ r, μ r * τ r))))
      (S ×ˢ univ) :=
    (hv.prod (hv.jacobianWithin_slice (hs.prod isOpen_univ))).ni.prod (hμ.prod (hμ.mul hτ)).liftLeft
  obtain ⟨L, -, bound⟩ := kSet_Icc.tube_bound (ni.mono (prod_mono sub Subset.rfl)) C
  simp only [Prod.norm_def, max_le_iff] at bound
  have small : ∀ᶠ t in 𝓝 s, ‖t - s‖ * (L * C ^ 16) < 1 :=
    ((continuousAt_id.sub continuousAt_const).norm.mul continuousAt_const).eventually
      (gt_mem_nhds (by simp))
  have cz := static hs
    (IsUltrametricDist.isOpen_closedBall 0 (one_pos.trans_le hC).ne') hC
  filter_upwards [hnb, small] with t ht len
  have st := ordConnected_Icc.uIcc_subset hsI ht
  have est : ∀ x ∈ closedBall 0 C,
      ‖gap id (f t) (g t) x - gap id (f s) (g s) x‖ ≤ ‖t - s‖ * (L * C ^ 16) * 0 := by
    refine short cz (st.trans sub) (fun _ => hv.holdLeft) (fun _ _ => rfl)
      hf hg ?_ ?_ ?_ len (fun x _ => by simp [h, gap])
    · exact fun r hr => image_id _ ▸
        union_subset (hf.window r hr).support (hg.window r hr).support
    · intro r hr x hx
      rw [sub_zero]
      exact (bound r (st hr) x (mem_closedBall_zero_iff.mp hx)).1
    · exact fun r hr => (bound r (st hr) 0 (norm_zero.trans_le (one_pos.le.trans hC))).2
  funext x
  rcases le_or_gt ‖x‖ C with hx | hx
  · simpa [gap_static, h, sub_eq_zero] using est x (mem_closedBall_zero_iff.mpr hx)
  · rw [off (hf.window t (sub ht)).support hx, off (hg.window t (sub ht)).support hx]

public theorem local_unique (hs : IsOpen S)
    (hv : RegularOn (uncurry v) (S ×ˢ univ)) (hμ : NearlyInternalOn μ S) (hτ : NearlyInternalOn τ S)
    (hf : Picture S v μ τ C f) (hg : Picture S v μ τ C g)
    {r A : ℝ}
    (jf : ∀ x t, t ∈ S → JetBound (closedBall 0 r) (fun s => f s x) t A)
    (jg : ∀ x t, t ∈ S → JetBound (closedBall 0 r) (fun s => g s x) t A)
    (hst : uIcc s t ⊆ S) (ht : ‖t - s‖ < r)
    (h : f s = g s) : f t = g t := by
  have e := local_germ hs hv hμ hτ hf hg (hst left_mem_uIcc) h
  funext x
  have v := (hf.reg.holdRight (mem_univ x)).sub (hg.reg.holdRight (mem_univ x))
  exact sub_eq_zero.mp (v.taylor_zero hs
    (fun y hy => (jf x y hy).sub (jg x y hy)) hst ht
    (e.mono fun _ he => sub_eq_zero.mpr (congrFun he x)))

end Stress.Raw.Proof

end

end OAI.Analysis.AsymptoticField
