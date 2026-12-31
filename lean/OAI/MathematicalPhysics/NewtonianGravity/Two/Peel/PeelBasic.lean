module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelDefs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Basic facts on Peel coordinates

Elementary API for the pole parameters, the filter `near` of uniform neighborhoods,
and limits along momentum segments approaching an escaping end.

Points are nested pair types. We use named projections. Projection identities such as
`(x.add a b).L = x.L` hold by definition.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology Real ContDiff

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Peel

variable {M Z : Type}

namespace Point

theorem ext {x y : Point M Z}
    (hm : x.m = y.m) (hp : x.p = y.p) (hθ : x.θ = y.θ) (hL : x.L = y.L)
    (hz : x.z = y.z) (ht : x.t = y.t) (hh : x.h = y.h) : x = y :=
  Prod.ext (Prod.ext hm hp)
    (Prod.ext (Prod.ext (Prod.ext hθ hL) hz) (Prod.ext ht hh))

variable (x : Point M Z)

theorem add_zero : x.add 0 0 = x :=
  ext rfl rfl (_root_.add_zero _) rfl rfl (_root_.add_zero _) rfl

theorem add_add (a b c d : ℝ) : (x.add a b).add c d = x.add (a+c) (b+d) :=
  ext rfl rfl (add_assoc _ _ _) rfl rfl (add_assoc _ _ _) rfl

theorem add_comm (a b c d : ℝ) : (x.add a b).add c d = (x.add c d).add a b :=
  ext rfl rfl (add_right_comm _ _ _) rfl rfl (add_right_comm _ _ _) rfl

theorem add_mapZ (a b : ℝ) (f : Z → Z) :
    (x.add a b).mapZ f = (x.mapZ f).add a b := rfl

theorem atP_self : x.atP x.p = x := rfl

theorem atP_atP (s t : ℝ) : (x.atP s).atP t = x.atP t := rfl

end Point

namespace Pole

variable (P : Pole M) {m : M} {h w L : ℝ}

theorem D_add (x : Point M Z) (a b : ℝ) : P.D (x.add a b) = P.D x := rfl

theorem D_mapZ (x : Point M Z) (f : Z → Z) : P.D (x.mapZ f) = P.D x := rfl

theorem D_atP (x : Point M Z) (s : ℝ) : P.D (x.atP s) = s^2/2 + P.gap x := rfl

theorem D_atP_lt (x : Point M Z) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    P.D (x.atP s) < P.D (x.atP t) :=
  add_lt_add_left (div_lt_div_of_pos_right
    (pow_lt_pow_left₀ hst hs (by decide)) zero_lt_two) _

theorem hasDerivAt_e (hL : L ≠ 0) : HasDerivAt (P.e m) (P.freq m L) L := by
  have hd := (hasDerivAt_const L (-P.k m ^ 2)).div
    ((hasDerivAt_pow 2 L).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero _ hL))
  refine hd.congr_deriv ?_
  unfold freq
  norm_num
  field_simp

theorem freq_pos (hk : 0 < P.k m) (hL : 0 < L) : 0 < P.freq m L :=
  div_pos (pow_pos hk _) (pow_pos hL _)

theorem radicand_pos (hh : 0 < h) : 0 < w^2 + 2*h :=
  add_pos_of_nonneg_of_pos (sq_nonneg w) (mul_pos zero_lt_two hh)

theorem action_pos (hk : 0 < P.k m) (hh : 0 < h) : 0 < P.action m h w :=
  div_pos hk (Real.sqrt_pos.2 (radicand_pos hh))

theorem e_action (hk : 0 < P.k m) (hh : 0 < h) :
    P.e m (P.action m h w) = - (w^2 + 2*h) / 2 := by
  unfold e action
  rw [div_pow, Real.sq_sqrt (radicand_pos hh).le]
  field_simp

section Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E}
variable [NormedAddCommGroup M] [NormedSpace ℝ M]

theorem contDiffAt_e {m : E → M} {L : E → ℝ}
    (hm : ContDiffAt ℝ n m x) (hL : ContDiffAt ℝ n L x)
    (hk : ContDiffAt ℝ n P.k (m x)) (hne : L x ≠ 0) :
    ContDiffAt ℝ n (fun y => P.e (m y) (L y)) x :=
  ((hk.comp x hm).pow 2).neg.div (contDiffAt_const.mul (hL.pow 2))
    (mul_ne_zero two_ne_zero (pow_ne_zero _ hne))

theorem contDiffAt_freq {m : E → M} {L : E → ℝ}
    (hm : ContDiffAt ℝ n m x) (hL : ContDiffAt ℝ n L x)
    (hk : ContDiffAt ℝ n P.k (m x)) (hne : L x ≠ 0) :
    ContDiffAt ℝ n (fun y => P.freq (m y) (L y)) x :=
  ((hk.comp x hm).pow 2).div (hL.pow 3) (pow_ne_zero _ hne)

theorem contDiffAt_action {m : E → M} {h w : E → ℝ}
    (hm : ContDiffAt ℝ n m x) (hh : ContDiffAt ℝ n h x) (hw : ContDiffAt ℝ n w x)
    (hk : ContDiffAt ℝ n P.k (m x)) (hpos : 0 < h x) :
    ContDiffAt ℝ n (fun y => P.action (m y) (h y) (w y)) x :=
  (hk.comp x hm).div (((hw.pow 2).add (contDiffAt_const.mul hh)).sqrt (radicand_pos hpos).ne')
    (Real.sqrt_pos.2 (radicand_pos hpos)).ne'

end Calculus
end Pole

variable [NormedAddCommGroup M] [NormedSpace ℝ M]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

section PointCalculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {x : E}
variable {f : E → Point M Z}

theorem Point.contDiffAt_add {a b : E → ℝ} (hf : ContDiffAt ℝ n f x)
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => (f y).add (a y) (b y)) x :=
  hf.fst.prodMk <|
    (((hf.snd.fst.fst.fst.add ha).prodMk hf.snd.fst.fst.snd).prodMk hf.snd.fst.snd).prodMk
      ((hf.snd.snd.fst.add hb).prodMk hf.snd.snd.snd)

theorem Point.contDiffAt_atP {a : E → ℝ} (hf : ContDiffAt ℝ n f x)
    (ha : ContDiffAt ℝ n a x) :
    ContDiffAt ℝ n (fun y => (f y).atP (a y)) x :=
  (hf.fst.fst.prodMk ha).prodMk hf.snd

omit [NormedSpace ℝ M] [NormedSpace ℝ Z] in
theorem Point.tendsto_atP (y : Point M Z) : Tendsto y.atP (𝓝 y.p) (𝓝 y) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds

end PointCalculus

namespace Problem

variable (P : Problem M Z) (x : Point M Z)

theorem rev_rev : P.rev (P.rev x) = x :=
  Point.ext rfl (neg_neg _) (neg_neg _) rfl (P.revZ_involutive _) (neg_neg _) rfl

theorem rev_add (a b : ℝ) : P.rev (x.add a b) = (P.rev x).add (-a) (-b) :=
  Point.ext rfl rfl (neg_add _ _) rfl rfl (neg_add _ _) rfl

theorem D_rev : P.D (P.rev x) = P.D x := by
  change (-x.p)^2 / 2 + P.gap x = _
  rw [neg_sq]
  rfl

theorem L₀_pos : 0 < P.L₀ := P.action_pos P.k_pos P.h_pos

theorem e_L₀ : P.e P.m₀ P.L₀ = -P.h₀ := by
  rw [L₀, P.e_action P.k_pos P.h_pos]
  ring

/-- The regularity and positivity requirements needed of a problem's data at a point. -/
structure Nice : Prop where
  k_pos : 0 < P.k x.m
  κ_pos : 0 < P.κ x.m
  k_analytic : AnalyticAt ℝ P.k x.m
  κ_analytic : AnalyticAt ℝ P.κ x.m
  h_pos : 0 < x.h
  L_pos : 0 < x.L
  conserved : ∀ J ∈ P.conserved, AnalyticAt ℝ J x.z

namespace Nice
variable {P x} {n : WithTop ℕ∞}

theorem freq_pos (hx : P.Nice x) : 0 < P.freq x.m x.L :=
  P.freq_pos hx.k_pos hx.L_pos

theorem cd_κ (hx : P.Nice x) : ContDiffAt ℝ n (fun y => P.κ y.m) x :=
  hx.κ_analytic.contDiffAt.comp x contDiffAt_id.fst.fst

theorem cd_freq (hx : P.Nice x) : ContDiffAt ℝ n (fun y => P.freq y.m y.L) x :=
  P.contDiffAt_freq contDiffAt_id.fst.fst contDiffAt_id.snd.fst.fst.snd
    hx.k_analytic.contDiffAt hx.L_pos.ne'

theorem cd_gap (hx : P.Nice x) : ContDiffAt ℝ n P.gap x :=
  (P.contDiffAt_e contDiffAt_id.fst.fst contDiffAt_id.snd.fst.fst.snd
    hx.k_analytic.contDiffAt hx.L_pos.ne').add contDiffAt_id.snd.snd.snd

theorem cd_D (hx : P.Nice x) : ContDiffAt ℝ n P.D x :=
  ((contDiffAt_id.fst.snd.pow 2).div_const 2).add hx.cd_gap

theorem continuous_D (hx : P.Nice x) : ContinuousAt P.D x :=
  (hx.cd_D (n := ⊤)).continuousAt

theorem cd_pole (hx : P.Nice x) (h : P.D x ≠ 0) : ContDiffAt ℝ n P.pole x :=
  hx.cd_κ.div hx.cd_D h

end Nice

/-! ### The filter `near` -/

/-- Transverse distance to the central cylinder. -/
def radius : ℝ :=
  dist (x.m, x.p, x.L, x.z, x.h) (P.m₀, 0, P.L₀, 0, P.h₀)

theorem continuous_radius : Continuous P.radius :=
  (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk
    (continuous_snd.fst.fst.snd.prodMk (continuous_snd.fst.snd.prodMk
      continuous_snd.snd.snd)))).dist continuous_const

theorem radius_eq :
    P.radius x = max (dist x.m P.m₀)
      (max |x.p| (max |x.L - P.L₀| (max ‖x.z‖ |x.h - P.h₀|))) := by
  simp only [radius, Prod.dist_eq, Real.dist_eq, dist_zero_right, Real.norm_eq_abs]

theorem radius_add (a b : ℝ) : P.radius (x.add a b) = P.radius x := rfl

theorem radius_rev : P.radius (P.rev x) = P.radius x := by
  rw [radius_eq, radius_eq]
  dsimp [rev, Point.p, Point.z]
  rw [abs_neg, P.revZ.norm_map]

theorem radius_mapZ (g : Z ≃ₗᵢ[ℝ] Z) : P.radius (x.mapZ g) = P.radius x := by
  rw [radius_eq, radius_eq]
  dsimp [Point.mapZ, Point.z]
  rw [g.norm_map]

theorem basis_near : P.near.HasBasis (fun r : ℝ => 0 < r) (fun r => {y | P.radius y < r}) :=
  Metric.nhds_basis_ball.comap _

theorem eventually_near {Q : Point M Z → Prop} :
    (∀ᶠ y in P.near, Q y) ↔ ∃ r > 0, ∀ y, P.radius y < r → Q y :=
  P.basis_near.eventually_iff

theorem eventually_radius_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ y in P.near, P.radius y < r :=
  P.basis_near.mem_of_mem hr

theorem locally_near {Q : Point M Z → Prop} (h : ∀ᶠ y in P.near, Q y) :
    ∀ᶠ y in P.near, ∀ᶠ z in 𝓝 y, Q z := by
  obtain ⟨r, hr, hQ⟩ := P.eventually_near.1 h
  exact (P.eventually_radius_lt hr).mono fun y hy =>
    (P.continuous_radius.continuousAt.eventually (gt_mem_nhds hy)).mono hQ

theorem add_near {Q : Point M Z → Prop} (h : ∀ᶠ y in P.near, Q y) :
    ∀ᶠ y in P.near, ∀ a b, Q (y.add a b) := by
  obtain ⟨r, hr, hQ⟩ := P.eventually_near.1 h
  exact (P.eventually_radius_lt hr).mono fun _ hy _ _ => hQ _ hy

theorem tendsto_near {α : Type*} {f : α → Point M Z} {l : Filter α}
    (hm : Tendsto (fun i => (f i).m) l (𝓝 P.m₀))
    (hp : Tendsto (fun i => (f i).p) l (𝓝 0))
    (hL : Tendsto (fun i => (f i).L) l (𝓝 P.L₀))
    (hz : Tendsto (fun i => (f i).z) l (𝓝 0))
    (hh : Tendsto (fun i => (f i).h) l (𝓝 P.h₀)) :
    Tendsto f l P.near :=
  tendsto_comap_iff.mpr
    (hm.prodMk_nhds (hp.prodMk_nhds (hL.prodMk_nhds (hz.prodMk_nhds hh))))

private theorem tendsto_core :
    Tendsto (fun y => (y.m, y.p, y.L, y.z, y.h)) P.near (𝓝 (P.m₀, 0, P.L₀, 0, P.h₀)) :=
  tendsto_comap

theorem tendsto_m : Tendsto Point.m P.near (𝓝 P.m₀) :=
  P.tendsto_core.fst_nhds

theorem tendsto_p : Tendsto Point.p P.near (𝓝 0) :=
  P.tendsto_core.snd_nhds.fst_nhds

theorem tendsto_L : Tendsto Point.L P.near (𝓝 P.L₀) :=
  P.tendsto_core.snd_nhds.snd_nhds.fst_nhds

theorem tendsto_z : Tendsto Point.z P.near (𝓝 0) :=
  P.tendsto_core.snd_nhds.snd_nhds.snd_nhds.fst_nhds

theorem tendsto_h : Tendsto Point.h P.near (𝓝 P.h₀) :=
  P.tendsto_core.snd_nhds.snd_nhds.snd_nhds.snd_nhds

theorem tendsto_gap : Tendsto P.gap P.near (𝓝 0) := by
  have he : Tendsto (fun y => P.e y.m y.L) P.near (𝓝 (P.e P.m₀ P.L₀)) :=
    (((P.k_analytic.continuousAt.tendsto.comp P.tendsto_m).pow 2).neg.div
      (tendsto_const_nhds.mul (P.tendsto_L.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero _ P.L₀_pos.ne')))
  simpa only [e_L₀, neg_add_cancel] using! he.add P.tendsto_h

theorem tendsto_D : Tendsto P.D P.near (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using!
    (((P.tendsto_p.pow 2).div_const 2).add P.tendsto_gap)

theorem eventually_nice : ∀ᶠ y in P.near, P.Nice y := by
  filter_upwards
    [P.tendsto_m.eventually (P.k_analytic.continuousAt.eventually (lt_mem_nhds P.k_pos)),
     P.tendsto_m.eventually (P.κ_analytic.continuousAt.eventually (lt_mem_nhds P.κ_pos)),
     P.tendsto_m.eventually P.k_analytic.eventually_analyticAt,
     P.tendsto_m.eventually P.κ_analytic.eventually_analyticAt,
     P.tendsto_h.eventually (lt_mem_nhds P.h_pos),
     P.tendsto_L.eventually (lt_mem_nhds P.L₀_pos),
     P.tendsto_z.eventually P.conserved_analytic]
    with y hk hκ hka hκa hh hL hJ
  exact ⟨hk, hκ, hka, hκa, hh, hL, hJ⟩

theorem good_le_near : P.good ≤ P.near := inf_le_left

theorem eventually_good {Q : Point M Z → Prop} :
    (∀ᶠ y in P.good, Q y) ↔ ∀ᶠ y in P.near, 0 ≤ y.p ∧ 0 < P.D y → Q y :=
  eventually_inf_principal

theorem good_mem : ∀ᶠ y in P.good, 0 ≤ y.p ∧ 0 < P.D y :=
  P.eventually_good.2 (Eventually.of_forall fun _ => id)

theorem tendsto_good {α : Type*} {f : α → Point M Z} {l : Filter α}
    (h : Tendsto f l P.near)
    (h' : ∀ᶠ i in l, 0 ≤ (f i).p ∧ 0 < P.D (f i)) :
    Tendsto f l P.good :=
  tendsto_inf.2 ⟨h, tendsto_principal.2 h'⟩

theorem add_good {Q : Point M Z → Prop} (h : ∀ᶠ y in P.good, Q y) :
    ∀ᶠ y in P.good, ∀ a b, Q (y.add a b) :=
  P.eventually_good.2 ((P.add_near (P.eventually_good.1 h)).mono fun _ hy hgood a b =>
    hy a b hgood)

theorem locally_good {Q : Point M Z → Prop} (h : ∀ᶠ y in P.good, Q y) :
    ∀ᶠ y in P.good, ∀ᶠ z in 𝓝 y, 0 ≤ z.p → Q z := by
  refine P.eventually_good.2 ?_
  filter_upwards [P.eventually_nice, P.locally_near (P.eventually_good.1 h)]
    with y hy hQ hgood
  filter_upwards [hQ, hy.continuous_D.eventually (lt_mem_nhds hgood.2)]
    with z hz hD hp
  exact hz ⟨hp, hD⟩

/-! ### Approaching an endpoint -/

theorem tendsto_atP {α : Type*} {f : α → Point M Z} {g : α → ℝ} {l : Filter α}
    (hf : Tendsto f l P.near) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => (f i).atP (g i)) l P.near :=
  P.tendsto_near (P.tendsto_m.comp hf : _) hg (P.tendsto_L.comp hf : _)
    (P.tendsto_z.comp hf : _) (P.tendsto_h.comp hf : _)

theorem atP_near {Q : Point M Z → Prop} (h : ∀ᶠ y in P.near, Q y) :
    ∃ r > 0, ∀ᶠ y in P.near, ∀ p, |p| < r → Q (y.atP p) := by
  obtain ⟨r, hr, hQ⟩ := P.eventually_near.1 h
  refine ⟨r, hr, (P.eventually_radius_lt hr).mono fun y hy p hp => hQ _ ?_⟩
  rw [radius_eq, max_lt_iff, max_lt_iff] at hy ⊢
  exact ⟨hy.1, hp, hy.2.2⟩

theorem atP_escape {Q : Point M Z → Prop} (h : ∀ᶠ y in P.good, Q y) :
    ∀ᶠ y in P.near, 0 ≤ y.p → P.D y = 0 → ∀ᶠ p in 𝓝[>] y.p, Q (y.atP p) := by
  filter_upwards [P.locally_near (P.eventually_good.1 h)] with y hQ hp hD
  have ht : Tendsto y.atP (𝓝[>] y.p) (𝓝 y) :=
    y.tendsto_atP.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually hQ, self_mem_nhdsWithin] with p hQ' (hlt : y.p < p)
  exact hQ' ⟨hp.trans hlt.le, lt_of_eq_of_lt hD.symm (P.D_atP_lt y hp hlt)⟩

theorem D_endPoint (w p : ℝ) (a : EndAux M Z) (hk : 0 < P.k a.1.1) (hh : 0 < a.1.2) :
    P.D (P.endPoint w p a) = (p^2 - w^2)/2 := by
  change p^2/2 + (P.e a.1.1 (P.action a.1.1 a.1.2 w) + a.1.2) = _
  rw [P.e_action hk hh]
  ring

theorem atP_endPoint (w p : ℝ) (a : EndAux M Z) (s : ℝ) :
    (P.endPoint w p a).atP s = P.endPoint w s a := rfl

theorem cd_endPoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {w p : E → ℝ} {a : E → EndAux M Z} {b : E}
    (hw : ContDiffAt ℝ n w b) (hp : ContDiffAt ℝ n p b) (ha : ContDiffAt ℝ n a b)
    (hk : ContDiffAt ℝ n P.k (a b).1.1) (hh : 0 < (a b).1.2) :
    ContDiffAt ℝ n (fun v => P.endPoint (w v) (p v) (a v)) b := by
  have hL := P.contDiffAt_action ha.fst.fst ha.fst.snd hw hk hh
  exact (ha.fst.fst.prodMk hp).prodMk
    (((ha.snd.fst.prodMk hL).prodMk ha.snd.snd).prodMk
      (contDiffAt_const.prodMk ha.fst.snd))

theorem analyticAt_endPoint (φ : ℝ) :
    AnalyticAt ℝ (fun v : ℝ × EndAux M Z => P.endPoint v.1 v.1 v.2) (0, P.endBase φ) :=
  (P.cd_endPoint (b := ((0 : ℝ), P.endBase φ))
    contDiffAt_id.fst contDiffAt_id.fst contDiffAt_id.snd
    P.k_analytic.contDiffAt P.h_pos).analyticAt

theorem nhds_le_near (hm : x.m = P.m₀) (hp : x.p = 0) (hL : x.L = P.L₀)
    (hz : x.z = 0) (hh : x.h = P.h₀) :
    𝓝 x ≤ P.near := by
  refine tendsto_id'.mp (P.tendsto_near ?_ ?_ ?_ ?_ ?_)
  · rw [← hm]
    exact continuous_fst.fst.continuousAt
  · rw [← hp]
    exact continuous_fst.snd.continuousAt
  · rw [← hL]
    exact continuous_snd.fst.fst.snd.continuousAt
  · rw [← hz]
    exact continuous_snd.fst.snd.continuousAt
  · rw [← hh]
    exact continuous_snd.snd.snd.continuousAt

theorem tendsto_endPoint (φ : ℝ) :
    Tendsto (fun v : ℝ × EndAux M Z => P.endPoint v.1 v.1 v.2)
      (𝓝 (0, P.endBase φ)) P.near :=
  (P.analyticAt_endPoint φ).continuousAt.tendsto.mono_right
    (P.nhds_le_near _ rfl rfl rfl rfl rfl)

theorem eventually_D_endPoint (φ : ℝ) :
    ∀ᶠ v in 𝓝 ((0 : ℝ), P.endBase φ), P.D (P.endPoint v.1 v.1 v.2) = 0 := by
  filter_upwards [(P.tendsto_endPoint φ).eventually P.eventually_nice] with v hv
  rw [D_endPoint P _ _ _ hv.k_pos hv.h_pos, sub_self, zero_div]

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.Two.Peel
