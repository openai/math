module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTankAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Stability
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Props
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Engine
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Graph
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Basic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.TankBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinAngle

/-!
# Edge stability on the tank and photon paths to handoff

Two uses of the handoff:

* Stability of geometry on the handoff slice (`TankAPI`).
* Generators as actual null paths up to the slice (`GeometryAPI`):
  the differential of the height function satisfies the front equation,
  hence the conormal is null, and its metric dual points along the
  characteristics.

Nullness and normality here are with respect to the conformal metric;
there is no geodesic extension analysis at this layer.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Passing through the handoff screen

Edge patterns (position and address, as functions of parameters and angle)
on the handoff slice respect smooth convergence on the post-pulse portion.
-/

section

open Optics

variable {ι : Type*} {l : Filter ι}

lemma slice_sphere (a F) : (slice a F).OnSphere :=
  fun _ _ _ hn => (Kerr.rad_rot ..).trans hn

lemma slice_zero (F) : (slice 0 F).turn = Prod.snd :=
  funext fun _ => Kerr.rot_zero_axis ..

lemma slice_tends {k : ℕ∞ω} (hk : k ≤ ∞)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}
    {a : ι → V 3} {a₀} (ha : Tendsto a l (𝓝 a₀))
    {F : ι → P → ℝ → Front} {F₀ : P → ℝ → Front}
    (ht : ∀ v ∈ Slice.post, Front.Tends k l
      (fun i => Function.uncurry (F i)) (Function.uncurry F₀) (p,v)) :
    Slice.Tends k l (fun i q => slice (a i) (F i q)) (fun q => slice a₀ (F₀ q)) p := by
  refine ⟨ht, ?_⟩
  intro x _ n _
  have h : ContDiffAt ℝ k (fun z => Kerr.rot z.1 (Handoff.twirl z.2.1) z.2.2) (a₀,x,n) :=
    Kerr.contDiffAt_rot contDiffAt_fst
      ((Handoff.contDiff_twirl.of_le hk).contDiffAt.comp _ contDiffAt_snd.fst)
      contDiffAt_snd.snd
  exact ((tendsCAt_const ha).prodMk contDiffAt_snd.tendsCAt).andThen
    (x := (p,x,n)) h.tendsCAt

variable {N : ℕ}

lemma compact_box : IsCompact (box N) := isCompact_Icc.prod (isCompact_closedBall ..)

lemma compact_panel : IsCompact (panel N) :=
  compact_box.prod ((isCompact_rad_le _).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad) fun _ hx => hx.2)

lemma layer_ne {x} (hx : x ∈ layer) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)

/-- Test convergence of patterns at all parameters. -/
structure Screen (δ : ℝ) (l : Filter ι) (S : ι → ℝ × V N → Slice)
    (s : ℝ × V N → Slice) : Prop where
  good : ∀ p ∈ box N, (s p).Good δ
  tends : ∀ p ∈ box N, Slice.Tends 8 l S s p

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : Set E} {k : ℕ∞ω} {n : ℕ}
  {f : ι → E → F} {g : E → F} {ε : ℝ}

lemma near_bound (hK : IsCompact K) (hn : n ≤ k)
    (h : TendsCOn k l f g K) (hg : ∀ x ∈ K, jnorm n g x < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, jnorm n (f i) x < ε := by
  apply hK.eventually_all
  exact fun x hx => ((h x hx).tendsto_jnorm hn).eventually (gt_mem_nhds (hg x hx))

lemma near_sub (hK : IsCompact K) (hn : n ≤ k)
    (h : TendsCOn k l f g K) (he : 0 < ε) :
    ∀ᶠ i in l, ∀ x ∈ K, jnorm n (f i - g) x < ε := by
  apply hK.eventually_all
  exact fun x hx => ((h x hx).tendsto_jnorm_sub hn).eventually (gt_mem_nhds he)

end

namespace Screen

variable {δ ε : ℝ} {S : ι → ℝ × V N → Slice} {s : ℝ × V N → Slice}
variable (h : Screen δ l S s)
include h

lemma edge : TendsCOn 8 l (fun i => (patterns (S i)).f) (patterns s).f (panel N) :=
  fun _ hz => (h.tends _ hz.1).edge (by decide) (h.good _ hz.1) (layer_ne hz.2)

lemma address : TendsCOn 8 l (fun i => (patterns (S i)).A) (patterns s).A (panel N) :=
  fun _ hz => (h.tends _ hz.1).address (by decide) (h.good _ hz.1) (layer_ne hz.2)

lemma reg : (patterns s).Reg where
  f_cd z hz := (h.edge z hz).contDiffAt
  A_cd z hz := (h.address z hz).contDiffAt.of_le (by decide)
  A_unit _ hp n _ := (h.good _ hp).rad_address n

lemma reg_near :
    ∀ᶠ i in l, (∀ p ∈ box N, (S i p).Good δ) → (patterns (S i)).Reg := by
  have hf := h.edge.eventually_contDiffAt compact_panel le_rfl (by decide)
  have hg := h.address.eventually_contDiffAt compact_panel le_rfl (by decide)
  filter_upwards [hf.all_of_nhdsSet, hg.all_of_nhdsSet] with i hf hg hv
  exact ⟨hf, fun z hz => (hg z hz).of_le (by decide),
    fun p hp n _ => (hv p hp).rad_address n⟩

lemma close (he : 0 < ε) :
    ∀ᶠ i in l, (patterns (S i)).Close (patterns s) ε := by
  filter_upwards [near_sub (n := 8) compact_panel (by decide) h.edge he,
    near_sub (n := 1) compact_panel (by decide) h.address he] with i hf hg
  exact ⟨fun z hz => (hf z hz).le, fun z hz => (hg z hz).le⟩

end Screen

end

/-!
## Proof of the Tank API
-/

section

variable {k : ℕ} {T : Tank} {i : Inlet} {C : Param → Chest}
    {Z δ : ℝ} {a : V 3} {w : V 3 → ℝ}

private lemma stability (hZ : 5 ≤ Z) (hr : T.Runs k Z i C)
    (hw : ∀ n, rad n = 1 → 0 < w n)
    (hs : T.Rides Z δ a (.seed w) C)
    {ι : Type} {l : Filter ι} {ws : ι → V 3 → ℝ} {Cs : ι → Param → Chest}
    (hedge : ∀ n, rad n = 1 → TendsCAt 9 l ws w n)
    (hu : ∀ p ∈ params, ∀ z ∈ (T.box Z).set, 0 < z.w →
      TendsCAt 9 l (fun j y => (Cs j y.1).u y.2) (fun y => (C y.1).u y.2) (p,z)) :
    let s p := T.slice a (.seed w) (C p)
    let S j p := T.slice a (.seed (ws j)) (Cs j p)
    Screen δ l S s ∧
    (∀ p ∈ params, ∀ v ∈ Icc T.a Z,
      Front.Smooth 8 (fun z => (s z.1).track z.2) (p,v)) ∧
    ∀ᶠ j in l, T.Rides Z δ a (.seed (ws j)) (Cs j) := by
  intro s S
  unfold Tank.Rides at hs
  have test p (hp : p ∈ params) : Ham.Test 8 l
      (fun j q => T.ham (Cs j q)) (fun q => T.ham (C q))
      T.a (fun j _ => .seed (ws j)) (fun _ => .seed w) Z p := by
    unfold Tank.ham
    refine Ham.engine_test (by decide) (by decide) tendsto_const_nhds ?_
      (hs.self_of_nhdsSet p hp).1 ?_
    · unfold Front.seed
      apply Front.tends_graph
      intro n hn
      exact (chainT (x := (p,n)) contDiffAt_snd.tendsCAt (hedge n hn) rfl).inv (hw n hn).ne'
    · rw [uIcc_of_le (show T.a ≤ Z from hr.good.time.le)]
      intro z ht hz hu'
      have hz' : z ∈ (T.box Z).set := ⟨ht,Ioo_subset_Icc_self hz,hu'⟩
      have h := (hr.at hp).slab
      exact ⟨(h.full z hz').good, h.live.cd_lapse ht.1 hu', hu p hp z hz' hz.1⟩
  have sub : Slice.post ⊆ uIcc T.a Z := fun v hv =>
    Icc_subset_uIcc ⟨(hr.neg.le.trans (by norm_num)).trans hv.1, hv.2.trans hZ⟩
  have sc : Screen δ l S s := by
    refine ⟨fun p hp => (hs.self_of_nhdsSet p hp).2, ?_⟩
    intro p hp
    unfold S s Tank.slice
    apply slice_tends (by decide) tendsto_const_nhds
    exact fun v hv => ((test p hp).sub (sub hv)).tends
  refine ⟨sc, fun p hp v hv => ((test p hp).sub (Icc_subset_uIcc hv)).tends.smooth, ?_⟩
  unfold Tank.Rides
  apply around isCompact_params
  intro p hp
  have hW : ∀ u ∈ uIcc T.a Z, ContinuousAt T.W u := by
    rw [uIcc_of_le (show T.a ≤ Z from hr.good.time.le)]
    exact fun u hu => (hr.good.cd_top _ hu).self_of_nhds.continuousAt
  filter_upwards [(test p hp).ride (hs.self_of_nhdsSet p hp).1 hW,
    (sc.tends p hp).good (by decide) (sc.good p hp)] with z ht hg
  have hz := ht (fun y => rad_hat y)
  exact ⟨hz, hg (slice_sphere _ _) (fun v hv => (hz.regular v (sub hv)).sphere)⟩

/-- Constant test gives all the needed regularity of the track and slice. -/
private lemma tank_smooth (hk : 9 ≤ k) (hZ : 5 ≤ Z) (hr : T.Runs k Z i C)
    (hw : ∀ n, rad n = 1 → 0 < w n ∧ ContDiffAt ℝ 9 w n)
    (hs : T.Rides Z δ a (.seed w) C) :
    let s p := T.slice a (.seed w) (C p)
    Screen δ (pure ()) (fun _ => s) s ∧
    ∀ p ∈ params, ∀ v ∈ Icc T.a Z,
      Front.Smooth 8 (fun z => (s z.1).track z.2) (p,v) := by
  have h := stability hZ hr (fun n hn => (hw n hn).1) hs (l := pure ())
    (ws := fun _ => w) (Cs := fun _ => C)
    (fun n hn => (hw n hn).2.tendsCAt)
    (fun _ hp _ hz _ => (((hr.at hp).u_joint hz).of_le (by exact_mod_cast hk)).tendsCAt)
  exact ⟨h.1, h.2.1⟩

theorem tanks : TankAPI where
  reg := by
    intro k hk Z hZ T i C hr w hw δ a hs
    exact (tank_smooth hk hZ hr hw hs).1.reg
  stable := by
    intro k Z hZ T i C hr w hw δ a hs ι l ws Cs hedge hu ε he
    have h := stability hZ hr hw hs hedge hu
    exact h.2.2.and (h.1.close he)

end

/-!
## Duality for the AP characteristic speed

Write α(p) for the normal dr − p·d(angle) − H(p) dv.
By construction of H, α(p) is null. Hence dα/dp annihilates α-sharp,
identifying the angle speed of the latter (normalized by the time
component) as precisely −dH/dp. This identifies the front generator
as dual to its normal.
-/

section

open scoped _root_.Matrix ComplexConjugate
open Kerr AP

/-- The conormal dr − p·d(angle) − h dv at z, with r = 1/x. -/
private def con (z : V 4) (r : ℝ) (p : V 3) (h : ℝ) : V 4 := fun i =>
  let v : V 4 := Pi.single i 1;
  -r^2 * fderiv ℝ x z v - p ⬝ᵥ fderiv ℝ ang z v - h * v 0

private lemma con_dot (z r p h v) : con z r p h ⬝ᵥ v =
    -r^2 * fderiv ℝ x z v - p ⬝ᵥ fderiv ℝ ang z v - h * v 0 :=
  let proj : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let D : V 4 →L[ℝ] ℝ :=
    (-r^2) • fderiv ℝ x z - (dotProductB p).comp (fderiv ℝ ang z) - h • proj
  dual_dot D v

private lemma d_con (z r p y) {h : ℝ → ℝ} {c} (hh : HasDerivAt h c 0) :
    HasDerivAt (fun t => con z r (p + t • y) (h t)) (con z 0 y c) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  dsimp only [con]
  have hd := d_dot (d_line p y) (hasDerivAt_const _ (fderiv ℝ ang z (Pi.single i 1)))
  simp only [dotProduct_zero, add_zero] at hd
  rw [zero_pow (by decide), neg_zero, zero_mul]
  exact ((hasDerivAt_const _ _).sub hd).sub (hh.mul_const _)

private lemma d_null {g : Mat 4 4} (hg : Lorentz g)
    {f : ℝ → V 4} {a} (hf : HasDerivAt f a 0) (hn : ∀ x, bil g (f x) (f x) = 0) :
    bil g a (f 0) = 0 := by
  have hd : HasDerivAt (fun x => bil g (f x) (f x))
      (bil g a (f 0) + bil g (f 0) a) 0 :=
    d_dot hf (g.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ hf)
  simp only [hn, hg.bil_comm (f 0)] at hd
  linarith [hd.unique (hasDerivAt_const _ _)]

private lemma dual {z : V 4} (hz : x z < 2) {g : Mat 4 4} (hg : Lorentz g)
    (b : V 3 → ℝ) {p k : V 3}
    (db : ∀ y, HasDerivAt (fun t : ℝ => b (p + t • y)) (k ⬝ᵥ y) 0)
    {r c : ℝ} (hr : r ≠ 0)
    (hn : ∀ q, bil g⁻¹ (con z r q (b q)) (con z r q (b q)) = 0)
    (ht : (c • (g⁻¹ *ᵥ con z r p (b p))) 0 = 1)
    {v : V 4} (hv : v 0 = 1) (hk : fderiv ℝ ang z v = -k)
    (he : con z r p (b p) ⬝ᵥ v = 0) (w : V 4) :
    bil g v w = c * (con z r p (b p) ⬝ᵥ w) := by
  let u := c • (g⁻¹ *ᵥ con z r p (b p))
  change u 0 = 1 at ht
  have hu : con z r p (b p) ⬝ᵥ u = 0 := by
    unfold u
    rw [dotProduct_smul]
    exact smul_eq_zero.mpr (.inr (hn p))
  have hku : fderiv ℝ ang z u = -k := by
    have ha (y) : con z 0 y (k ⬝ᵥ y) ⬝ᵥ u = 0 := by
      have hd := d_null hg.inv (d_con z r p y (db y)) (fun _ => hn _)
      simp only [zero_smul, add_zero] at hd
      unfold u
      rw [dotProduct_smul]
      exact smul_eq_zero.mpr (.inr hd)
    funext i
    specialize ha (Pi.single i 1)
    simp [con_dot, ht] at ha
    rw [Pi.neg_apply]
    linarith
  have eq : v = u := by
    refine polar_ext hz (hv.trans ht.symm) ?_ (hk.trans hku.symm)
    apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hr))
    rw [con_dot, hv, hk] at he
    rw [con_dot, ht, hku] at hu
    linarith
  rw [eq]
  unfold u
  rw [bil_smul_left, hg.bil_raise_left]

private lemma cov_null {r l : ℝ} (hr : r ≠ 0) (hl : l ≠ 0) (s : State) (u p) :
    let c := cov 1 r u p (speed 1 l s r u p);
    -2 * (c 3 * pair c (s.Y r⁻¹ l)).re +
      2 * Complex.normSq (pair c (s.Z r⁻¹)) = 0 := by
  have c3 h : cov 1 r u p h 3 = ((-r^2 : ℝ) : ℂ) := by simp [cov]
  have diff h V : pair (cov 1 r u p h) V = pair (cov 1 r u p 0) V - h * V 0 := by
    simp [pair, cov]
    ring
  dsimp only
  rw [c3, Complex.re_ofReal_mul, diff _ (s.Y _ _), diff _ (s.Z _), State.Y_0,
    State.Z_0, mul_zero, sub_zero, Complex.sub_re, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re, speed]
  field_simp
  ring

variable [PhysicalAPI]

private lemma represent {a : Pt} (hu : a.u ≠ 0) (hw : a.w < 2)
    (r p h) (v : V 4) :
    pair (cov 1 r a.u p h) (vrow a v) = (con (event a) r p h ⬝ᵥ v : ℝ) := by
  have he : x (event a) < 2 := (x_event hu hw).trans_lt hw
  have hm := dyad_metric hu p (fderiv ℝ ang (event a) v)
  have hx : n a.u ⬝ᵥ fderiv ℝ ang (event a) v = 0 := by
    rw [← ang_event hu hw]
    exact ang_dot_fderiv he v
  rw [hx, Complex.ofReal_zero, mul_zero, sub_zero] at hm
  rw [vrow_polar hu hw, con_dot]
  simp only [pair, cov, quad_0, quad_1, quad_2, quad_3]
  rw [Complex.ofReal_sub, Complex.ofReal_sub, ← hm]
  push_cast
  ring

private lemma depth {a : Pt} (hu : a.u ≠ 0) (hw : a.w < 2) (r p h) :
    con (event a) r p h ⬝ᵥ depthVec (event a) = -r^2 := by
  apply Complex.ofReal_injective
  rw [← represent hu hw, vrow_depthVec hu hw]
  simp [pair, X, cov]

/-- A vector with time component 1, correct angular velocity and annihilated
by the conormal is proportional to the conormal's metric dual. -/
private lemma engine_dual {L : Pt → ℝ} {s : Pt → State} (hL : IsInv L) (hs : IsEquiv s)
    {t : ℝ} {q : Phase} (hn : rad q.1 = 1) (hr : q.2.1 ≠ 0) (hw : q.2.1⁻¹ < 2)
    {z : V 4} (hz : polar t q.2.1⁻¹ q.1 = z)
    (hg : ∀ u : Q, u ≠ 0 →
      let a := ((t,q.2.1⁻¹),u)
      (s a).Good q.2.1⁻¹ (L a))
    (hd : DifferentiableAt ℝ (engine 1 L s).val (t,q))
    {v : V 4} (hv : v 0 = 1) (hk : fderiv ℝ ang z v = -(engine 1 L s).dp (t,q))
    (he : con z q.2.1 q.2.2 (engine 1 L s (t,q)) ⬝ᵥ v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, bil (cg L s z) v w =
      c * (con z q.2.1 q.2.2 (engine 1 L s (t,q)) ⬝ᵥ w) := by
  let a : Pt := ((t,q.2.1⁻¹),spinor q.1)
  have hu : a.u ≠ 0 := spinor_ne_zero (nz hn)
  have hn' : n a.u = q.1 := (n_spinor (nz hn)).trans (dir_eq hn)
  have hz' : z = event a := by rw [← hz, event, hn']
  -- replace z
  rw [hz'] at he hk ⊢
  rw [cg_event hu hw (hL _ hu) (hs _ hu)]
  have hl : 0 < L a := (hg _ hu).1
  have hlrz := lorentz_gmat hu hw (hg _ hu)
  let g := gmat (L a) (s a) a
  let b p := engine 1 L s (t,q.1,q.2.1,p)
  refine ⟨L a / q.2.1 ^ 2, div_pos hl (sq_pos_of_ne_zero hr),
    dual ((x_event hu hw).trans_lt hw) hlrz b (Ham.d_p hd) hr ?_ ?_ hv hk he⟩
  · intro p
    rw [bil_invgmat hu hw (hg _ hu) (represent hu hw _ _ _)]
    have hb : b p = speed 1 (L a) (s a) q.2.1 a.u p :=
      engine_eq 1 hu (hn'.trans (hat_eq hn).symm) (hL _ hu) (hs _ hu) p
    rw [hb]
    exact cov_null hr hl.ne' _ _ _
  · let α := con (event a) q.2.1 q.2.2 (b q.2.2)
    have hd : α ⬝ᵥ depthVec (event a) = -q.2.1^2 := depth hu hw ..
    rw [← hlrz.bil_raise_left, hlrz.bil_comm, bil_gmat_depthVec _ _ hu hw,
      neg_inj] at hd
    change (L a / q.2.1 ^ 2) * (g⁻¹ *ᵥ α) 0 = 1
    rw [div_mul_eq_mul_div, hd, div_self (pow_ne_zero 2 hr)]

end

/-!
## Proof of Geometry API
-/

section

open Kerr AP

private lemma normal [PhysicalAPI]
    {L : Pt → ℝ} {s : Pt → State} (hL : IsInv L) (hs : IsEquiv s)
    {a t : ℝ} {f : Front} (hf : f.Isotropic) {y} (hy : rad y = 1)
    (h : (engine 1 L s).Cross a f t) :
    let H := engine 1 L s
    let F := H.advance a f
    let q := F t y
    q.2.1 ≠ 0 → q.2.1⁻¹ < 2 →
    (∀ u : Q, u ≠ 0 →
      let b := ((t,q.2.1⁻¹),u)
      (s b).Good q.2.1⁻¹ (L b)) →
    Normal F (cg L s) t y := by
  intro H F q hr hw hg
  unfold Normal
  intro z v
  have hn : rad q.1 = 1 := h.final.sphere y
  have hz : x z < 2 := (x_polar _ hw hn).trans_lt hw
  have hzn : ang z = q.1 := ang_polar _ hw hn
  have hm : (F (z 0)).height (ang z) = q.2.1 := by
    rw [hzn]
    exact h.final.height_eq hy
  have ht := h.smooth.tends (l := pure ())
  have hcoord : ContDiffAt ℝ 2 (fun w => (w 0, ang w)) z :=
    (by fun_prop : ContDiffAt ℝ 2 (fun w => w 0) z).prodMk (contDiffAt_ang hz)
  have dm : ContDiffAt ℝ 2 (fun w => (F (w 0)).height (ang w)) z :=
    (chainC hcoord (ht.height le_rfl h.final (rad_ang hz)).contDiffAt rfl : _)
  have dl : DifferentiableAt ℝ (lag F) z :=
    ((dm.inv (hm.symm ▸ hr)).sub (contDiffAt_x hz)).differentiableAt (by decide)
  have dt : DifferentiableAt ℝ (tag F) z :=
    (chainC hcoord (ht.label le_rfl h.final (rad_ang hz)).contDiffAt rfl).differentiableAt
      (by decide)
  -- Identify the differential of `lag` via the contact calculation.
  have eq (w) : con z q.2.1 q.2.2 (H (t,q)) ⬝ᵥ w = q.2.1^2 * fderiv ℝ (lag F) z w := by
    let γ (u : ℝ) := z + u • w
    have d : HasDerivAt γ w 0 := d_line z w
    have e : γ 0 = z := by simp [γ]
    have de := dl.hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
    have da := (differentiableAt_ang hz).hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
    have dx := (differentiableAt_x hz).hasFDerivAt.comp_hasDerivAt_of_eq _ d e.symm
    have du := hasDerivAt_pi.mp d 0
    have ha : ∀ᶠ u in 𝓝 0, rad (ang (γ u)) = 1 :=
      ((continuous_x.continuousAt.comp d.continuousAt).tendsto.eventually
        (gt_mem_nhds (show x (γ 0) < 2 from e.symm ▸ hz))).mono fun _ h => rad_ang h
    have dh : HasDerivAt (fun u => (F (γ u 0)).height (ang (γ u)))
        (q.2.2 ⬝ᵥ fderiv ℝ ang z w + w 0 * H (t,q)) 0 :=
      h.height hf hy du da (by rw [e]; rfl)
        ((congrArg ang e).trans hzn) ha
    have hm' : (F (γ 0 0)).height (ang (γ 0)) = q.2.1 := by rw [e,hm]
    have de' := de.unique ((dh.inv (hm'.symm ▸ hr)).sub dx)
    rw [con_dot, de', hm']
    field_simp
    ring
  -- The path stays on `{lag = 0}` with fixed label and correct angle.
  have d := h.hasDerivAt y
  have dn : HasDerivAt (fun u => (F u y).1) (-H.dp (t,q)) t := d_fst d
  have dw := (d_fst (d_snd d)).inv hr
  have dv : HasDerivAt (path F y) v t :=
    (hasDerivAt_polar (hasDerivAt_id' t) dw dn hw hn).differentiableAt.hasDerivAt
  have hv : v 0 = 1 := (hasDerivAt_pi.mp dv 0).unique (hasDerivAt_id' t)
  have near : ∀ᶠ u in 𝓝 t,
      ang (path F y u) = (F u y).1 ∧ lag F (path F y u) = 0 ∧ tag F (path F y u) = y := by
    filter_upwards [dw.continuousAt.tendsto.eventually (gt_mem_nhds hw), h.eventually]
      with u hw hu
    have hu' : (F u).Regular := hu.final
    have ha : ang (path F y u) = (F u y).1 := ang_polar _ hw (hu'.sphere y)
    have hx : x (path F y u) = (F u y).2.1⁻¹ := x_polar _ hw (hu'.sphere y)
    rw [lag, tag, Front.depth, ha, hx, show path F y u 0 = u from rfl,
      hu'.height_eq hy, hu'.label_eq hy, sub_self]
    exact ⟨rfl,rfl,rfl⟩
  have hk : fderiv ℝ ang z v = -H.dp (t,q) :=
    ((differentiableAt_ang hz).hasFDerivAt.comp_hasDerivAt_of_eq _ dv rfl).unique
      (dn.congr_of_eventuallyEq (near.mono fun _ h => h.1))
  have hl : fderiv ℝ (lag F) z v = 0 :=
    (dl.hasFDerivAt.comp_hasDerivAt_of_eq _ dv rfl).unique
      ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (near.mono fun _ h => h.2.1))
  have ht : fderiv ℝ (tag F) z v = 0 :=
    (dt.hasFDerivAt.comp_hasDerivAt_of_eq _ dv rfl).unique
      ((hasDerivAt_const t y).congr_of_eventuallyEq (near.mono fun _ h => h.2.2))
  -- These velocity conditions identify the conormal dual.
  obtain ⟨c,hc,hb⟩ := engine_dual hL hs hn hr hw (z := z) (t := t) rfl hg
    ((h.cd y).differentiableAt (by decide)) hv hk ((eq v).trans (by rw [hl,mul_zero]))
  refine ⟨hv, hl, ht, c * q.2.1^2, mul_pos hc (sq_pos_of_ne_zero hr), fun w => ?_⟩
  rw [hb, mul_assoc, ← eq]

theorem geometries [PhysicalAPI] : GeometryAPI where
  geometry := by
    intro k hk Z hZ T i C hr w hw δ a hs p hp
    let s q := T.slice a (.seed w) (C q)
    change Geometry _ _ _ _ _ s _ _
    obtain ⟨sc,hsm⟩ := tank_smooth hk hZ hr hw hs
    have hsm' {v} (hv : v ∈ Icc T.a Z) :
        Front.Smooth 8 (fun z => (s z.1).track z.2) (p,v) := hsm p hp v hv
    unfold Tank.Rides at hs
    obtain ⟨h,hg⟩ := hs.self_of_nhdsSet p hp
    have ha {v} (hv : v ∈ Icc T.a Z) (y) : (v,(s p).track v y) ∈ Ham.Afloat T.W :=
      h.clear v (Icc_subset_uIcc hv) y
    have hb {v} (hv : v ∈ Icc T.a Z) (y) :
        ((s p).track v y).2.1⁻¹ ∈ Ioo 0.4 0.6 := by
      obtain ⟨hl,hu⟩ := (ha hv y).1
      rw [← one_div]
      exact ⟨(show (0.4:ℝ) < 1 / 2.2 by norm_num).trans
          (one_div_lt_one_div_of_lt (Ham.afloat_pos (ha hv y)) hu),
        (one_div_lt_one_div_of_lt (by norm_num) hl).trans (by norm_num)⟩
    have reg {v} (hv : v ∈ Icc T.a Z) : ((s p).track v).Regular :=
      h.regular v (Icc_subset_uIcc hv)
    refine ⟨hg, reg, fun hv n => ⟨hb hv _, (ha hv _).2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn
      have eq : (s p).track T.a = Front.seed w := Ham.advance_self ..
      rw [eq]
      have hl := h.toCross.initial.label_eq hn
      simp only [Front.seed, Front.graph, Front.of_run, hat_eq hn] at hl
      have hl' : (Front.seed w).label n = n := hl
      rw [Front.depth, Front.height, hl']
      exact ⟨by simp [Front.seed, Front.graph, hat_eq hn], rfl⟩
    · intro v y hv hy
      have hc := (hr.at hp).slab
      refine normal (Scri.isInv_lapse T.L) hc.equiv (Front.isotropic_graph _) hy
        (h.toCross.sub (Icc_subset_uIcc hv)) (Ham.afloat_pos (ha hv y)).ne'
        ((hb hv y).2.trans (by norm_num)) ?_
      intro u hu b
      exact (hc.full b ⟨hv, ⟨(inv_pos.mpr (Ham.afloat_pos (ha hv y))).le,
        (ha hv y).2.le⟩, hu⟩).good
    · intro v y hv hy
      have hh := chainC (x := (p,y,v))
        ((contDiffAt_fst.prodMk contDiffAt_snd.snd).prodMk contDiffAt_snd.fst)
        (hsm' hv y hy) rfl
      exact contDiffAt_polar contDiffAt_snd.snd
        (hh.snd.fst.inv (Ham.afloat_pos (ha hv y)).ne') hh.fst
    · intro v n hv hn
      have hh := chainC (x := (p,v,n))
        ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
        (((hsm' hv).tends (l := pure ())).height (by decide) (reg hv) hn).contDiffAt rfl
      exact hh.inv (Ham.afloat_pos (ha hv _)).ne'
    · intro v n hv hn
      exact chainC (x := (p,v,n))
        ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
        (((hsm' hv).tends (l := pure ())).label (by decide) (reg hv) hn).contDiffAt rfl
    · exact fun hn => ((sc.tends p hp).edge (by decide) hg (nz hn)).contDiffAt
    · exact fun hn => ((sc.tends p hp).address (by decide) hg (nz hn)).contDiffAt

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge
