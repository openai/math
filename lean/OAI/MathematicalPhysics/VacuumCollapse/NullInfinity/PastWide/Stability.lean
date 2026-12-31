module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Patch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Reference
public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide.Coat
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.BuildPatch
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Strip
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideEmbed
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.GateJets
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Exterior

/-!
# Wide stability of past completeness

Uses the internal past leg interface, and `Past.Complete`: past completeness in any maximal
development. No smoothness assumption on the *center* data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide

open scoped Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

/-!
## Sky: The perturbed exterior in DN gauge

Keep working on annuli. Select a consistent inverse of the chart and
recover the solution in the far coordinates. The conformal metric has
weighted stability here away from scri.
-/

section
open SmoothBranching.Middle SmoothBranching.Past SmoothBranching.Past.Exterior

open SmoothBranching.Middle.Gate

/-! ### Choosing the inverse across scales

Given target `x`, take the preimage closest to `turn x` with spatial cost
measured relative to radius. In a converging sequence in scaled coordinates,
this prescription does give the local inverse.
-/

variable {R b ε : ℝ} {p x : V 4} {F : ℕ → Map} {g : ℕ → Met}

def rel (x p : V 4) := tx (p 0 - turn x 0) ((rad (sp x))⁻¹ • (sp p - sp x))

def recover (x z : V 4) := tx (z 0 + turn x 0) (rad (sp x) • sp z + sp x)

lemma recover_rel (hx : sp x ≠ 0) (p : V 4) : recover x (rel x p) = p := by
  simp [recover, rel, smul_inv_smul₀ (rad_pos_iff.mpr hx).ne']

lemma rel_dil (hR : 0 < R) (x p : V 4) :
    rel (Static.dil R x) (Static.dil R p) = rel x p := by
  simp only [rel, turn_zero, Static.dil_zero, Static.sp_dil, rad_smul]
  rw [abs_of_pos hR, mul_inv_rev, ← smul_sub, mul_smul, inv_smul_smul₀ hR.ne']

attribute [local fun_prop] continuous_rad continuous_sp

lemma cont_recover : Continuous (Function.uncurry recover) := by
  change Continuous (fun y : V 4 × V 4 => tx (y.2 0 + (1 - y.1 0))
    (rad (sp y.1) • sp y.2 + sp y.1))
  apply Continuous.tx <;> fun_prop

lemma small_rel (hp : sp p ≠ 0) {U : Set (V 4)} (hu : U ∈ 𝓝 p) :
    ∃ r > 0, ∀ᶠ x in 𝓝 (turn p), ∀ q, ‖rel x q‖ < r → q ∈ U := by
  have e : Function.uncurry recover (turn p, 0) = p := by
    simp [recover, Function.uncurry]
  have t := cont_recover.tendsto (turn p, 0)
  rw [e, nhds_prod_eq] at t
  obtain ⟨A, ha, B, hb, h⟩ := mem_prod_iff.mp (t hu)
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hb
  refine ⟨r, hr, ?_⟩
  filter_upwards [ha, continuous_sp.continuousAt.eventually
    (eventually_ne_nhds (by simpa using hp : sp (turn p) ≠ 0))] with x hx hn q hq
  have hmem : recover x (rel x q) ∈ U := h (a := (x, rel x q))
    ⟨hx, sub (Metric.mem_ball.mpr (by simpa using hq))⟩
  rwa [recover_rel hn] at hmem

lemma rel_tends {ι : Type} {l : Filter ι} {a u : ι → V 4} (hp : sp p ≠ 0)
    (ha : Tendsto a l (𝓝 (turn p))) (hu : Tendsto u l (𝓝 p)) :
    Tendsto (fun i => rel (a i) (u i)) l (𝓝 0) := by
  have c : ContinuousAt (Function.uncurry rel) (turn p, p) := by
    have hn : rad (sp (turn p)) ≠ 0 := (rad_pos_iff.mpr (by simpa using hp)).ne'
    unfold Function.uncurry rel
    simp only [turn_zero]
    apply ContinuousAt.tx <;> fun_prop (disch := exact hn)
  have e : Function.uncurry rel (turn p, p) = 0 := by
    simp [Function.uncurry, rel]
  exact e ▸ c.tendsto.comp (ha.prodMk_nhds hu)

def nearest (f : Map) (x p : V 4) : Prop :=
  f p = x ∧ ∀ q, f q = x → ‖rel x q‖ ≤ ‖rel x p‖ → q = p

def H (F : ℕ → Map) (n : ℕ) (x : V 4) := Classical.epsilon (nearest (F n) x)

lemma H_eq {n : ℕ} (hp : nearest (F n) x p) : H F n x = p := by
  have hq : nearest (F n) x (H F n x) := Classical.epsilon_spec (by exact ⟨_, hp⟩)
  rcases le_total ‖rel x p‖ ‖rel x (H F n x)‖ with le | le
  · exact (hq.2 _ hp.1 le).symm
  · exact hp.2 _ hq.1 le

lemma nearest.unscale {f : Map} (hp : nearest (adapt R f) x p) (hR : 0 < R) :
    nearest f (Static.dil R x) (Static.dil R p) := by
  refine ⟨by rw [← adapted hR f, hp.1], fun q => ?_⟩
  rw [← dil_inv hR q, rel_dil hR, rel_dil hR]
  intro e le
  exact congrArg _ (hp.2 _ ((congrArg (Static.dil R⁻¹) e).trans (inv_dil hR _)) le)

namespace Coat

variable (C : Coat b ε g F) (hp : p ∈ coneSlab b ε)
include C hp

lemma left :
    ∀ᶠ j in both ×ˢ 𝓝 p,
      H F j.1.1 (F j.1.1 (Static.dil j.1.2 j.2)) = Static.dil j.1.2 j.2 := by
  have t := (C.pair hp).right
  obtain ⟨U, hu, ev⟩ := t.eventually_injOn (by decide) (invertible (det_turn p))
  obtain ⟨r, hr, small⟩ := small_rel hp.2 hu
  have n := (rel_tends hp.2 t.tendsto tendsto_snd).norm
  rw [norm_zero] at n
  filter_upwards [tendsto_snd.eventually hu, tendsto_fst.eventually ev,
    t.tendsto.eventually small, n.eventually (gt_mem_nhds hr),
    tendsto_fst.eventually both_pos] with j hj inj recovers lt hR
  have hm : nearest (onAnnulus F j.1) (onAnnulus F j.1 j.2) j.2 :=
    ⟨rfl, fun q eq le => inj (recovers q (le.trans_lt lt)) hj eq⟩
  rw [← adapted hR (F _)]
  exact H_eq (hm.unscale hR)

lemma onto : map (fun j => (j.1, onAnnulus F j.1 j.2))
    (both ×ˢ 𝓝 p) = both ×ˢ 𝓝 (turn p) :=
  (C.pair hp).right.map_eq (by decide) (invertible (det_turn p))

lemma inverse_pair : Pair 380 both amp (fun _ => turn) (onAnnulus (H F)) turn (turn p) := by
  have l : ∀ᶠ j in both ×ˢ 𝓝 p, onAnnulus (H F) j.1 (onAnnulus F j.1 j.2) = j.2 := by
    filter_upwards [C.left hp, tendsto_fst.eventually both_pos] with j hj hR
    simp only [onAnnulus, adapt, Function.comp_apply, dil_inv hR, hj, inv_dil hR]
  have r : ∀ᶠ j in both ×ˢ 𝓝 (turn p), onAnnulus F j.1 (onAnnulus (H F) j.1 j.2) = j.2 := by
    rw [← C.onto hp, eventually_map]
    exact l.mono fun _ hj => congrArg _ hj
  have pair := C.pair hp
  have t := pair.right.inverse (by decide) (invertible (det_turn p)) l
    (.of_forall turn_turn)
  refine ⟨cd_turn.contDiffAt.tendsCAt, t, ?_⟩
  have pair2 := pair.post cd_turn.contDiffAt (by decide)
  rw [← turn_turn p] at pair2
  apply Tracks.symm
  exact (pair2.pre t).track.congr (.of_forall fun _ => turn_turn _)
    (r.mono fun _ hj => congrArg turn hj)

end Coat

lemma unscale_cd {f : Map} {k : ℕ∞ω} (hR : 0 < R) (hc : ContDiffAt ℝ k (adapt R f) p) :
    ContDiffAt ℝ k f (Static.dil R p) := by
  have e : Static.dil R ∘ adapt R f ∘ Static.dil R⁻¹ = f :=
    funext fun x => (adapted hR _ _).trans (congrArg f (dil_inv hR _))
  rw [← inv_dil hR p] at hc
  rw [← e]
  exact (dil_cd _).contDiffAt.comp _ (hc.comp _ (dil_cd _).contDiffAt)

lemma unscale_germ {f : Map} {k : ℕ∞ω} (hR : 0 < R) (hf : Germ k (adapt R f) p) :
    Germ k f (Static.dil R p) := by
  have cd := unscale_cd hR hf.cd
  have hj := adapt_jac hR (cd.differentiableAt ((zero_lt_one.trans_le hf.one).ne'))
  have hn : (D R).det * (jacmat (adapt R f) p).det ≠ 0 := mul_ne_zero (D_det hR) hf.det
  rw [← Matrix.det_mul, hj, Matrix.det_mul] at hn
  exact ⟨cd, left_ne_zero_of_mul hn, hf.one⟩

lemma Coat.germ (C : Coat b ε g F) (hp : p ∈ coneSlab b ε) :
    ∀ᶠ j in both ×ˢ 𝓝 p, Germ 360 (F j.1.1) (Static.dil j.1.2 j.2) := by
  have pair := C.pair hp
  have t := (pair.jm (k := 379) (by decide)).right.tendsto.matrix_det
  filter_upwards [t.eventually (eventually_ne_nhds (det_turn p)),
    pair.right.eventually_contDiffAt (k := 360) (by decide) (by decide),
    tendsto_fst.eventually both_pos] with _ det cd r
  exact unscale_germ r ⟨cd, det, by decide⟩

/-! ### Vacuum and data in DN gauge (at unscaled points) -/

def DataAt (d : Data) (h : Met) (z : V 3) : Prop :=
  Sliced (Far.phys h (tx 1 z)) ∧ (Coord.sliceData (Far.phys h) 1).flipK z = d z

structure Transfer (d : Data) (a : Met) (f u : Map) (p : V 4) : Prop where
  vac : VacAt 400 a p
  data : p 0 = 0 → Coord.sliceData a 0 (sp p) = d (sp p)
  sol : Sol a f p
  germ : Germ 360 f p
  left : u (f p) = p

namespace Transfer

variable {d : Data} {a : Met} {f u : Map} (h : ∀ᶠ q in 𝓝 p, Transfer d a f u q)
include h

lemma left_germ : u ∘ f =ᶠ[𝓝 p] id := h.mono fun _ hx => hx.left

lemma met : a =ᶠ[𝓝 p] Coord.pullback f (Far.phys (push a u)) := by
  have t := h.self_of_nhds
  have g : Germ 2 f p := ⟨t.sol.chart.cd, t.germ.det, by decide⟩
  exact (g.push_pull (left_germ h) t.sol.chart.pos).mp .rfl

lemma dn : Far.DN (push a u (f p)) (f p) := by
  have t := h.self_of_nhds
  have c := t.sol.chart
  have hs := t.vac.sliced
  have det := t.germ.det
  have hd : Far.DN (Far.phys (push a u) (f p)) (f p) :=
    (c.dn (met h).eq_of_nhds det hs).mpr ⟨t.sol.null, t.sol.cross_pos hs det⟩
  rw [phys_push c.y_pos] at hd
  exact smul_dn hd (pow_pos c.y_pos _)

variable [CurvatureAPI]

lemma ricci : Coord.ricci (Far.phys (push a u)) (f p) = 0 := by
  have t := h.self_of_nhds
  have r := t.germ.symm (left_germ h)
  obtain ⟨reg, v⟩ := vac_reg (by decide) (h.mono fun _ hx => hx.vac)
  have m : Coord.IsMetricAt 2 a (u (f p)) := by
    rw [t.left]
    exact reg.metric.of_le (by decide)
  rw [Coord.ricci_congr ((pos_ev t.sol.chart.pos).mono fun _ => phys_push),
    m.ricci_pullback (r.cd.of_le (by decide)) r.det, Coord.pullback, t.left, v, zero_pull]

lemma strip : Far.StripVac 350 (push a u) (f p) := by
  have t := h.self_of_nhds
  have r := t.germ.symm (left_germ h)
  constructor
  · refine ((Far.contDiffAt_y t.sol.chart.ne).pow 2).smul (Coord.contDiffAt_pullback ?_
      (r.cd.of_le (by decide)))
    rw [t.left]
    exact t.vac.cd.of_le (by decide)
  · rw [← t.germ.map, eventually_map]
    exact h.eventually_nhds.mono fun _ => dn
  · rw [← t.germ.map, eventually_map]
    exact h.eventually_nhds.mono fun _ hx => ricci hx

lemma bottom [SecondAPI] (hp : p 0 = 0) : DataAt d (push a u) (sp p) := by
  obtain ⟨x, rfl⟩ : ∃ x, tx 0 x = p := ⟨sp p, by rw [← hp, tx_sp]⟩
  rw [sp_tx]
  have t := h.self_of_nhds
  have tr : Trace 0 1 id f x := by
    filter_upwards [(continuousAt_const.tx continuousAt_id).eventually h] with z hz
    simpa [turn] using hz.sol.tr rfl
  have sign := ((orientation t.sol.chart tr differentiableAt_id t.vac.sliced
    t.sol.null).mp t.sol.sign).1
  have hv := strip h
  rw [show f (tx 0 x) = tx 1 x from tr.self_of_nhds] at hv
  obtain ⟨m, hs⟩ := physical hv.cd hv.dn one_pos
  have e := t.data hp
  rw [sp_tx, Coord.sliceData_congr (met h),
    Coord.sliceData_pullback_neg (ψ := id) (m.of_le (by decide)) hs t.sol.chart.cd tr
      t.germ.det sign, Data.pullback_id] at e
  exact ⟨hs, e⟩

end Transfer

/-! ### Metric tracking in DN gauge -/

lemma push_ref (m : ℝ) (hx : 0 < x 0) : push (gm m) turn x = Wedge.h m x := by
  have d := cd_turn.differentiable (show (1 : ℕ∞ω) ≠ 0 by decide)
  rw [push, gm, ← Coord.pullback_comp (d _) (d _),
    show turn ∘ turn = id from funext turn_turn, Coord.pullback_id, Far.phys, inv_pow,
    smul_inv_smul₀ (pow_pos (Far.y_pos.mpr hx) 2).ne']

lemma push_scaled {f : Map} (hR : 0 < R) (hx : sp x ≠ 0)
    (hf : ContDiffAt ℝ 1 (adapt R f) x) (a : Met) :
    push (scale R a) (adapt R f) x = cloth R (push a f) x := by
  have df := (unscale_cd hR hf).differentiableAt one_ne_zero
  rw [push, ← pull_adapt hR df, scale_apply, smul_smul, cloth_apply, push, smul_pull,
    y_dil hR hx, div_pow, div_eq_mul_inv]

def hsky (g : ℕ → Met) (F : ℕ → Map) (n : ℕ) := push (g n) (H F n)

structure Sky (b ε m : ℝ) (e : ℕ → Data) (h : ℕ → Met) : Prop where
  pair {x : V 4} : turn x ∈ coneSlab b ε →
    Pair 350 both amp (cloths (fun _ => Wedge.h m)) (cloths h) (Wedge.h 0) x
  ev {x : V 4} : turn x ∈ coneSlab b ε → ∀ᶠ j in both ×ˢ 𝓝 x,
    Far.StripVac 350 (h j.1.1) (Static.dil j.1.2 j.2) ∧ (j.2 0 = 1 →
      DataAt (marked m (e j.1.1)) (h j.1.1) (sp (Static.dil j.1.2 j.2)))

variable {δ m : ℝ} {e : ℕ → Data} (P : Physical b ε δ m e g) (C : Coat b ε g F)

include P C

lemma sky_pair [Wedge.Chart] (hx : turn x ∈ coneSlab b ε) :
    Pair 350 both amp (cloths (fun _ => Wedge.h m)) (cloths (hsky g F)) (Wedge.h 0) x := by
  have hz : sp x ≠ 0 := by simpa using hx.2
  have pi := C.inverse_pair hx
  rw [turn_turn] at pi
  have tx := (cd_turn (r := ∞)).continuous.tendsto x
  refine ((pi.of_le (by decide)).push ((P.pair hx).of_le (by decide)) hz
    (by decide)).congr ?_ ?_ ?_
  · filter_upwards [(tendsto_fst.prodMk (tx.comp tendsto_snd)).eventually
      (P.band.ev P.mass hx), tendsto_fst.eventually both_pos] with j hj r
    change Zone (m / _) (turn j.2) at hj
    have w := hj.wedge
    have hp := hj.pos
    rw [turn_turn] at w hp
    have h := w.metricFacts.pull_dil r
    rw [mul_div_cancel₀ _ r.ne'] at h
    exact (push_ref _ hp).trans h.symm
  · filter_upwards [pi.right.eventually_contDiffAt (k := 1) (by decide) (by decide),
      tendsto_fst.eventually both_pos,
      tendsto_snd.eventually (continuous_sp.continuousAt.eventually (eventually_ne_nhds hz))]
      with _ cd r hn
    exact push_scaled r hn cd _
  · filter_upwards [tx.eventually (P.band.flat hx).ev] with _ hj
    exact push_ref _ (by simpa only [turn_turn] using hj.pos)

/-! ### Conclude -/

lemma transfer (hp : p ∈ coneSlab b ε) :
    ∀ᶠ j in both ×ˢ 𝓝 p, ∀ᶠ q in 𝓝 (Static.dil j.1.2 j.2),
      Transfer (marked m (e j.1.1)) (g j.1.1) (F j.1.1) (H F j.1.1) q := by
  have ev : ∀ᶠ j in both ×ˢ 𝓝 p, Transfer (marked m (e j.1.1)) (g j.1.1)
      (F j.1.1) (H F j.1.1) (Static.dil j.1.2 j.2) := by
    filter_upwards [P.ev hp, C.ev hp, C.germ hp, C.left hp] with _ hit sol germ left
    exact ⟨hit.vac, hit.trace, sol, germ, left⟩
  filter_upwards [ev.eventually_snd, tendsto_fst.eventually both_pos] with _ hj r
  filter_upwards [dil_nhds r hj]
  rintro _ ⟨_, h, rfl⟩; exact h

theorem Physical.sky [Wedge.Chart] [CurvatureAPI] [SecondAPI] : ∃ h, Sky b ε m e h := by
  refine ⟨_, fun hx => sky_pair P C hx, fun {x} hx => ?_⟩
  rw [eventually_and]
  constructor
  · have t := C.onto hx
    rw [turn_turn] at t
    rw [← t, eventually_map]
    filter_upwards [transfer P C hx, tendsto_fst.eventually both_pos] with j hj r
    dsimp only [onAnnulus]
    rw [adapted r]
    exact Transfer.strip hj
  · have t := (cd_turn (r := ∞)).continuous.tendsto x
    filter_upwards [(tendsto_fst.prodMk (t.comp tendsto_snd)).eventually (transfer P C hx)]
      with j hj hp
    have hz : Static.dil j.1.2 (turn j.2) 0 = 0 := sub_eq_zero.mpr hp.symm
    simpa only [Static.sp_dil, Function.comp_apply, sp_turn, hsky] using Transfer.bottom hj hz

end

/-!
## Prefix: The DN prefix

For a fixed `G > 0`, we now have a DN solution with full gate estimates
at every gate from the bottom to `G`. Pass from annular convergence to
estimates on the full tail. As in `Middle/GateJets`.
-/

section
open SmoothBranching.Middle SmoothBranching.Past SmoothBranching.Past.Exterior

open SmoothBranching.Far

variable {G ε m : ℝ} {x z : V 4} {e : ℕ → Data} {h : ℕ → Met}

lemma slab (he : 0 < ε) (ht : x 0 ∈ Icc G 1) (hx : sp x ≠ 0) :
    turn x ∈ coneSlab (1 - G) ε :=
  ⟨⟨by rw [turn_zero]; linarith only [ht.2, he],
      by rw [turn_zero]; linarith only [ht.1, he]⟩, by simpa⟩

def Jet (m : ℝ) (h : ℕ → Met) (n : ℕ) (b : Bool) (z : V 4) : Prop :=
  n * (jnorm 280 (localMetric b (h n) - localMetric b (Wedge.h m)) z : ℝ) ≤ wt false (z 1)

variable (S : Sky (1 - G) ε m e h) (he : 0 < ε)

include S he in
lemma angle (b : Bool) (hz : z 0 ∈ Icc G 1) :
    ∀ᶠ j in both ×ˢ 𝓝 z, Jet m h j.1.1 b (shift j.1.2 j.2) := by
  have hc : Continuous (fun z : V 4 => wt false (z 1)) := by
    unfold wt; fun_prop
  have hx : turn (stereo b z) ∈ _ := slab he (x := stereo b z) hz (sp_stereo_ne_zero b z)
  have pp := (Pair.refl ((contDiff_stereo b).contDiffAt (x := z)).tendsCAt).pullMetric
    (k := 280) ((S.pair hx).of_le (by decide)) (by decide)
  filter_upwards [tendsto_fst.eventually both_pos,
    pp.jet (n := 280) hc.continuousAt (wt_pos ..)] with j r hj
  change |(j.1.1 : ℝ) * massWeight false j.1.2| * jnorm 280
    (localMetric b (Gate.cloth j.1.2 (h j.1.1)) -
      localMetric b (Gate.cloth j.1.2 (Wedge.h m))) j.2 ≤ _ at hj
  have pos : 0 < massWeight false j.1.2 := Real.sqrt_pos.mpr r
  rw [abs_of_nonneg (by positivity), local_cloth r, local_cloth r, mul_right_comm] at hj
  rw [Jet, shift_wt r, le_div_iff₀ pos, shift, ← jnorm_comp_add_right]
  exact hj

def circle (G : ℝ) := {x : V 4 | x 0 ∈ Icc G 1 ∧ rad (sp x) = 1}

def angles (G : ℝ) := {z : V 4 | z 0 ∈ Icc G 1 ∧ z 1 = 0 ∧ ‖sp (sp z)‖ ≤ 8}

lemma angles_compact (G : ℝ) : IsCompact (angles G) := by
  apply compact_tx (S := {z | z 0 = 0 ∧ ‖sp z‖ ≤ 8}) isCompact_Icc
  have hc := (isCompact_closedBall (0 : V 2) 8).image
    (continuous_const (y := (0 : ℝ)) |>.tx continuous_id')
  convert hc using 1
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨sp z, by simpa using hn, by dsimp; rw [← hz, tx_sp]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨rfl, by rw [sp_tx]; simpa using hx⟩

def Point (m : ℝ) (e : ℕ → Data) (h : ℕ → Met) (n : ℕ) (x : V 4) :=
  StripVac 350 (h n) x ∧ (x 0 = 1 → DataAt (marked m (e n)) (h n) (sp x))

include S he in
lemma uniform_annulus : ∀ᶠ i in both,
    (∀ x ∈ circle G, Point m e h i.1 (Static.dil i.2 x)) ∧
    (∀ b, ∀ z ∈ angles G, Jet m h i.1 b (shift i.2 z)) := by
  have hc : IsCompact (circle G) := compact_tx isCompact_Icc (isCompact_rad_eq 1)
  rw [eventually_and]
  constructor
  · exact hc.eventually_all fun x hx =>
      S.ev (slab he hx.1 (rad_pos_iff.mp (hx.2.symm ▸ one_pos)))
  · exact eventually_all.mpr fun b =>
      (angles_compact G).eventually_all fun _ hz => angle S he b hz.1

include S he in
lemma uniform : ∃ L, ∀ᶠ n in atTop,
    (∀ x, sp x ≠ 0 → x 0 ∈ Icc G 1 → t x < L → Point m e h n x) ∧
    (∀ b z, z 0 ∈ Icc G 1 → z 1 < L → ‖sp (sp z)‖ < 8 → Jet m h n b z) := by
  obtain ⟨_, ev, _, hr, go⟩ := eventually_prod_iff.mp (uniform_annulus S he)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually hr)
  refine ⟨-L, ev.mono fun n hn => ⟨fun x hx hy ht => ?_, fun b z hy ht ha => ?_⟩⟩
  · have r := rad_pos_iff.mpr hx
    have r0 := hL (-t x) (by linarith only [ht])
    rw [exp_neg_t hx] at r0
    have c : Static.dil (rad (sp x))⁻¹ x ∈ circle G :=
      ⟨hy, by rw [Static.sp_dil, rad_smul, abs_of_pos (inv_pos.mpr r), inv_mul_cancel₀ r.ne']⟩
    simpa only [dil_inv r] using (go hn r0).1 _ c
  · have c : shift (Real.exp (z 1)) z ∈ angles G := by
      simp only [angles, mem_ofPred, shift_zero, shift_one, shift_ang, Real.log_exp, sub_self]
      exact ⟨hy, trivial, ha.le⟩
    have r := (go hn (hL (-(z 1)) (by linarith only [ht]))).2 b _ c
    simpa [shift, add_assoc, ← Pi.single_add] using r

variable {d : Data}

open SmoothBranching.PDE.Ein in
theorem Close.gates [Wedge.Chart] [CurvatureAPI] [SecondAPI] [Static.API]
    [PDE.Ein.Evolution] [CauchyAPI] [Reduction] [Eikonal.API]
    (c : Close m d e) (hG : G ∈ Ioc 0 1) :
    ∃ L, ∀ U ≤ L, ∀ δ > 0, ∀ᶠ n in atTop, ∃ h,
      (∀ Y ∈ Icc G 1, GateInput 280 false (Wedge.h m) h Y U δ) ∧
      (∀ x, x ≠ 0 → t (tx 1 x) < U → DataAt (marked m (e n)) h x) := by
  obtain ⟨ε, _, _, P⟩ := c.physical (b := 1 - G) ⟨sub_nonneg.mpr hG.2,
    by linarith only [hG.1]⟩
  obtain ⟨_, C⟩ := P.coat
  obtain ⟨h, S⟩ := P.sky C
  obtain ⟨L, ev⟩ := uniform S P.band.pos
  refine ⟨L, fun U hu δ hd => ?_⟩
  filter_upwards [ev, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop δ⁻¹)]
    with n hn hle
  refine ⟨h n, fun Y hY => ⟨?_, ?_⟩, ?_⟩
  · rintro x hx rfl ht
    have hv := (hn.1 x hx hY (ht.trans_le hu)).1
    exact ⟨hv.cd.of_le (by decide), hv.dn, hv.vacuum⟩
  · rintro b z rfl ht ha
    rw [← inv_mul_le_iff₀ hd]
    exact (mul_le_mul_of_nonneg_right hle (jnorm_nonneg ..)).trans
      (hn.2 b z hY (ht.trans_le hu) ha)
  · intro x hx ht
    simpa only [sp_tx] using
      (hn.1 (tx 1 x) (by simpa) ⟨hG.2, le_rfl⟩ (ht.trans_le hu)).2 rfl

end

/-!
## Extend: Complete a DN prefix to scri

A variant of `Far.Strip`: given a solution on the first part of the strip,
with full jet estimates there, continue it to scri. Provided it has already
got close enough to scri, only one short step is needed. This way we have a
bound on the number of derivatives lost.

Here we take Y from 1 to 0, use the wide weight and aim for a full `FarOutput`.
-/

namespace Extend
open SmoothBranching.Far SmoothBranching.Far.Physical

abbrev Field := V 4 → Mat 4 4

open SmoothBranching.Far.Strip hiding Field

variable {k : ℕ} {M U T G : ℝ} {h₀ h : Field}

/-! ### From stronger jets to patch errors

Uniform algebra near a regular reference, using `Twins` from the patch solver.
-/

variable {α E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : α → V 4} {e : α → ℝ}

lemma conormal {u v : α → V 4 → E} (h : Twins k x e u v) (hx : ∀ i, x i 0 ∈ Ioc 0 1) :
    ∀ᶠ C in atTop, ∀ᶠ i in small e,
      cnorm k (v i - u i) (x i) ≤ zoomFee k 1 * C * e i := by
  filter_upwards [h] with C hC
  filter_upwards [hC] with i hi
  rw [mul_assoc]
  exact (cnorm_le_jnorm (hx i).1 (hx i).2 (hi.cd'.sub hi.cd)).trans
    (mul_le_mul_of_nonneg_left hi.diff (zoomFee_pos ..).le)

/-- Uniformly on Y ∈ (0, 1]. -/
lemma patch_error {u v : α → Field} (h : Twins (k + 2) x e u v)
    (hx : ∀ i, x i 0 ∈ Ioc 0 1) {b : ℝ} (hb : 0 < b) (hu : ∀ i, u i (x i) ∈ safe b) :
    ∃ C > 0, ∀ᶠ i in small e, PatchError k false (u i) (v i) (x i) (C * e i) := by
  have hs := (h.curvature hb (.of_forall hu)).2.2
  have yy := hs.post (entryL (0 : Fin 4) (0 : Fin 4)).contDiff
  have ya := hs.post (g := fun m => sp (sp (m 0))) (by
    exact contDiff_sp.comp (contDiff_sp.comp
      (contDiff_pi.mpr fun j => (entryL (0 : Fin 4) j).contDiff)))
  have aa := hs.post Strip.cd_sigma
  have hm := h.of_le (Nat.le_succ (k + 1))
  have shift := hm.post_on (isClosed_safe b) (fun _ hb' => cd_b (safe_pd hb hb').det_ne)
    (.of_forall hu)
  have ev : ∀ᶠ C in atTop, ∀ᶠ i in small e,
      PatchError k false (u i) (v i) (x i) (zoomFee k 1 * C * e i) := by
    filter_upwards [conormal (hm.of_le (Nat.le_succ k)) hx,
      conormal (hm.partial_deriv 0) hx, conormal (shift.of_le (Nat.le_succ k)) hx,
      conormal (shift.partial_deriv 0) hx, conormal yy hx, conormal ya hx, conormal aa hx]
      with C t n s d y r a
    filter_upwards [t, n, s, d, y, r, a] with i ht hn hs hd hy hr ha
    have hp := hx i
    have h1 := Real.sqrt_le_one.mpr hp.2
    have h2 : η (x i 0) ≤ 1 := by
      by_contra! hh
      have hz : 1 < η (x i 0) ^ 16 := one_lt_pow₀ hh (by decide)
      rw [η_pow hp.1] at hz
      exact hz.not_ge hp.2
    exact ⟨⟨ht, (mul_le_of_le_one_left (cnorm_nonneg ..) h1).trans hn, hs, hd,
      (mul_le_of_le_one_left (cnorm_nonneg ..)
        ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hp.2).trans h1)).trans hy,
      (mul_le_of_le_one_left (cnorm_nonneg ..)
        (pow_le_one₀ (η_pos _).le h2)).trans hr, ha⟩, by simp⟩
  obtain ⟨C, hC, t⟩ := ((eventually_gt_atTop 0).and ev).exists
  exact ⟨_, mul_pos (zoomFee_pos ..) hC, t⟩

structure Sample (k : ℕ) (M T : ℝ) where
  z : V 4
  box_mem : z ∈ box M T
  height : z 0 ∈ Ioc 0 1
  b : Bool
  K : Field
  cd : ContDiffAt ℝ (↑(k + 100 : ℕ)) K z

variable [CurvatureAPI] {ε : ℝ}

lemma stereo_error (hr : Ref (k + 100) h₀ M T) (he : 0 < ε) :
    ∃ δ > 0, ∀ i : Sample k M T,
      jnorm (k + 100) (i.K - localMetric i.b h₀) i.z ≤ δ * wt false (i.z 1) →
      PatchError k false (localMetric i.b h₀) i.K i.z (ε * wt false (i.z 1)) := by
  let u := fun i : Sample k M T => localMetric i.b h₀
  let diff := fun i : Sample k M T => jnorm (k + 100) (i.K - u i) i.z
  have nonneg i : 0 ≤ diff i := jnorm_nonneg ..
  obtain ⟨B, hB, bd⟩ := hr.bounds
  have hb (b : Bool) (z) (hz : z ∈ box M T) := bd b z hz.1 hz.2.1 hz.2.2
  have hp := ref_patch hr (by omega) le_rfl
  have twin : Twins (k + 100) Sample.z diff u Sample.K := by
    refine Twins.of (C := max B 1) (.of_forall fun i => ?_)
    have hz := i.box_mem
    exact ⟨(hp i.b).cd i.z hz.1 hz.2.1 hz.2.2, i.cd, (hb _ _ hz).jet.trans (le_max_left ..),
      le_mul_of_one_le_left (nonneg i) (le_max_right ..)⟩
  obtain ⟨C, hC, ev⟩ := patch_error (k := k) (twin.of_le (by omega)) Sample.height
    (inv_pos.mpr hB) (fun i => ref_safe (hp _) (hb _) i.box_mem)
  obtain ⟨δ, hd, hs⟩ := shrink false (fun i => i.z 1) (fun i => i.box_mem.2.1)
    he nonneg C hC ev
  exact ⟨δ, hd, fun i hi => error_mono (hs i hi).1 le_rfl (hs i hi).2 i.height.1⟩

lemma to_step (hr : Ref (k + 100) h₀ M T) (hm : 1 < M) (hu : U ≤ T) (he : 0 < ε) (G : ℝ) :
    ∃ δ > 0, ∀ h, (∀ Y ∈ Icc G 1, GateInput (k + 100) false h₀ h Y U δ) →
      Step k false h₀ h h 1 G U ε := by
  obtain ⟨δ, hd, hs⟩ := stereo_error hr he
  refine ⟨δ, hd, fun h hi => ⟨?_, fun _ _ _ _ => .rfl⟩⟩
  rintro p ⟨hx, hy, hg, ht⟩
  have gate := hi _ ⟨hg, hy.2⟩
  have vac := gate.vac p hx rfl ht
  refine ⟨⟨vac.cd.of_le (by norm_cast; omega), vac.dn, vac.vacuum⟩, ?_⟩
  rintro b hb z rfl
  rw [belt_stereo] at hb
  rw [t_stereo] at ht
  have ang := (factor_upper ((by norm_num : (3 : ℝ) / 32 < 1 / 8).trans hb).le).trans
    (by norm_num : (6 : ℝ) < 8)
  exact hs ⟨z, ⟨⟨hy.1.le, hy.2.trans_lt hm⟩, ht.trans_le hu, ang⟩, hy,
    b, _, cd_localMetric vac.cd⟩ (gate.error b z rfl ht ang)

/-! ### Glue to a single short step

As in `Far.Strip.CanStep.trans` and `Prepared.solve`.
-/

variable {V' : ℝ}

omit [CurvatureAPI] in
lemma glue (hG : G ≤ 1) (hv : V' < U)
    (first : Step k false h₀ h h 1 G U ε)
    {h' : Field} (last : Step k false h₀ h h' G 0 V' ε) :
    ∃ g, Step k false h₀ h g 1 0 V' ε := by
  let g (x : V 4) := if x 0 < G then h' x else h x
  have near (x : V 4) (hn : sp x ≠ 0) (hY : G ≤ x 0) (ht : t x < V') : g =ᶠ[𝓝 x] h := by
    rcases hY.lt_or_eq with hY | hY
    · filter_upwards [(continuous_apply _).continuousAt.eventually (lt_mem_nhds hY)]
        with x hx using ite_eq_right (show ¬x 0 < G from not_lt_of_ge (le_of_lt hx))
    · filter_upwards [last.agree x hn hY.symm ht] with x hx
      simp [g, hx]
  refine ⟨g, ?_, fun x hn hy ht => near x hn (hG.trans hy.ge) ht⟩
  rintro x ⟨hn, hy, hl, ht⟩
  rcases lt_or_ge (x 0) G with hlo | hhi
  · refine (last.result x ⟨hn, ⟨hy.1, hlo.le⟩, hl, ht⟩).move hy.1 le_rfl le_rfl ?_
    filter_upwards [(continuous_apply _).continuousAt.eventually (gt_mem_nhds hlo)]
      with x hx using ite_eq_left hx
  · exact (first.result x ⟨hn, hy, hhi, ht.trans hv⟩).move hy.1 le_rfl le_rfl (near x hn hhi ht)

omit [CurvatureAPI] in
lemma weaken {δ : ℝ} (gate : GateInput k false h₀ h G T ε) (he : ε ≤ δ) :
    GateInput k false h₀ h G T δ :=
  ⟨gate.vac, fun b z hy ht ha =>
    (gate.error b z hy ht ha).trans (mul_le_mul_of_nonneg_right he (wt_pos ..).le)⟩

theorem complete [TransportAPI] [PatchAPI] (hk : 100 ≤ k)
    (hr : Ref (k + 100) h₀ M T) (hm : 1 < M) :
    ∃ G ∈ Ioc (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ V' U, V' < U → U ≤ T → ∀ ε > (0 : ℝ),
      ∃ δ > 0, ∀ h, (∀ Y ∈ Icc G 1, GateInput (k + 100) false h₀ h Y U δ) →
        ∃ g, FarOutput k false h₀ h g 1 V' ε C := by
  obtain ⟨A⟩ := prepare hk (ref_mono hr (by omega))
  obtain ⟨G, last, hG⟩ := ((small_step A.toAnchor (one_pos.trans hm) hk hr).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  have hC := A.C_pos
  refine ⟨G, hG, 16 * (1 + A.C), by positivity, fun V' U hv hu ε he => ?_⟩
  obtain ⟨e₁, h₁, close⟩ := A.close false one_pos le_rfl V' ε he
  obtain ⟨e₂, h₂, small⟩ := A.small false
  have pos := lt_min h₁ h₂
  obtain ⟨d₁, p₁, first⟩ := to_step hr hm hu pos G
  obtain ⟨d₂, p₂, solve⟩ := last false U V' hu hv _ pos
  refine ⟨_, lt_min p₁ p₂, fun h hi => ?_⟩
  obtain ⟨_, sh⟩ := solve h (weaken (hi G ⟨le_rfl, hG.2⟩) (min_le_right ..))
  obtain ⟨g, step⟩ := glue hG.2 hv (first h (fun y hy => weaken (hi y hy) (min_le_left ..))) sh
  have ht := hv.le.trans hu
  exact ⟨g, close pos (min_le_left ..)
    ⟨step, ht, one_pos, le_rfl, hm, pos.le,
      fun t h => small _ (min_le_right ..) t (h.trans_le ht)⟩⟩

end Extend

/-!
## Finish past stability at level 1000

The DN prefix and the short step give a launch as required by
`Past.Exterior`. Now use the dispersive reference and the interior
argument just as in `Exterior`.
-/

section
open SmoothBranching.Middle SmoothBranching.Past SmoothBranching.Past.Exterior

open SmoothBranching.Ultra SmoothBranching.Far
open SmoothBranching.Past.Collar (A last CollarAPI)
open SmoothBranching.Ultra.UIdx (index)

variable {m T : ℝ} {d : Data} {e : ℕ → Data}

/-! ### Choose a rapid sequence in the wide topology -/

section
variable [SmoothBranching.WideAPI]

lemma amplify {j : ℕ} (cd : ∀ n, ContDiff ℝ j (e n))
    (h : Tendsto (fun n => wideSq j (e n)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => wideSq j ((k : ℝ) • e n)) atTop (𝓝 0) := by
  induction k with
  | zero =>
    simp [SmoothBranching.WideAPI.zero]
  | succ k ih =>
    have hs := (ih.add h).add (ih.add h)
    rw [add_zero, add_zero] at hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
      (fun n => ?_)
    rw [Nat.cast_succ, add_smul, one_smul, ← two_mul]
    exact SmoothBranching.WideAPI.add_le (contDiff_const.smul (cd n)) (cd n)

lemma faster {j : ℕ} (cd : ∀ n, ContDiff ℝ j (e n))
    (h : Tendsto (fun n => wideSq j (e n)) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n : ℕ => wideSq j ((n : ℝ) • e (k n))) atTop (𝓝 0) := by
  obtain ⟨b, -, hb, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 from one_pos)
  choose k hk fast using fun n : ℕ => ((eventually_ge_atTop n).and
    ((amplify cd h n).eventually (gt_mem_nhds (hb n).1))).exists
  exact ⟨k, tendsto_atTop_mono hk tendsto_id,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => (fast n).le)⟩

lemma closer (hm : 0 ≤ m) (hs : ∃ R, d.StaticEnd m R) (hd : ContDiff ℝ 1000 d)
    (he : ∀ n, (e n).SmoothVac)
    (h : Tendsto (fun n => wideSq 1000 (e n - d)) atTop (𝓝 0)) :
    ∃ k, Close m d (e ∘ k) := by
  have cd (n) : ContDiff ℝ 1000 (e n - d) := ((he n).contDiff 1000).sub hd
  obtain ⟨k, hk, fast⟩ := faster (j := 1000) cd h
  refine ⟨k, hm, hs, fun n => he _, fun x => ?_, fun x hx => ?_⟩
  · have ht := SmoothBranching.WideAPI.tends (k := 996)
      (fun x => (hd.of_le (by decide)).contDiffAt.tendsCAt) (.of_forall cd) h x
    exact (ht.reindex hk).of_le (by decide)
  · let f (n : ℕ) := (n : ℝ) • (e (k n) - d)
    have ht := Data.tendsCOn_zoom 420 1 f (j := 1000) (by decide)
      (.of_forall fun n => contDiff_const.smul (cd _)) fast x hx
    refine ht.congr (.of_forall fun j => ?_) .rfl
    rw [pow_one, Pi.smul_apply, amp, mul_comm, mul_smul]
    simp [Data.zoom, Data.h, Data.k, f, smul_comm j.1.2 (j.1.1 : ℝ)]

end

/-! ### Launch, as `Past.Exterior.launch` -/

lemma bottom_germ [SecondAPI] {x : V 3} {g h : Met} (data : DataAt d h x)
    (agr : g =ᶠ[𝓝 (tx 1 x)] h) : DataAt d g x := by
  have eq : phys g =ᶠ[𝓝 (tx 1 x)] phys h := agr.mono fun _ h => by rw [phys, phys, h]
  refine ⟨eq.self_of_nhds.symm ▸ data.1, Eq.trans ?_ data.2⟩
  simp only [Data.flipK, Data.h, Data.k, Coord.sliceData_congr eq]

section Solve

open SmoothBranching.PDE.Ein
variable [CurvatureAPI] [SecondAPI] [Static.API] [Wedge.Chart] [Wedge.RefAPI]
variable [PDE.Ein.Evolution] [CauchyAPI] [Reduction] [Eikonal.API]
variable [TransportAPI] [PatchAPI] [CollarAPI]

lemma Close.launch (c : Close m d e) :
    ∀ᶠ T in atTop, ∃ g pm ε C, Made m T e g pm ε C := by
  -- Pick a fixed tail for far reference; how small a gate do we need?
  obtain ⟨L, hL⟩ := ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).eventually
    (eventually_gt_atTop (Wedge.base m))).exists
  have ref := Wedge.RefAPI.ref 280 c.mass hL
  obtain ⟨G, hG, C, -, complete⟩ := Extend.complete (k := 180) (by decide) ref (by norm_num)
  -- Reach that gate, at the cost of taking a smaller tail.
  obtain ⟨L', gates⟩ := c.gates hG
  -- For T large, this is enough room for `last`, the cutoff set by the collar.
  have ht : Tendsto (fun T => A T + 4) atTop atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
  have hl : Tendsto (last m) atTop atBot := (Wedge.Chart.tA_tendsto c.mass).comp ht
  filter_upwards [eventually_ge_atTop 20, ht.eventually (eventually_lt_atBot (Wedge.cut m)),
    hl.eventually (eventually_lt_atBot (min L L'))] with T hT hcut h
  -- Any desired launch smallness.
  have far (ε) (he : 0 < ε) : ∀ᶠ n in atTop, ∃ g,
      (∃ g₀, FarOutput 180 false (Wedge.h m) g₀ g 1 (last m T) ε C) ∧
      Bottom m T g (e n).flipK := by
    obtain ⟨δ, hd, go⟩ := complete _ _ h (min_le_left ..) ε he
    filter_upwards [gates _ (min_le_right ..) δ hd] with n hn
    obtain ⟨g₀, input, data⟩ := hn
    obtain ⟨g, out⟩ := go g₀ input
    exact ⟨g, ⟨_, out⟩, fun x hx ht =>
      bottom_germ (data x hx (ht.trans h)) (out.agree _ (by simpa) rfl ht)⟩
  -- Let the launch smallness tend to zero; pass to ultra and adjust the collar.
  obtain ⟨ε, he, ev⟩ := shrink far
  obtain ⟨g, hg⟩ := ev_choice (ev.mono fun _ => And.right)
  have f := via_index.eventually hg
  have room : Room m T := ⟨c.mass, hT, hcut⟩
  have input : Collar.Input m T (g index) :=
    ⟨c.mass, hT, hcut, C, ε index, he.comp via_index, f.mono fun _ => And.left⟩
  obtain ⟨pm, ha⟩ := CollarAPI.adjust input
  exact ⟨g index, pm, ε index, C, room, he.comp via_index,
    (f.and ha.ok).mono (fun _ h => ⟨room, h.1.1, h.2⟩), f.mono (fun _ => And.right), ha⟩

variable [FrameAPI] [ConformalAPI] [SurfaceAPI]
variable [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [WP.API]

-- As in Exterior.provider

lemma Close.success (c : Close m d e) (href : QuietRef m d) :
    ∃ n, Complete (e n) := by
  obtain ⟨_, ⟨_, _, _, _, hx⟩, _, _, hr⟩ := (c.launch.and href).exists
  refine Exterior.success c.smooth c.tends hx ?_
    (hr.cd.of_le (by decide)) (hr.cd_inv.of_le (by decide))
    (Function.rightInverse_invFun hr.bij.2) (Function.leftInverse_invFun hr.bij.1)
    hr.data hr.label (fun p h => hr.exterior p h.1 h.2)
  refine Gauge.reference ?_ fun p ht ha => (hr.decay ht ha).of_le (by decide)
  intro p hp
  have hv := hr.vacuum p hp
  exact ⟨hv.cd.of_le (by decide), hv.sliced, hv.ricci⟩

public theorem stable [SmoothBranching.WideAPI] [Scri.API] {l : NP.Leg} (hl : l.Good 2000) :
    ∃ ε > 0, ∀ d : Data, d.SmoothVac → wideSq 1000 (d - l.d) < ε → Past.Complete d := by
  by_contra! h
  obtain ⟨b, -, hb, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 from one_pos)
  choose e smooth close bad using fun n => h (b n) (hb n).1
  obtain ⟨k, c⟩ := closer hl.mass ⟨_, hl.static_end⟩
    (Reference.data_regular hl (by decide)) smooth
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => bot_le) (fun n => (close n).le))
  obtain ⟨n, complete⟩ := c.success (Reference.quietRef (hl.of_le (by decide)))
  exact bad (k n) complete

end Solve

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.PastWide
