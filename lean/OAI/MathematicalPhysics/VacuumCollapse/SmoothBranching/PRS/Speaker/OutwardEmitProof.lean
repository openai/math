module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitGain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitDetect
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Base
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

/-!
# Emission theorems

Proofs of `Pitch` in parts 1–3 and `Detect` in parts 1, 4 (PRS VI.D):
1. Vacuum and tangent propagation.
2. Extending secants.
3. Response and restoration.
4. Detection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
# 1. Recovering the gauge and vacuum equations; propagation of tangents

For the emission lemma, one solves about a vacuum baseline,
zero gauge both before and after adding the increment. The nonlinear
solve itself uses the reduced system. To recover vacuum and gauge
we work with differences, particularly the change in the gauge constraint.
The homogeneous subsidiary equation and the spectral condition on
it then suffice. This works uniformly for any individual emission,
without a smallness assumption except as entailed by its rate into the
past. Compare PRS II.A/C and VI.D.

Related variation tools here serve two purposes:

* getting rate estimates for this argument by translated secants;
* for the C¹ response including nontriviality tests, getting linearized
  reduced and gauge equations on the infinitesimal chords.
-/

section
open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground hiding j1 j2
open PDE (FinitePropagation)
open EAlg.Reduced (ReducedAPI)

variable {k l n : ℕ} {T U : Set ℝ} {z : V 4} {a b c P β : ℝ}
variable {S W : Speaker} {d : Delta}

/-! ## Linear propagation -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v : V 4 → E}

theorem j1_null (h : v =ᶠ[𝓝 z] 0) : j1 v z = 0 :=
  (j1_congr h).trans (Prod.ext rfl (funext fun _ => pd_zero))

theorem j2_null (h : v =ᶠ[𝓝 z] 0) : j2 v z = 0 := by
  rw [j2_congr h]
  refine Prod.ext (j1_null .rfl) (funext fun i => funext fun j => ?_)
  change pd i (pd j (0 : V 4 → E)) z = 0
  rw [show pd j (0 : V 4 → E) = 0 from funext fun _ => pd_zero, pd_zero]

end

section
variable {I : Type} [Fintype I]

theorem principal_bound {m : LC I ℝ} {v : V 4 → (I → ℝ)}
    (e : m.resid (j2 v z) = 0) :
    ‖wavePrincipal m.a v z‖ ≤ ‖LC.residL I ℝ m‖ * ‖(v z, grad v z)‖ := by
  have r : wavePrincipal m.a v z = LC.residL I ℝ m (j1 v z, 0) := by
    rw [LC.resid, neg_eq_zero, add_eq_zero_iff_eq_neg] at e
    rw [LC.residL_apply, LC.resid]
    simp only [boxJet, Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_add]
    exact e
  rw [r]
  refine ((LC.residL I ℝ m).le_opNorm _).trans ?_
  rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact le_rfl

theorem linear_forward [FinitePropagation] {M : Machine I} {v : Ground (I → ℝ)}
    (hs : S.Valid 1 (Iio c))
    (ha : ∀ z, (M.lc.uncurry z).a = Reduced.psym (S.u.uncurry z))
    (hm : M.lc.Class 1 (Iio c)) (hv : v.Class 2 (Iio c))
    (he : ∀ z : V 4, z 0 ∈ Iio c → (M.lc.uncurry z).resid (j2 v.uncurry z) = 0)
    (h : EqOn v 0 (Iio a)) :
    EqOn v 0 (Iio c) := by
  let g z := (Reduced.psym (S.u.uncurry z))⁻¹
  let K := PDE.slab (Iio c)
  have gc (z) (hz : z ∈ K) : ContDiffAt ℝ 1 g z :=
    (Reduced.psym_cd (hs.cd.at hz) (hs.good _ hz)).matrix_inv (hs.good _ hz).goodA.1.det_ne
  have gs (z) (hz : z ∈ K) : Sliced (g z) := sliced (hs.good z hz)
  obtain ⟨t, ht⟩ := exists_lt (min c a)
  obtain ⟨htc, hta⟩ := lt_min_iff.mp ht
  have gd : PDE.Depends g K {z | z 0 = t} := by
    refine PDE.Depends.slab ordConnected_Iio htc
      (fun z hz => (gc z hz).continuousAt.continuousWithinAt) gs ?_
    intro s hs' x k
    simp only [PDE.slice, g, uncurry_tx]
    exact congrArg (fun u => (Reduced.psym u)⁻¹) (hs.per s hs' x k)
  have mc : ContinuousOn (fun z => ‖LC.residL I ℝ (M.lc.uncurry z)‖) K :=
    fun z hz => ((LC.residL I ℝ).continuous.continuousAt.comp
      (hm.at (z := z) hz).continuousAt).norm.continuousWithinAt
  have r (z) (hz : z ∈ K) :
      v.uncurry z = 0 ∧ grad v.uncurry z = 0 := by
    refine PDE.Depends.zero gd gc gs (fun _ hy => hv.at hy) mc ?_ ?_ z hz
    · intro y hy
      rw [show (g y)⁻¹ = _ from (hs.good y hy).goodA.1.inv_inv, ← ha]
      exact principal_bound (he y hy)
    · rintro y ⟨-, hy⟩
      change y 0 = t at hy
      have h0 : v.uncurry =ᶠ[𝓝 y] 0 :=
        (nhds_slab isOpen_Iio (hy.symm ▸ hta)).mono fun _ hx => congrFun (h hx) _
      exact ⟨h0.self_of_nhds, congrArg Prod.snd (j1_null h0)⟩
  intro s ht
  funext x
  rw [← uncurry_tx v]
  exact (r _ ht).1

end

/-! ## The chamber, periodically repeated -/

def studio (T : Set ℝ) : Set (V 4) :=
  {z | z 0 ∈ T ∧ torRad (sp z) < 0.121}

theorem studio_open (ho : IsOpen T) : IsOpen (studio T) :=
  (ho.preimage (continuous_apply _)).inter
    (isOpen_Iio.preimage (continuous_torRad.comp sp_cont))

theorem studio_contains (ht : z 0 ∈ T) (hx : rad (sp z) < 0.121) :
    z ∈ studio T := by
  refine ⟨ht, ?_⟩
  rwa [torRad_eq (mem_cube_of_rad (hx.le.trans (by norm_num)))]

theorem studio_split (ht : z 0 ∈ T) :
    z ∈ studio T ∨ sp z ∈ outer 0.12 :=
  (lt_or_ge _ _).imp (fun h => ⟨ht, h⟩)
    (fun h => mem_outer.mpr (lt_of_lt_of_le (by norm_num) h))

theorem studio_copy (hz : z ∈ studio T) :
    ∃ m, (z + tx 0 (grid m)) 0 ∈ T ∧ rad (sp (z + tx 0 (grid m))) < 0.121 := by
  obtain ⟨m, hm⟩ := grid_copy z
  refine ⟨m, by simpa using hz.1, ?_⟩
  rw [← torRad_eq hm, sp_add_tx, torRad_per]
  exact hz.2

theorem setting (S : Speaker) (z : V 4) :
    S.env =ᶠ[𝓝 z] Reduced.params S.p.uncurry sigma 0 0 := .rfl

/-- Vanishing at zero gauge. -/
theorem Valid.vac_iff [ReducedAPI] (hs : S.Valid 2 T) (ht : z 0 ∈ T)
    (hc : S.C =ᶠ[𝓝 z] 0) : S.F z = 0 ↔ S.E z = 0 := by
  have hu := hs.good z ht
  have h1 := hs.of_le (show 1 ≤ 2 by decide)
  have e := Reduced.ward (setting S z) (h1.pcd.at ht) sigma_cd.contDiffAt (hs.cd.at ht) hu
  rw [show Reduced.constraint S.env S.u.uncurry = S.C from rfl,
    j1_null hc, map_zero, add_zero, Pi.zero_apply, sub_zero] at e
  rw [← (mv_inj hu.normE_det).eq_iff, Matrix.mulVec_zero]
  exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩

theorem Vac.C0 (h : S.Vac T) (hs : S.Valid k T) (ho : IsOpen T) (hz : z ∈ studio T) :
    S.C z = 0 := by
  obtain ⟨m, hm, hx⟩ := studio_copy hz
  exact (hs.translate ho hz.1 m).C.trans (h.gauge _ hm hx)

theorem Vac.F0 [ReducedAPI] (h : S.Vac T) (hs : S.Valid 2 T) (ho : IsOpen T)
    (hz : z ∈ studio T) : S.F z = 0 := by
  obtain ⟨m, hm, hx⟩ := studio_copy hz
  rw [(hs.translate ho hz.1 m).F, hs.vac_iff hm]
  · exact h.ein _ hm hx
  filter_upwards [(studio_open ho).eventually_mem (studio_contains hm hx)]
    with y hy using h.C0 hs ho hy

theorem Emits.plays [ReducedAPI] (h : S.Emits k T d)
    (hs : S.Valid k T) (hv : S.Vac T) (ho : IsOpen T) (hk : 2 ≤ k) :
    S.Plays k T d := by
  refine ⟨h.supp, h.cd hs, h.per hs, h.valid.good, fun z ht => ?_⟩
  rcases studio_split ht with hz | hx
  · rw [h.vac.F0 (h.valid.of_le hk) ho hz, hv.F0 (hs.of_le hk) ho hz]
  · exact (h.supp.translate_plus S ho ht hx).F

/-! ## Subsidiary propagation for supported increments -/

theorem Valid.subsidiary [ReducedAPI] (hs : S.Valid 3 T) (ht : z 0 ∈ T)
    (he : S.F =ᶠ[𝓝 z] 0) :
    (Reduced.cw (S.state z)).resid (j2 S.C z) = 0 := by
  have hu := hs.good z ht
  have h2 := hs.of_le (show 2 ≤ 3 by decide)
  have e := Reduced.propagate (setting S z) (h2.pcd.at ht) sigma_cd.contDiffAt (hs.cd.at ht) hu
  apply mv_inj hu.normC_det
  rw [Matrix.mulVec_zero]
  refine e.trans ?_
  refine (congrArg _ (j1_null ?_)).trans (map_zero _)
  filter_upwards [he] with y hy
  change Matrix.mulVec _ (S.F y) + 0 = 0
  change S.F y = 0 at hy
  rw [hy, Matrix.mulVec_zero, add_zero]

/-- The increment of the constraint, supported (we are *not* imposing
vacuum/gauge on the full torus). -/
def whistle (S : Speaker) (d : Delta) : Ground (V 4) :=
  Ground.curry ((S.plus d).C - S.C)

theorem whistle_uncurry (S : Speaker) (d : Delta) :
    (whistle S d).uncurry = (S.plus d).C - S.C :=
  uncurry_curry _

theorem Plays.whistle_support (h : S.Plays k T d) (ho : IsOpen T) :
    Supported T (whistle S d) := by
  intro t ht x hx
  simpa only [whistle, Ground.curry, Pi.sub_apply, sub_eq_zero] using
    (h.supp.translate_plus S (z := tx t x) ho ht (by simpa)).C

theorem Plays.whistle_cd (h : S.Plays k T d) (hs : S.Valid k T) (hl : l+1 ≤ k) :
    (whistle S d).Class l T := by
  intro t ht x
  rw [whistle_uncurry]
  exact ((h.valid hs).C_cd hl ht).sub (hs.C_cd hl ht)

theorem Plays.whistle_per (h : S.Plays k T d) (hs : S.Valid k T) (ho : IsOpen T) :
    (whistle S d).Per T :=
  fun t ht => ((h.valid hs).C_per ho t ht).sub (hs.C_per ho t ht)

theorem Vac.whistle (h : S.Vac T) (hs : S.Valid k T) (ho : IsOpen T)
    (d : Delta) (hz : z ∈ studio T) :
    (whistle S d).uncurry =ᶠ[𝓝 z] (S.plus d).C := by
  rw [whistle_uncurry]
  filter_upwards [(studio_open ho).eventually_mem hz] with y hy
  rw [Pi.sub_apply, h.C0 hs ho hy, sub_zero]

theorem Plays.whistle_eqn [ReducedAPI] (h : S.Plays 3 T d)
    (hs : S.Valid 3 T) (hv : S.Vac T) (ho : IsOpen T) (ht : z 0 ∈ T) :
    (Reduced.cw ((S.plus d).state z)).resid (j2 (whistle S d).uncurry z) = 0 := by
  rcases studio_split ht with hz | hx
  · rw [j2_congr (hv.whistle hs ho d hz)]
    apply (h.valid hs).subsidiary ht
    filter_upwards [(studio_open ho).eventually_mem hz] with y hy
    exact (h.eqn _ hy.1).trans (hv.F0 (hs.of_le (by decide)) ho hy)
  · rw [j2_null ((h.whistle_support ho).eventually ho ht hx), ← LC.residL_apply, map_zero]

theorem Plays.whistle_forward [ReducedAPI] [FinitePropagation] (h : S.Plays 3 (Iio c) d)
    (hs : S.Baseline 3 c) (he : EqOn (whistle S d) 0 (Iio a)) :
    EqOn (whistle S d) 0 (Iio c) := by
  have ht := h.valid hs.valid
  refine linear_forward (ht.of_le (by decide)) ((S.plus d).cb_a) (ht.cb_cd (by decide))
    (h.whistle_cd hs.valid le_rfl) ?_ he
  rw [cb_lc]
  exact fun _ => h.whistle_eqn hs.valid hs.vac isOpen_Iio

theorem Plays.of_whistle [ReducedAPI] (h : S.Plays k T d)
    (hs : S.Valid k T) (hv : S.Vac T) (ho : IsOpen T) (hk : 2 ≤ k)
    (he : EqOn (whistle S d) 0 T) : S.Emits k T d := by
  have hc (z) (hz : z ∈ studio T) : (S.plus d).C z = 0 :=
    (hv.whistle hs ho d hz).self_of_nhds.symm.trans (congrFun (he hz.1) _)
  refine ⟨h.supp, h.valid hs, ?_, fun z ht hx => hc z (studio_contains ht hx)⟩
  intro z ht hx
  have hz := studio_contains ht hx
  rw [← ((h.valid hs).of_le hk).vac_iff ht, h.eqn _ ht, hv.F0 (hs.of_le hk) ho hz]
  exact ((studio_open ho).eventually_mem hz).mono hc

/-! ## Choosing a microphone -/

theorem Station.tuned [Panel] (hw : W.Station k P β) (hk : 500000 ≤ k) :
    Tuned P Machine.threshold W.band ∧ Tuned P Machine.threshold W.cb ∧
      Tuned P Machine.threshold W.xb := by
  refine Panel.panel hw.valid hw.periodic hk hw.period_ge le_rfl ?_
  exact le_trans (b := 500000) (by norm_num [Machine.threshold]) (by exact_mod_cast hk)

theorem Station.fd [Panel] [Cold.API] (hw : W.Station k P β) (hk : 500000 ≤ k) :
    FiniteDimensional ℝ (W.Fast P β) := by
  have hc := hw.can.cold 32 le_rfl (le_trans (by decide) hk)
  norm_num only [Nat.cast_ofNat] at hc
  exact Cold.API.fd (hw.tuned hk).1.post ⟨_, Panel.accepts⟩ hc hw.pos

theorem Station.mic [Panel] [Cold.API] (hw : W.Station k P β) (hk : 500000 ≤ k) :
    Nonempty (Cold.Mic (W.Fast P β) (W.rank P β)) :=
  Cold.API.exists_mic (hw.fd hk) rfl

/-- Fixed baseline. Jointly for all labels, get within the booth at
any sufficiently early seam. -/
theorem enter_booth [Snout.PreparedAPI]
    (hw : W.Station k P β) (m : Cold.Mic (W.Fast P β) n) (hr : W.rank P β = n)
    (hs : S.Baseline k c) (ha : S.Asym k P W) (hk : 600000 ≤ k)
    {X : Type} {d : X → Delta} (hd : ∀ x, S.Plays k (Iio c) (d x)) (hf : Fade k β d) :
    ∃ R C : ℝ, ∀ᶠ j : ℤ in atBot,
      slot (j*P) ⊆ Iio c ∧
      Booth k (j*P) P S (pulse P β) m R C ∧
      ∀ x, PlaysAt k (j*P) P S (pulse P β) (d x) R := by
  obtain ⟨R, C, hR, _, hb⟩ := booth_still hw m hr hs ha hk le_rfl
  refine ⟨R, C, ?_⟩
  filter_upwards [slot_eventually hw.P_pos c, hb,
    (seam hw.P_pos).eventually (hf.small hw.P_pos hw.pos hR)]
      with j hj hb he using ⟨hj, hb, fun x => ⟨(hd x).mono hj, he x⟩⟩

/-! ## Tangents -/

variable {v u : Delta}

/-- Linearized reduced equation, with support. -/
structure Hum (S : Speaker) (k : ℕ) (T : Set ℝ) (v : Delta) : Prop where
  supp : Supported T v
  cd : v.Class k T
  per : v.Per T
  eqn : ∀ z : V 4, z 0 ∈ T →
    (Reduced.form.lin (S.state2 z)).resid (j2 v.uncurry z) = 0

theorem Supported.sub (h : Supported T v) (g : Supported T u) :
    Supported T (v - u) := by
  intro t ht x hx
  rw [Pi.sub_apply, Pi.sub_apply, h _ ht _ hx, g _ ht _ hx, sub_zero]

theorem Supported.smul (h : Supported T v) (a : ℝ) : Supported T (a • v) := by
  intro t ht x hx
  rw [Pi.smul_apply, Pi.smul_apply, h _ ht _ hx, smul_zero]

namespace Hum

theorem of_le (h : S.Hum k T v) (hl : l ≤ k) : S.Hum l T v :=
  { h with cd := h.cd.of_le hl }

theorem mono (h : S.Hum k T v) (s : U ⊆ T) : S.Hum k U v :=
  ⟨h.supp.mono s, h.cd.mono s, fun t ht => h.per t (s ht), fun z hz => h.eqn z (s hz)⟩

theorem shift (h : S.Hum k T v) (s : MapsTo (· + a) U T) :
    (S.advance a).Hum k U (v.advance a) := by
  refine ⟨h.supp.advance s, h.cd.advance s, fun _ ht => h.per _ (s ht), fun z hz => ?_⟩
  rw [advance_state2, advance_uncurry, j2_shift]
  exact h.eqn _ (s hz)

theorem forward [FinitePropagation] (h : S.Hum k (Iio c) v)
    (hs : S.Valid k (Iio c)) (hk : 3 ≤ k) (he : EqOn v 0 (Iio a)) :
    EqOn v 0 (Iio c) := by
  refine linear_forward (hs.of_le (by omega)) S.band_a (hs.band_cd hk)
    (h.cd.of_le (by omega)) ?_ he
  rw [band_lc]
  exact h.eqn

theorem sub (h : S.Hum k T v) (g : S.Hum k T u) (hk : 2 ≤ k) :
    S.Hum k T (v-u) := by
  refine ⟨h.supp.sub g.supp, h.cd.sub g.cd, fun t ht => (h.per t ht).sub (g.per t ht),
    fun z hz => ?_⟩
  have e : j2 (v-u).uncurry z = j2 v.uncurry z - j2 u.uncurry z := by
    rw [← uncurry_j2, ← uncurry_j2, ← uncurry_j2]
    exact congrFun ((h.cd.of_le hk).j2_sub (g.cd.of_le hk) hz) _
  rw [e, ← LC.residL_apply, map_sub, LC.residL_apply, LC.residL_apply, h.eqn z hz, g.eqn z hz,
    sub_zero]

end Hum

/-! ## Secants with unchanged settings -/

variable {ι : Type} {L : Filter ι} {t : ι → ℝ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ι → V 4 → E} {x y : V 4 → E}

theorem secant_pd (h : SecantAt k L t f g x y z) (hl : l+1 ≤ k) (i : Fin 4) :
    SecantAt l L t (fun r => pd i (f r)) (fun r => pd i (g r)) (pd i x) (pd i y) z :=
  (h.fderiv_right (by exact_mod_cast hl)).clm
    (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

theorem secant_j1 (h : SecantAt k L t f g x y z) (hl : l+1 ≤ k) :
    SecantAt l L t (fun r => j1 (f r)) (fun r => j1 (g r)) (j1 x) (j1 y) z := by
  unfold j1
  exact (h.of_le (by exact_mod_cast Nat.le_of_succ_le hl)).prodMk
    (.pi h.step (fun i => secant_pd h hl i))

theorem secant_j2 (h : SecantAt k L t f g x y z) (hl : l+2 ≤ k) :
    SecantAt l L t (fun r => j2 (f r)) (fun r => j2 (g r)) (j2 x) (j2 y) z := by
  unfold j2
  exact (secant_j1 h (by omega)).prodMk
    (.pi h.step fun i => .pi h.step fun j => secant_pd (secant_pd h hl j) le_rfl i)

theorem secant_fixed [L.NeBot] (h : SecantAt k L t f g x y z)
    (he : ∀ᶠ i in L, g i z = f i z) : y z = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (value_limit h.slope) tendsto_const_nhds
  filter_upwards [he] with i hi
  rw [hi, sub_self, smul_zero]

end

/-- Gauge variation. -/
def tone (S : Speaker) (v : Delta) (z : V 4) :=
  fderiv ℝ Reduced.C (S.state z) (0, j1 v.uncurry z)

/-- Two converging families of speakers and a common limiting slope. -/
structure Beat (k : ℕ) (L : Filter ι) (t : ι → ℝ) (A B : ι → Speaker) (S : Speaker)
    (v : Delta) (T : Set ℝ) : Prop where
  cvg : Converge k L A S T
  step : SecantStep L t
  slope : Hearken k T L (fun i => (t i)⁻¹ • ((B i).u - (A i).u)) v
  same : ∀ i, (B i).p = (A i).p

namespace Beat
variable {A B : ι → Speaker} (h : Beat k L t A B S v T)
include h

theorem field (ht : z 0 ∈ T) :
    SecantAt k L t (fun i => (A i).u.uncurry) (fun i => (B i).u.uncurry)
      S.u.uncurry v.uncurry z :=
  ⟨h.step, h.cvg.u z ht, h.slope z ht⟩

theorem env (hl : l+1 ≤ k) (ht : z 0 ∈ T) :
    SecantAt l L t (fun i => (A i).env) (fun i => (B i).env) S.env 0 z := by
  rw [show (fun i => (B i).env) = (fun i => (A i).env) by
    funext i; rw [Speaker.env, Speaker.env, h.same]]
  exact SecantAt.diagonal h.step (h.cvg.env hl ht)

theorem state (hl : l+1 ≤ k) (ht : z 0 ∈ T) :
    SecantAt l L t (fun i => (A i).state) (fun i => (B i).state)
      S.state (fun x => (0, j1 v.uncurry x)) z :=
  (h.env hl ht).prodMk (secant_j1 (h.field ht) hl)

theorem state2 (hl : l+2 ≤ k) (ht : z 0 ∈ T) :
    SecantAt l L t (fun i => (A i).state2) (fun i => (B i).state2)
      S.state2 (fun x => (0, j2 v.uncurry x)) z :=
  (h.env (by omega) ht).prodMk (secant_j2 (h.field ht) hl)

theorem gauge (hl : l+1 ≤ k) (ht : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z)) :
    SecantAt l L t (fun i => (A i).C) (fun i => (B i).C)
      S.C (S.tone v) z := by
  have hc : ContDiffAt ℝ ((l : ℕ∞ω)+1) Reduced.C (S.state z) :=
    Reduced.C_cd contDiffAt_id hg
  exact (h.state hl ht).post hc le_rfl (by simp)

theorem eqn [L.NeBot] (hk : 2 ≤ k) (ht : z 0 ∈ T)
    (hg : Reduced.Good (S.u.uncurry z))
    (he : ∀ᶠ i in L, (B i).F z = (A i).F z) :
    (Reduced.form.lin (S.state2 z)).resid (j2 v.uncurry z) = 0 := by
  have hc : ContDiffAt ℝ 1 Reduced.form.resid (S.state2 z) :=
    Reduced.form_resid_cd contDiffAt_id hg
  have hs := (h.state2 (l := 0) hk ht).post hc le_rfl (by decide)
  rw [Reduced.lin_resid hg]
  exact secant_fixed hs he

end Beat

theorem beat {A : ι → Speaker} {f g : ι → Delta}
    (hc : Converge k L A S T) (hd : Hearken k T L f d) (ht : SecantStep L t)
    (hv : Hearken k T L (fun i => wavelet (t i) (f i) (g i)) v) :
    Beat k L t (fun i => (A i).plus (f i)) (fun i => (A i).plus (g i)) (S.plus d) v T := by
  refine ⟨hc.plus hd, ht, ?_, fun _ => rfl⟩
  simp only [plus_u, add_sub_add_left_eq_sub]
  exact hv

theorem hum_of_limit [L.NeBot] {A : ι → Speaker} {f g : ι → Delta}
    (hk : 2 ≤ k) (hs : S.Plays k T d)
    (hc : Converge k L A S T) (hd : Hearken k T L f d) (ht : SecantStep L t)
    (hv : Hearken k T L (fun i => wavelet (t i) (f i) (g i)) v)
    (hp : ∀ᶠ i in L, (A i).Plays k T (f i) ∧ (A i).Plays k T (g i)) :
    (S.plus d).Hum k T v := by
  have hb := beat hc hd ht hv
  refine ⟨hv.supported ?_, hv.cd, hv.per ?_, fun z hz => hb.eqn hk hz (hs.good z hz) ?_⟩
  · exact hp.mono fun i h => (h.2.supp.sub h.1.supp).smul _
  · exact hp.mono fun i h τ ht => ((h.2.per _ ht).sub (h.1.per _ ht)).map ((t i)⁻¹ • ·)
  · exact hp.mono fun i h => (h.2.eqn _ hz).trans (h.1.eqn _ hz).symm

/-! ## Album tangents -/

theorem wavelet_eq {a : ℝ} (ha : a ≠ 0) (h : EqOn (u-d) (a • v) T) :
    EqOn (wavelet a d u) v T := by
  intro t ht
  rw [wavelet, Pi.smul_apply, h ht, Pi.smul_apply, inv_smul_smul₀ ha]

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ch : Chords X Y} {D : X → Delta} {v : Y → Delta} {y : Y}

abbrev Chords.punct (ch : Chords X Y) : Set Y := {y | ch.t y ≠ 0}

theorem Chords.neBot (ch : Chords X Y) (y : Y) : (𝓝[ch.punct] y).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (ch.dense y)

theorem Album.tangent [ReducedAPI] (h : S.Album k c β ch D v)
    (hs : S.Baseline k c) (hk : 2 ≤ k) (hy : ch.t y = 0) :
    (S.plus (D (ch.p y))).Hum k (Iio c) (v y) ∧
    EqOn ((S.plus (D (ch.p y))).tone (v y)) 0 (studio (Iio c)) := by
  let L := 𝓝[ch.punct] y
  have : L.NeBot := ch.neBot y
  have ht : SecantStep L ch.t :=
    ⟨self_mem_nhdsWithin, hy ▸ (ch.ct.tendsto y).mono_left nhdsWithin_le_nhds⟩
  have hd := ((h.disk.listen _).reindex (ch.cp.tendsto y)).mono_left (M := L)
    nhdsWithin_le_nhds
  have hv : Hearken k (Iio c) L
      (fun i => wavelet (ch.t i) ((D ∘ ch.p) i) ((D ∘ ch.q) i)) (v y) :=
    ((h.listen y).mono_left nhdsWithin_le_nhds).congr_lhs isOpen_Iio
      (ht.ne.mono fun i hi => (wavelet_eq hi (h.slope i)).symm)
  have hp (x : X) := (h.disk.emits x).plays hs.valid hs.vac isOpen_Iio hk
  refine ⟨hum_of_limit hk (hp _) hs.valid.converge hd ht hv
    (.of_forall fun i => ⟨hp _, hp _⟩), fun z hz => ?_⟩
  have hb := beat hs.valid.converge hd ht hv
  have hc (x : X) := (h.disk.emits x).vac.C0 (h.disk.emits x).valid isOpen_Iio hz
  exact secant_fixed (hb.gauge (l := 0) (by omega) hz.1 ((hp _).good z hz.1))
    (.of_forall fun i => (hc _).trans (hc _).symm)

end

/-! ## Gauge restoration -/

theorem rewind_whistle (S : Speaker) (d : Delta) (P β : ℝ) (j : ℤ) :
    (rewind (whistle S d) P β j).uncurry =
      fun z => (pulse P β j)⁻¹ •
        (((S.plus d).advance (j*P)).C z - (S.advance (j*P)).C z) := by
  funext z
  change (pulse P β j)⁻¹ • ((whistle S d).advance (j*P)).uncurry z = _
  rw [advance_uncurry, whistle_uncurry, advance_C, advance_C]
  rfl

theorem Warp.whistle
    (hw : W.Station k P β) (ha : S.Asym k P W)
    (h : Warp k P β d) (hl : l+1 ≤ k) :
    Warp l P β (whistle S d) := by
  intro κ p j hj
  obtain ⟨v, hv⟩ := h p j hj
  let τ i := j i * P
  have ht : SecantStep (p:Filter κ) (fun i => pulse P β (j i)) :=
    ⟨.of_forall (fun _ => Real.exp_ne_zero _),
      Real.tendsto_exp_atBot.comp (((seam hw.P_pos).comp hj).const_mul_atBot hw.pos)⟩
  have hb : Beat k p (fun i => pulse P β (j i))
      (fun i => S.advance (τ i)) (fun i => (S.plus d).advance (τ i)) W v univ := by
    refine ⟨Converge.reindex ha hj, ht, ?_, fun _ => rfl⟩
    simp only [plus_advance, sub_plus]
    exact hv
  refine ⟨Ground.curry (W.tone v), fun z hz => ?_⟩
  simp only [rewind_whistle, uncurry_curry]
  exact (hb.gauge hl hz (hw.valid.good z hz)).slope

section
variable [ReducedAPI] [FinitePropagation] [Panel] [Cold.API] [Snout.PreparedAPI]

/-- **A fast supported wave is an emission.** -/
theorem Plays.emits (h : S.Plays k (Iio c) d)
    (hw : W.Station k P β) (hs : S.Baseline k c) (ha : S.Asym k P W)
    (hk : 600000 ≤ k) (hf : Faint k β d) :
    S.Emits k (Iio c) d := by
  have h3 : 3 ≤ k := by omega
  have h101 : 101 ≤ k := by omega
  have h102 : 101+1 ≤ k := by omega
  -- Same decay for the change in the constraint.
  have hwd : Warp 101 P β d :=
    Faint.warp (hf.of_le h102) (h.cd.of_le h102) hw.P_pos
  have hcd := h.whistle_cd hs.valid (l := 100) h101
  have hper := h.whistle_per hs.valid isOpen_Iio
  have hf' : Faint 100 β (whistle S d) :=
    Warp.faint (hwd.whistle (hw.of_le h101) (ha.of_le h101) le_rfl) hcd hper hw.P_pos
  -- At an early enough seam, apply auxiliary uniqueness.
  obtain ⟨m⟩ := hw.mic (by omega)
  obtain ⟨_, _, hb⟩ := enter_booth hw m rfl hs ha hk (fun _ => h) hf
  obtain ⟨j, ⟨s, b, g⟩, cost⟩ := (hb.and
    ((seam hw.P_pos).eventually (hf'.small hw.P_pos hw.pos zero_lt_one))).exists
  have hsil := b.silent (g ()) (hcd.mono s) (fun _ ht => hper _ (s ht))
    ((h.whistle_support isOpen_Iio).mono s) (cost ())
    (fun _ ht => (h.of_le h3).whistle_eqn (hs.valid.of_le h3) hs.vac isOpen_Iio (s ht))
  -- And propagate.
  exact h.of_whistle hs.valid hs.vac isOpen_Iio (by omega)
    ((h.of_le h3).whistle_forward (hs.of_le h3) hsil)

end

/-! ## Low regularity uniqueness in a booth -/

open Snout

variable {F : Submodule ℝ (Phase (Ten ℝ))} {m : Cold.Mic F n}
variable {R C A B : ℝ} {w : ℤ → ℝ}

theorem Booth.tangent (h : Booth k a P S w m R C)
    (hd : PlaysAt k a P S w d R)
    (hv : (S.plus d).Hum k (slot a) v) (hc : Cost k a P w v A) :
    Cost (k-100) a P w v (C * ‖hear m a v‖) := by
  have ht := hv.shift (slot_add a)
  rw [plus_advance] at ht
  rw [← hear_shift]
  refine Cost.of_price (h.press.tangent (hd.plays.advance (slot_add _)) hd.cost.price
    ht.cd ht.per ht.supp hc.price ?_)
  rw [band_lc]
  exact ht.eqn

theorem Cost.sub (h : Cost k a P w v A) (g : Cost k a P w u B)
    (hv : v.Class k (slot a)) (hu : u.Class k (slot a)) (hp : 0 < P) :
    Cost k a P w (v-u) (A+B) := by
  refine ⟨fun z hz => (jnorm_sub (hv.at hz) (hu.at hz)).trans
    (add_le_add (h.cap z hz) (g.cap z hz)), fun i hi z hz => ?_⟩
  rw [add_mul]
  have hz' := slot_sub.mp (slab_arena hp hi hz)
  exact (jnorm_sub (hv.at hz') (hu.at hz')).trans
    (add_le_add (h.slabs i hi z hz) (g.slabs i hi z hz))

variable [FinitePropagation]

theorem Booth.null (h : Booth k a P S w m R C)
    (hd : PlaysAt k a P S w d R) (s : slot a ⊆ Iio c)
    (hs : (S.plus d).Valid k (Iio c))
    (hv : (S.plus d).Hum k (Iio c) v) (hc : Cost k a P w v A)
    (he : hear m a v = 0) :
    EqOn v 0 (Iio c) := by
  have hp := h.tangent hd (hv.mono s) hc
  rw [he, norm_zero, mul_zero] at hp
  exact hv.forward hs (le_trans (by decide) h.level) hp.zero_eq

theorem Booth.same (h : Booth k a P S w m R C)
    (hd : PlaysAt k a P S w d R) (s : slot a ⊆ Iio c)
    (hs : (S.plus d).Valid k (Iio c))
    (hv : (S.plus d).Hum k (Iio c) v) (hc : Cost k a P w v A)
    (hu : (S.plus d).Hum k (Iio c) u) (hc' : Cost k a P w u B)
    (he : hear m a v = hear m a u) :
    EqOn v u (Iio c) := by
  have hk := h.level
  have cp := hc.sub hc' (hv.cd.mono s) (hu.cd.mono s) h.period
  have read : hear m a (v-u) = 0 := by
    rw [hear_sub m (hv.cd.of_le (by omega)) (hu.cd.of_le (by omega)) (s (slot_mem a)),
      he, sub_self]
  have nul := h.null hd s hs (hv.sub hu (by omega)) cp read
  exact fun _ ht => sub_eq_zero.mp (nul ht)

variable [ReducedAPI] [PreparedAPI]
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {ch : Chords X Y} {D : X → Delta} {v : Y → Delta}

theorem Album.distinct (h : S.Album k c β ch D v)
    (hw : W.Station k P β) (m : Cold.Mic (W.Fast P β) n) (hr : W.rank P β = n)
    (hs : S.Baseline k c) (ha : S.Asym k P W) (hk : 600000 ≤ k) :
    ∃ C, ∀ᶠ j : ℤ in atBot,
      Notes ch (fun x => hear m (j * P) (D x)) (fun y => hear m (j * P) (v y)) ∧
      ∀ y, ch.t y = 0 →
        (hear m (j * P) (v y) = 0 → EqOn (v y) 0 (Iio c)) ∧
        Cost (k-100) (j * P) P (pulse P β) (v y) (C * ‖hear m (j * P) (v y)‖) := by
  obtain ⟨_, C, hb⟩ := enter_booth hw m hr hs ha hk (fun x =>
    (h.disk.emits x).plays hs.valid hs.vac isOpen_Iio (by omega)) h.disk.rate
  refine ⟨C, ?_⟩
  filter_upwards [hb, (seam hw.P_pos).eventually (h.rate.small hw.P_pos hw.pos zero_lt_one)]
    with j ⟨s, b, hp⟩ cost
  refine ⟨h.notes (by omega) m (s (slot_mem _)), fun y hy => ?_⟩
  have ht := (h.tangent hs (by omega) hy).1
  exact ⟨b.null (hp _) s (h.disk.emits _).valid ht (cost y),
    b.tangent (hp _) (ht.mono s) (cost y)⟩

end

/-!
# 2. Extending secants

(This file proves `Pitch`; part 3 is the overall assembly.)

To get C¹ convergence and regularity for the response theorem, we want
extended difference quotients. Here we show slopes extend and converge
using only compactness and uniqueness; no differentiation of solvers.

Consider a disk of plays. Suppose we have a candidate continuous disk
of reading slopes, correct on genuine chords, and the corresponding
estimate on genuine secants. Then secants admit a continuous extension
through the tangent chords by finite-window compactness and the linear
tangent uniqueness with prescribed reading. This also works for
varying disks, and recovers lower-regularity limit secants as long
as low-order uniqueness applies.
-/

section
open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground
open PDE (FinitePropagation WaveSmoothAPI)

variable {ι κ X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Filling holes for local convergence -/

/-- Extending convergence along L to convergence along M.
Hypothesis: for any B along L, a typical member along M is itself
a local limit of members at indices from B. -/
theorem Hearken.fill {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {T : Set ℝ} {L : Filter ι} {M : Filter κ}
    {f : ι → Ground E} {g : κ → Ground E} {u : Ground E}
    (h : Hearken k T L f u) (ho : IsOpen T)
    (hd : ∀ B ∈ L, ∀ᶠ i in M,
      ∃ (J : Type) (q : Filter J) (s : J → ι),
        q.NeBot ∧ s ⁻¹' B ∈ q ∧ Hearken k T q (f ∘ s) (g i)) :
    Hearken k T M g u := by
  intro z hz
  apply TendsCAt.of_tendsto_jnorm_sub (h.cd.at hz)
  · filter_upwards [(hd univ univ_mem).prod_mk (nhds_slab ho hz)]
      with x ⟨⟨_, _, _, _, _, hx⟩, hz⟩
    exact hx.cd.at hz
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun _ => ha.trans_le (jnorm_nonneg ..), ?_⟩
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have he := ((h.sub_same (.const h.cd)) z hz).tendsto_jnorm (k := k) le_rfl
  rw [show (0 : Ground E).uncurry = 0 from rfl, jnorm_zero_fun] at he
  obtain ⟨B, hB, Z, hZ, he'⟩ := mem_prod_iff.mp ((tendsto_order.mp he).2 _ hb)
  have hZ' : ∀ᶠ w in 𝓝 z, w ∈ Z := hZ
  filter_upwards [(hd B hB).prod_mk (hZ'.and (nhds_slab ho hz))]
    with x ⟨⟨J, q, s, hq, hs, hc⟩, hw, hw'⟩
  have ht := ((hc.sub (.const h.cd)) _ hw').tendsto_jnorm (k := k) le_rfl
  refine lt_of_le_of_lt
    (le_of_tendsto (ht.comp (tendsto_id.prodMk tendsto_const_nhds)) ?_) hba
  filter_upwards [hs] with j hj
  apply le_of_lt
  exact he' (a := (s j, x.2)) ⟨hj, hw⟩

/-! ## Data at the two levels -/

variable {F : Submodule ℝ (Phase (Ten ℝ))} {n : ℕ}

/-- Common parameters. Time interval, seam, period, reading; two
regularity levels (high convergence, low uniqueness). -/
structure Mixer (F : Submodule ℝ (Phase (Ten ℝ))) (n : ℕ) where
  c : ℝ
  a : ℝ
  P : ℝ
  m : Cold.Mic F n
  k : ℕ
  lo : ℕ
  length : a + 2 < c
  period : 0 < P
  min : 10 ≤ lo
  gap : lo + 100 ≤ k

/-- A disk and candidate reading slopes. -/
structure Take (X Y : Type) (n : ℕ) where
  S : Speaker
  w : ℤ → ℝ
  d : X → Delta
  g : Y → V n

abbrev Take.cut (r : Take X Y n) (ch : Chords X Y) (y : Y) : Delta :=
  wavelet (ch.t y) (r.d (ch.p y)) (r.d (ch.q y))

namespace Mixer

variable (M : Mixer F n) (ch : Chords X Y) (r : Take X Y n)

abbrev times := Iio M.c
abbrev out := M.k - 100

theorem sub : slot M.a ⊆ M.times := Iio_subset_Iio M.length.le
theorem seam_mem : M.a ∈ M.times := M.sub (slot_mem _)

theorem lo_le_out : M.lo ≤ M.out := Nat.le_sub_of_add_le M.gap
theorem out_le : M.out ≤ M.k := Nat.sub_le ..
theorem lo_le : M.lo ≤ M.k := M.lo_le_out.trans M.out_le
theorem min_out : 10 ≤ M.out := M.min.trans M.lo_le_out
theorem room : M.out + 13 ≤ M.k := by have := M.gap; unfold out; omega

/-- Characterization of a slope. The last two conditions (cost, tangent)
are needed to identify it at zero. -/
structure Tag (y : Y) (v : Delta) : Prop where
  read : hear M.m M.a v = r.g y
  slope : EqOn (r.d (ch.q y) - r.d (ch.p y)) (ch.t y • v) M.times
  cost : Cost M.lo M.a M.P r.w v 1
  hum : ch.t y = 0 → (r.S.plus (r.d (ch.p y))).Hum M.lo M.times v

/-- Also high regularity and cost. -/
structure Full (y : Y) (v : Delta) : Prop extends M.Tag ch r y v where
  cd : v.Class M.out M.times
  high : Cost M.out M.a M.P r.w v 1

/-- Target disk, with low uniqueness. -/
structure Stable : Prop where
  valid : r.S.Valid M.k M.times
  play : ∀ x, r.S.Plays M.k M.times (r.d x)
  unique {y v u} : M.Tag ch r y v → M.Tag ch r y u → EqOn v u M.times

/-- Source disk, with secant estimates. -/
structure Solid : Prop extends M.Stable ch r where
  cont : ∀ x, Hearken M.k M.times (𝓝 x) r.d (r.d x)
  cont' : Continuous r.g
  read : ∀ y ∈ ch.punct, hear M.m M.a (r.cut ch y) = r.g y
  cost : ∀ y ∈ ch.punct, Cost M.k M.a M.P r.w (r.cut ch y) 1

/-! ## Compactness of genuine secants -/

/-- A test of convergence for secants. -/
structure Test (y : Y) (L : Filter ι) (R : ι → Take X Y n) (z : ι → Y) : Prop where
  target : M.Stable ch r
  source : ∀ᶠ i in L, M.Solid ch (R i) ∧ z i ∈ ch.punct
  conv : Converge M.k L (fun i => (R i).S) r.S M.times
  weight : ∀ j, Tendsto (fun i => (R i).w j) L (𝓝 (r.w j))
  left : Hearken M.k M.times L (fun i => (R i).d (ch.p (z i))) (r.d (ch.p y))
  right : Hearken M.k M.times L (fun i => (R i).d (ch.q (z i))) (r.d (ch.q y))
  scalar : Tendsto (ch.t ∘ z) L (𝓝 (ch.t y))
  read : Tendsto (fun i => (R i).g (z i)) L (𝓝 (r.g y))

variable {M ch r}
variable {y : Y} {L : Filter ι} {R : ι → Take X Y n} {z : ι → Y} {v : Delta}

theorem Tag.cut (h : M.Tag ch r y v) (hy : y ∈ ch.punct) :
    EqOn (r.cut ch y) v M.times :=
  wavelet_eq hy h.slope

namespace Test

theorem mono (h : M.Test ch r y L R z) {K : Filter ι} (s : K ≤ L) :
    M.Test ch r y K R z :=
  ⟨h.target, h.source.filter_mono s, h.conv.reindex (tendsto_id.mono_left s),
   fun j => (h.weight j).mono_left s, h.left.mono_left s, h.right.mono_left s,
   h.scalar.mono_left s, h.read.mono_left s⟩

theorem pair (h : M.Test ch r y L R z) (hy : ch.t y = 0) :
    PairTest M.k L M.c r.S (r.d (ch.p y)) (fun i => (R i).S)
      (fun i => (R i).d (ch.p (z i))) (fun i => (R i).d (ch.q (z i))) := by
  refine ⟨h.target.valid, h.target.play _, h.source.mono fun _ g =>
    ⟨g.1.valid, g.1.play _, g.1.play _⟩, h.conv, h.left, ?_⟩
  rw [ch.same y hy]
  exact h.right

theorem full [L.NeBot] (h : M.Test ch r y L R z)
    (hv : Hearken M.out M.times L (fun i => (R i).cut ch (z i)) v) :
    M.Full ch r y v := by
  have hk : 2 ≤ M.out := le_trans (by decide) M.min_out
  have cost := (hv.mono M.sub).cost M.period (h.source.mono fun _ g =>
    (g.1.cost _ g.2).of_le M.out_le) h.weight
  refine ⟨⟨?_, ?_, cost.of_le M.lo_le_out, ?_⟩, hv.cd, cost⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hv.hear (by omega) _ M.seam_mem)
      h.read (h.source.mono fun _ g => g.1.read _ g.2)
  · have hd := (h.right.sub h.left).congr_lhs (g := fun i =>
      ch.t (z i) • (R i).cut ch (z i)) isOpen_Iio (by
        filter_upwards [h.source] with i g
        rw [Take.cut, wavelet, smul_inv_smul₀ g.2]
        exact fun _ _ => rfl)
    exact hd.unique (hv.smul h.scalar)
  · intro hy
    have ht : SecantStep L (ch.t ∘ z) :=
      ⟨h.source.mono fun _ g => g.2, hy ▸ h.scalar⟩
    have hum := hum_of_limit hk ((h.target.play _).of_le M.out_le)
      (h.conv.of_le M.out_le) (h.left.of_le M.out_le) ht hv (h.source.mono fun _ g =>
        ⟨(g.1.play _).of_le M.out_le, (g.1.play _).of_le M.out_le⟩)
    exact hum.of_le M.lo_le_out

variable [WaveSmoothAPI] [FinitePropagation]

theorem compact {p : Ultrafilter ι} (h : M.Test ch r y p R z) :
    ∃ v, Hearken M.out M.times p (fun i => (R i).cut ch (z i)) v := by
  by_cases hy : ch.t y = 0
  · exact (h.pair hy).compact M.room M.min_out M.length
      (h.source.mono fun _ g => ⟨g.2, (g.1.cost _ g.2).1⟩)
  · exact ⟨r.cut ch y, ((h.right.sub h.left).smul (h.scalar.inv₀ hy)).of_le M.out_le⟩

variable [L.NeBot]

theorem exists_full (h : M.Test ch r y L R z) : ∃ v, M.Full ch r y v := by
  have g := h.mono (Ultrafilter.of_le L)
  obtain ⟨v, hv⟩ := g.compact
  exact ⟨v, g.full hv⟩

theorem limit (h : M.Test ch r y L R z) (hv : M.Tag ch r y v) :
    Hearken M.out M.times L (fun i => (R i).cut ch (z i)) v := by
  apply Hearken.of_ultrafilter
  intro p hp
  have g := h.mono hp
  obtain ⟨u, hu⟩ := g.compact
  exact hu.congr_rhs isOpen_Iio (h.target.unique (g.full hu).toTag hv)

end Test

/-! ## Extension for one disk -/

namespace Solid

theorem test (h : M.Solid ch r) (y : Y) :
    M.Test ch r y (𝓝[ch.punct] y) (fun _ => r) id :=
  ⟨h.toStable, (eventually_mem_nhdsWithin.mono fun _ hz => ⟨h, hz⟩), h.valid.converge,
   fun _ => tendsto_const_nhds,
   (h.cont _).reindex ((ch.cp.tendsto y).mono_left nhdsWithin_le_nhds),
   (h.cont _).reindex ((ch.cq.tendsto y).mono_left nhdsWithin_le_nhds),
   (ch.ct.tendsto y).mono_left nhdsWithin_le_nhds,
   (h.cont'.tendsto y).mono_left nhdsWithin_le_nhds⟩

variable [WaveSmoothAPI] [FinitePropagation]

theorem within (h : M.Solid ch r) (hv : M.Tag ch r y v) :
    Hearken M.out M.times (𝓝[ch.punct] y) (r.cut ch) v :=
  haveI := ch.neBot y
  (h.test y).limit hv

theorem slope_cont (h : M.Solid ch r) {u : Y → Delta}
    (hu : ∀ y, M.Tag ch r y (u y)) (y : Y) :
    Hearken M.out M.times (𝓝 y) u (u y) := by
  refine (h.within (hu y)).fill isOpen_Iio fun B hB => ?_
  filter_upwards [eventually_nhdsWithin_iff.mp hB |>.eventually_nhds] with z hz
  exact ⟨Y, _, id, ch.neBot z, eventually_nhdsWithin_iff.mpr hz, h.within (hu z)⟩

theorem extend (h : M.Solid ch r) : ∃ u : Y → Delta, ∀ y, M.Full ch r y (u y) :=
  Classical.skolem.mp fun y =>
    haveI := ch.neBot y
    (h.test y).exists_full

end Solid

/-! ## Varying disks -/

variable (M ch r L R) in
/-- Convergence of the disks and reading slopes; want to deduce
convergence of the disk slopes as well. -/
structure Run : Prop where
  target : M.Stable ch r
  source : ∀ᶠ i in L, M.Solid ch (R i)
  conv : Converge M.k L (fun i => (R i).S) r.S M.times
  weight : ∀ j, Tendsto (fun i => (R i).w j) L (𝓝 (r.w j))
  delta : ∀ x, Hearken M.k M.times (L ×ˢ 𝓝 x)
    (fun z => (R z.1).d z.2) (r.d x)
  read : ∀ y, Tendsto (fun z => (R z.1).g z.2) (L ×ˢ 𝓝 y) (𝓝 (r.g y))

theorem Run.test (h : M.Run ch r L R) (y : Y) :
    M.Test ch r y (L ×ˢ 𝓝[ch.punct] y) (R ∘ Prod.fst) Prod.snd := by
  have ht : Tendsto Prod.snd (L ×ˢ 𝓝[ch.punct] y) (𝓝 y) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact
    ⟨h.target, h.source.prod_mk eventually_mem_nhdsWithin, h.conv.reindex tendsto_fst,
     fun j => (h.weight j).comp tendsto_fst,
     (h.delta _).reindex (tendsto_fst.prodMk ((ch.cp.tendsto y).comp ht)),
     (h.delta _).reindex (tendsto_fst.prodMk ((ch.cq.tendsto y).comp ht)),
     (ch.ct.tendsto y).comp ht,
     (h.read y).comp (tendsto_fst.prodMk ht)⟩

/-- Joint slope convergence, recovering any lower-order target tags. -/
theorem Run.slope [WaveSmoothAPI] [FinitePropagation] [L.NeBot]
    (h : M.Run ch r L R) (hv : M.Tag ch r y v) {u : ι → Y → Delta}
    (hu : ∀ᶠ i in L, ∀ y, M.Tag ch (R i) y (u i y)) :
    Hearken M.out M.times (L ×ˢ 𝓝 y) (fun z => u z.1 z.2) v := by
  have := ch.neBot y
  refine ((h.test y).limit hv).fill isOpen_Iio fun B hB => ?_
  obtain ⟨A, hA, C, hC, hAC⟩ := mem_prod_iff.mp hB
  have hA' : ∀ᶠ i in L, i ∈ A := hA
  filter_upwards [((hA'.and h.source).and hu).prod_mk
      (eventually_nhdsWithin_iff.mp hC).eventually_nhds] with ⟨i, z⟩ ⟨⟨⟨hi, hs⟩, ht⟩, hz⟩
  refine ⟨Y, _, Prod.mk i, ch.neBot z, ?_, hs.within (ht z)⟩
  exact mem_of_superset (eventually_nhdsWithin_iff.mpr hz) fun _ hx => hAC ⟨hi, hx⟩

/-! ## Getting the hypotheses from solver data -/

variable {ρ C β : ℝ}

theorem stable [FinitePropagation]
    (hs : r.S.Valid M.k M.times) (hp : ∀ x, r.S.Plays M.k M.times (r.d x))
    (hb : Booth M.lo M.a M.P r.S r.w M.m ρ C)
    (hc : ∀ x, Cost M.lo M.a M.P r.w (r.d x) ρ) :
    M.Stable ch r := by
  refine ⟨hs, hp, ?_⟩
  intro y v u hv hu
  by_cases hy : y ∈ ch.punct
  · exact (hv.cut hy).symm.trans (hu.cut hy)
  · have he : ch.t y = 0 := not_ne_iff.mp hy
    have hd := hp (ch.p y)
    exact hb.same ⟨(hd.of_le M.lo_le).mono M.sub, hc _⟩ M.sub
      ((hd.valid hs).of_le M.lo_le)
      (hv.hum he) hv.cost (hu.hum he) hu.cost (hv.read.trans hu.read.symm)

abbrev hi (M : Mixer F n) := M.k + 200

theorem hi_le (M : Mixer F n) : M.k ≤ M.hi := Nat.le_add_right ..

theorem k_min (M : Mixer F n) : 10 ≤ M.k := M.min.trans M.lo_le

/-- Data for a new disk. High plays throughout; cost through slot.
Low booth (for uniqueness); also high booth (for the secant
estimate, with room to lose derivatives). -/
structure Session (M : Mixer F n) (ch : Chords X Y)
    (r : Take X Y n) (f : X → V n) (ρ C : ℝ) : Prop where
  valid : r.S.Valid M.hi M.times
  play : ∀ x, r.S.Plays M.hi M.times (r.d x)
  cost : ∀ x, Cost M.hi M.a M.P r.w (r.d x) ρ
  read : ∀ x, hear M.m M.a (r.d x) = f x
  notes : Notes ch f r.g
  vol : ∀ y, C * ‖r.g y‖ ≤ 1
  low : Booth M.lo M.a M.P r.S r.w M.m ρ C
  high : Booth M.hi M.a M.P r.S r.w M.m ρ C

namespace Session

variable {f : X → V n} (h : M.Session ch r f ρ C)
include h

theorem here (x : X) : PlaysAt M.hi M.a M.P r.S r.w (r.d x) ρ :=
  ⟨(h.play x).mono M.sub, h.cost x⟩

theorem stable [FinitePropagation] : M.Stable ch r :=
  Mixer.stable (h.valid.of_le M.hi_le) (fun x => (h.play x).of_le M.hi_le) h.low
    (fun x => (h.cost x).of_le (M.lo_le.trans M.hi_le))

theorem estimate (x x' : X) :
    Cost (M.hi-100) M.a M.P r.w (r.d x - r.d x') (C * ‖f x - f x'‖) := by
  rw [← h.read, ← h.read]
  exact h.high.estimate (h.here x) (h.here x')

theorem ancient (x : X) :
    Hearken (M.hi-100) (slot M.a) (𝓝 x) r.d (r.d x) := by
  have hc (x) := (h.here x).plays.cd.of_le (Nat.sub_le M.hi 100)
  have ht : Tendsto (fun y => C * ‖f y - f x‖) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (((h.notes.cont.tendsto x).sub_const (f x)).norm.const_mul C)
  refine Hearken.of_sub ?_ (.const (hc x))
  exact .of_bound ht isOpen_Iio (.of_forall fun y => ⟨(hc y).sub (hc x), (h.estimate y x).cap⟩)

theorem cont [FinitePropagation] [WaveSmoothAPI] (x : X) :
    Hearken M.k M.times (𝓝 x) r.d (r.d x) := by
  have l := Nat.sub_le M.hi 100
  have hv := h.valid.of_le l
  have hw : Window (M.hi-100) (𝓝 x) (M.a+2) M.c r.S (r.d x) (fun _ => r.S) r.d :=
    ⟨M.length, hv, (h.play x).of_le l, .of_forall fun _ => hv,
     .of_forall fun _ => ((h.play _).of_le l).mono M.sub, hv.converge, h.ancient x⟩
  exact hw.far (by unfold hi; omega) M.k_min
    (.of_forall fun y => (h.play y).of_le M.hi_le)

theorem cut_read (hy : y ∈ ch.punct) :
    hear M.m M.a (r.cut ch y) = r.g y := by
  have hd (x) := (h.play x).cd.of_le (show 1 ≤ M.hi by unfold hi; omega)
  rw [Take.cut, wavelet, hear_smul M.m ((hd _).sub (hd _)) _ M.seam_mem,
      hear_sub M.m (hd _) (hd _) M.seam_mem, h.read, h.read, h.notes.slope,
      inv_smul_smul₀ hy]

theorem cut_cost (hy : y ∈ ch.punct) :
    Cost M.k M.a M.P r.w (r.cut ch y) 1 := by
  have hd (x) := (h.here x).plays.cd.of_le (Nat.sub_le M.hi 100)
  have hc := (h.estimate (ch.q y) (ch.p y)).smul ((hd _).sub (hd _)) M.period (ch.t y)⁻¹
  rw [mul_left_comm, ← norm_smul, h.notes.slope, inv_smul_smul₀ hy] at hc
  exact (hc.weaken h.high.weight (h.vol y)).of_le (by unfold hi; omega)

theorem solid [FinitePropagation] [WaveSmoothAPI] : M.Solid ch r :=
  ⟨h.stable, h.cont, h.notes.cont', fun _ => h.cut_read, fun _ => h.cut_cost⟩

theorem zero [FinitePropagation] (x : X) (hx : f x = 0) :
    EqOn (r.d x) 0 M.times :=
  (h.play x).unique h.valid (by unfold hi; omega) (plays_zero h.valid)
    (h.high.zero (h.here x) ((h.read _).trans hx))

theorem detected [FinitePropagation] (hy : ch.t y = 0)
    (hv : M.Tag ch r y v) (t : ℝ) (hz : EqOn v 0 (Iio t)) :
    r.g y = 0 := by
  have he := (hv.hum hy).forward (((h.play _).valid h.valid).of_le
    (M.lo_le.trans M.hi_le)) (le_trans (by decide) M.min) hz
  rw [← hv.read, hear_congr M.m he isOpen_Iio M.seam_mem, hear_zero]

end Session

/-! ## Individual and moving conclusions -/

theorem Session.album [Reduced.ReducedAPI] [FinitePropagation] [WaveSmoothAPI]
    [Panel] [Cold.API] [Snout.PreparedAPI]
    {f : X → V n} (h : M.Session ch r f ρ C)
    {u : Y → Delta} (hu : ∀ y, M.Full ch r y (u y))
    {W : Speaker} (hw : W.Station M.out M.P β)
    (hv : r.S.Vac M.times)
    (ha : r.S.Asym M.out M.P W)
    (ht : ∃ D : ℝ, 0 < D ∧ ∀ᶠ ℓ in atBot, r.w ℓ = D * pulse M.P β ℓ) :
    r.S.Album M.out M.c β ch r.d u := by
  obtain ⟨D, hD, hb⟩ := ht
  have l := M.out_le.trans M.hi_le
  have hd : Fade M.out β r.d :=
    Fade.of_cost M.period hw.pos.le hD.le (hb.mono fun _ e => e.le)
      (fun x => (h.cost x).of_le l)
  have hk := h.low.level.trans M.lo_le_out
  have hs : r.S.Baseline M.out M.c := ⟨h.valid.of_le l, hv⟩
  have he (x) := ((h.play x).of_le l).emits hw hs ha hk (hd.singleton x)
  exact
    ⟨⟨he, fun x => (h.cont x).of_le M.out_le, hd⟩,
     h.solid.slope_cont (fun y => (hu y).toTag),
     Fade.of_cost M.period hw.pos.le hD.le (hb.mono fun _ e => e.le)
       (fun y => (hu y).high), fun y => (hu y).slope⟩

end Mixer

theorem follow {k l : ℕ} {P a c C : ℝ} {w : ℕ → ℤ → ℝ}
    {d : X → Delta} {e : ℕ → X → Delta}
    (hp : 0 < P) (hl : l ≤ k)
    (hw : ∃ b, 0 < b ∧ ∀ i j, j ≤ 0 → w i j ≤ pulse P b j)
    (conv : ∀ x, Hearken k (Iio c) (atTop ×ˢ 𝓝 x) (fun z => e z.1 z.2) (d x))
    (ctrl : ∀ᶠ i in atTop, ∀ x, (e i x).Class k (slot a) ∧ Cost k a P (w i) (e i x) C) :
    Follow l P c d e := by
  refine ⟨fun s hs x x₀ hx => ((conv x₀).of_le hl).reindex (hs.prodMk hx), ?_⟩
  intro s hs x j hj
  obtain ⟨b, hb, hw⟩ := hw
  have h := moving hp hb (fun i => hw (s i))
    ((hs.eventually ctrl).mono fun i hi => hi (x i)) ((seam hp).comp hj)
  exact h.of_le hl

end

/-!
# 3. Response and restoration

Here we read old emissions at an early seam, make new ones to
prescribed readings, reap a regularity gain by low-order uniqueness,
and use finite continuation. This combines with secant convergence
and gives the C¹ response theorem.

See also PRS "Emission lemma" and "Change of terminal seam".
-/

section
open _root_.Set _root_.Filter EAlg Micro Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground Snout
open PDE (FinitePropagation WaveSmoothAPI)
open EAlg.Reduced (ReducedAPI)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F : Submodule ℝ (Phase (Ten ℝ))} {n : ℕ}

/-- Notation for the requested conclusion. -/
abbrev Reply (k l : ℕ) (P c a β : ℝ) (m : Cold.Mic F n) (ch : Chords X Y)
    (d : X → Delta) (v : Y → Delta) (A : ℕ → Speaker)
    (f : ℕ → X → V n) (g : ℕ → Y → V n) :=
  ∃ (e : ℕ → X → Delta) (u : ℕ → Y → Delta),
    Follow k P c d e ∧ Follow k P c v u ∧
    ∀ᶠ i in atTop,
      (A i).Album l c β ch (e i) (u i) ∧
      (∀ x, hear m a (e i x) = f i x) ∧
      (∀ y, hear m a (u i y) = g i y) ∧
      (∀ x, f i x = 0 → EqOn (e i x) 0 (Iio c)) ∧
      (∀ y, ch.t y = 0 → ∀ t, EqOn (u i y) 0 (Iio t) → g i y = 0)

namespace Mixer

variable (M : Mixer F n)

/-! We use:
* top: baselines, ancient solver
* rich: its output
* strong: convergence of ancient solves
* mid: after old regularity restoration
* hi: after new continuation
* k: high convergence
* out: after slope extension
* lo: fits the old disk. -/

abbrev top := M.hi + 500
abbrev rich := M.hi + 400
abbrev strong := M.hi + 300
abbrev mid := M.hi + 200

theorem high : M.hi ≤ M.top := Nat.le_add_right ..
theorem low : M.lo ≤ M.top := M.lo_le.trans (M.hi_le.trans M.high)

/-- New booth levels, plus reading budget. -/
structure Service (A : Speaker) (w : ℤ → ℝ) (ρ C : ℝ)
    (f : X → V n) (g : Y → V n) : Prop where
  low : Booth M.lo M.a M.P A w M.m ρ C
  high : Booth M.hi M.a M.P A w M.m ρ C
  full : Booth M.top M.a M.P A w M.m ρ C
  room : ∀ x, ‖f x‖ ≤ ρ
  level : ∀ x, C * ‖f x‖ ≤ ρ
  vol : ∀ y, C * ‖g y‖ ≤ 1

end Mixer

/-- Data and hypotheses with seam fixed. Old album and estimates at low
level. On every new baseline (eventually), solvability and estimates
at several levels via the adiabatic theory remain available.
Everything that follows through `Book.reply` is at a fixed seam.
The weights play little role: we pass them to limits on the ancient end,
and at the end use the tail equality for vacuum and decay
(together with the uniform bound for moving-window convergence). -/
structure Book (M : Mixer F n) (ch : Chords X Y) where
  T : ℝ
  ρ : ℝ
  C : ℝ
  S : Speaker
  A : ℕ → Speaker
  d : X → Delta
  v : Y → Delta
  f : ℕ → X → V n
  g : ℕ → Y → V n
  W : Speaker
  β₀ : ℝ
  β : ℝ
  w₀ : ℤ → ℝ
  w : ℕ → ℤ → ℝ
  trim : M.c < T
  old : S.Baseline M.top T
  album : S.Album M.lo T β₀ ch d v
  booth : Booth M.lo M.a M.P S w₀ M.m ρ C
  dCost : ∀ x, Cost M.lo M.a M.P w₀ (d x) ρ
  vCost : ∀ y, Cost M.lo M.a M.P w₀ (v y) 1
  collar : ∀ z : V 4, z 0 ∈ slot M.a → ∀ y, ‖y‖ ≤ ρ →
    Reduced.Good (S.u.uncurry z + y)
  new : ∀ i, (A i).Baseline M.top T
  base : Converge M.top atTop A S (Iio T)
  service : ∀ᶠ i in atTop, M.Service (A i) (w i) ρ C (f i) (g i)
  notes : ∀ i, Notes ch (f i) (g i)
  val : TendstoUniformly f (fun x => hear M.m M.a (d x)) atTop
  slope : TendstoUniformly g (fun y => hear M.m M.a (v y)) atTop
  weight : ∀ j, Tendsto (fun i => w i j) atTop (𝓝 (w₀ j))
  bound : ∃ b, 0 < b ∧ ∀ i j, j ≤ 0 → w i j ≤ pulse M.P b j
  tail : ∀ i, ∃ D, 0 < D ∧ ∀ᶠ j in atBot, w i j = D * pulse M.P β j
  station : W.Station M.top M.P β
  asym : ∀ i, (A i).Asym M.top M.P W

namespace Book

variable {M : Mixer F n} {ch : Chords X Y} (b : Book M ch)
variable {e : ℕ → X → Delta}

theorem joint {G : Type} [UniformSpace G] {f : X → G} {g : ℕ → X → G}
    (h : TendstoUniformly g f atTop) (hc : Continuous f) (x : X) :
    Tendsto (fun z => g z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
  ((hc.tendsto x).comp tendsto_snd).congr_uniformity fun _ hu =>
    (tendsto_fst.eventually (h _ hu)).mono fun _ hg => hg _

theorem short : M.times ⊆ Iio b.T := Iio_subset_Iio b.trim.le
theorem sub : slot M.a ⊆ Iio b.T := M.sub.trans b.short

theorem low : b.S.Baseline M.lo b.T := b.old.of_le M.low

theorem old_notes :
    Notes ch (fun x => hear M.m M.a (b.d x)) (fun y => hear M.m M.a (b.v y)) :=
  b.album.notes (le_trans (by decide) M.min) M.m (b.short M.seam_mem)

theorem low_play [ReducedAPI] (x : X) : b.S.Plays M.lo (Iio b.T) (b.d x) :=
  (b.album.disk.emits x).plays b.low.valid b.low.vac isOpen_Iio (le_trans (by decide) M.min)

/-! ## The ancient solve -/

structure Short (i : ℕ) (x : X) (u : Delta) : Prop where
  here : PlaysAt M.rich M.a M.P (b.A i) (b.w i) u b.ρ
  read : hear M.m M.a u = b.f i x

def Samples (e : ℕ → X → Delta) : Prop :=
  ∀ᶠ i in atTop, ∀ x, b.Short i x (e i x)

theorem solve : ∃ e, b.Samples e := by
  refine Eventually.choice (b.service.mono fun i h => Classical.skolem.mp fun x => ?_)
  obtain ⟨u, g, p⟩ := h.full.solve _ (h.room x)
  exact ⟨u, g.weaken (by unfold Mixer.rich Mixer.top; omega) h.full.weight (h.level x), p⟩

theorem strong : M.strong ≤ M.top := by unfold Mixer.strong Mixer.top; omega

variable {b}

theorem Short.congr {i : ℕ} {x : X} {u v : Delta}
    (h : b.Short i x u) (he : EqOn u v (slot M.a)) : b.Short i x v := by
  have hv := ((b.new i).valid.of_le
    (show M.rich ≤ M.top by unfold Mixer.rich Mixer.top; omega)).mono b.sub
  exact ⟨⟨h.here.plays.congr hv isOpen_Iio he, h.here.cost.congr M.period he⟩,
    (hear_congr M.m he.symm isOpen_Iio (slot_mem _)).trans h.read⟩

namespace Samples

variable [ReducedAPI]

/-- Compactness, then low uniqueness give convergence — through
orders higher than the regularity given for old emissions. -/
theorem ancient (h : b.Samples e) (x : X) :
    Hearken M.strong (slot M.a) (atTop ×ˢ 𝓝 x) (fun z => e z.1 z.2) (b.d x) := by
  apply Hearken.of_ultrafilter
  intro p hp
  have ht := tendsto_fst.mono_left hp
  have he : ∀ᶠ z in (p : Filter (ℕ × X)), b.Short z.1 z.2 (e z.1 z.2) :=
    (ht.eventually h).mono fun z g => g z.2
  have gap : M.strong+1 ≤ M.rich := by unfold Mixer.strong Mixer.rich; omega
  have lo : M.lo ≤ M.strong :=
    M.lo_le.trans (M.hi_le.trans (Nat.le_add_right ..))
  have lr := lo.trans ((Nat.le_succ _).trans gap)
  obtain ⟨u, hu⟩ := Hearken.ascoli (k := M.strong) isOpen_Iio (he.mono fun _ g =>
    ⟨g.here.plays.cd.of_le gap, (g.here.cost.of_le gap).cap⟩)
  have hq := hu.of_le lo
  have cost := hq.cost M.period (he.mono fun _ g => g.here.cost.of_le lr)
    (fun j => (b.weight j).comp ht)
  have ref := b.low.valid.mono b.sub
  have conv := ((b.base.of_le M.low).mono b.sub).reindex ht
  have play := conv.plays ref (le_trans (by decide) M.min) hq
    (fun _ hz => b.collar _ hz _ (cost.eval hz)) (he.mono fun _ g => g.here.plays.of_le lr)
  have listen := hq.hear (le_trans (by decide) M.min) M.m (slot_mem _)
  have hear := tendsto_nhds_unique_of_eventuallyEq listen
    ((joint b.val b.old_notes.cont x).mono_left hp) (he.mono fun _ g => g.read)
  exact hu.congr_rhs isOpen_Iio
    (b.booth.unique ⟨play, cost⟩ ⟨(b.low_play x).mono b.sub, b.dCost x⟩ hear)

/-! ## Longer windows -/

variable [Persist]

theorem restored (h : b.Samples e) (x : X) :
    b.S.Plays M.mid (Iio b.T) (b.d x) :=
  let g := (b.low_play x).of_le (show 12 ≤ M.lo from le_trans (by decide) b.booth.level)
  g.endure (b.old.valid.of_le strong) (h.ancient x).cd
    (by unfold Mixer.mid Mixer.strong; omega)

theorem window (h : b.Samples e) (x : X) {c : ℝ} (h₁ : M.c ≤ c) (h₂ : c ≤ b.T) :
    Window M.mid (atTop ×ˢ 𝓝 x) (M.a+2) c b.S (b.d x)
      (fun z => b.A z.1) (fun z => e z.1 z.2) := by
  have l : M.mid ≤ M.strong := by unfold Mixer.mid Mixer.strong; omega
  have l' := l.trans strong
  have l'' : M.mid ≤ M.rich := by unfold Mixer.mid Mixer.rich; omega
  have s := Iio_subset_Iio h₂
  exact ⟨M.length.trans_le h₁, (b.old.valid.of_le l').mono s, (h.restored x).mono s,
    .of_forall fun _ => ((b.new _).valid.of_le l').mono s,
    (tendsto_fst.eventually h).mono fun _ g => (g _).here.plays.of_le l'',
    ((b.base.of_le l').mono s).reindex tendsto_fst, (h.ancient x).of_le l⟩

end Samples

/-- Continue samples through the trimmed interval. -/
structure Long (b : Book M ch) (i : ℕ) (x : X) (u : Delta) : Prop where
  sample : b.Short i x u
  play : (b.A i).Plays M.hi M.times u

def Tour (b : Book M ch) (e : ℕ → X → Delta) : Prop :=
  ∀ᶠ i in atTop, ∀ x, b.Long i x (e i x)

theorem Tour.samples (h : b.Tour e) : b.Samples e :=
  h.mono fun _ g x => (g x).sample

abbrev target (b : Book M ch) : Take X Y n :=
  ⟨b.S, b.w₀, b.d, fun y => hear M.m M.a (b.v y)⟩

abbrev page (b : Book M ch) (e : ℕ → X → Delta) (i : ℕ) : Take X Y n :=
  ⟨b.A i, b.w i, e i, b.g i⟩

theorem tag [ReducedAPI] (b : Book M ch) (y : Y) :
    M.Tag ch b.target y (b.v y) :=
  ⟨rfl, (b.album.slope y).mono b.short, b.vCost y, fun hy =>
    (b.album.tangent b.low (le_trans (by decide) M.min) hy).1.mono b.short⟩

theorem Tour.session (h : b.Tour e) :
    ∀ᶠ i in atTop, M.Session ch (b.page e i) (b.f i) b.ρ b.C := by
  filter_upwards [h, b.service] with i g s
  exact ⟨((b.new i).valid.of_le M.high).mono b.short, fun x => (g x).play,
    fun x => (g x).sample.here.cost.of_le (Nat.le_add_right ..),
    fun x => (g x).sample.read, b.notes i, s.vol, s.low, s.high⟩

variable [ReducedAPI] [Persist] [WaveSmoothAPI] [FinitePropagation]

theorem extend [PanelAPI] [CompactSpace X] (b : Book M ch) : ∃ e, b.Tour e := by
  obtain ⟨e, h⟩ := b.solve
  have hm : M.hi+12 ≤ M.mid := by unfold Mixer.mid; omega
  have he (x : X) : ∀ᶠ z in atTop ×ˢ 𝓝 x, ∃ u, b.Long z.1 z.2 u := by
    have hw := (h.window x b.trim.le le_rfl).extendsTo hm
      (M.k_min.trans M.hi_le) M.length.le b.trim
    filter_upwards [hw, tendsto_fst.eventually h] with z ⟨u, hp, he⟩ g
    exact ⟨u, (g _).congr he.symm, hp⟩
  have uniform := on_product isCompact_univ (fun i x => ∃ u, b.Long i x u)
    (fun _ _ _ ht x _ hx => (ht.prodMk hx).eventually (he x))
  exact Eventually.choice (uniform.mono fun i g => Classical.skolem.mp fun x => g x trivial)

/-! ## Putting in slopes -/

theorem Tour.run (h : b.Tour e) :
    M.Run ch b.target atTop (b.page e) := by
  have l := M.hi_le.trans M.high
  have l' : M.k ≤ M.mid := M.hi_le.trans (Nat.le_add_right ..)
  have valid := (b.old.valid.of_le l).mono b.short
  have play (x) := ((h.samples.restored x).of_le l').mono b.short
  refine ⟨Mixer.stable valid play b.booth b.dCost, h.session.mono (fun _ g => g.solid),
    (b.base.of_le l).mono b.short, b.weight, fun x => ?_, joint b.slope b.old_notes.cont'⟩
  exact (h.samples.window x le_rfl b.trim.le).far
    (by unfold Mixer.mid Mixer.hi; omega) M.k_min
    ((tendsto_fst.eventually h).mono fun _ g => (g _).play.of_le M.hi_le)

theorem reply [CompactSpace X] [PanelAPI] [Panel] [Cold.API] [PreparedAPI]
    (b : Book M ch) {k l : ℕ} (hk : k ≤ M.out) (hl : l ≤ M.out) :
    Reply k l M.P M.c M.a b.β M.m ch b.d b.v b.A b.f b.g := by
  obtain ⟨e, h⟩ := b.extend
  have run := h.run
  obtain ⟨u, hu⟩ := Eventually.choice (run.source.mono fun _ g => g.extend)
  have tags := hu.mono (show ∀ i, _ → ∀ y, M.Tag ch (b.page e i) y (u i y) from
    fun _ g y => (g y).toTag)
  refine ⟨e, u, ?_, ?_, ?_⟩
  · exact follow M.period (hk.trans M.out_le) b.bound run.delta
      (h.session.mono fun _ g x =>
        ⟨(g.here x).plays.cd.of_le M.hi_le, (g.cost x).of_le M.hi_le⟩)
  · have slope (y) := run.slope (b.tag y) tags
    exact follow M.period hk b.bound slope (hu.mono fun _ g y =>
      ⟨(g y).cd.mono M.sub, (g y).high⟩)
  · have hi := (M.out_le.trans M.hi_le).trans M.high
    filter_upwards [h.session, hu] with i s g
    have album := s.album g (b.station.of_le hi) ((b.new i).vac.mono b.short)
      ((b.asym i).of_le hi) (b.tail i)
    exact ⟨album.of_le hl, s.read, fun y => (g y).read, s.zero,
      fun y hy => s.detected hy (g y).toTag⟩

end Book

/-! ## Choosing the seam -/

theorem out_margin (H : ℕ) : H-10000 ≤ (H-1000)-100 := by
  rw [Nat.sub_sub]
  exact Nat.sub_le_sub_left (by decide) _

theorem allowance {ρ C : ℝ} (hr : 0 < ρ) (hc : 0 < C) :
    ∃ ε > 0, ε ≤ 1 ∧ ε + ε ≤ ρ ∧ C * (ε + ε) ≤ ρ ∧ C * (ε + ε) ≤ 1 := by
  let t := min (min 1 ρ) (min (ρ/C) (1/C))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t/2, by positivity, (half_le_self ht.le).trans
    ((min_le_left ..).trans (min_le_left ..)), ?_⟩
  rw [add_halves, mul_comm C]
  exact ⟨(min_le_left ..).trans (min_le_right ..),
    (le_div_iff₀ hc).mp ((min_le_right ..).trans (min_le_left ..)),
    (le_div_iff₀ hc).mp ((min_le_right ..).trans (min_le_right ..))⟩

theorem smaller {R : ℝ} (h : 0 < R) :
    ∀ᶠ t in atTop, 0 < t⁻¹ ∧ t⁻¹ ≤ R :=
  ((eventually_gt_atTop 0).mono fun _ ht => inv_pos.mpr ht).and
    (tendsto_inv_atTop_zero.eventually (ge_mem_nhds h))

theorem quiet {I : Type} {f : ℕ → I → V n} {g : I → V n} {ε : ℝ}
    (he : 0 < ε) (h : TendstoUniformly f g atTop) (hg : ∀ x, ‖g x‖ ≤ ε) :
    ∀ᶠ i in atTop, ∀ x, ‖f i x‖ ≤ ε + ε := by
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε he] with i hi x
  refine (norm_le_insert' _ (g x)).trans (add_le_add (hg x) ?_)
  rw [← dist_eq_norm, dist_comm]
  exact (hi x).le

variable [Panel] [PreparedAPI] [Cold.API] [FinitePropagation] [PanelAPI]
variable [WaveSmoothAPI] [Persist] [ReducedAPI]

theorem respond [CompactSpace X]
    {ch : Chords X Y} {d : X → Delta} {v : Y → Delta}
    {k H : ℕ} {P T c : ℝ} {W : unitInterval → Speaker} {β : unitInterval → ℝ}
    {S : Speaker} {A : ℕ → Speaker} {σ : ℕ → ℤ → unitInterval}
    (m : Cold.Mic ((W 0).Fast P (β 0)) n)
    (hk : 1000000 ≤ k) (hH : k ≤ H) (hc : c < T)
    (hw : Score H P W β) (hs : Swap H P T W S A σ)
    (hd : S.Album k T (β 0) ch d v)
    (hn : (W 0).rank P (β 0) = n) :
    ∀ᶠ j : ℤ in atBot, ∀ (f : ℕ → X → V n) (g : ℕ → Y → V n),
      (∀ i, Notes ch (f i) (g i)) →
      TendstoUniformly f (fun x => hear m (j * P) (d x)) atTop →
      TendstoUniformly g (fun y => hear m (j * P) (v y)) atTop →
      Reply (k-10000) (H-10000) P c (j*P) (β 1) m ch d v A f g := by
  let lo := k-2000
  let k' := H-1000
  let hi := k'+200
  let t := hi+500
  have hlo : 600000 ≤ lo := by omega
  have hll : lo ≤ H := by omega
  have ht : t ≤ H := by omega
  have station := hw.station 0
  have hp := station.P_pos
  -- Find common booth radius and constant, with room to stay
  -- in the domain of metric variables at the limit.
  have levels (l : ℕ) (hl : 600000 ≤ l) (hl' : l ≤ H) :
      ∀ᶠ C in atTop, ∀ᶠ j : ℤ in atBot, ∀ᶠ i in atTop,
        Booth l (j*P) P (A i) (meter P β σ i j) m C⁻¹ C := by
    obtain ⟨r, u, hr, _, h⟩ := booth_swap hw hs m hn hl hl'
    filter_upwards [smaller hr, eventually_ge_atTop u] with C ⟨h₁, h₂⟩ h₃
    exact h.mono fun _ hj => hj.mono fun _ b => b.weaken h₁ h₂ h₃
  obtain ⟨r₀, u₀, hr₀, hu₀, old⟩ := booth_still station m hn hs.old hs.oldAsym hlo hll
  obtain ⟨r, hr, safe⟩ := hs.oldAsym.collar hs.old station
  obtain ⟨C, low, high, full, ⟨hrho, h₀⟩, h₁, hu⟩ := ((levels lo hlo hll).and <|
    (levels hi (by omega) (by omega)).and <| (levels t (by omega) ht).and <|
    (smaller hr₀).and <| (smaller hr).and (eventually_ge_atTop u₀)).exists
  have hC := hu₀.trans_le hu
  obtain ⟨ε, hε, small, room, level, vol⟩ := allowance hrho hC
  have room' : ε ≤ C⁻¹ := (le_add_of_nonneg_right hε.le).trans room
  -- Seam choice; low-level cost on old emissions and slopes.
  have hdl := hd.of_le (show lo ≤ k from Nat.sub_le ..)
  have sd := (seam hp).eventually (hdl.disk.rate.small hp station.pos hε)
  have sv := (seam hp).eventually (hdl.rate.small hp station.pos hε)
  filter_upwards [(seam hp).eventually (eventually_lt_atBot (c-2)),
      old, safe, low, high, full, sd, sv] with j hj bo collar new lowHi allHi dc vc
  let M : Mixer _ n :=
    ⟨c, j*P, P, m, k', lo, lt_sub_iff_add_lt.mp hj, hp,
      le_trans (by decide) hlo, by omega⟩
  intro f g notes val slope
  have sub : slot (j*P) ⊆ Iio T := Iio_subset_Iio (M.length.trans hc).le
  have h1 : 1 ≤ lo := le_trans (by decide) hlo
  have qf := quiet hε val fun x =>
    (dc x).norm_hear h1 ((hdl.disk.listen x).cd.mono sub) m
  have qg := quiet hε slope fun y =>
    (vc y).norm_hear h1 ((hdl.listen y).cd.mono sub) m
  have service : ∀ᶠ i in atTop,
      M.Service (A i) (meter P β σ i j) C⁻¹ C (f i) (g i) := by
    filter_upwards [new, lowHi, allHi, qf, qg] with i hl hh ht hf hg
    exact ⟨hl, hh, ht, fun x => (hf x).trans room,
      fun x => (mul_le_mul_of_nonneg_left (hf x) hC.le).trans level,
      fun y => (mul_le_mul_of_nonneg_left (hg y) hC.le).trans vol⟩
  -- Now use the fixed-seam proof.
  obtain ⟨b, hb, bound⟩ := meter_bound σ hw
  let book : Book M ch :=
    ⟨T, C⁻¹, C, S, A, d, v, f, g, W 1, β 0, β 1, pulse P (β 0),
      fun i => meter P β σ i j,
      hc, hs.old.of_le ht, hdl, bo.weaken hrho h₀ hu,
      fun x => (dc x).weaken bo.weight room',
      fun y => (vc y).weaken bo.weight small,
      fun _ hz _ hy => collar _ hz _ (hy.trans h₁.2),
      fun i => (hs.new i).of_le ht, hs.converges.of_le ht, service,
      notes, val, slope, meter_fixed hw hs j, ⟨b, hb, fun i => bound i j⟩,
      fun i => meter_tail β hs i j, (hw.station 1).of_le ht,
      fun i => (hs.newAsym i).of_le ht⟩
  have hout := out_margin H
  exact book.reply ((Nat.sub_le_sub_right hH 10000).trans hout) hout

public theorem pitchProof : Pitch where
  fd hw hk := hw.fd (le_trans (by decide) hk)
  distinct m hk hw hs ha h hn := by
    obtain ⟨_, g⟩ := h.distinct hw m hn hs ha (le_trans (by decide) hk)
    exact g.mono fun _ f => ⟨f.1, fun y hy => (f.2 y hy).1⟩
  respond m := Speaker.respond m

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Speaker.pitchProof

/-!
# 4. Probe on emitting tangent vectors

For VI.D on immersion. Translate a nonzero tangent vector to ever
earlier seams. After normalization by its reading, the tangent estimate
lets us take a nonzero limit at the stationary speaker. This fast
variation gives a witness for the geometric probe:

* auxiliary uniqueness on fast vector fields at station;
* by gauge identity, the variation cannot then be pure gauge
  (with rim condition) via a fast field;
* apply the probe criterion, then go back via openness.

Thus we have a robustness statement already on the chamber.
-/

section
open _root_.Set _root_.Filter EAlg Ha WJ
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Ground hiding j1 j2
open EAlg.Reduced (ReducedAPI)
open PDE (FinitePropagation)
open G
open Micro (grid)

variable {S W : Speaker} {P β a b : ℝ} {k : ℕ} {z : V 4}

/-! ## Fast vector uniqueness -/

namespace Echo

/-- Supported solution to the vector-field wave equation with a fast rate. -/
structure Whir (S : Speaker) (β : ℝ) (T : Set ℝ) (u : Ground (V 4)) : Prop where
  cd : u.Class 40 T
  per : u.Per T
  supp : Supported T u
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : V 4, z 0 ∈ T →
    jnorm 40 u.uncurry z ≤ B * Real.exp (β * z 0)
  eqn : ∀ z : V 4, z 0 ∈ T →
    (Reduced.xw (S.state z)).resid (j2 u.uncurry z) = 0

namespace Whir
variable {u : Ground (V 4)}

theorem shift {T U : Set ℝ} (h : Whir S β T u) (s : MapsTo (· + a) U T) :
    Whir (S.advance a) β U (u.advance a) := by
  refine ⟨h.cd.advance s, fun _ ht => h.per _ (s ht), h.supp.advance s, ?_, fun z hz => ?_⟩
  · obtain ⟨B, hB, g⟩ := h.bound
    refine ⟨B * Real.exp (β * a), by positivity, fun z hz => ?_⟩
    rw [jnorm_advance]
    refine (g _ (s hz)).trans ?_
    change B * Real.exp (β * (z 0 + a)) ≤ _
    rw [add_comm, mul_add, Real.exp_add, ← mul_assoc]
  · rw [advance_state, advance_uncurry, j2_shift]
    exact h.eqn _ (s hz)

theorem span (t : ℝ) : Span (Iic t) := by
  obtain ⟨s, hs⟩ := exists_lt t
  exact ⟨convex_Iic _, s, hs.le, t, self_mem_Iic, hs.ne⟩

variable [RegAPI]

theorem wave (h : Whir S β (Iic 0) u) (hb : 0 < β) :
    ∃ C : ℝ, ∀ t ≤ 0, Wave 32 (Iic t) u (C * Real.exp (β * t)) := by
  obtain ⟨B, hB, g⟩ := h.bound
  obtain ⟨K, _, f⟩ := Iso_tri (E := V 4) 32
  norm_num only [Nat.cast_ofNat] at f
  refine ⟨K * B, fun t ht => ?_⟩
  have s := Iic_subset_Iic.mpr ht
  have cd := h.cd.mono s
  have cd1 := cd.of_le (show 1 ≤ 40 by decide)
  have i : Iso 40 (Iic t) u (B * Real.exp (β * t)) :=
    (Iso_jnorm_iff (span t) cd).mpr ⟨by positivity, fun z hz =>
      (g z (s hz)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hb.le)) hB)⟩
  have q := f (Iso_of_le i (by decide)) (fun _ hz => h.per _ (s hz))
  rw [mul_assoc]
  exact Wave_iff.mpr ⟨cd1, Tri_ws_zero q, Tri_ws_zero (Tri_dt q cd1 (span t))⟩

variable [Panel]

theorem trail (h : Whir S β (Iic 0) u) (hb : 0 < β) :
    S.xb.Trail hall 32 β u := by
  obtain ⟨C, g⟩ := h.wave hb
  have fits := (Panel.fits (span 0) (by norm_num) ⟨_, g 0 le_rfl⟩).mpr h.supp
  have cd := h.cd.of_le (show 2 ≤ 40 by decide)
  refine ⟨cd, fits, fun t ht x _ => ?_, C, fun t ht => (g t ht).pair _ self_mem_Iic⟩
  refine (Storm.mach_off (I := Ix) (Ground.curry (Reduced.xw ∘ S.state)) cd ht x).trans ?_
  rw [← uncurry_tx u.j2, uncurry_j2]
  exact h.eqn _ ht

/-- Fast vector uniqueness. -/
theorem zero [StabilityAPI] [FinitePropagation] (h : Whir W β (Iio 0) u)
    (hw : W.Station k P β) (hk : 500000 ≤ k) :
    EqOn u 0 (Iio 0) := by
  have tune := (hw.tuned hk).2.2
  have nt : W.xb.NoTrail hall 32 β :=
    (tune.post.zero_iff (by norm_num) (by norm_num [Machine.threshold])).mp hw.can.xb_zero
  -- Shift by -P for a closed half-line.
  have s : MapsTo (· + -P) (Iic 0) (Iio 0) :=
    fun _ ht => add_neg_of_nonpos_of_neg ht (neg_lt_zero.mpr hw.P_pos)
  have hp : W.Periodic (-P) := ⟨hw.periodic.u.neg, hw.periodic.p.neg⟩
  have hs := h.shift s
  rw [hp.advance] at hs
  have e := nt (hs.trail hw.pos)
  have e' : EqOn u 0 (Iio (-P)) := by
    intro t ht
    have ht' := (lt_neg_iff_add_neg.mp (show t < -P from ht)).le
    have a : u (t + P + -P) = 0 := e ht'
    rwa [add_neg_cancel_right] at a
  -- And propagate.
  have hv := hw.valid.mono (subset_univ (Iio 0))
  refine linear_forward (hv.of_le (by omega)) W.xb_a (hv.xb_cd (by omega))
    (h.cd.of_le (by decide)) ?_ e'
  rw [xb_lc]
  exact h.eqn

end Whir

/-! ## Zero extension of the vector field -/

variable {Y : V 4 → V 4}

theorem dom_open (a : ℝ) : IsOpen (Probe.dom a) :=
  (isOpen_Iio.preimage (continuous_apply 0)).inter
    (isOpen_Iio.preimage (continuous_rad.comp sp_cont))

def pad (Y : V 4 → V 4) : Ground (V 4) :=
  fun t x => if 0.12 < torRad x then 0 else PDE.periodize4 Y (tx t x)

theorem pad_supp (Y : V 4 → V 4) : Supported (Iio 0) (pad Y) :=
  fun _ _ _ hx => ite_eq_left (mem_outer.mp hx)

theorem pad_per (Y : V 4 → V 4) : (pad Y).Per (Iio 0) := by
  intro t ht x m
  have e : PDE.periodize4 Y (tx t (x + grid m)) = PDE.periodize4 Y (tx t x) :=
    PDE.perOn_periodize4 Y t ht x m
  unfold pad
  rw [torRad_per, e]

theorem pad_eq
    (h : ∀ z ∈ Probe.dom 0, 0.12 < rad (sp z) → Y z = 0) :
    EqOn (pad Y).uncurry Y (Probe.dom 0) := by
  intro z hz
  rw [uncurry, pad, tx_sp]
  split
  next hh => exact (h z hz (lt_of_lt_of_le hh (torRad_le _))).symm
  next => exact PDE.periodize4_eq Y ((norm_le_rad _).trans_lt (hz.2.trans (by norm_num)))

/-- A vector wave in the test class extends to the whole torus. -/
theorem whir
    (hs : S.Valid k univ)
    (hf : Probe.Fast β 0 Y 40)
    (hy : ∀ z ∈ Probe.dom 0, 0.12 < rad (sp z) → Y z = 0)
    (he : ∀ z ∈ Probe.dom 0, (Reduced.xw (S.state z)).resid (j2 Y z) = 0) :
    Whir S β (Iio 0) (pad Y) := by
  obtain ⟨B, hB⟩ := hf
  have pos := le_max_right B 0
  have ok (z : V 4) (ht : z 0 ∈ Iio 0) :
      ContDiffAt ℝ 40 (pad Y).uncurry z ∧
      jnorm 40 (pad Y).uncurry z ≤ max B 0 * Real.exp (β * z 0) ∧
      (Reduced.xw (S.state z)).resid (j2 (pad Y).uncurry z) = 0 := by
    rcases studio_split ht with hz | hx
    · obtain ⟨m, hm⟩ := studio_copy hz
      let r := tx 0 (grid m)
      have e : (pad Y).uncurry =ᶠ[𝓝 z] fun w => Y (w + r) := by
        have htend : Tendsto (· + r) (𝓝 z) (𝓝 (z + r)) :=
          (continuous_id'.add continuous_const).tendsto _
        filter_upwards [htend.eventually ((dom_open 0).eventually_mem hm),
          nhds_slab isOpen_Iio ht] with w hw hw'
        exact (grid_eq (pad_per Y) hw' m).symm.trans (pad_eq hy hw)
      obtain ⟨c, b⟩ := hB _ hm
      rw [jnorm_congr e, jnorm_comp_add_right, j2_congr e, j2_shift,
        (hs.translate isOpen_univ (mem_univ _) m).state]
      refine ⟨?_, (jnorm_le_iff.mpr b).trans ?_, he _ hm⟩
      · exact (c.comp z (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq e
      · simpa using mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.exp_pos (β * z 0)).le
    · have e := (pad_supp Y).eventually isOpen_Iio ht hx
      rw [jnorm_congr e, jnorm_zero_fun, j2_null e, ← LC.residL_apply, map_zero]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq e, mul_nonneg pos (Real.exp_pos _).le, rfl⟩
  exact ⟨fun _ ht _ => (ok _ ht).1, pad_per Y, pad_supp Y,
    ⟨_, pos, fun _ ht => (ok _ ht).2.1⟩, fun _ ht => (ok _ ht).2.2⟩

/-! ## Gauge identity and non-Lie test -/

def g (S : Speaker) : Probe.Field := mat ∘ S.phys

variable {v : Delta}

theorem vary (σ : ℝ) (u k : Ten ℝ) :
    Real.exp σ • fderiv ℝ Reduced.decode u k = mat (Reduced.vary σ u k) := by
  have dp : ContDiffAt ℝ 1 (Reduced.phys σ) u :=
    Reduced.phys_cd contDiffAt_const contDiffAt_id
  have dd : ContDiffAt ℝ 1 Reduced.decode u :=
    Reduced.decode_cd contDiffAt_id
  have p := mat.hasFDerivAt.comp u (dp.differentiableAt one_ne_zero).hasFDerivAt
  have d := (dd.differentiableAt one_ne_zero).hasFDerivAt.const_smul (Real.exp σ)
  rw [show mat ∘ Reduced.phys σ = _ from funext (Reduced.mat_phys σ)] at p
  rw [← Reduced.fderiv_phys]
  exact DFunLike.congr_fun (d.unique p) k

theorem vary_inj (σ : ℝ) (u : Ten ℝ) :
    Function.Injective (Reduced.vary σ u) := by
  intro x y e
  apply mv_inj (Reduced.lift_det u)
  exact smul_right_injective _ (Real.exp_ne_zero _) e

def humY (S : Speaker) (Y : V 4 → V 4) (z : V 4) :=
  Reduced.J (S.state z) (j1 Y z)

/-- In reduced variables the infinitesimal pullback has a prescribed
formula in terms of value and gradient of the field. -/
theorem humY_eq (hs : S.Valid 1 univ) (h : S.dphys v z = Probe.Lie (g S) Y z) :
    v.uncurry z = humY S Y z := by
  apply vary_inj (sigma z) (S.u.uncurry z)
  apply mat_injective
  rw [← vary, ← dphys, h]
  have hu := hs.cd.at (z := z) (mem_univ _)
  have hσ : ContDiffAt ℝ 1 sigma z := sigma_cd.contDiffAt
  have e : Reduced.vary (sigma z) (S.u.uncurry z) (humY S Y z) =
      lie (j1 S.phys z) (j1 Y z) :=
    Reduced.J_phys (p := S.env z) (hu.differentiableAt (by decide))
      (hσ.differentiableAt one_ne_zero) rfl _
  have hp : ContDiffAt ℝ 1 S.phys z := Reduced.phys_cd hσ hu
  rw [e, lie_j1 (hp.differentiableAt one_ne_zero)]
  rfl

theorem x_wave [ReducedAPI] (hs : S.Valid 2 univ)
    (hc : S.C =ᶠ[𝓝 z] 0) (ht : S.tone v z = 0)
    (hv : v.uncurry =ᶠ[𝓝 z] humY S Y)
    (hy : ContDiffAt ℝ 2 Y z) :
    (Reduced.xw (S.state z)).resid (j2 Y z) = 0 := by
  have hg := hs.good z (mem_univ _)
  have h1 := hs.of_le (show 1 ≤ 2 by decide)
  have e := Reduced.CJ (setting S z) (h1.pcd.at (mem_univ _))
    sigma_cd.contDiffAt (hs.cd.at (mem_univ _)) hg hy
  rw [show Reduced.constraint _ _ = S.C from rfl, hc.fderiv_eq, fderiv_zero,
    Pi.zero_apply, zero_apply, add_zero] at e
  rw [tone, j1_congr hv] at ht
  apply mv_inj hg.normX_det
  rw [Matrix.mulVec_zero]
  exact e.symm.trans ht

open Snout (arena)

/-- Candidate witness at a station. -/
structure Chime (W : Speaker) (β : ℝ) (v : Delta) : Prop where
  gauge : EqOn W.C 0 (Probe.dom 0)
  tone : EqOn (W.tone v) 0 (Probe.dom 0)
  cd : v.Class 51 arena
  supp : Supported arena v
  per : v.Per arena
  faint : Faint 51 β v
  nz : ¬ EqOn v 0 (Iio 0)

theorem Chime.heard (h : Chime W β v) : ¬ EqOn v.uncurry 0 (Probe.dom 0) := by
  intro e
  apply h.nz
  have he (z : V 4) (ht : z 0 ∈ Iio 0) : v.uncurry z = 0 := by
    have ht' : z 0 ∈ arena := (mem_Iio.mp ht).trans (by norm_num)
    rcases studio_split ht with hz | hx
    · obtain ⟨m, hm⟩ := studio_copy hz
      exact (grid_eq h.per ht' m).symm.trans (e hm)
    · exact h.supp _ ht' _ hx
  intro t ht
  funext x
  rw [← uncurry_tx v]
  exact he _ ht

theorem Chime.noLie [ReducedAPI] [FinitePropagation] [Panel] [RegAPI] [StabilityAPI]
    (h : Chime W β v)
    (hw : W.Station k P β) (hk : 500000 ≤ k) :
    Probe.NoLie β (g W) (W.dphys v) := by
  intro Y hf hy lie
  have hv : EqOn v.uncurry (humY W Y) (Probe.dom 0) :=
    fun _ hz => humY_eq (hw.valid.of_le (by omega)) (lie hz)
  have wh : Whir W β (Iio 0) (pad Y) := by
    refine whir hw.valid hf hy (fun z hz => ?_)
    obtain ⟨_, b⟩ := hf
    have hn := (dom_open 0).mem_nhds hz
    exact x_wave (hw.valid.of_le (by omega))
      (h.gauge.eventuallyEq_of_mem hn) (h.tone hz) (hv.eventuallyEq_of_mem hn)
      ((b z hz).1.of_le (by decide))
  have nul := wh.zero hw hk
  have e : EqOn Y 0 (Probe.dom 0) :=
    fun _ hz => (pad_eq hy hz).symm.trans (congrFun (nul hz.1) _)
  refine h.heard (hv.trans (fun z hz => ?_))
  rw [humY, j1_null (e.eventuallyEq_of_mem ((dom_open 0).mem_nhds hz)), map_zero]
  rfl

/-! ## Shifting and convergence -/

variable {ι : Type} {L : Filter ι} {A : ι → Speaker} {u : ι → Delta}
variable {T : Set ℝ}

theorem g_eq (S : Speaker) :
    g S = fun z => Real.exp (sigma z) • Reduced.decode (S.u.uncurry z) :=
  funext fun _ => Reduced.mat_phys ..

theorem scale (z : V 4) (a : ℝ) : -2 * a + sigma (z + tx a 0) = sigma z := by
  change -2 * a + 2 * (z 0 + a) = 2 * z 0
  ring

theorem view_g (S : Speaker) (a : ℝ) :
    Probe.view a (g S) = g (S.advance a) := by
  funext z
  rw [Probe.view, g_eq, g_eq, smul_smul, ← Real.exp_add, scale, advance_u, advance_uncurry]

theorem echo (hp : S.Periodic P) (j : ℤ) : S.advance (j * P) = S :=
  Periodic.advance ⟨hp.u.int_mul j, hp.p.int_mul j⟩

theorem view_dphys (S : Speaker) (v : Delta) (a : ℝ) :
    Probe.view a (S.dphys v) = (S.advance a).dphys (v.advance a) := by
  funext z
  rw [Probe.view, dphys, dphys, smul_smul, ← Real.exp_add, scale, advance_u,
    advance_uncurry, advance_uncurry]

theorem dphys_smul (S : Speaker) (v : Delta) (a : ℝ) :
    S.dphys (a • v) = a • S.dphys v := by
  funext z
  rw [Pi.smul_apply, dphys, dphys,
    show (a • v).uncurry z = a • v.uncurry z from rfl, map_smul, smul_comm]

theorem g_limit (h : Converge k L A S T) (ht : z 0 ∈ T) :
    TendsCAt k L (fun i => g (A i)) (g S) z := by
  simp only [g_eq]
  have cd : ContDiffAt ℝ k Reduced.decode (S.u.uncurry z) :=
    Reduced.decode_cd contDiffAt_id
  exact sigma_cd.exp.contDiffAt.tendsCAt.smul ((h.u z ht).post cd)

theorem dphys_limit (h : Converge k L A S T) (hv : Hearken k T L u v) (ht : z 0 ∈ T) :
    TendsCAt k L (fun i => (A i).dphys (u i)) (S.dphys v) z := by
  have cd : ContDiffAt ℝ k (fderiv ℝ Reduced.decode) (S.u.uncurry z) :=
    (Reduced.decode_cd contDiffAt_id).fderiv_right le_rfl
  have lim := ((h.u z ht).post cd).clm_apply (hv z ht)
  exact sigma_cd.exp.contDiffAt.tendsCAt.smul lim

theorem g_cd (h : S.Valid k T) (ht : z 0 ∈ T) : ContDiffAt ℝ k (g S) z :=
  (g_limit (L := pure ()) h.converge ht).contDiffAt

def lyric (S : Speaker) (v : Delta) : Ground (Mat 4 4) := Ground.curry (S.dphys v)

theorem lyric_cd (h : S.Valid k T) (hv : v.Class k T) : (lyric S v).Class k T := by
  intro t ht x
  rw [lyric, uncurry_curry]
  exact (dphys_limit (L := pure ()) h.converge (.const hv) ht).contDiffAt

theorem lyric_per (h : S.Valid k T) (hv : v.Per T) : (lyric S v).Per T := by
  intro t ht x m
  simp only [lyric, Ground.curry, dphys, uncurry_tx]
  rw [h.per t ht, hv t ht]
  rfl

theorem rewind_lyric (hp : S.Periodic P) (β : ℝ) (v : Delta) (j : ℤ) :
    (rewind (lyric S v) P (β+2) j).uncurry = S.dphys (rewind v P β j) := by
  have e := view_dphys S v (j*P)
  rw [echo hp] at e
  rw [rewind, rewind, dphys_smul, ← e]
  funext z
  change (pulse P (β+2) j)⁻¹ • ((lyric S v).advance (j*P)).uncurry z = _
  rw [advance_uncurry, lyric, uncurry_curry, Pi.smul_apply, Probe.view, smul_smul]
  rw [pulse, pulse, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add,
    add_mul, neg_mul, neg_add]

theorem lyric_warp (hs : S.Valid k univ) (hp : S.Periodic P) (h : Warp k P β v) :
    Warp k P (β+2) (lyric S v) := by
  intro κ p j hj
  obtain ⟨r, hr⟩ := h p j hj
  refine ⟨lyric S r, fun z hz => ?_⟩
  simp only [rewind_lyric hp]
  rw [lyric, uncurry_curry]
  exact dphys_limit hs.converge hr hz

theorem Chime.fast (h : Chime W β v) (hw : W.Station 50 P β) :
    Probe.Fast (β+2) 1 (W.dphys v) 50 := by
  have hs := hw.valid.mono (subset_univ arena)
  have cd := lyric_cd hs (h.cd.of_le (by decide))
  have per := lyric_per hs h.per
  have warp := lyric_warp hw.valid hw.periodic (Faint.warp h.faint h.cd hw.P_pos)
  have b : (1:ℝ) < 2 := by norm_num
  obtain ⟨B, hB⟩ := (warp.faint cd per hw.P_pos).through cd per b
  rw [show W.dphys v = (lyric W v).uncurry from (uncurry_curry _).symm]
  exact ⟨B, fun z hz => ⟨cd.at (hz.1.trans b), jnorm_le_iff.mp (hB z hz.1.le)⟩⟩

theorem Chime.witness [ReducedAPI] [FinitePropagation] [Panel] [RegAPI] [StabilityAPI]
    (h : Chime W β v) (hw : W.Station k P β) (hk : 500000 ≤ k) :
    Probe.Witness (g W) (W.dphys v) := by
  have hw' := hw.of_le (show 50 ≤ k by omega)
  refine ⟨β, P, h.fast hw', fun z _ => ⟨g_cd hw'.valid (mem_univ _),
    (hw.valid.good z (mem_univ _)).phys_det (sigma z)⟩, hw.P_pos, ?_, h.noLie hw hk⟩
  intro n
  rw [show -(n:ℝ) = ((-(n:ℤ) : ℤ):ℝ) by simp, view_g, echo hw.periodic]
  exact fun _ _ => rfl

/-! ## Magnification -/

theorem tone_limit (h : Converge k L A S T) (hv : Hearken k T L u v)
    (hk : 1 ≤ k) (ht : z 0 ∈ T) (hg : Reduced.Good (S.u.uncurry z)) :
    Tendsto (fun i => (A i).tone (u i) z) L (𝓝 (S.tone v z)) := by
  have cd : ContDiffAt ℝ (0:ℕ) (fderiv ℝ Reduced.C) (S.state z) :=
    (Reduced.C_cd (x := S.state z) contDiffAt_id hg).fderiv_right le_rfl
  have f := (h.state (r := 0) hk ht).post cd
  have j := tends_j1 (r := 0) (hv z ht) hk
  exact value_limit (f.clm_apply (tendsCAt_fixed.prodMk j))

theorem tone_shift (S : Speaker) (v : Delta) (a b : ℝ) (z : V 4) :
    (S.advance a).tone (b • v.advance a) z = b • S.tone v (z + tx a 0) := by
  rw [tone, tone, advance_state,
    show (b • v.advance a).uncurry = b • (v.advance a).uncurry from rfl, EAlg.j1_smul,
    advance_uncurry, j1_shift, ← map_smul, Prod.smul_mk b (0 : Reduced.Param), smul_zero]

variable {n : ℕ} {F : Submodule ℝ (Phase (Ten ℝ))} {m : Cold.Mic F n}

theorem hear_adv (m : Cold.Mic F n) (a : ℝ) (v : Delta) :
    hear m 0 (v.advance a) = hear m a v :=
  hear_shift ..

theorem hear_past (cd : v.Class 1 arena) (h : EqOn v 0 (Iio 0)) :
    hear m 0 v = 0 := by
  have cad : Hearken 1 arena (𝓝[<] 0) (fun t => v.advance t) (v.advance 0) := by
    intro z hz
    have hz' : (z + tx 0 0 : V 4) 0 ∈ arena := by simpa using (show z 0 < 2 from hz)
    apply tends_advance (g := fun _ => v) (a := id)
    · exact (cd.at hz').tendsCAt
    · exact tendsto_id.mono_left nhdsWithin_le_nhds
  have e := cad.hear le_rfl m (show 0 ∈ arena from mem_Iio.mpr (by norm_num))
  simp only [hear_adv] at e
  exact tendsto_nhds_unique_of_eventuallyEq e tendsto_const_nhds
    (eventually_mem_nhdsWithin.mono fun _ ht =>
      (hear_congr m h isOpen_Iio ht).trans (hear_zero _ _))

/-- Bounds for a magnified tangent vector. -/
structure Ringing (m : Cold.Mic F n) (P β C : ℝ) (S : Speaker) (v : Delta) : Prop where
  gauge : EqOn S.C 0 (Probe.dom 0)
  tone : EqOn (S.tone v) 0 (Probe.dom 0)
  cd : v.Class 52 arena
  supp : Supported arena v
  per : v.Per arena
  price : Snout.Price 52 P (pulse P β) v C
  norm : ‖hear m 0 v‖ = 1

variable {C : ℝ}

theorem t_arena (hz : z ∈ Probe.dom 0) : z 0 ∈ arena :=
  mem_Iio.mpr (hz.1.trans (by norm_num))

theorem chime [L.NeBot] (hw : W.Station 51 P β)
    (ha : Converge 51 L A W arena) (hv : Hearken 51 arena L u v)
    (hr : ∀ᶠ i in L, Ringing m P β C (A i) (u i)) :
    Chime W β v := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, hv.cd, hv.supported (hr.mono fun _ => (·.supp)),
    hv.per (hr.mono fun _ => (·.per)), ?_, ?_⟩
  · have lim := value_limit (ha.C (r := 0) (by decide)
      (t_arena hz) (hw.valid.good z (mem_univ _)))
    exact tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
      (hr.mono fun _ h => h.gauge hz)
  · have lim := tone_limit ha hv (by decide) (t_arena hz) (hw.valid.good z (mem_univ _))
    exact tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
      (hr.mono fun _ h => h.tone hz)
  · rw [show arena = slot 0 by unfold slot; rw [zero_add]] at hv
    have b : Cost 51 0 P (pulse P β) v C := by
      refine hv.cost (w' := fun _ => pulse P β) hw.P_pos (hr.mono fun i h => ?_)
        (fun _ => tendsto_const_nhds)
      apply Cost.of_price
      rw [show (u i).advance 0 = u i by funext t; unfold Ground.advance; rw [add_zero]]
      exact h.price.of_le (by decide)
    exact Fade.of_cost hw.P_pos hw.pos.le zero_le_one
      (.of_forall fun _ => (one_mul _).symm.le) (fun _ => b)
  · intro e
    have lim := (hv.hear (by decide) m (show 0 ∈ arena from mem_Iio.mpr (by norm_num))).norm
    have one := tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds
      (hr.mono fun _ h => h.norm)
    rw [hear_past (hv.cd.of_le (by decide)) e, norm_zero] at one
    exact zero_ne_one one

def magnify (m : Cold.Mic F n) (a : ℝ) (v : Delta) : Delta :=
  ‖hear m a v‖⁻¹ • v.advance a

theorem magnify_rings (hv : S.Hum 52 T v)
    (hc : EqOn S.C 0 (studio T)) (ht : EqOn (S.tone v) 0 (studio T))
    (cost : Cost 52 a P (pulse P β) v (C * ‖hear m a v‖))
    (hp : 0 < P) (s : slot a ⊆ T)
    (hne : hear m a v ≠ 0) :
    Ringing m P β C (S.advance a) (magnify m a v) := by
  have hs := (slot_add a).mono Subset.rfl s
  have h := hv.shift hs
  have ne := norm_ne_zero_iff.mpr hne
  have hit {z} (hz : z ∈ Probe.dom 0) : z + tx a 0 ∈ studio T :=
    studio_contains (hs (t_arena hz)) (by rw [sp_add_tx, add_zero]; exact hz.2)
  unfold magnify
  refine ⟨fun z hz => (advance_C S a z).trans (hc (hit hz)), fun z hz => ?_,
    h.cd.smul _, h.supp.smul _, fun τ hτ => (h.per τ hτ).map (‖hear m a v‖⁻¹ • ·), ?_, ?_⟩
  · rw [tone_shift, ht (hit hz), Pi.zero_apply, smul_zero]
    rfl
  · have b := cost.price.smul h.cd hp (‖hear m a v‖⁻¹)
    rwa [norm_inv, norm_norm, mul_left_comm, inv_mul_cancel₀ ne, mul_one] at b
  · rw [hear_smul m (h.cd.of_le (by decide)) _ (show 0 ∈ arena from mem_Iio.mpr (by norm_num)),
      hear_adv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ne]

/-! ## Assembly -/

variable [Probe.API]

theorem from_zoom (hp : Probe.LinProbe 0 (g (S.advance a))
    ((S.advance a).dphys (magnify m a v)))
    (hne : hear m a v ≠ 0) (hb : a ≤ b) :
    Probe.LinProbe b (g S) (S.dphys v) := by
  have ne := norm_ne_zero_iff.mpr hne
  have h := Probe.API.rescale hp ne
  rw [magnify, dphys_smul, smul_inv_smul₀ ne, ← view_dphys, ← view_g,
    Probe.API.view_iff, zero_add] at h
  exact Probe.API.larger h hb

variable [ReducedAPI] [FinitePropagation] [Panel] [RegAPI] [StabilityAPI]

/-- Take a magnified limit; this gives a witness at station.
Then magnified tangents themselves pass the probe. -/
theorem nearly {p : Ultrafilter ι}
    (hw : W.Station k P β) (hk : 500000 ≤ k)
    (ha : Converge 51 p A W arena)
    (hr : ∀ᶠ i in (p : Filter ι), Ringing m P β C (A i) (u i)) :
    ∀ᶠ i in (p : Filter ι), Probe.LinProbe 0 (g (A i)) ((A i).dphys (u i)) := by
  obtain ⟨w, h⟩ := Hearken.ascoli (k := 51) isOpen_Iio
    (hr.mono fun _ r => ⟨r.cd, r.price.global⟩)
  have lim := chime (hw.of_le (by omega)) ha h hr
  have pr := Probe.API.of_witness (lim.witness hw hk)
  apply Probe.API.isOpen pr
  · exact fun _ hz => (g_limit ha (t_arena hz)).of_le (by decide)
  · exact fun _ hz => (dphys_limit ha h (t_arena hz)).of_le (by decide)

theorem probe (hw : W.Station k P β) (hk : 500000 ≤ k)
    (hs : S.Baseline k b) (ha : S.Asym k P W)
    (hv : S.Hum k (Iio b) v) (ht : EqOn (S.tone v) 0 (studio (Iio b)))
    (cost : ∀ᶠ j : ℤ in atBot,
      hear m (j * P) v ≠ 0 ∧
      Cost (k-100) (j*P) P (pulse P β) v (C * ‖hear m (j*P) v‖)) :
    Probe.LinProbe b (g S) (S.dphys v) := by
  let p : Ultrafilter ℤ := Ultrafilter.of atBot
  have sub : (p : Filter ℤ) ≤ atBot := Ultrafilter.of_le _
  let t (j : ℤ) := j * P
  have cvg : Converge 51 p (fun j => S.advance (t j)) W arena :=
    (Converge.reindex (ha.of_le (by omega)) (tendsto_id.mono_left sub)).mono (subset_univ _)
  have early := slot_eventually hw.P_pos b
  have hr : ∀ᶠ j in (p : Filter ℤ),
      Ringing m P β C (S.advance (t j)) (magnify m (t j) v) := by
    filter_upwards [cost.filter_mono sub, early.filter_mono sub] with j c e
    exact magnify_rings (hv.of_le (by omega)) (fun _ => hs.vac.C0 hs.valid isOpen_Iio)
      ht (c.2.of_le (by omega)) hw.P_pos e c.1
  have pr := nearly hw hk cvg hr
  obtain ⟨j, h, c, e⟩ := (pr.and ((cost.and early).filter_mono sub)).exists
  exact from_zoom h c.1 (mem_Iio.mp (e (slot_mem _))).le

end Echo

public theorem detectProof
    [Probe.API] [ReducedAPI] [FinitePropagation] [Panel] [RegAPI] [StabilityAPI]
    [Cold.API] [Snout.PreparedAPI] : Detect where
  probe := by
    intro X Y _ _ c d v k P T β W S y hk hw hs ha h hy nz
    have hl : 500000 ≤ k := by omega
    obtain ⟨m⟩ := hw.mic hl
    obtain ⟨C, cost⟩ := h.distinct hw m rfl hs ha (by omega)
    obtain ⟨hv, ht⟩ := h.tangent hs (by omega) hy
    have he := h.disk.emits (c.p y)
    have cvg := ha.plus (h.disk.rate.singleton _) (he.cd hs.valid) hw.P_pos hw.pos
    apply Echo.probe (m := m) (C := C) hw hl ⟨he.valid, he.vac⟩ cvg hv ht
    filter_upwards [cost] with j hj
    exact ⟨mt (hj.2 y hy).1 nz, (hj.2 y hy).2⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Speaker.detectProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker
