module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WaveMatch.Match
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Equations
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Uniqueness

/-!
# Stability for winding matches

Part I: local uniqueness. Work on an interval covered by one cheap play.
Airs (Euler solutions) are stable on such an interval provided that they
have small vorticity at just one time. Use the distortion bound and a bootstrap.

Part II: cover the paths through the terminal overlap, using the two itineraries.
Propagate any gate match through this overlap.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WaveMatch

open Analysis.AsymptoticField Asymptotic.Wind LaunchDepth Set Metric Function Filter
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

variable [Scale]

/-! ## Local uniqueness -/

/-- A local evolution interval, all its ambient programming coming
from an affordable play (with its distortion control). -/
structure Cover (c : LaunchDepth.Track) (W ε : ℝ) (i : ℕ) (I : Set 𝓡) : Prop where
  cost_gt : 1 < cost c
  workspace : 1 < W
  isOpen : IsOpen I
  ord : I.OrdConnected
  short : ∀ a ∈ I, ∀ b ∈ I, ‖b - a‖ ≤ 1
  play : ∃ (P : Play) (T L : ℝ), P.Good W ε T L univ ∧
    T⁻¹ ≤ cost c ∧ L⁻¹ ≤ cost c ∧ EqOn (ambient c i) P.prog I

/-- Smallness threshold on vorticity, to continue an ambient distortion estimate. -/
def Calm (c : LaunchDepth.Track) (I : Set 𝓡) (ω : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ t ∈ I, ∀ x, ‖ω t x‖ ≤ (cost c)⁻¹ ^ 5

variable {c : LaunchDepth.Track} {i : ℕ} {I J : Set 𝓡}
  {ω η : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {W ε : ℝ} {a t : 𝓡}

private lemma Cover.mono (d : Cover c W ε i I) (s : J ⊆ I) (o : IsOpen J) (ord : J.OrdConnected) :
    Cover c W ε i J where
  cost_gt := d.cost_gt
  workspace := d.workspace
  isOpen := o
  ord := ord
  short _ ha _ hb := d.short _ (s ha) _ (s hb)
  play := by
    obtain ⟨P, T, L, g, t, l, e⟩ := d.play
    exact ⟨P, T, L, g, t, l, e.mono s⟩

lemma wind_eq :
    wind c i ω t = ambient c i t + NearlyInternal.cBs (ω t) := by
  funext x
  simp only [wind, Raw.field, one_smul, Pi.add_apply]

private lemma wind_congr (e : ω t = η t) :
    wind c i ω t = wind c i η t := by
  rw [wind_eq, wind_eq, e]

namespace Air

variable (h : Air c i I ω)
include h

private lemma off (ht : t ∈ I) (x) (hx : 1 < ‖x‖) : ω t x = 0 :=
  not_ne_iff.mp (fun e => hx.not_ge
    (mem_closedBall_zero_iff.mp (h.support t ht e)))

private lemma compact (ht : t ∈ I) : BoundedSupport (ω t) :=
  ⟨1, h.off ht⟩

private lemma slice (ht : t ∈ I) : Regular (ω t) :=
  h.reg.comp ((RegularOn.const _).prod .id) fun _ _ => ⟨ht, trivial⟩

/-- Change play or restrict interval, provided velocity still agrees. -/
private lemma restrict {j} (s : J ⊆ I) (e : EqOn (wind c j ω) (wind c i ω) J) :
    Air c j J ω where
  reg := h.reg.mono (prod_mono s Subset.rfl)
  support _ ht := h.support _ (s ht)
  div _ ht := h.div _ (s ht)
  vort _ ht x := by
    rw [← wind, e ht]
    exact h.vort _ (s ht) x

/-- A nearly-internal sensor for spatial maxima. -/
private lemma meter :
    ∃ g : 𝓡 → 𝓡, NearlyInternalOn g I ∧
    ∀ t ∈ I, (∃ x, ‖g t‖ = ‖ω t x‖) ∧ ∀ x, ‖ω t x‖ ≤ ‖g t‖ := by
  obtain ⟨N, n, p, e⟩ := exists_norm_form (Y := AsymptoticVector3)
  obtain ⟨K, k, sub, _⟩ := cSet_univ.truncate
    (isBounded_closedBall (x := (0 : AsymptoticVector3)) (r := 1))
  rw [univ_inter] at sub
  have ne : K.Nonempty := ⟨0, sub (mem_closedBall_self zero_le_one)⟩
  refine ⟨_, k.ni_colMax ne ((n.after h.reg.ni).mono (prod_mono Subset.rfl (subset_univ _))),
    fun t ht => ?_⟩
  have m := k.colMax_spec ne ((n.after (h.slice ht).ni).mono (subset_univ K))
  obtain ⟨x, _, eq⟩ := m.1
  refine ⟨⟨x, (congrArg norm eq.symm).trans (e _)⟩, fun y => ?_⟩
  by_cases z : ω t y = 0
  · rw [z, norm_zero]; exact norm_nonneg _
  · rw [← e]
    exact norm_mono (p _) (m.2 ⟨y, sub (h.support t ht z), rfl⟩)

end Air

section

variable [HarmCol]

private lemma Cover.reg (d : Cover c W ε i I) :
    RegularOn (uncurry (ambient c i)) (I ×ˢ univ) := by
  obtain ⟨P, T, L, g, _, _, e⟩ := d.play
  exact (g.regular_prog.mono (subset_univ _)).congr (fun _ hp => congrFun (e hp.1) _)

variable [NearlyInternal.ColKernelTheory]

namespace Air
variable (h : Air c i I ω)
include h

private lemma cdiv_wind (ht : t ∈ I) (x) :
    cdiv univ (wind c i ω t) x = 0 := by
  have r : Regular (ambient c i t) := Play.prog_regular _ _
  have q := NearlyInternal.cBs_op.reg (h.slice ht) (h.compact ht)
  have e : cdiv univ (ambient c i t) x = 0 := Play.prog_cdiv _ _ _
  rw [wind_eq]
  refine ((r.regAt univ_mem).cdiv_add (q.regAt univ_mem)).trans ?_
  rw [NearlyInternal.cdiv_cBs (h.slice ht) (h.compact ht), e, Pi.zero_apply, add_zero]

private lemma reg_wind (d : Cover c W ε i I) :
    RegularOn (uncurry (wind c i ω)) (I ×ˢ univ) :=
  (d.reg.add (NearlyInternal.cBs_op.regularOn_open d.isOpen
    h.reg ⟨1, fun _ ht => h.off ht⟩)).congr fun _ _ => congrFun wind_eq _

/-- Along trajectories vorticity obeys the displacement equation. -/
private lemma carried (d : Cover c W ε i I) (s : J ⊆ I) {y} (hy : CTraj (wind c i ω) y J) :
    CTraj (clin (wind c i ω) y) (fun t => ω t (y t)) J := by
  refine ⟨h.reg.ni.comp (.prod .id hy.ni) (fun _ ht => ⟨s ht, trivial⟩), fun t ht => ?_⟩
  have nh := (d.isOpen.prod isOpen_univ).mem_nhds
    (show (t, y t) ∈ I ×ˢ univ from ⟨s ht, trivial⟩)
  have ro := h.reg.regAt nh
  have rw := Material.slice ((h.reg_wind d).regAt nh)

  have eq : Material.rate t (wind c i ω t) ω (y t) =
      clin (wind c i ω) y t (ω t (y t)) := by
    have eo := h.vort t (s ht) (y t)
    rw [← wind] at eo
    rw [Material.rate_eq ro, eo, Material.curl_cross rw (Material.slice ro),
      h.cdiv_wind (s ht), h.div _ (s ht), zero_smul, zero_smul, sub_zero,
      sub_zero, sub_add_cancel, dirDerivWithin, fderivWithin_univ]
    rfl
  rw [← eq]
  exact ro.onPath (hy.deriv t ht)

/-- Room: confinement, existence and cheap stretching. -/
private lemma room (d : Cover c W ε i I) (s : J ⊆ I) (l : Calm c J ω) :
    Room (wind c i ω) (ambient c i) J W 1 (cost c ^ 2) := by
  obtain ⟨P, T, L, g, ct, cl, e⟩ := d.play
  have tiny (t) (ht : t ∈ J) (x) (_ : ‖x‖ ≤ W) :
      P.Tiny (wind c i ω) t x ((cost c)⁻¹ ^ 5) :=
    Play.Tiny.of_vort (μ := 1) (by rw [one_smul, wind_eq, e (s ht)])
      (h.slice (s ht)) (h.support t (s ht)) (l t ht) (by simp)
  have r := g.room ct cl (by trop [d.cost_gt]) (by trop [d.cost_gt])
    (fun _ ha _ hb => d.short _ (s ha) _ (s hb))
    ((h.reg_wind d).mono (prod_mono s Subset.rfl)) tiny
  exact r.congr (eqOn_refl ..) (e.mono s)

/-- Bootstrap calm from small initial data. -/
lemma calm (d : Cover c W ε i I) (ha : a ∈ I)
    (init : ∀ x, ‖ω a x‖ ≤ (cost c)⁻¹ ^ 8) : Calm c I ω := by
  obtain ⟨g, n, e⟩ := h.meter
  have start : ‖g a‖ ≤ (cost c)⁻¹ ^ 5 := by
    obtain ⟨x, eq⟩ := (e a ha).1
    trop [eq, init x, d.cost_gt]
  intro t ht x
  have interval := d.ord.uIcc_subset ha ht
  refine ((e t ht).2 x).trans ((n.mono interval).bootstrap start ?_ t right_mem_uIcc).le
  intro u hu lo
  have sub := d.ord.uIcc_subset ha (interval hu)
  obtain ⟨z, eq⟩ := (e u (sub right_mem_uIcc)).1
  rw [eq]
  by_cases hz : ω u z = 0
  · rw [hz, norm_zero]
    trop [d.cost_gt]

  -- Trace the maximizing parcel back.
  have r := h.room d sub (fun v hv p => ((e v (sub hv)).2 p).trans (lo v hv))
  have end_pos := h.support u (sub right_mem_uIcc) hz
  have small := (mem_closedBall_zero_iff.mp end_pos).trans d.workspace.le
  have all := (uIcc_comm u a).subset
  obtain ⟨y, hy, rfl⟩ := r.exists_traj all small
  have back := r.stays d.workspace.le all hy small
  rw [uIcc_comm] at hy

  -- Vorticity is transported by stretching.
  have cost_y := (r.stable Subset.rfl hy back).bound a left_mem_uIcc u right_mem_uIcc _
    (h.carried d sub hy)
  trop [cost_y, init (y a), d.cost_gt]

/-- Same ambient: compare vorticity by small-curl uniqueness, and parcels
by stable-flow uniqueness. -/
lemma same (d : Cover c W ε i I)
    (k : Air c i I η) (l : Calm c I ω) (m : Calm c I η)
    (ha : a ∈ I) (ea : ω a = η a) :
    EqOn ω η I ∧ ∀ y z,
      CTraj (wind c i ω) y I → CTraj (wind c i η) z I →
      y a = z a → ‖y a‖ ≤ 1 → EqOn y z I := by
  have r := h.room d Subset.rfl l
  have reg := h.reg_wind d
  have tight := LaunchDepth.tight_of_room d.isOpen d.ord d.workspace (sq_nonneg _) r reg
    (fun _ ht => h.cdiv_wind ht)
  have eq : EqOn ω η I := fun _ ht =>
    Raw.Proof.small_vort_unique d.isOpen d.reg (.const _) h k tight m
      (fun _ _ => norm_one.le) (d.ord.uIcc_subset ha ht)
      (by trop [d.short _ ha _ ht, d.cost_gt]) ea
  refine ⟨eq, fun y z hy hz pos lo t ht => ?_⟩
  have s := d.ord.uIcc_subset ha ht
  have good := (r.stableFlow s (lo.trans d.workspace.le)).good
    (reg.mono (prod_mono s Subset.rfl))
  have yz : CTraj (wind c i ω) z I :=
    hz.congr_field fun _ ht => congrFun (wind_congr (eq ht)) _
  exact (good.unique t right_mem_uIcc y (hy.mono s) rfl).trans
    (good.unique t right_mem_uIcc z (yz.mono s) pos.symm).symm

end Air
end

/-! ## Winding itineraries -/

variable [Params]

/-- Conditions for matching the paths of a track. -/
structure Stage (c : LaunchDepth.Track) (W ε : ℝ) : Prop where
  setup : c.Setup W ε
  theater : c.theater.Law W ε
  laws : c.Laws W ε
  route : (Track.Routing c) W ε
  wide : Cadence.collar < c.width
  workspace : 1 < W
  painted : c.theater.Painted

def band (c : LaunchDepth.Track) (i j : ℕ) :=
  thicken Cadence.collar (Icc (c.start i) (c.gate j))

/-- One local pass: a schedule from launch i to gate j, and a certificate
that its replay gives the programmed incident on the band.
Y is the launch position map from spool rooms. -/
structure Itinerary (c : LaunchDepth.Track) (W ε : ℝ) (i j : ℕ)
    (U : Excursion.Schedule Excursion.Spot)
      (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop extends Stage c W ε where
  good : (c.delay (c.start i) (c.D.replay (c.base j) 0 U)).Good W ε
    c.width (c.L.turns ^ 3)⁻¹ univ
  duration : c.gate j = c.start i + c.β * U.time
  fit : c.L.d.Fits U
  trace : ∃ a, c.D.Can (c.base j) U c.L.tick c.L.d.cap a .nil ∧
    Y = fun b => c.D.anchor (c.base j) 0 a ∘ post c j b
  ambient_eq : EqOn (ambient c i)
    (c.delay (c.start i) (c.D.replay (c.base j) 0 U)).prog (band c i j)

namespace Stage

variable (g : Stage c W ε)
include g

lemma cost_gt : 1 < cost c :=
  (one_lt_pow₀ g.laws.loom.turns_lt (by decide : (3 : ℕ) ≠ 0)).trans_le (le_max_left ..)

private lemma width_le : c.width ≤ 1 := g.laws.width_le.trans
  (g.laws.pause_le.trans g.setup.norm_β)

lemma nil (j) : c.D.anchor (c.base j) 0 .nil = id :=
  g.setup.frame.alignment.anchor_nil (g.laws.base_norm j) 0

lemma short (hi : i ≤ c.m) :
    Itinerary c W ε i i (c.L.short i) (post c i) where
  toStage := g
  good := g.laws.short hi
  duration := (sub_add_cancel ..).symm
  fit := (g.laws.loom.short hi).1
  trace := ⟨.nil, g.setup.frame.can_short (g.laws.base_norm _) hi, by rw [g.nil]; rfl⟩
  ambient_eq := by
    intro t ht
    have : t ∈ (Track.shortBand c) i := ht
    rw [g.route.short hi] at this
    exact congrArg VJet.ceval (g.route.play_initial hi this.2).2.2

lemma fit_long (hi : i < c.m) : c.L.d.Fits (c.L.long i) :=
  ScheduleFits.append (g.laws.loom.graft hi).1 (g.laws.loom.join hi).1

lemma long (hi : i < c.m) :
    Itinerary c W ε i (i + 1) (c.L.long i) (via c i) where
  toStage := g
  good := g.route.pair_good hi
  duration := g.route.long_gate hi
  fit := g.fit_long hi
  trace := ⟨_, {
    norm := g.laws.base_norm _
    fits := g.setup.frame.fits_dcap
    upper := Drum.Fits.upper (g.fit_long hi)
    trace := (g.laws.loom.graft hi).2.2.append (g.laws.loom.join hi).2.2
    performs := g.route.long hi }, rfl⟩
  ambient_eq := fun _ ht => congrArg VJet.ceval (g.route.pair_play hi ht).2.2

end Stage

namespace Itinerary
variable {j : ℕ} {U : Excursion.Schedule Excursion.Spot}
  {Y : Bool → AsymptoticVector3 → AsymptoticVector3}
  (d : Itinerary c W ε i j U Y)
include d

lemma performs : U.Performs c.L.tick := by
  obtain ⟨_, can, _⟩ := d.trace
  exact can.performs

private lemma le : c.start i ≤ c.gate j :=
  (le_add_of_nonneg_right (mul_pos d.setup.pos_β d.performs.time_pos).le).trans d.duration.ge

lemma start : c.start i ∈ band c i j :=
  subset_thicken (Real.exp_pos _) (left_mem_Icc.mpr d.le)

lemma gate : c.gate j ∈ band c i j :=
  subset_thicken (Real.exp_pos _) (right_mem_Icc.mpr d.le)

lemma cover : Cover c W ε i (band c i j) where
  cost_gt := d.cost_gt
  workspace := d.workspace
  isOpen := isOpen_thicken
  ord := ordConnected_thicken ordConnected_Icc
  play := ⟨_, _, _, d.good, le_max_right .., (inv_inv _).le.trans (le_max_left ..), d.ambient_eq⟩
  short := by
    have l : ‖c.gate j - c.start i‖ ≤ 1 := by
      rw [d.duration, add_sub_cancel_left, norm_mul, d.performs.norm, mul_one]
      exact d.setup.norm_β
    exact short_thicken (d.wide.le.trans d.width_le) l

end Itinerary

namespace Stage

variable (g : Stage c W ε)
include g

lemma cover (h : Local c i I) (o : IsOpen I) (ord : I.OrdConnected) :
    Cover c W ε i I := by
  rcases h with ⟨hi, s⟩ | ⟨hi, s⟩
  · exact (g.short hi).cover.mono s o ord
  · exact (g.long hi).cover.mono s o ord

/-- A match of small flows and corresponding parcel positions at a gate
propagates to a match on the overlap. -/
lemma propagate [HarmCol] [NearlyInternal.ColKernelTheory]
    (hi : i < c.m) (h : Air c i (Track.pairBand c i) ω)
    (k : Air c (i + 1) (Track.shortBand c (i + 1)) η)
    (vort : ω (c.gate (i + 1)) = η (c.gate (i + 1)))
    (l : Calm c (Track.pairBand c i) ω) (m : Calm c (Track.shortBand c (i + 1)) η)
    (traj : ∀ b x y z, x ∈ strip (5 / 8) →
      CTraj (wind c i ω) y (Track.pairBand c i) →
      CTraj (wind c (i + 1) η) z (Track.shortBand c (i + 1)) →
      y (c.start i) = via c i b x → z (c.start (i + 1)) = post c (i + 1) b x →
      y (c.gate (i + 1)) = z (c.gate (i + 1)) ∧ ‖y (c.gate (i + 1))‖ ≤ 1)
    (t) (ht : ‖t - c.gate (i + 1)‖ < Cadence.collar) :
    Meet c i ω η t := by
  let I := Track.toGate c (i + 1) ∩ (Track.suffixBand c) (i + 1)
  have ht' : t ∈ I := (g.route.gate_overlap _ _).mpr ht
  have gate : c.gate (i + 1) ∈ I :=
    (g.route.gate_overlap _ _).mpr (by rw [sub_self, norm_zero]; exact Real.exp_pos _)
  have s₁ : I ⊆ (Track.pairBand c) i := fun _ hx =>
    mem_thicken_of_close (g.long hi).gate ((g.route.gate_overlap _ _).mp hx)
  have s₂ : I ⊆ (Track.shortBand c) (i + 1) := fun _ hx =>
    mem_thicken_of_close (g.short hi).gate ((g.route.gate_overlap _ _).mp hx)
  have d := (g.long hi).cover.mono s₁ (isOpen_thicken.inter isOpen_thicken)
    ((ordConnected_thicken ordConnected_Iic).inter (ordConnected_thicken ordConnected_Ici))

  -- On this overlap incident polynomials agree.
  have ve : EqOn (wind c i η) (wind c (i + 1) η) I := by
    intro x hx
    have ae : ambient c i x = ambient c (i + 1) x :=
      congrArg VJet.ceval ((g.route.play_suffix hi.le
        (g.route.suffix_anti i.le_succ hi hx.2)).2.2.trans (g.route.play_suffix hi hx.2).2.2.symm)
    rw [wind_eq, wind_eq, ae]

  obtain ⟨eq, parcels⟩ := (h.restrict s₁ (eqOn_refl ..)).same d (k.restrict s₂ ve)
    (fun _ hx => l _ (s₁ hx)) (fun _ hx => m _ (s₂ hx)) gate vort

  have drift {y z} (hy : CTraj (wind c i ω) y (Track.pairBand c i))
      (hz : CTraj (wind c (i + 1) η) z (Track.shortBand c (i + 1))) :=
    fun same lo => parcels _ _ (hy.mono s₁)
      ((hz.mono s₂).congr_field (fun r hr => congrFun (ve hr) _)) same lo ht'
  refine ⟨eq ht', (wind_congr (eq ht')).trans (ve ht'), drift, ?_⟩
  intro b x y z hx hy hz ey ez
  obtain ⟨e, lo⟩ := traj b x y z hx hy hz ey ez
  exact drift hy hz e lo

end Stage
end PressureFeedback.WaveMatch

end

end OAI.MathematicalPhysics.NavierStokes
