module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVentLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.VentProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFourierTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.OAverageRotate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Proof for `VentTheory`

We combine the inflation result with symmetry (including Fourier
tests for the vacuum operators and the optical multiplier) and with
the construction of receipts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false

noncomputable section
section
namespace VentProof

open ZoomCalc Rotate

variable [Zoom] {i : Type} [Finite i] {φ : Map} {h : Clock i}

/-! ## Sliding the clock -/

def slide {X B : Type} (h : Clock i) (f : Clock i × X → B) (z : Clock i × X) : B :=
  f (z.1 + h, z.2)

theorem periodic_slide {B : Type} {f : Clock i → B} (hf : PeriodicZ f)
    (h : Clock i) : PeriodicZ (fun t => f (t + h)) := by
  intro t k hk
  dsimp only
  rw [add_right_comm, hf _ _ hk]

/-! ## Vacuum operator test -/

open Axis

section

variable {m : Plan i} {U : Set K4} {f f' : MP i}

omit [Finite i] in
theorem profile_shift_iff :
    ProfileMatch φ U (Shift h) f f' ↔ ProfileMatch φ U (Mirror false) f (slide h f') :=
  ⟨fun g _ _ ht => g (congrArg (· + h) (mirror_false.mp ht)), by
    rintro g t _ rfl; exact g (mirror_false.mpr rfl)⟩

variable [FourierTheory]

theorem mode_slide (h : Clock i) (hf : m.Basic f) {k} (hk : CartInt k) :
    Clock.mode (slide h f) k = waveZ k h • Clock.mode f k :=
  funext fun x => fourierCoeffZ_translate ((LiftsOn.id.pair (.const x)).post hf.lifts)
    (hf.periodic x) h hk

theorem basic_slide (h : Clock i) (hf : m.Basic f) : m.Basic (slide h f) where
  lifts := ((LiftsOn.id.fst.add (.const h)).pair (.snd .id)).post hf.lifts
  periodic x := periodic_slide (hf.periodic x) h
  spectrum k hk ho := by rw [mode_slide h hf hk, hf.spectrum k hk ho, smul_zero]
  face k hk := by
    rw [mode_slide h hf hk.1]
    intro x hx
    refine (hf.face k hk x hx).mono ?_
    exact fun x hx => by rw [Set.mem_ofPred_eq, Pi.smul_apply, hx, smul_zero]

variable [IntegrationTheory] [ClockTheory]

theorem play_shift {u : Kernel i}
    (lin : ∀ k, CartInt k → IsLinearMap KC (u k))
    (bas : ∀ {f}, m.Basic f → m.Basic (u.play f))
    (mode : ∀ {f}, m.Basic f → ∀ {k}, CartInt k →
      Clock.mode (u.play f) k = u k (Clock.mode f k))
    (hu : KernelMatch φ U false m m u u)
    (hf : m.Basic f) (hf' : m.Basic f') (g : ProfileMatch φ U (Shift h) f f') :
    ProfileMatch φ U (Shift h) (u.play f) (u.play f') := by
  rw [profile_shift_iff] at g ⊢
  refine .of_here (bas hf) (basic_slide h (bas hf')) fun k hk => ?_
  have hk' := φ.cartInt_freq_of false hk
  rw [mode_slide h (bas hf') hk', mode hf hk, mode hf' hk',
    ← (lin _ hk').map_smul, ← mode_slide h hf' hk']
  exact hu k hk (inBand_mode hf hk) (inBand_mode (basic_slide h hf') hk')
    (g.mode (fun x _ => (LiftsOn.id.pair (.const x)).post hf.lifts) hk)

theorem opsLink [Axis.Theory] [GraftTheory]
    {r : Rig i} {t : Ret} (hs : r.dock.Safe)
    (hC : KernelMatch φ U false r.dock.plan r.dock.plan r.dock.horn.C r.dock.horn.C)
    (hT : KernelMatch φ U false r.dock.plan r.dock.plan r.dock.horn.T r.dock.horn.T)
    (hB : KernelMatch φ U false r.dock.plan r.dock.plan (r.dock.buzz t) (r.dock.buzz t)) :
    r.OpsLink t φ U h := by
  have c := hs.calibrated
  have trim {y y'} (hy : r.dock.plan.Basic y) (hy' : r.dock.plan.Basic y')
      (g : ProfileMatch φ U (Shift h) y y') :
      ProfileMatch φ U (Shift h) (r.dock.trim t y) (r.dock.trim t y') :=
    AdditiveMatch.sub g (play_shift (hs.buzz t).linear (hs.basic_buzz t) (hs.mode_buzz t)
      hB hy hy' g)
  constructor
  · intro f f' hf hf' g
    have a := Plan.basic_of_sane hf
    have a' := Plan.basic_of_sane hf'
    exact trim (c.C_response a).1 (c.C_response a').1
      (play_shift c.C_safe.linear (fun h => (c.C_response h).1)
        (Axis.Theory.mode_play c.bounded c.C_safe) hC a a' g)
  · intro f f' a a' g
    exact trim (c.T_response a).1 (c.T_response a').1
      (play_shift c.T_safe.linear (fun h => (c.T_response h).1)
        (Axis.Theory.mode_play c.bounded c.T_safe) hT a a' g)

end

/-! ## Multiplier comparison -/

/-- Shift with wrapping. -/
def Wrap (h θ θ' : Clock i) : Prop :=
  ∃ k, CartInt k ∧ θ' = θ + h + k

theorem wrap {θ θ' : Clock i} (ht : Shift h θ θ') : Wrap h θ θ' :=
  ⟨0, .zero, ht.trans (add_zero _).symm⟩

namespace Multiplier

variable {b : Beacon i} {Ω Y : Avg.Port} {c : K} {w : ℝ}

abbrev Admitted (b : Beacon i) (Ω : Avg.Port) (f : OP i) :=
  (b.guard Ω).Admit Ω f

variable {f f' : OP i} (hf : Admitted b Ω f)
include hf

theorem good : b.scope.Good Ω f := hf.good

theorem lift (z) (hz : z ∈ Ω) : Lifts (fun θ => f (θ, z)) :=
  let ⟨_, hl, _⟩ := (good hf).regular z hz
  hl.comp (LiftsOn.id.pair (.const z)) fun _ _ => mem_disc_self

theorem hit {k z} (hk : CartInt k) (hz : z ∈ Ω) (hn : Clock.mode f k z ≠ 0) :
    b.scope.Hit Ω k z := by
  have he : k ≠ 0 := by
    rintro rfl
    rw [Clock.mode_DC] at hn
    exact hn (hf.hard.mean hz)
  refine ⟨hz, hk, he, ?_, ?_⟩
  · exact of_not_not fun h => hn ((good hf).pass.vanish hz hk he (.inl h))
  · exact fun h => hn ((good hf).pass.vanish hz hk he (.inr h))

variable [FourierTheory]

theorem slide_mode (h : Clock i) {k z} (hk : CartInt k) (hz : z ∈ Ω) :
    Clock.mode (slide h f) k z = waveZ k h • Clock.mode f k z :=
  fourierCoeffZ_translate (lift hf _ hz) ((good hf).periodic _ hz) h hk

variable [ClockTheory] (see : b.scope.Sees Ω b.R w)
include see

theorem lifts_J (z) (hz : z ∈ Ω) : Lifts (fun θ => b.device.J f (θ, z)) := by
  obtain ⟨p, hp⟩ := ClockTheory.weight_bounded see.weight
  change Lifts (synthZ (fun k => b.R k z * Clock.mode f k z))
  refine lifts_synthZ ((see.lifts _ hz).mul ?_) ⟨p, fun k hk hn => ?_⟩
  · exact (lifts_fourierCoeffZ (lift hf _ hz)).mono (Set.subset_univ _)
  · exact hp k (hit hf hk hz (right_ne_zero_of_mul hn)).freq hk

omit [FourierTheory] [ClockTheory] see hf in
theorem periodic_J (f : OP i) : Clock.Periodic (b.device.J f) :=
  Clock.periodic_paint _

variable [Lucid.ScopeTheory]

omit [FourierTheory] [ClockTheory] in
theorem J_mode {k z} (hk : CartInt k) (hz : z ∈ Ω) :
    Clock.mode (b.device.J f) k z = b.R k z * Clock.mode f k z :=
  Lucid.ScopeTheory.mode_paint see (good hf) hz hk

theorem slide_J_mode (h : Clock i) {k z} (hk : CartInt k) (hz : z ∈ Ω) :
    Clock.mode (slide h (b.device.J f)) k z = b.R k z * Clock.mode (slide h f) k z := by
  rw [slide_mode hf h hk hz]
  have e : Clock.mode (slide h (b.device.J f)) k z = waveZ k h • Clock.mode (b.device.J f) k z :=
    fourierCoeffZ_translate (lifts_J hf see _ hz) (periodic_J _ _) _ hk
  rw [e, J_mode hf see hk hz, mul_smul_comm]

omit hf

theorem primitive [IntegrationTheory]
    (link : b.Link Ω φ Y c) (dom : PhaseDomain φ Y c Ω Ω)
    (hf : (b.guard Ω).Admit Ω f) (hf' : (b.guard Ω).Admit Ω f')
    (m : WaveMatch φ Y c (Wrap h) 2 f f') :
    WaveMatch φ Y c (Wrap h) 1 (b.device.J f) (b.device.J f') := by
  have m' : WaveMatch φ Y c (Mirror false) 2 f (slide h f') :=
    fun _ _ ht => m (wrap (congrArg (· + h) (mirror_false.mp ht)))
  suffices WaveMatch φ Y c (Mirror false) 1 (b.device.J f) (slide h (b.device.J f')) by
    rintro t _ ⟨k, hk, rfl⟩ z hz
    exact (periodic_J f' _ _ k hk).trans (this (mirror_false.mpr rfl) hz)
  refine .of_mode (fun _ _ => periodic_J f _) (fun z hz => lifts_J hf see z (dom.sub hz))
    (fun _ _ => periodic_slide (periodic_J f' _) _)
    (fun _ hz => (LiftsOn.id.add (.const h)).post (lifts_J hf' see _ (dom.mapsTo hz)))
    fun k hk z hz => ?_
  have hk' := φ.cartInt_freq_of false hk
  have rel := m'.mode (fun _ hz => lift hf _ (dom.sub hz)) hk hz
  rw [J_mode hf see hk (dom.sub hz), slide_J_mode hf' see h hk' (dom.mapsTo hz), rel, map_mul]
  by_cases hn : Clock.mode f k z = 0
  · rw [hn, map_zero, smul_zero, mul_zero, mul_zero, smul_zero]
  have hn' : Clock.mode f' (φ.freq false k) (φ.lift c z) ≠ 0 := by
    intro e
    rw [slide_mode hf' h hk' (dom.mapsTo hz), e, smul_zero] at rel
    exact (smul_ne_zero (pow_ne_zero _ dom.ne_zero) ((map_ne_zero φ.scalar).mpr hn)) rel.symm
  rw [link.ratio (by simp [Map.freq]) hz (hit hf hk (dom.sub hz) hn)
      (hit hf' hk' (dom.mapsTo hz) hn'), smul_mul_assoc, mul_smul_comm,
      smul_smul, sq, inv_mul_cancel_left₀ dom.ne_zero, pow_one]

end Multiplier

/-! ## Hamiltonian symmetry -/

variable {U : Set K4} {Y : Avg.Port} {c : K}

open scoped Matrix

theorem form_dot (m : KM) (p : K4) :
    Score.form m p = (fun i => (p i : KC)) ⬝ᵥ m *ᵥ (fun i => (p i : KC)) := by
  simp only [Score.form, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mat_inv (φ : Map) (m : KM) : (φ.mat m)⁻¹ = φ.mat (m⁻¹) := by
  by_cases h : IsUnit m
  · apply Matrix.inv_eq_right_inv
    rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), map_one]
  · have h' : ¬ IsUnit (φ.mat m) := fun he => h (by simpa using he.map φ.symm.mat)
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse,
      Ring.inverse_non_unit _ h', Ring.inverse_non_unit _ h, map_zero]

theorem quadratic {g g'} (m : FieldMatch φ U g g') (h : Set.MapsTo Prod.fst Y U) :
    PhaseMatch φ Y c 2 (Score.Q g) (Score.Q g') := by
  intro z hz
  dsimp only [Score.Q, Map.lift]
  have e : (fun i => ((c • (φ.iso.m *ᵥ z.2)) i : KC)) =
      c • φ.vec (fun i => (z.2 i : KC)) := by
    rw [φ.vec_ofK]; funext i; rw [Pi.smul_apply, Pi.smul_apply, KC.smul_def]
    exact KC.ofK_mul _ _
  rw [m (h hz), mat_inv, form_dot, form_dot, e, Matrix.mulVec_smul, ← φ.vec_mulVec,
    dotProduct_smul, smul_dotProduct, φ.vec_dot, smul_smul, sq]

/-! ## Wrapping and means -/

theorem profileWrap {y y'}
    (m : ProfileMatch φ U (Shift h) y y') (p : Clock.Periodic y') :
    ProfileMatch φ U (Wrap h) y y' := by
  rintro t _ ⟨k, hk, rfl⟩ x hx
  exact (p _ _ _ hk).trans (m rfl hx)

/-- Mean matching for the wrap relation follows without
assuming periodicity; wrap forces it. -/
theorem wrapUnit [IntegrationTheory] {B S : Type}
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (L : B →ₗ[K] B) {f g : Clock i → B} (hf : Lifts f)
    (m : ∀ ⦃t t'⦄, Wrap h t t' → g t' = L (f t)) :
    integralZ unitZ g = L (integralZ unitZ f) := by
  have p : PeriodicZ (fun t => L (f t)) :=
    fun t k hk => (m (wrap rfl)).symm.trans (m ⟨k, hk, add_right_comm ..⟩)
  have e : g = fun t => L (f (t + -h)) :=
    funext fun t => m (wrap (neg_add_cancel_right t h).symm)
  rw [e, unitZ_translate _ p (hf.linear L), map_integralZ]

theorem meanMatch [IntegrationTheory] {f f'}
    (m : ProfileMatch φ U (Wrap h) f f') (hf : Lifts f) :
    FieldMatch φ U (Clock.mean f) (Clock.mean f') :=
  fun x hx => wrapUnit φ.mat.toLinearMap ((LiftsOn.id.pair (.const x)).post hf)
    (fun _ _ ht => m ht hx)

/-! ## Optical sync from matching inputs to the device -/

theorem start_sync {q q' H H'} (hq : PhaseMatch φ Y c 2 q q')
    (hH : WaveMatch φ Y c (Wrap h) 2 H H') :
    InSync 1 Set.univ (WaveMatch φ Y c (Wrap h) 2)
      (Furnace.start q H) (Furnace.start q' H') := by
  intro d _
  rw [perm_one]
  unfold Furnace.start
  dsimp
  split
  · exact hq.inert
  split
  · exact AdditiveMatch.sub hH hq.inert
  exact AdditiveMatch.zero

theorem match_generator {U : Avg.Device i} {H H'}
    (G : AxisLink φ Y c (Wrap h) 1 Set.univ U U (H : Series Unit (OP i)) H') (d ℓ) :
    WaveMatch φ Y c (Shift h) 1 ((U.passage d H).G ℓ) ((U.passage d H').G ℓ) := by
  dsimp only [Avg.Device.passage]
  split
  · exact fun _ _ ht => (G.gen ℓ).eval (fun _ _ => trivial) (wrap ht)
  exact AdditiveMatch.zero

theorem match_flux {U : Avg.Device i} {H H'}
    (G : AxisLink φ Y c (Wrap h) 1 Set.univ U U (H : Series Unit (OP i)) H') (d ℓ) :
    PhaseMatch φ Y c 2 ((U.passage d H).V ℓ) ((U.passage d H').V ℓ) := by
  dsimp only [Avg.Device.passage]
  split
  · exact (G.flux ℓ).eval (fun _ _ => trivial)
  exact AdditiveMatch.zero

variable {r : Rig i} {l : Load} {a a' : Air} {t : Ret}
variable {A A' : Ether} {P P' : Space (Site i)}

theorem carries_lifts (S : r.Room l A P) {f} (hf : Rig.Carries P f)
    (a : Air) : Lifts (f a) :=
  LiftsOn.matrix (fun j k =>
    ((LiftsOn.const a).pair .id).post (S.full.width (hf j k)).lifts)

theorem carries_periodic (S : r.Room l A P) {f} (hf : Rig.Carries P f)
    (a : Air) : Clock.Periodic (f a) :=
  fun x t d hd => Matrix.ext (fun j k => S.periodic (hf j k) a x t d hd)

theorem carries_sub (S : r.Room l A P) {f g}
    (hf : Rig.Carries P f) (hg : Rig.Carries P g) : Rig.Carries P (f - g) :=
  fun j k => Hull.Stable.sub S.full.stable
    (f := fun _ (z : Site i) => f z.1 z.2 j k) (g := fun _ (z : Site i) => g z.1 z.2 j k) (hf j k) (hg j k)

theorem carries_osc (S : r.Room l A P) {g} {o}
    (hot : (r.hearth A P).Hot (r.furnace t) l g o) :
    Rig.Carries P (fun a => Clock.osc (o.F a)) :=
  carries_sub S hot.F (g := fun a => inert (o.eff a)) hot.eff

variable [AfterTheory] [FourierTheory] [ClockTheory] [Lucid.ScopeTheory]
  [IntegrationTheory] [LinkTheory]

theorem finish_match (R : r.Warm) (S : r.Room l A P) (S' : r.Room l A' P')
    (W : (r.hearth A P).Warm (r.furnace t) l)
    (W' : (r.hearth A' P').Warm (r.furnace t) l)
    (e : r.Servo l a a' φ U Y c)
    {g g' y y'}
    (d : (r.hearth A P).Done (r.furnace t) l g y)
    (d' : (r.hearth A' P').Done (r.furnace t) l g' y')
    (mg : FieldMatch φ U (g a) (g' a'))
    (my : ProfileMatch φ U (Shift h) (y a) (y' a')) :
    ((r.furnace t).finish l g y).Match ((r.furnace t).finish l g' y') a a' φ U Y c h := by
  have hot := W.hot d
  have hot' := W'.hot d'
  have mw := profileWrap my (carries_periodic S' d'.has a')
  have each {θ θ'} (ht : Wrap h θ θ') :=
    e.oracle _ _ (hot.ready a θ) (hot'.ready a' θ')
      (AdditiveMatch.add mg (mw.freeze ht))
  have F : ProfileMatch φ U (Wrap h)
      (((r.furnace t).finish l g y).F a) (((r.furnace t).finish l g' y').F a') :=
    fun _ _ ht => (each ht).1
  have H : WaveMatch φ Y c (Wrap h) 2
      (((r.furnace t).finish l g y).H a) (((r.furnace t).finish l g' y').H a') :=
    fun _ _ ht => (each ht).2
  have see := (R.ready (R.valid.bare_ready (d.metric.2 a))).toSees
  have lk : DeviceLink φ Y c (Wrap h) r.oracle.Ω r.oracle.Ω (r.beacon.guard r.oracle.Ω)
      (r.beacon.guard r.oracle.Ω) r.beacon.device r.beacon.device :=
    ⟨e.link.χ, fun _ _ => (map_zero φ.mat).symm, fun hf hf' =>
      Multiplier.primitive see e.link e.phase hf.admit hf'.admit⟩
  obtain ⟨G, J⟩ := LinkTheory.sync (D := Set.univ) (fun L => wrapUnit L) (hot.session a) (hot'.session a')
    ⟨⟨trivial, fun _ _ => trivial⟩, .rfl, fun _ _ => trivial⟩ e.phase lk
    (start_sync (quadratic mg e.view) H)
  exact
    { y := my
      F := fun _ _ ht => F (wrap ht)
      eff := meanMatch F (carries_lifts S hot.F a)
      H := fun _ _ ht => H (wrap ht)
      J := J.eval (fun _ _ => trivial)
      G := match_generator G r.cap
      V := match_flux G r.cap }

/-! ## Symmetry at the vacuum solve -/

theorem solve_match [Axis.Theory] [BoilerTheory]
    (R : r.Warm) (S : r.Room l A P) (S' : r.Room l A' P')
    (L : (r.hearth A P).Lit (r.furnace t) l)
    (L' : (r.hearth A' P').Lit (r.furnace t) l)
    (e : r.Servo l a a' φ U Y c) (ops : r.OpsCheck P P' t a a' φ U h) {k k'}
    (d : (r.hearth A P).Paid (r.furnace t) l k)
    (d' : (r.hearth A' P').Paid (r.furnace t) l k')
    (mg : FieldMatch φ U (k.1 a) (k'.1 a'))
    (seed : ProfileMatch φ U (Shift h) (k.2 a) (k'.2 a')) :
    (r.solve t l k).Match (r.solve t l k') a a' φ U Y c h := by
  rw [Rig.solve, (r.furnace t).solve_finish l k, (r.furnace t).solve_finish l k']
  refine finish_match R S S' L.warm L'.warm e (L.solve_done d) (L'.solve_done d') mg ?_
  suffices ∀ n, ProfileMatch φ U (Shift h) ((r.furnace t).stage l k n a)
      ((r.furnace t).stage l k' n a') by
    intro θ θ' ht x hx
    exact (((L'.converges d').limZ.apply a').apply _).uniq
      (((((L.converges d).limZ.apply a).apply (θ, x)).linear φ.mat.toLinearMap).congr
        (.of_forall fun n => (this n ht hx).symm))
  intro n
  induction n with
  | zero =>
    rw [Furnace.stage_zero, Furnace.stage_zero, Pi.zero_apply, Pi.zero_apply]
    exact AdditiveMatch.zero
  | succ n ih =>
    rw [Furnace.stage_next, Furnace.stage_next]
    have w := L.stage_wave d n
    have w' := L'.stage_wave d' n
    have b := L.done d.metric w (L.stage_price d n)
    have b' := L'.done d'.metric w' (L'.stage_price d' n)
    have hot := L.warm.hot b
    have hot' := L'.warm.hot b'
    have m := finish_match R S S' L.warm L'.warm e b b' mg ih
    have mC := ops.C w.has w'.has ⟨L.wave_fine w a, w.sliced a⟩
      ⟨L'.wave_fine w' a', w'.sliced a'⟩ ih
    have mT := ops.T (carries_osc S hot) (carries_osc S' hot')
      (L.fine hot.F a).fineM_basic (L'.fine hot'.F a').fineM_basic
      (AdditiveMatch.sub m.F m.eff.inert)
    exact AdditiveMatch.sub (AdditiveMatch.add seed mC) mT

end VentProof
end

section
namespace VentProof

open ZoomCalc

variable [Zoom] {i : Type} [Finite i] {r : Rig i} {l : Load} {t u : Ret}
  {A : Ether} {P : Space (Site i)}

/-! ## Realizing receipts -/

section

variable {W : Score.World}

theorem patch [ArcTheory] [RawTheory] {r : Oracle} (R : r.Valid)
    {a g} (ready : r.Ready l a g) (x) : Raw.Patch r.w g x :=
  have h := R.patch a x
  (add_sub_cancel _ _ : r.venue a + (g - r.venue a) = g) ▸
  Raw.patch_add h ((ready.width.hol x).sub h.hol)
    (fun y hy => (ready.symm y).sub (h.symm _ hy))
    (Raw.priceOn_of_price ready.price) (by linarith only [R.floor_large l, R.pos])

theorem width [RawTheory] (S : r.Room l A P) {f} (hf : Rig.Carries P f) (a) :
    UniformZ r.oracle.w (f a) :=
  (uniform_matrix.mpr (fun j k => S.full.width (hf j k))).freeze a

theorem osc_symm [ClockTheory] {F : MP i} (symm : ∀ z, (F z).IsSymm) (z) :
    (Clock.osc F z).IsSymm := by
  refine (symm z).sub (show (Clock.mean F z.2).IsSymm from Matrix.ext fun j k => ?_)
  rw [Matrix.transpose_apply, ← Clock.mode_DC, Clock.mode_entry, Clock.mode_entry]
  exact congrArg (fun f => Clock.mode f 0 z.2) (funext fun w => (symm w).apply j k)

theorem osc_price [IntegrationTheory] {o : Output i} {Ω p Λ} {g : Air → MF}
    (h : o.Close Ω p (Output.base Λ g)) (a) :
    Price p (Clock.osc (o.F a)) := by
  intro z
  have e := ((h.F a) z)
  change Price p (o.F a z - Raw.E Λ (g a) z.2) at e
  refine e.sub_trans (Price.sub_symm ?_)
  have f := ((h.eff a) z.2)
  change Price p (o.eff a z.2 - Clock.mean (i := i) (inert (Raw.E Λ (g a))) z.2) at f
  rw [Clock.mean_inert] at f
  exact f

variable {p s : ℝ}

theorem claim_opt
    (R : r.Warm) (covers : r.Covers W) (th : r.Threshold l W p s)
    {g o} (hot : (r.hearth A P).Hot (r.furnace u) l g o)
    (hp : Price p o.y) (a) (t seed filter) :
    (r.receipt t seed filter).Claim W (o.pass a) (o.H a) (o.J a) ∧
    (r.receipt t seed filter).Opt W (g a) (o.H a) (o.J a) := by
  have hl : s + W.r + 1000 * r.oracle.w ≤ p - 20000 * r.oracle.w := by
    linarith only [th.room, R.valid.pos]
  have ew : W.r ≤ s + W.r + 1000 * r.oracle.w := by
    linarith only [th.nonneg, R.valid.pos]
  have low : 100 * r.oracle.w ≤ W.r := by
    linarith only [covers.cost, covers.ok.gain_pos, covers.ok.pos, covers.ok.reserve]
  have hc := (hot.close hp th.toggle).mono hl
  have pass := (hot.pass th.nonneg low hc.H).claim a
  have h : (r.receipt t seed filter).Claim W (o.pass a) (o.H a) (o.J a) :=
    (pass.restrict covers.port covers.cost le_rfl th.coverage).switch
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun ℓ => Lucid.Scope.admit_mono (pass.admitG ℓ) covers.port)
  have d := hc.mono ew
  refine ⟨h, ⟨_, h⟩, ?_, (d.J a).subset covers.port, Rig.shrinks⟩
  intro z hz
  have e : Price W.r (o.H a (0, z) - Clock.mean (o.H a) z) := h.osc (0, z) hz
  exact e.sub_symm.sub_trans (d.H a (0, z) (covers.port hz))

variable [Axis.Theory] [ClockTheory] [IntegrationTheory] [RawTheory]
  [ArcTheory] [AfterTheory]

theorem realize (R : r.Warm) (S : r.Room l A P)
    (H : (r.hearth A P).Warm (r.furnace u) l)
    (covers : r.Covers W) (th : r.Threshold l W p s) {g y}
    (d : (r.hearth A P).Done (r.furnace u) l g y)
    (price : Price p y)
    {a seed} {filter : MP i → Prop}
    (sy : r.dock.plan.zone.saneY (y a)) (mean : Clock.mean (y a) = 0)
    (fine : r.dock.plan.FineM (Clock.osc (((r.furnace u).finish l g y).F a)))
    (fp : y a = seed + (r.dock.ops t).C (y a) -
      (r.dock.ops t).T (Clock.osc (((r.furnace u).finish l g y).F a)))
    (hf : filter (Clock.osc (((r.furnace u).finish l g y).F a))) :
    ((r.furnace u).finish l g y).Realizes a W (r.receipt t seed filter) (g a) := by
  have hot := H.hot d
  obtain ⟨c, o⟩ := claim_opt R covers th hot price a t seed filter
  have ready := d.metric.2 a
  have lo : W.r ≤ p := by linarith only [th.room, th.nonneg, R.valid.pos]
  exact
    { claim := c
      opt := o
      vac :=
        { gw := ⟨a, R.valid.bare_ready ready⟩
          saneY := sy
          saneF := fine.fineM_basic
          strict := ⟨fine, hf⟩
          fp := ⟨seed, ⟨rfl, by change Price _ (seed - seed); rw [sub_self]; exact .zero⟩, fp⟩
          patch := fun _ => (patch R.valid ready _).mono covers.cost
          uniform := ready.width.mono covers.cost
          uniform_Y := (width S d.has a).mono covers.cost
          uniform_B := (width S (carries_osc S hot) a).mono covers.cost
          symm_Y := d.symm a
          symm_B := osc_symm (fun z => R.valid.symm (hot.ready a z.1) z.2)
          mean_Y := mean
          mean_B := Clock.mean_osc _
          price := (price.mono lo).apply a
          bound := ⟨_, osc_price (hot.close price th.toggle) a⟩ } }

theorem solve_realize [BoilerTheory]
    (R : r.Warm) (S : r.Room l A P)
    (L : (r.hearth A P).Lit (r.furnace t) l)
    (covers : r.Covers W) (th : r.Threshold l W p s) {k}
    (d : (r.hearth A P).Paid (r.furnace t) l k)
    (price : Price (p + r.oracle.w) k.2)
    {a} {filter : MP i → Prop}
    (hf : filter (Clock.osc ((r.solve t l k).F a))) :
    (r.solve t l k).Realizes a W (r.receipt t (k.2 a) filter) (k.1 a) := by
  have T := L.ticket d
  rw [Rig.solve, Furnace.solve_finish]
  rw [Rig.solve, Furnace.solve_F] at hf
  refine realize R S L.warm covers th (L.solve_done d) (T.y_price _ price)
    ⟨L.wave_fine T.graded.y a, T.graded.y.sliced a⟩ (T.graded.y.mean a) ?_ ?_ hf
  · have H := L.fine T.feedback.has a
    rwa [Furnace.solve_F] at H
  · have H := T.feedback.fixed a
    rwa [Furnace.solve_F] at H

end

/-! ## Putting together the law -/

-- Make the definitional invariance explicit to avoid a slow
-- defeq on furnaces with different operators in private replay.

theorem swap (o : Oracle) (w w' : Air → Raw.Ops (Clock i))
    (d : Air → Avg.Device i) (cap : ℕ) :
    (Furnace.mk o w d cap).finish = (Furnace.mk o w' d cap).finish :=
  rfl

theorem finish_eq (t : Ret) : r.finish = (r.furnace t).finish :=
  swap r.oracle (fun _ => r.dock.ops .full) (fun _ => r.dock.ops t) (fun _ => r.beacon.device) r.cap

theorem warm [ArcTheory] [IntegrationTheory] [HullTheory] [Lucid.LucidTheory] [Lucid.ScopeTheory]
    (R : r.Warm) (S : r.Room l A P) (t) : (r.hearth A P).Warm (r.furnace t) l where
  valid := R.valid
  cap := R.cap
  gain := R.gain
  le := R.le
  full := S.full
  angle hc := let ⟨_, v⟩ := S.fluid.width; (v _ hc).lifts
  ether := S.ether
  ether_bare := S.ether_bare
  steam h := {
    aura := Inflate.aura R S h
    aura_bare := Inflate.aura R S.bare h
    mean := Inflate.mean_mem S h
    single g hg := Uniaxial.single R S h g (fun t => (hg t).2)
  }

end VentProof
end

section

open ZoomCalc VentProof

public theorem ventTheory [Axis.Theory] [ClockTheory] [IntegrationTheory] [RawTheory]
    [ArcTheory] [GenericTheory] [FourierTheory] [HullTheory]
    [Lucid.LucidTheory] [Lucid.ScopeTheory] [Rotate.LinkTheory]
    [GraftTheory] [BoilerTheory] [AfterTheory] : VentTheory where
  warm := warm
  lit := fun h s => Inflate.lit h s
  finish_match := by
    intro _ _ _ _ _ _ _ _ _ t _ _ _ _ _ _ _ h s s'
    rw [finish_eq t]
    exact finish_match h s s' (warm h s _) (warm h s' _)
  solve_match h s s' := solve_match h.toWarm s.toRoom s'.toRoom (Inflate.lit h s) (Inflate.lit h s')
  play_shift := play_shift
  opsLink := opsLink
  finish_realizes := by
    intro _ _ _ _ _ _ _ _ t _ _ _ h s
    rw [finish_eq t]
    exact realize h s (warm h s _)
  solve_realizes h s := solve_realize h.toWarm s.toRoom (Inflate.lit h s)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.ventTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
