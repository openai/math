module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run.Phase
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Holo

/-!
# Coefficients on an energy wing

A common normalization applies to the through-horizon solver and to
the two-power expansions in the analytic scattering argument. In
particular the potentially large tail pressure operator can be written
using only regular operators (and scalar weights).

Here is the operator toolkit. The normalized coefficient data at a
single energy are called a chord. In a valid string of chords on the
energy band the complex scalar values encode ray direction, speeds and
background gas (with two powers removed). We build operators for one
wing as functions of such strings, by continuous linear operations on
continuous families of the coefficients from `Spec.Equations`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Set MeasureTheory Function Sphere Wing
open scoped Topology ContDiff FastInstances FastInstances.Normed Tempo

/-! Additional optional instance shortcuts for normed spaces (same
caveats as `Tempo`). -/

@[expose] public section

namespace Presto

variable (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F]
@[reducible] scoped instance (priority := 1100) : UniformSpace E := by infer_instance
@[reducible] scoped instance (priority := 1100) : PseudoMetricSpace E := by infer_instance

scoped instance (priority := 1100) [CompleteSpace E] [CompleteSpace F] :
    CompleteSpace (E × F) := by infer_instance

scoped instance (priority := 1100) [CompleteSpace E] (K : Type*)
    [TopologicalSpace K] [CompactSpace K] : CompleteSpace C(K, E) := by infer_instance

variable [NormedSpace ℂ E] [NormedSpace ℂ F]
scoped instance (priority := 1100) [CompleteSpace F] :
    CompleteSpace (E →L[ℂ] F) := by infer_instance
scoped instance (priority := 1100) : IsScalarTower ℂ ℂ E := by infer_instance
scoped instance (priority := 1100) : SMulCommClass ℂ ℂ E := by infer_instance

variable [NormedSpace ℝ E]
scoped instance (priority := 1100) : IsScalarTower ℝ ℂ E := by infer_instance
scoped instance (priority := 1100) : SMulCommClass ℝ ℂ E := by infer_instance
scoped instance (priority := 1100) : SMulCommClass ℂ ℝ E := by infer_instance

end Presto
end

open scoped Presto

/-! ## Some linear lifts -/

section

variable {E F I O : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup I] [NormedSpace ℂ I]
    [NormedAddCommGroup O] [NormedSpace ℂ O]

private def along : C(K, E →L[ℂ] F) →L[ℂ] C(K, E) →L[ℂ] C(K, F) := by
  let op (p : C(K, E →L[ℂ] F) × C(K, E)) : C(K, F) :=
    ⟨_, p.1.continuous.clm_apply p.2.continuous⟩
  refine IsBoundedBilinearMap.toContinuousLinearMap (f := op) ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl
  · exact fun a _ _ => ContinuousMap.ext fun e => map_add (a e) _ _
  · exact fun _ a _ => ContinuousMap.ext fun e => map_smul (a e) _ _
  · refine ⟨1, one_pos, fun a f => ?_⟩
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg a) (norm_nonneg f))).mpr fun e =>
      (a e).le_of_opNorm_le_of_le (a.norm_coe_le_norm _) (f.norm_coe_le_norm _)

/-- Lift a band of linear maps to a new source and target via specified maps. -/
private def raise (a : I →L[ℂ] C(K, E)) (b : C(K, F) →L[ℂ] O) :
    C(K, E →L[ℂ] F) →L[ℂ] I →L[ℂ] O :=
  ((ContinuousLinearMap.compL ℂ _ _ _ b).comp
    ((ContinuousLinearMap.compL ℂ _ _ _).flip a)).comp along

private theorem raise_apply (a : I →L[ℂ] C(K, E)) (b : C(K, F) →L[ℂ] O)
    (f : C(K, E →L[ℂ] F)) (i : I) :
    raise a b f i = b (along f (a i)) := rfl

private def constant : E →L[ℂ] C(K, E) where
  toFun := ContinuousMap.const K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst

private def jointMap : E × Packet F →L[ℂ] C(K, E × F) where
  toFun x := (constant x.1).prodMk (Packet.incl x.2)
  map_add' u v := by rw [Prod.snd_add, map_add]; rfl
  map_smul' c v := by rw [Prod.smul_snd, map_smul]; rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.fst.prodMk ((Packet.incl.continuous.comp continuous_fst.snd).eval continuous_snd))

private def clip : ℝ → K := projIcc _ _ (by norm_num)

omit [NormedSpace ℂ F] in
private theorem int_clip (f : C(K, F)) : IntegrableOn (fun e => f (clip e)) K :=
  (f.continuous.comp continuous_projIcc).continuousOn.integrableOn_compact isCompact_Icc

private def sumBand : C(K, F) →L[ℂ] F :=
  let t : C(K, F) →ₗ[ℂ] F := {
    toFun := fun f => ∫ e in K, f (clip e)
    map_add' := fun f g => integral_add (int_clip f) (int_clip g)
    map_smul' := fun c f => integral_smul c (fun e => f (clip e)) }
  t.mkContinuous (volume.real K) fun f => by
    rw [mul_comm]
    exact norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun e _ => f.norm_coe_le_norm _)

end

/-! ## Chords and instruments -/

variable {m : ℕ}

@[expose] public section

/-- Coefficient data at one energy.

* `x`: scaling for inverse momentum (1 for tr, −q for ta).
* `l`: radial connection coefficient.
* `rate`: pace.
* `vol`: quadrature weight, including radius squared.
* `ray`: scaled ray with `x/z` as second entry.
* `particle`: scaled particle with entries
  `(f, x*f_y, z*f_z)` divided by a common scalar.
-/
abbrev Chord := ((ℂ × ℂ) × (ℂ × ℂ)) × Ray × Particle

namespace Chord

def x (s : Chord) := s.1.1.1
def l (s : Chord) := s.1.1.2
def rate (s : Chord) := s.1.2.1
def vol (s : Chord) := s.1.2.2
def ray (s : Chord) := s.2.1
def particle (s : Chord) := s.2.2

def pressure (s : Chord) : Polar m × Gas m →L[ℂ] Source m :=
  s.vol • stressScale s.x s.ray s.particle.1

def emit (s : Chord) : State m →L[ℂ] Gas m :=
  s.rate • gasScale s.x s.l s.ray s.particle

private def slow (s : Chord) : Gas m →L[ℂ] Gas m :=
  s.rate • ContinuousLinearMap.id ℂ _

private def rotate (s : Chord) : Gas m →L[ℂ] Gas m :=
  s.rate • s.ray.1 • spin

theorem cd_pressure : ContDiff ℂ ω (pressure (m := m)) :=
  contDiff_fst.snd.snd.smul (contDiff_stressScale.comp
    (contDiff_fst.fst.fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)))

theorem cd_emit : ContDiff ℂ ω (emit (m := m)) :=
  contDiff_fst.snd.fst.smul (contDiff_gasScale.comp
    (contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.prodMk contDiff_snd)))

private theorem cd_slow : ContDiff ℂ ω (slow (m := m)) :=
  contDiff_fst.snd.fst.smul contDiff_const

private theorem cd_rotate : ContDiff ℂ ω (rotate (m := m)) :=
  contDiff_fst.snd.fst.smul (contDiff_snd.fst.fst.smul contDiff_const)

theorem pressure_zero {s : Chord} (h : s.particle = 0) :
    s.pressure (m := m) = 0 := by
  rw [pressure, h, Prod.fst_zero, stressScale_zero, smul_zero]

theorem emit_zero {s : Chord} (h : s.particle = 0) :
    s.emit (m := m) = 0 := by
  rw [emit, h, gasScale_zero, smul_zero]

end Chord

/-- Operators on one wing of a packet system. -/
abbrev Instrument (m : ℕ) :=
  ((Polar m × BandData m) →L[ℂ] Source m) ×
  (State m →L[ℂ] BandData m) ×
  (BandData m →L[ℂ] BandData m) ×
  (BandData m →L[ℂ] BandData m)

def Instrument.load (i : Instrument m) := i.1
def Instrument.spray (i : Instrument m) := i.2.1
def Instrument.noise (i : Instrument m) := i.2.2.1
def Instrument.wheel (i : Instrument m) (lam : ℂ) :=
  (1+lam) • i.noise - i.2.2.2

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : Chord → E}

private def sound (h : ContDiff ℂ ω f) (p : C(K, Chord)) : C(K, E) :=
  ⟨_, h.continuous.comp p.continuous⟩

private theorem diff_sound [CompleteSpace E] (h : ContDiff ℂ ω f) :
    Differentiable ℂ (sound h) :=
  differentiableOn_univ.mp (Holo.of_uncurry isOpen_univ
    (h.continuous.comp (continuous_fst.eval continuous_snd)).continuousOn
    (fun e => ((h.differentiable (by decide)).comp
      (ContinuousMap.evalCLM ℂ e).differentiable).differentiableOn))

private def instrument (p : C(K, Chord)) : Instrument m :=
  (raise jointMap sumBand (sound Chord.cd_pressure p),
   raise constant Packet.project (sound Chord.cd_emit p),
   raise Packet.incl Packet.project (sound Chord.cd_slow p),
   raise Packet.incl Packet.project (sound Chord.cd_rotate p))

private theorem diff_instrument : Differentiable ℂ (instrument (m := m)) :=
  ((raise _ _).differentiable.comp (diff_sound _)).prodMk
    (((raise _ _).differentiable.comp (diff_sound _)).prodMk
      (((raise _ _).differentiable.comp (diff_sound _)).prodMk
        ((raise _ _).differentiable.comp (diff_sound _))))

end

public section

def music (f : ℝ → Chord) : Instrument m :=
  instrument (tab f)

theorem music_congr {f g : ℝ → Chord} (h : EqOn f g K) :
    music (m := m) f = music g := by
  rw [music, music, tab, tab, show (fun e : K => f e) = (fun e : K => g e)
    from funext fun e => h e.property]

theorem cd_music {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ → Chord} {x : X} (h : ∀ e ∈ K, ContDiffAt ℝ n (uncurry f) (x, e)) :
    ContDiffAt ℝ n (fun x => music (m := m) (f x)) x := by
  have cd := contDiffOn_univ.mp
    (Holo.smooth isOpen_univ (diff_instrument (m := m)).differentiableOn)
  have le : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact ((cd.restrict_scalars ℝ).of_le le).comp_contDiffAt x (cd_tab h)

theorem diff_music {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → ℝ → Chord} {s : Set X} (hs : IsOpen s)
    (hc : ContinuousOn (uncurry f) (s ×ˢ K))
    (hd : ∀ e ∈ K, DifferentiableOn ℂ (fun x => f x e) s) :
    DifferentiableOn ℂ (fun x => music (m := m) (f x)) s :=
  diff_instrument.comp_differentiableOn (Holo.mkD hs
    (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn fun z h => ⟨h.1, z.2.property⟩)
    (fun e => hd _ e.property))

private theorem project_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : C(K, E)} {f : ℝ → E} (eq : ∀ e : K, b e = f e)
    (hz : ∀ e ∈ K, e ∉ Ioo 1.6 1.9 → f e = 0) {e : ℝ} (he : e ∈ K) :
    Packet.project b e = f e := by
  have hc : ContinuousOn f K :=
    continuousOn_iff_continuous_domRestrict.mpr (b.continuous.congr eq)
  rw [← Packet.mk_on hc
    (hz _ (by constructor <;> norm_num) (by simp))
    (hz _ (by constructor <;> norm_num) (by simp)) he,
    Packet.mk_eq, ← funext eq, ContinuousMap.mkD_of_continuous b.continuous]
  rfl

variable {f : ℝ → Chord}

theorem load_eq (h : ContinuousOn f K) (u : Polar m) (b : BandData m) :
    (music f).load (u, b) = ∫ e in K, (f e).pressure (u, b e) := by
  let v := sound (Chord.cd_pressure (m := m)) (tab f)
  change raise jointMap sumBand v (u, b) = _
  rw [raise_apply]
  apply setIntegral_congr_fun measurableSet_Icc
  intro e he
  change (tab f (clip e)).pressure (u, Packet.incl b (clip e)) = _
  rw [tab_apply h, Packet.incl_apply, clip, projIcc_of_mem _ he]

theorem spray_eq (h : ContinuousOn f K)
    (hz : ∀ e ∈ K, e ∉ Ioo 1.6 1.9 → (f e).particle = 0)
    (s : State m) {e : ℝ} (he : e ∈ K) :
    (music f).spray s e = (f e).emit s := by
  let v := sound (Chord.cd_emit (m := m)) (tab f)
  change raise constant Packet.project v s e = _
  rw [raise_apply]
  apply project_eval (f := fun e => (f e).emit s) _ _ he
  · intro e
    change (tab f e).emit s = _
    rw [tab_apply h]
  · intro e he hn
    rw [Chord.emit_zero (hz e he hn)]
    rfl

private theorem self_eq {L : Chord → (Gas m →L[ℂ] Gas m)} (hL : ContDiff ℂ ω L)
    (h : ContinuousOn f K) (b : BandData m) (e : ℝ) :
    raise Packet.incl Packet.project (sound hL (tab f)) b e = L (f e) (b e) := by
  by_cases he : e ∈ K
  · rw [raise_apply]
    apply project_eval (f := fun e => L (f e) (b e)) _ _ he
    · intro e
      change L (tab f e) (Packet.incl b e) = _
      rw [tab_apply h, Packet.incl_apply]
    · intro e _ hn
      rw [Packet.vanish _ hn, map_zero]
  · have hn : e ∉ Ioo 1.6 1.9 := fun l => he (Ioo_subset_Icc_self l)
    rw [Packet.vanish _ hn, Packet.vanish _ hn, map_zero]

theorem noise_eq (h : ContinuousOn f K) (b : BandData m) (e : ℝ) :
    (music f).noise b e = (f e).rate • b e :=
  self_eq Chord.cd_slow h b e

theorem wheel_eq (h : ContinuousOn f K) (lam : ℂ) (b : BandData m) (e : ℝ) :
    (music f).wheel lam b e =
      (f e).rate • ((1+lam) • b e - (f e).ray.1 • spin (b e)) := by
  have r : (music f).2.2.2 b e = (f e).rate • (f e).ray.1 • spin (b e) :=
    self_eq Chord.cd_rotate h b e
  rw [Instrument.wheel, sub_apply, smul_apply,
    Packet.sub_apply, Packet.smul_apply, noise_eq h, r, smul_comm, ← smul_sub]

theorem load_zero (h : ContinuousOn f K) (z : ∀ e ∈ K, (f e).particle = 0) :
    (music (m := m) f).load = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨u, b⟩
  rw [load_eq h]
  have : ∀ e ∈ K, (f e).pressure (u, b e) = 0 := fun e he => by
    rw [Chord.pressure_zero (z e he)]
    rfl
  exact (setIntegral_congr_fun measurableSet_Icc this).trans (integral_zero ..)

theorem spray_zero (h : ContinuousOn f K) (z : ∀ e ∈ K, (f e).particle = 0) :
    (music (m := m) f).spray = 0 := by
  apply ContinuousLinearMap.ext
  intro s
  apply Packet.ext_band
  intro e he
  rw [spray_eq h (fun e he _ => z e he) _ he, Chord.emit_zero (z e he),
    zero_apply, zero_apply, Packet.zero_apply]

end

/-! ## Actual strings -/

@[expose] public section

variable {p : Pair} {i : Bool} {g : Radial} {y e : ℝ}

def xc (g : Radial) (y : ℝ) : ℂ := -(g.q y : ℂ)

def vol (g : Radial) (y e : ℝ) : ℂ := (g.R y : ℂ)^2 * (gap (g.q y) e : ℂ)⁻¹

def treble (g : Radial) (y e : ℝ) : Chord :=
  let z := tr.z (g.q y) e
  (((1, g.l y), tr.pace (g.q y) e, vol g y e),
    ((z : ℂ), (z : ℂ)⁻¹, (e : ℂ)),
    particle g y z)

/-- Tail formula with parameters (energy sign and scaled particle). -/
def echo (g : Radial) (σ : ℝ) (y e : ℝ) (j : Particle) : Chord :=
  let Z : ℂ := Pair.zTr (g.q y) e
  let t : ℂ := σ
  (((xc g y, g.l y), ta.pace (g.q y) e, vol g y e),
    (xc g y * (2*t / Z), t * Z / 2, t * e),
    j)

def attenuate (X P : ℂ) (j : Particle) : Particle :=
  (j.1/P, X*j.2.1/P, j.2.2/P)

/-- Actual tail data with a power `P` removed. -/
def bass (g : Radial) (y : ℝ) (P : ℂ) (e : ℝ) : Chord :=
  echo g (way (g.q y)) y e (attenuate (xc g y) P (particle g y (ta.z (g.q y) e)))

theorem Deck.xne (h : Deck p i y) : xc (p.rad i) y ≠ 0 :=
  neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr h.ne)

/-- Regularity and support at a fixed radial point. -/
structure Pitch (f : ℝ → Chord) : Prop where
  cont : ContinuousOn f K
  quiet : ∀ e, 1.5 < e → e ∉ Ioo 1.6 1.9 → (f e).particle = 0

theorem Pitch.spray {f : ℝ → Chord} (h : Pitch f) (s : State m) (he : 1.5 < e) :
    (music f).spray s e = (f e).emit s := by
  by_cases l : e ∈ Ioo 1.6 1.9
  · exact spray_eq h.cont (fun e he => h.quiet e (wide he)) s (Ioo_subset_Icc_self l)
  · rw [Packet.vanish _ l, Chord.emit_zero (h.quiet e he l), zero_apply]

variable {n : ℕ}

theorem radial_mono (h : RadialAt g n y) {k : ℕ} (hk : k ≤ n) : RadialAt g k y := by
  have l : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  exact ⟨h.q.of_le l, h.k.of_le l, h.R.of_le l, h.l.of_le l, fun z => (h.f z).of_le l⟩

private theorem cd_vol (h : RadialAt g n y) (hq : -1 < g.q y) (he : 1.5 < e) :
    ContDiffAt ℝ n (uncurry (vol g)) (y, e) :=
  ((cplx (h.R.comp (y, e) contDiffAt_fst)).pow _).mul
    ((cplx (cd_gap (h.q.comp (y, e) contDiffAt_fst) contDiffAt_snd hq he)).inv
      (Complex.ofReal_ne_zero.mpr (gap_pos hq he).ne'))

theorem cd_treble (h : RadialAt g (n+1) y) (hq : -1 < g.q y) (he : 1.5 < e) :
    ContDiffAt ℝ n (uncurry (treble g)) (y, e) := by
  have c : tr.Chart (g.q y) e := ⟨hq, he, by simp⟩
  have h' := radial_mono h (Nat.le_succ n)
  have q := h'.q.comp (y, e) contDiffAt_fst
  have z := c.cd_z q contDiffAt_snd
  exact ((contDiffAt_const.prodMk (cplx (h'.l.comp (y, e) contDiffAt_fst))).prodMk
    ((cplx (cd_pace tr q contDiffAt_snd hq he)).prodMk (cd_vol h' hq he))).prodMk
      (((cplx z).prodMk (((cplx z).inv (Complex.ofReal_ne_zero.mpr c.pos.ne')).prodMk
        (cplx contDiffAt_snd))).prodMk
        ((h.particle (tr.z (g.q y) e)).comp (g := uncurry (particle g)) (y, e) (contDiffAt_fst.prodMk z)))

theorem cd_divc {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {n : ℕ∞ω} {f g : X → ℂ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) (ne : g x ≠ 0) :
    ContDiffAt ℝ n (fun t => f t / g t) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv ne)

theorem cd_echo (h : RadialAt g n y) (hq : -1 < g.q y) (he : 1.5 < e)
    {j : ℝ × ℝ → Particle} (hj : ContDiffAt ℝ n j (y, e)) (σ : ℝ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => echo g σ p.1 p.2 (j p)) (y, e) := by
  have c : tr.Chart (g.q y) e := ⟨hq, he, by simp⟩
  have q := h.q.comp (y, e) contDiffAt_fst
  have z := cplx (c.cd_z q contDiffAt_snd)
  have x := (cplx q).neg
  exact ((x.prodMk (cplx (h.l.comp (y, e) contDiffAt_fst))).prodMk
    ((cplx (cd_pace ta q contDiffAt_snd hq he)).prodMk (cd_vol h hq he))).prodMk
      (((x.mul (cd_divc contDiffAt_const z
        (Complex.ofReal_ne_zero.mpr c.pos.ne'))).prodMk
          (((contDiffAt_const.mul z).div_const _).prodMk
            (contDiffAt_const.mul (cplx contDiffAt_snd)))).prodMk hj)

theorem cd_bass (h : RadialAt g (n+1) y) (hc : ta.Chart (g.q y) e)
    {P : ℝ → ℂ} (hp : ContDiffAt ℝ n P y) (ne : P y ≠ 0) :
    ContDiffAt ℝ n (fun t : ℝ × ℝ => bass g t.1 (P t.1) t.2) (y, e) := by
  have h' := radial_mono h (Nat.le_succ n)
  have q := h'.q.comp (y, e) contDiffAt_fst
  have z := hc.cd_z q contDiffAt_snd
  have j := (h.particle (ta.z (g.q y) e)).comp (y, e) (contDiffAt_fst.prodMk z)
  have v := hp.comp (y, e) contDiffAt_fst
  have scaled := (cd_divc j.fst v ne).prodMk
    ((cd_divc ((cplx q).neg.mul j.snd.fst) v ne).prodMk (cd_divc j.snd.snd v ne))
  refine (cd_echo h' hc.base hc.wide scaled (way (g.q y))).congr_of_eventuallyEq ?_
  filter_upwards [way_eventually q.continuousAt (hc.exists_ rfl)] with t ht
  change way (g.q t.1) = way (g.q y) at ht
  rw [bass, ht]
  rfl

private theorem Site.quiet (h : Site p i y) {w : Wing} (c : w.Chart ((p.rad i).q y) e)
    (he : e ∉ Ioo 1.6 1.9) :
    particle (p.rad i) y (w.z ((p.rad i).q y) e) = 0 :=
  particle_zero h.valid h.lt c.pos (by rw [c.abs_eng]; exact he)

theorem Site.pitch_tr (h : Site p i y) (hr : RadialAt (p.rad i) 1 y) :
    Pitch (treble (p.rad i) y) where
  cont _ he :=
    ((cd_treble (n := 0) hr h.base (wide he)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  quiet _ he := h.quiet ⟨h.base, he, by simp⟩

theorem Deck.pitch_tr (h : Deck p i y) : Pitch (treble (p.rad i) y) :=
  h.toSite.pitch_tr (h.rad _)

theorem Deck.pitch_ta (h : Deck p i y) {P : ℂ} (ne : P ≠ 0) :
    Pitch (bass (p.rad i) y P) where
  cont _ he :=
    ((cd_bass (n := 0) (h.rad _) ((h.both ta).chart he) contDiffAt_const ne).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  quiet e he hn := by
    have c : ta.Chart ((p.rad i).q y) e := ⟨h.base, he, fun _ => h.ne⟩
    change attenuate _ _ _ = _
    rw [h.toSite.quiet c hn]
    simp [attenuate]

private theorem tr_ray (c : tr.Chart (g.q y) e) :
    ray (g.q y) (tr.z (g.q y) e) = (treble g y e).ray := by
  rw [ray, c.eng, Complex.ofReal_inv, sgn, one_mul]
  rfl

private theorem way_sq (q : ℝ) : (way q : ℂ)^2 = 1 := by
  unfold way
  split <;> norm_num

theorem z_bass (c : ta.Chart (g.q y) e) (P : ℂ) :
    (bass g y P e).ray.1 = ta.z (g.q y) e := by
  change -(g.q y : ℂ) * (2*(way (g.q y) : ℂ) / _) = _
  rw [z, ta_scaled c.base c.wide]
  push_cast
  rfl

private theorem ta_ray (c : ta.Chart (g.q y) e) (P : ℂ) :
    let r := (bass g y P e).ray
    ray (g.q y) (ta.z (g.q y) e) = (r.1, r.2.1 / xc g y, r.2.2) := by
  rw [ray, c.eng, Complex.ofReal_inv, Complex.ofReal_mul]
  refine Prod.ext (z_bass c P).symm (Prod.ext ?_ rfl)
  dsimp only
  rw [← z_bass c P]
  change (xc g y * (2*(way (g.q y) : ℂ)/_))⁻¹ =
    ((way (g.q y) : ℂ) * _ / 2) / _
  rw [mul_inv, inv_div]
  have nz : (way (g.q y) : ℂ) ≠ 0 := fun h => by
    have := way_sq (g.q y)
    rw [h] at this
    norm_num at this
  field_simp
  rw [way_sq, mul_one]

private theorem ta_particle {P : ℂ} (ne : P ≠ 0) (nx : xc g y ≠ 0) (e : ℝ) :
    let j := (bass g y P e).particle
    particle g y (ta.z (g.q y) e) =
      (P*j.1, P*(j.2.1/xc g y), P*j.2.2) := by
  dsimp only [bass, echo, Chord.particle, attenuate]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp

/-- Stretch three slots of pressure independently. -/
def zoom (a b c : ℂ) : Source m →L[ℂ] Source m :=
  ContinuousLinearMap.prodMap (a • ContinuousLinearMap.id ℂ _)
    (ContinuousLinearMap.prodMap (b • ContinuousLinearMap.id ℂ _)
      (c • ContinuousLinearMap.id ℂ _))

theorem zoom_apply (a b c : ℂ) (t : Source m) :
    zoom a b c t = (a • t.1, b • t.2.1, c • t.2.2) := rfl

theorem cd_zoom : ContDiff ℂ ω
    (fun p : ℂ × ℂ × ℂ => zoom (m := m) p.1 p.2.1 p.2.2) := by
  let L : (ℂ × ℂ × ℂ) →ₗ[ℂ] (Source m →L[ℂ] Source m) := {
    toFun p := zoom p.1 p.2.1 p.2.2
    map_add' := fun p q => ContinuousLinearMap.ext fun t => by
      simp only [add_apply, zoom_apply, Prod.fst_add, Prod.snd_add, add_smul, Prod.mk_add_mk]
    map_smul' := fun a p => ContinuousLinearMap.ext fun t => by
      simp only [RingHom.id_apply, smul_apply, zoom_apply, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
        smul_eq_mul, mul_smul] }
  exact L.toContinuousLinearMap.contDiff

/-! ## Normalized pressure -/

theorem Site.drop_tr (h : Site p i y) (hr : RadialAt (p.rad i) 1 y)
    (u : Polar m) (b : BandData m) :
    drop tr (p.rad i) y u b = (music (treble (p.rad i) y)).load (u, b) := by
  rw [load_eq (h.pitch_tr hr).cont, drop, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro e he
  dsimp only
  rw [tr_ray (h.wide_tr.chart he), smul_smul, Chord.pressure, smul_apply]
  rfl

theorem Deck.drop_ta (h : Deck p i y) {P : ℂ} (ne : P ≠ 0)
    (u : Polar m) (b : BandData m) :
    drop ta (p.rad i) y u b =
      zoom (P / xc (p.rad i) y ^ 2) (P / xc (p.rad i) y) P
        ((music (bass (p.rad i) y P)).load (P • u, b)) := by
  rw [load_eq (h.pitch_ta ne).cont, drop, ← integral_smul,
    ← ContinuousLinearMap.integral_comp_comm]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro e he
    have c := (h.both ta).chart he
    have f : ((p.rad i).f y _ : ℂ) = P* (bass (p.rad i) y P e).particle.1 :=
      congrArg Prod.fst (ta_particle ne h.xne e)
    dsimp only
    rw [ta_ray c P, f, stressInt_scale h.xne, smul_smul, Chord.pressure, smul_apply,
      map_smul, zoom_apply]
    rfl
  · exact ContinuousOn.integrableOn_compact isCompact_Icc
      ((Chord.cd_pressure.continuous.comp_continuousOn (h.pitch_ta ne).cont).clm_apply
        (continuousOn_const.prodMk b.continuous.continuousOn))

/-! ## The packet system -/

abbrev PacketState (m : ℕ) := State m × BandData m × BandData m
abbrev PacketSource (m : ℕ) := Source m × BandData m × BandData m

def packets {E : Type} (g : Radial) (F : Fields E m) (y : ℝ) :
    E × BandData m × BandData m :=
  (F.state y, pack tr g F y, pack ta g F y)

def load (X P : ℂ) (T B : Instrument m) (s : PacketState m) : Source m :=
  T.load (s.1.1, s.2.1) +
    zoom (P/X^2) (P/X) P (B.load (P • s.1.1, s.2.2))

/-- Packet ODE, for state, derivative and forcing at a regular
point off the horizon. `P` is the chosen tail power; `X=-q`. -/
structure Flight (X P : ℂ) (lam : ℂ) (p : Params) (T B : Instrument m)
    (s v : PacketState m) (r : PacketSource m) : Prop where
  du : v.1.1 = du p.l s.1
  dw : v.1.2.1 = evolveW lam p (s.1, load X P T B s + r.1)
  dd : X • v.1.2.2 = -alpha lam p • s.1.2.2 +
    drive p (s.1.1, s.1.2.1, (load X P T B s + r.1).2.2)
  dt : v.2.1 = T.wheel lam s.2.1 + T.spray s.1 + T.noise r.2.1
  db : X • v.2.2 = B.wheel lam s.2.2 +
    (P/X) • B.spray (s.1.1, X • s.1.2) + B.noise r.2.2

def ActualFlight (g : Radial) (lam : ℂ) (y : ℝ) (P : ℂ) :=
  Flight (m := m) (xc g y) P lam (params g y)
    (music (treble g y)) (music (bass g y P))

namespace Deck

variable (h : Deck p i y)
include h
local notation "G" => p.rad i

theorem load_eq_stress {Q : Profile m} (hq : Q.RegAt G n y) {P : ℂ} (ne : P ≠ 0) :
    load (xc G y) P (music (treble G y)) (music (bass G y P)) (packets G Q y) =
      stress G y (Q.state y).1 (Q.gas y) := by
  rw [h.stress_split hq, h.toSite.drop_tr (h.rad _), h.drop_ta ne]
  rfl

private theorem spray_bass {P : ℂ} (ne : P ≠ 0) (s : State m)
    (he : e ∈ K) :
    let z := ta.z ((G).q y) e
    (ta.pace ((G).q y) e : ℂ) • gasSource ((G).l y) (ray ((G).q y) z) (particle G y z) s =
      (P / xc G y) • (music (bass G y P)).spray (s.1, xc G y • s.2) e := by
  have c := (h.both ta).chart he
  have ss : (s.1, xc G y • s.2) = xc G y • ((xc G y)⁻¹ • s.1, s.2) := by
    exact Prod.ext (smul_inv_smul₀ h.xne _).symm rfl
  dsimp only
  rw [ta_ray c P, ta_particle ne h.xne, gasSource_scale h.xne,
    (h.pitch_ta ne).spray _ (wide he), ss, map_smul, smul_smul (P / _) _,
    div_mul_cancel₀ _ h.xne, smul_comm _ P, Chord.emit, smul_apply]
  rfl

omit h in
private theorem ext_iff {a b : BandData m} : a = b ↔ ∀ e ∈ K, a e = b e :=
  ⟨by rintro rfl _ _; rfl, Packet.ext_band⟩

variable {lam : ℂ} {F : Force m} {Q : Profile m}

private theorem dt_iff :
    (∀ e ∈ K, WindAt tr G lam F Q y e) ↔
      let T := music (m := m) (treble G y)
      deriv (pack tr G Q) y = T.wheel lam (pack tr G Q y) +
        T.spray (Q.state y) + T.noise (pack tr G F y) := by
  dsimp only
  rw [ext_iff]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  have c := (h.both tr).chart he
  simp only [WindAt, x, Complex.ofReal_one, one_smul, Packet.add_apply]
  rw [wheel_eq h.pitch_tr.cont, h.pitch_tr.spray _ c.wide, noise_eq h.pitch_tr.cont,
    smul_add, smul_add, tr_ray c, Chord.emit, smul_apply]
  rfl

private theorem db_iff {P : ℂ} (ne : P ≠ 0) :
    (∀ e ∈ K, WindAt ta G lam F Q y e) ↔
      let B := music (m := m) (bass G y P)
      xc G y • deriv (pack ta G Q) y = B.wheel lam (pack ta G Q y) +
        (P / xc G y) • B.spray ((Q.state y).1, xc G y • (Q.state y).2) +
        B.noise (pack ta G F y) := by
  dsimp only
  rw [ext_iff]
  refine forall_congr' fun e => forall_congr' fun he => ?_
  have c := (h.both ta).chart he
  simp only [WindAt, x, Complex.ofReal_neg, Packet.add_apply, Packet.smul_apply]
  rw [smul_add, smul_add, h.spray_bass ne _ he,
    wheel_eq (h.pitch_ta ne).cont, noise_eq (h.pitch_ta ne).cont, z_bass c]
  rfl

theorem cd_packets {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Fields E m}
    (hf : f.RegAt G n y) : ContDiffAt ℝ n (packets G f) y :=
  hf.state.prodMk ((cd_pack hf (h.rad _).q (h.both tr)).prodMk
    (cd_pack hf (h.rad _).q (h.both ta)))

theorem flight_iff {P : ℂ} (ne : P ≠ 0)
    (hq : ∀ᶠ t in 𝓝 y, Q.RegAt G n t)
    (hf : F.RegAt G n y) (hn : 1 ≤ n) :
    ReducedAt G lam n F Q y ↔
      ActualFlight G lam y P (packets G Q y) (deriv (packets G Q) y) (packets G F y) := by
  have dt (w) := der_pack hq (h.rad _).q hn (h.both w)
  have q := hq.self_of_nhds
  have d : HasDerivAt (packets G Q)
      (deriv Q.state y, deriv (pack tr G Q) y, deriv (pack ta G Q) y) y :=
    (q.differentiableAt hn).hasDerivAt.prodMk ((dt tr).prodMk (dt ta))
  rw [d.deriv]
  have e := h.load_eq_stress q ne
  constructor
  · intro r
    have g := r.evo h.ne
    have w := (h.vlasov_iff hq hf hn).mp g.gas
    exact ⟨g.du, by rw [e]; exact g.dw, by rw [e]; exact g.dd,
      h.dt_iff.mp (w tr), (h.db_iff ne).mp (w ta)⟩
  intro r
  refine ⟨q, fun _ => ⟨r.du, ?_, ?_, ?_⟩⟩
  · rw [total, ← e]
    exact r.dw
  · rw [total, ← e]
    exact r.dd
  · apply (h.vlasov_iff hq hf hn).mpr
    rintro (_|_)
    · exact h.dt_iff.mpr r.dt
    · exact (h.db_iff ne).mpr r.db

end Deck

/-! ## Smooth coefficients for the large-rate solver

Use two tail copies (one for each side of the horizon).
On its own side the chord is the ordinary bass. On the other side,
continue the ray entries smoothly, with particle zero.
-/

inductive Side
| lo
| hi
deriving DecidableEq

namespace Side

def sign : Side → ℝ
  | lo => 1
  | hi => -1

def flip : Side → Side
  | lo => hi
  | hi => lo

def Active (s : Side) (q : ℝ) : Prop := 0 < -(s.sign) * q

instance (s : Side) (q : ℝ) : Decidable (s.Active q) := Real.decidableLT _ _

variable {q : ℝ} {s : Side}

@[simp] theorem lo_active : lo.Active q ↔ q < 0 := by simp [Active, sign]
@[simp] theorem hi_active : hi.Active q ↔ 0 < q := by simp [Active, sign]

theorem Active.ne (h : s.Active q) : q ≠ 0 := by
  intro e
  simp [Active, e] at h

theorem exists_active (ne : q ≠ 0) : ∃ s : Side, s.Active q := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨lo, lo_active.mpr h⟩
  · exact ⟨hi, hi_active.mpr h⟩

theorem Active.eq (h : s.Active q) : s.sign = way q := by
  cases s
  · rw [sign, way, ite_eq_left (lo_active.mp h)]
  · rw [sign, way, ite_eq_right (hi_active.mp h).not_gt]

theorem Active.other (h : s.Active q) : ¬s.flip.Active q := by
  cases s
  · rw [flip, hi_active]; exact (lo_active.mp h).not_gt
  · rw [flip, lo_active]; exact (hi_active.mp h).not_gt

theorem Active.eventually (h : s.Active (g.q y)) (hq : ContinuousAt g.q y) :
    ∀ᶠ t in 𝓝 y, s.Active (g.q t) :=
  (continuousAt_const.mul hq).eventually (lt_mem_nhds h)

theorem flip_active (hn : q ≠ 0) (h : ¬s.Active q) : s.flip.Active q := by
  cases s
  · rw [flip, hi_active]; rw [lo_active] at h; exact lt_of_le_of_ne (le_of_not_gt h) hn.symm
  · rw [flip, lo_active]; rw [hi_active] at h; exact lt_of_le_of_ne (le_of_not_gt h) hn

end Side

/-- Power used to rescale tail perturbations in the large-rate solver. -/
def depth (n : ℕ) := 8*(n+1)

theorem depth_pos (n : ℕ) : 0 < depth n := by unfold depth; omega

theorem depth_even (n : ℕ) : Even (depth n) :=
  (show Even 8 by decide).mul_right _

def splitBass (g : Radial) (n : ℕ) (s : Side) (y e : ℝ) : Chord :=
  echo g s.sign y e <|
    if s.Active (g.q y) then
      attenuate (xc g y) (xc g y ^ (depth n+8)) (particle g y (ta.z (g.q y) e))
    else 0

variable {s : Side}

theorem split_active (ha : s.Active (g.q y)) (n : ℕ) :
    splitBass g n s y = bass g y (xc g y ^ (depth n+8)) := by
  funext
  rw [splitBass, ite_eq_left ha, ha.eq]
  rfl

theorem split_inactive (ha : ¬s.Active (g.q y)) (n : ℕ) (e) :
    (splitBass g n s y e).particle = 0 := by
  rw [splitBass, ite_eq_right ha]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem split_eq (g : Radial) (n : ℕ) (s : Side) (y e : ℝ) :
    let tail := fun F => (Pair.tailPart g F (-s.sign) (depth n+8) y e : ℂ)
    splitBass g n s y e = echo g s.sign y e
      (tail g.f, xc g y * tail (Pair.fy g), tail (fun y z => z * Pair.fz g y z)) := by
  have even := (depth_even n).add (show Even 8 by decide)
  have den : xc g y ^ (depth n+8) = ((|g.q y|^(depth n+8) : ℝ) : ℂ) := by
    rw [xc, even.neg_pow, even.pow_abs, Complex.ofReal_pow]
  dsimp only
  by_cases ha : 0 < -s.sign * g.q y
  · simp only [splitBass, Pair.tailPart, Side.Active, ite_eq_left ha]
    rw [den]
    simp only [Complex.ofReal_div, attenuate, particle, ← mul_div_assoc]
    rfl
  · simp only [splitBass, Pair.tailPart, Side.Active, ite_eq_right ha, Complex.ofReal_zero, mul_zero]
    rfl

theorem Deck.cd_split (h : Deck p i y) (n k : ℕ) (s : Side) (he : 1.5 < e) :
    ContDiffAt ℝ k (uncurry (splitBass (p.rad i) n s)) (y, e) := by
  by_cases ha : s.Active ((p.rad i).q y)
  · have pow := (cplx (h.rad k).q).neg.pow (depth n+8)
    refine (cd_bass (h.rad _) ⟨h.base, he, fun _ => h.ne⟩ pow
      (pow_ne_zero _ h.xne)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ha.eventually h.dq.continuousAt)] with t ht
    exact congrFun (split_active ht n) _
  refine (cd_echo (h.rad k) h.base he (j := fun _ => 0) contDiffAt_const s.sign).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually ((Side.flip_active h.ne ha).eventually h.dq.continuousAt)]
    with t ht
  have ne : ¬s.Active ((p.rad i).q t.1) := fun e => e.other ht
  dsimp only [uncurry]
  rw [splitBass, ite_eq_right ne]

theorem Site.deck (h : Site p i y) (ne : y ≠ p.c i) : Deck p i y :=
  ⟨h, h.valid.q_ne h.lt ne⟩

theorem Deck.ne_c (h : Deck p i y) : y ≠ p.c i :=
  fun eq => h.ne (eq.symm ▸ h.valid.q_c i)

theorem site_center (hp : p.Valid) (i : Bool) : Site p i (p.c i) :=
  ⟨hp, hp.c_lt i, by rw [hp.q_c]; norm_num⟩

/-- Parameters for the strong solver. -/
structure Ride where
  p : Pair
  i : Bool
  lam : ℂ
  n : ℕ
  hp : p.Valid
  hre : 0 ≤ lam.re
  hn : 6 ≤ n
  small : p.Small i (n+2)

end

@[expose] public section

namespace Ride

variable {y e : ℝ}

variable (r : Ride)

abbrev g := r.p.rad r.i
abbrev c := r.p.c r.i
abbrev endpt := r.p.Y - r.p.c (!r.i)
abbrev site := Site r.p r.i
abbrev deck := Deck r.p r.i

theorem center : r.site r.c := site_center r.hp r.i

theorem rad (h : r.site y) : RadialAt r.g (r.n+2) y :=
  radialAt r.hp h.lt (.inr r.small)

theorem cd_t (h : r.site y) (he : 1.5 < e) :
    ContDiffAt ℝ (r.n+1 : ℕ) (uncurry (treble r.g)) (y, e) :=
  cd_treble (r.rad h) h.base he

theorem cd_b (h : r.site y) (s : Side) (he : e ∈ K) :
    ContDiffAt ℝ (r.n+1 : ℕ) (uncurry (splitBass r.g r.n s)) (y, e) := by
  by_cases eq : y = r.c
  swap
  · exact (h.deck eq).cd_split _ _ _ (wide he)
  subst y
  have size : ((depth r.n+8 : ℕ) : ℝ) + ((r.n+1 : ℕ) : ℝ) + 1 < r.p.b r.i := by
    apply lt_of_le_of_lt _ r.small
    unfold depth
    push_cast
    linarith
  obtain ⟨hf, ha, hb⟩ := (r.hp.tail r.i).smooth (-s.sign) _ _ size _ he
  have k := radial_mono (r.rad h) (Nat.le_succ (r.n+1))
  have x := (cplx (k.q.comp (r.c, e) contDiffAt_fst)).neg
  have j := (cplx hf).prodMk ((x.mul (cplx ha)).prodMk (cplx hb))
  exact (cd_echo k h.base (wide he) j s.sign).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => split_eq ..)

theorem pitch_t (h : r.site y) : Pitch (treble r.g y) :=
  h.pitch_tr (radial_mono (r.rad h) (by omega))

theorem pitch_b (h : r.site y) (s : Side) : Pitch (splitBass r.g r.n s y) where
  cont _ he :=
    ((r.cd_b h s he).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  quiet e he hn := by
    by_cases a : s.Active (r.g.q y)
    · have d : r.deck y := ⟨h, a.ne⟩
      rw [split_active a]
      exact (d.pitch_ta (pow_ne_zero _ d.xne)).quiet _ he hn
    · exact split_inactive a _ _

def trInst (y : ℝ) : Instrument m :=
  music (treble r.g y)

def taInst (s : Side) (y : ℝ) : Instrument m :=
  music (splitBass r.g r.n s y)

theorem cd_trInst (h : r.site y) :
    ContDiffAt ℝ (r.n+1 : ℕ) (r.trInst (m := m)) y :=
  cd_music (fun _ he => r.cd_t h (wide he))

theorem cd_taInst (h : r.site y) (s : Side) :
    ContDiffAt ℝ (r.n+1 : ℕ) (r.taInst (m := m) s) y :=
  cd_music (fun _ he => r.cd_b h s he)

variable {s : Side}

theorem taInst_load_zero (h : r.site y) (a : ¬s.Active (r.g.q y)) :
    (r.taInst (m := m) s y).load = 0 :=
  load_zero (r.pitch_b h s).cont (fun e _ => split_inactive a _ e)

theorem taInst_spray_zero (h : r.site y) (a : ¬s.Active (r.g.q y)) :
    (r.taInst (m := m) s y).spray = 0 :=
  spray_zero (r.pitch_b h s).cont (fun e _ => split_inactive a _ e)

end Ride

theorem Wing.pace_ta {q e : ℝ} (hq : -1 < q) (he : 1.5 < e) :
    ta.pace q e = -1 + q * tr.pace q e := by
  have z := tr_pos hq he
  have g := gap_pos hq he
  dsimp only [pace]
  field_simp
  rw [show Pair.zTr q e = e + gap q e from rfl]
  linear_combination gap_sq hq he

namespace Ride
variable (r : Ride)

theorem xc_c : xc r.g r.c = 0 := by
  rw [xc, r.hp.q_c, Complex.ofReal_zero, neg_zero]

theorem taInst_wheel_c (s : Side) (b : BandData m) :
    (r.taInst s r.c).wheel r.lam b = (-(1+r.lam)) • b := by
  apply Packet.ext_band
  intro e he
  have p : (splitBass r.g r.n s r.c e).rate = -1 := by
    change (ta.pace (r.g.q r.c) e : ℂ) = _
    rw [pace_ta r.center.base (wide he), r.hp.q_c, zero_mul, add_zero]
    norm_num
  have z : (splitBass r.g r.n s r.c e).ray.1 = 0 := by
    change xc r.g r.c * _ = 0
    rw [r.xc_c, zero_mul]
  rw [taInst, wheel_eq (r.pitch_b r.center s).cont, p, z, zero_smul, sub_zero,
    neg_one_smul, Packet.smul_apply, neg_smul]

end Ride

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Run
