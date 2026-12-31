module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VRExposure
import OAI.Analysis.AsymptoticField.FrequencyBand
import OAI.Analysis.AsymptoticField.VectorOps
import OAI.Analysis.AsymptoticField.VectorIdentities

/-!
# Scalar track of a realization

Keep a loose aperture and a sharp probe-mode value fee.
Only the *value* pays the fee at this stage. This survives
differentiation when a sharp spatial aperture is available.

In particular:
* A spatial derivative of a nonzero probe mode pays only a
  sharp vertical rate: where the mode may live, the vertical
  aperture is good.
* The zero mode may use this argument through either of the
  two tight regions, but needs a separate global fee input
  when the vertical aperture isn't sharp everywhere.

Still in Col, extract scalar tracks from the footage
and confirm the muted-frame comparison (Paper III RZ.n/RV).
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VR

open Set Analysis.AsymptoticField Filter
open scoped FastCol Cache Topology Matrix Matrix.Norms.Elementwise

variable [Scale] [k : Params]
variable {s : Screen} {I : Set 𝓡} {Ω : Set AsymptoticVector3}

def Paid (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → 𝓡) (B : ℝ) :=
  ∀ x ∈ scope I Ω, ∀ m : ℤ, ‖song m f x‖ ≤ B * fade ^ m.natAbs

structure Track (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (f : Pt → 𝓡) (B : ℝ) : Prop
    extends Signal s I Ω f, Voice I Ω f where
  paid : Paid I Ω f B

def roll (f : Pt → 𝓡) := dirDerivWithin univ (1, 0, 0) f

def side (j : Fin 3) := dirDerivWithin univ (step j) (Y := 𝓡)

abbrev Bright (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) :=
  Rates (E := 𝓡) s I {p | p ∈ Ω ∧ tight s p} (bill 875)

variable {x : Pt} {f g : Pt → 𝓡} {A B : ℝ}

theorem Paid.nonneg (h : Paid I Ω f B) (hx : x ∈ scope I Ω) : 0 ≤ B := by
  simpa using (norm_nonneg _).trans (h x hx 0)

open Metric in
omit k in
/-- Interpolate label fees on an isotropic ball. -/
theorem label_fees
    {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : Pt → E} (h : RegularOn f (scope I Ω)) {δ x t U}
    (pos : 0 < δ) (room : ball x δ ⊆ U) (sub : U ⊆ Ω) (ht : t ∈ I)
    (size : ∀ y ∈ scope I Ω, ‖f y‖ ≤ A) {D : AsymptoticVector3 → Set Pt}
    (pure : ∀ p v, ‖v‖ ≤ δ → (0, v, 0) ∈ D p)
    (j : ∀ y ∈ scope I U, JetBound (D y.2.1) f y B) (β) :
    JetBound (closedBall 0 δ) (fun p => f (t, p, β)) x A := by
  have mem p (hp : p ∈ ball x δ) : (t, p, β) ∈ scope I Ω :=
    ⟨ht, sub (room hp), trivial⟩
  have r := h.comp ((RegularOn.const _).prod (RegularOn.id.prod (RegularOn.const _))) (fun p => mem p)
  rw [← um_box_eq]
  refine r.interp isOpen_ball subset_rfl (JetThick.ball _ _).step (B := B)
    ?_ (fun _ hp => size _ (mem _ hp)) _ (mem_ball_self pos)
  exact fun p hp =>
    ((j (t, p, β) ⟨ht, room hp, trivial⟩).right (mapsTo_preimage _ _)).left fun _ => pure p _

namespace Track

theorem mono (h : Track s I Ω f A) (l : A ≤ B) : Track s I Ω f B :=
  { h with paid := fun x hx m =>
      (h.paid x hx m).trans (mul_le_mul_of_nonneg_right l
        (pow_nonneg (Real.exp_pos _).le _)) }

theorem wide (h : Track s I Ω f A) : Wide s I Ω f :=
  h.toVoice.wide h.rates

variable [Separated k]

theorem size (h : Track s I Ω f A) (hx : x ∈ scope I Ω) : ‖f x‖ ≤ A :=
  h.value hx fun m => (h.paid x hx m).trans
    (mul_le_of_le_one_right (h.paid.nonneg hx) (pow_le_one₀ (by trop []) (by trop [])))

theorem mute (h : Track s I Ω f A) (hx : x ∈ scope I Ω)
    (l : A ≤ bill 877) : ‖mean f x - f x‖ ≤ tol := by
  refine h.difference hx fun m ne => (h.paid x hx m).trans ?_
  have e : fade ^ m.natAbs ≤ fade :=
    pow_le_of_le_one (by trop []) (by trop []) (by simpa)
  unfold tol
  exact (mul_le_mul l e (pow_nonneg (Real.exp_pos _).le _) (by trop [])).trans (by trop [])

theorem resolve (h : Track s I Ω f A) (b : A ≤ bill 877) : Resolve s I Ω f :=
  ⟨h.reg, h.wide, h.quiet, h.period, fun _ hx => h.mute hx b⟩

end Track

variable {v : ℝ}

theorem Rates.apply {d} {f : Pt → AsymptoticVector d} (h : Rates s I Ω v f) (i) :
    Rates s I Ω v (fun x => f x i) := by
  obtain ⟨r, A, j⟩ := h
  exact ⟨r, A, fun x hx => (j x hx).apply i⟩

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [Separated k] {f : Pt → E}

theorem Rates.derive (hs : s.Ok) (h : Rates s I Ω v f) (hv : 0 < v) (d : Pt) :
    Rates s I Ω v (dirDerivWithin univ d f) := by
  obtain ⟨r, A, j⟩ := h
  obtain ⟨δ, hδ, radius⟩ := hs.cap_floor r hv
  exact ⟨_, _, fun x hx => (j x hx).dirDerivWithin_of_ball_subset hδ
    (fun _ h => radius _ (mem_closedBall_zero_iff.mp h)) d⟩

theorem Signal.derive (hs : s.Ok) (o : IsOpen (scope I Ω)) (h : Signal s I Ω f) (d) :
    Signal s I Ω (dirDerivWithin univ d f) where
  reg := h.reg.cds_univ o [d]
  quiet := h.quiet.derive hs o [d]
  period := h.period.derive o [d]
  rates := h.rates.derive hs (Real.exp_pos _) d

end

theorem Track.congr (h : Track s I Ω f A) (e : EqOn g f (scope I Ω)) :
    Track s I Ω g A where
  toSignal := h.toSignal.congr h.open_scope e
  open_scope := h.open_scope
  band x hx := by
    rw [show _ = (fun z => f (cycle x z)) from funext fun z => e (cycle_mem hx z)]
    exact h.band x hx
  paid x hx m := by
    have a z := e (cycle_mem hx z)
    simp only [song, a]
    exact h.paid x hx m

/-! ## Spatial derivative fees -/

/-- Angular compensation doesn't affect the following smaller
isotropic marker radius. -/
theorem Mark.move_patch [Separated k] {f : AsymptoticVector3 → 𝓡} (h : Mark patchMark f)
    {p q} (d : ‖q-p‖ < (bill 810.8)⁻¹) :
    |f q - f p| < 0.001 := by
  have g : Mark {v | ‖v‖ ≤ (bill 810.8)⁻¹} f :=
    { h with jet := fun x => (h.jet x).mono_set fun v hv =>
        ⟨(norm_hor_le _).trans ((show _ ≤ _ from hv).trans (by trop [])),
          (norm_le_pi_norm _ _).trans hv⟩ }
  exact g.move_ball d

def center (s : Screen) : Set AsymptoticVector3 :=
  {p | s.A p ≤ 0.8 ∨ s.B p ≤ 0.8}

theorem Screen.Ok.near [Separated k] (hs : s.Ok) {p q} (hp : p ∈ center s)
    (d : ‖q-p‖ ≤ (bill 875)⁻¹) :
    tight s q := by
  have l := d.trans_lt (show (bill 875)⁻¹ < (bill 810.8)⁻¹ by trop [])
  have small {x y : 𝓡} (hy : y ≤ 0.8) (e : |x-y| < 0.001) :
      x ≤ 0.9 := (sub_lt_iff_lt_add.mp (abs_lt.mp e).2).le.trans
        ((by gcongr : (0.001:𝓡) + y ≤ 0.001 + 0.8).trans (by norm_num))
  rcases hp with a | b
  · exact .inl (small a (hs.a_mark.move_patch l))
  · exact .inr (small b (hs.b_mark.move_patch l))

namespace Track

variable [Separated k]

theorem derive (hs : s.Ok) (h : Track s I Ω f A) {d}
    (p : Paid I Ω (dirDerivWithin univ d f) B) :
    Track s I Ω (dirDerivWithin univ d f) B where
  toSignal := h.toSignal.derive hs h.open_scope d
  open_scope := h.open_scope
  band := (h.toVoice.derive [d]).band
  paid := p

/-- First use brightness (the sharp vertical aperture),
upgraded to full unit-cost probe aperture, to get coarse
mode jet bounds on a ball of labels. Then interpolate down
to the value fee. -/
theorem side_fee (hs : s.Ok) (h : Track s I Ω f A) {U} (sub : U ⊆ Ω)
    (br : Rates s I U (bill 875) f) (hx : x ∈ scope I Ω)
    (nb : ∀ q, ‖q - x.2.1‖ ≤ (bill 875)⁻¹ → q ∈ U) (j) (m : ℤ) :
    ‖song m (side j f) x‖ ≤ (A * bill 875) * fade ^ m.natAbs := by
  obtain ⟨r, C, jets⟩ := br
  have pos : 0 < (bill 875)⁻¹ := by trop []
  have room : Metric.ball x.2.1 (bill 875)⁻¹ ⊆ U :=
    fun _ hp => nb _ (by simpa [dist_eq_norm_sub] using (Metric.mem_ball.mp hp).le)
  have sig := h.song_reg m
  have sharp := label_fees sig pos room sub hx.1 (fun y hy => h.paid y hy m)
    (fun p _ => hs.spatial r p)
    (fun y hy => h.song_sunny ⟨hy.1, sub hy.2.1, trivial⟩
      (fun z => jets _ (cycle_mem hy z)) m) x.2.2
  have small := (sharp.dirDerivWithin_ball pos (asymptoticUnitVec j)).norm
  change ‖song m (cds univ [step j] f) x‖ ≤ _
  rw [← h.cds_song _ hx]
  rw [label_dirDerivWithin (sig.regAt (h.open_scope.mem_nhds hx)), norm_asymptoticUnitVec, one_mul,
      div_inv_eq_mul, mul_right_comm] at small
  exact small

theorem side_center (P : Patch s Ω) (h : Track s I Ω f A)
    (br : Bright s I Ω f) (hx : x ∈ scope I Ω)
    (cen : x.2.1 ∈ center s) (j) (m : ℤ) :
    ‖song m (side j f) x‖ ≤ (A * bill 875) * fade ^ m.natAbs :=
  h.side_fee P.screen (fun _ h => h.1) br hx (fun q d =>
    ⟨P.margin hx.2.1 (d.trans_lt (by trop [])), P.screen.near cen d⟩) j m

/-- A global bright field. -/
theorem side_all (hs : s.Ok) (h : Track s I univ f A)
    (br : Rates s I univ (bill 875) f) (j) :
    Track s I univ (side j f) (A * bill 875) :=
  h.derive hs fun _ hx => h.side_fee hs subset_rfl br hx (fun _ _ => trivial) j

end Track

/-- Pulling back values along a whole probe orbit, scaled by a
constant on that orbit. -/
theorem Track.scaled (h : Track s I Ω f A) (hx : x ∈ scope I Ω)
    {c : 𝓡} (hc : ‖c‖ ≤ 1) {y}
    (e : ∀ z, g (cycle y z) = c * f (cycle x z)) :
    StdBandR (fun z => g (cycle y z)) ∧
    ∀ m : ℤ, ‖song m g y‖ ≤ A * fade ^ m.natAbs := by
  have b := h.band x hx
  constructor
  · simp only [e]
    exact (StdBandR.const _).mul b
  intro m
  simp only [song, e, map_mul]
  rw [pcf_cmul _ b.niOn, norm_mul, norm_algebraMap']
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (h.paid x hx m)

theorem Rates.mul_const (h : Rates s I Ω v f) (c) : Rates s I Ω v (fun x => c * f x) := by
  obtain ⟨r, A, j⟩ := h
  exact ⟨r, _, fun x hx => (JetBound.const _).mul (j x hx)⟩

theorem Track.mul_const (h : Track s I Ω f A) {c} (hc : ‖c‖ ≤ 1) :
    Track s I Ω (fun x => c * f x) A where
  open_scope := h.open_scope
  reg := (.mul (.const _) h.reg)
  band x hx := (StdBandR.const _).mul (h.band x hx)
  quiet t p ht hp a α β := by simp only [h.quiet ht hp a α β]
  period x hx i := by simp only [h.period x hx i]
  rates := h.rates.mul_const c
  paid x hx := (h.scaled hx hc (y := x) (fun z => rfl)).2

/-! ## Grouping finitely many components -/

variable {d : ℕ}

theorem Rates.pi {f : Pt → AsymptoticVector d} (h : ∀ i, Rates s I Ω v (fun x => f x i)) :
    Rates s I Ω v f := by
  obtain ⟨r, p, j⟩ := together (fun r x => cap s r v x.2.1) (fun _ _ a _ => cap_time a) h
  exact ⟨r, r, fun x hx => JetBound.pi p (fun i => j i x hx)⟩

omit [Params] in
theorem sunny_mono {P Q} (h : P ⊆ Q) : sunny P ⊆ sunny Q := by
  rintro x ⟨v, hv, z⟩
  exact ⟨v, h hv, z⟩

namespace Resolve

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

theorem pi [FiniteDimensional 𝓡 E] [ModelVectorSpace E E₀]
    {f : Pt → Fin d → E} (h : ∀ i, Resolve s I Ω (fun x => f x i)) :
    Resolve s I Ω f := by
  have r := RegularOn.pi (f := f) fun i => (h i).reg
  exact {
    reg := r
    quiet _ _ ht hp a α β := funext fun i => (h i).quiet ht hp a α β
    period x hx j := funext fun i => (h i).period x hx j
    wide := by
      obtain ⟨r, p, j⟩ := together (fun r x => sunny (cap s r rough x.2.1))
        (fun _ _ a _ => sunny_mono (cap_time a)) (fun i => (h i).wide)
      exact ⟨r, r, fun x hx => JetBound.pi p (fun i => j i x hx)⟩
    near x hx := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
      rw [Pi.sub_apply, mean_apply r hx]
      exact (h i).near x hx
  }

theorem matrix {f : Pt → AsymptoticMatrix3} (h : ∀ i j, Resolve s I Ω (fun x => f x i j)) :
    Resolve s I Ω f :=
  pi (E := AsymptoticVector3) (f := f) fun i => pi (h i)

end Resolve

/-- Scalar track from a signal and probe decay. -/
theorem Signal.track (h : Signal s I Ω f) (o : IsOpen (scope I Ω))
    (d : ∀ x ∈ scope I Ω, Decay fun z => f (cycle x z)) :
    Track s I Ω f price where
  open_scope := o
  toSignal := h
  band x hx := (d x hx).band
  paid x hx := (d x hx).coeff

theorem Signal.apply {f : Pt → AsymptoticVector d} (h : Signal s I Ω f) (i) :
    Signal s I Ω (fun x => f x i) where
  reg := h.reg.apply i
  rates := h.rates.apply i
  quiet _ _ ht hp a α β := congrFun (h.quiet ht hp a α β) i
  period x hx j := congrFun (h.period x hx j) i

/-! ## Placement component -/

/-- Scalar pose component (also used on its time derivative).
The rough-width part need not have the sharp spatial aperture,
so we ask for frame values too. -/
structure Pose (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3)
    (f : Pt → 𝓡) (B : ℝ) : Prop extends Track s I Ω f B where
  bright : Bright s I Ω f
  frame (j) : ∀ x ∈ scope I Ω, ‖side j f x‖ ≤ B

variable {y : Footage}

omit [Params] in
theorem roll_Y (h : RegularAt y.Y x) (i) :
    roll (fun x => y.Y x i) x = y.dot x i :=
  h.cdr.dirDerivWithin_apply _ _

abbrev Portrait (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (g : Pt → AsymptoticVector3) :=
  ∀ i, Pose s I Ω (fun x => g x i) price

theorem Signal.portrait
    (o : IsOpen (scope I Ω)) {g : Pt → AsymptoticVector3}
    (h : Signal s I Ω g)
    (t : Rates s I {p | p ∈ Ω ∧ tight s p} (bill 875) g)
    (d : ∀ x ∈ scope I Ω, ∀ i, Decay fun z => g (cycle x z) i)
    (c : ∀ x ∈ scope I Ω, ‖labJac g x‖ ≤ price) :
    Portrait s I Ω g := fun i => {
  toTrack := (h.apply i).track o (fun x hx => d x hx i)
  bright := t.apply i
  frame j x hx := by
    rw [side, ← labJac_apply (h.reg.regAt (o.mem_nhds hx))]
    exact (Matrix.norm_entry_le_entrywise_sup_norm _).trans (c x hx)
}

/-- Pose-style visibility: sharp width on tight patches,
but through the whole patch we know the size of the frame. -/
theorem Pose.spatial [Separated k] (P : Patch s Ω) (h : Pose s I Ω f A) (j) :
    Track s I Ω (side j f) (A * bill 875) := by
  refine h.derive P.screen ?_
  change Paid I Ω (side j f) _
  intro x hx m
  by_cases a : -0.9 < s.A x.2.1
  · have e (z) : side j f (cycle x z) = side j f x :=
      h.quiet.derive P.screen h.open_scope [step j] hx.1 hx.2.1 a _ _
    simp only [song, e]
    exact decay_tail (by trop [h.frame j x hx]) m
  · exact h.side_center P h.bright hx (.inl ((le_of_not_gt a).trans (by norm_num))) j m

namespace Portrait

variable [Separated k] {g : Pt → AsymptoticVector3}

theorem resolve (h : Portrait s I Ω g) : Resolve s I Ω g :=
  .pi fun i => (h i).resolve (by trop [])

theorem jacobian (P : Patch s Ω) (h : Portrait s I Ω g) (i j) :
    Track s I Ω (fun x => labJac g x i j) (price * bill 875) :=
  ((h i).spatial P j).congr fun _ hx =>
    labJac_apply (h.resolve.reg.regAt ((h i).open_scope.mem_nhds hx)) i j

theorem jac (P : Patch s Ω) (h : Portrait s I Ω g) : Resolve s I Ω (labJac g) :=
  .matrix fun i j => (h.jacobian P i j).resolve (by trop [])

end Portrait

omit [Params] in
theorem dot_mute (r : RegularOn y.Y (scope I Ω)) (o : IsOpen (scope I Ω))
    (hx : x ∈ scope I Ω) : y.mute.dot x = mean y.dot x :=
  cds_mean r o hx [_]

omit [Params] in
theorem Ft_mute (r : RegularOn y.Y (scope I Ω)) (o : IsOpen (scope I Ω))
    (hx : x ∈ scope I Ω) :
    labJac y.mute.dot x = mean (labJac y.dot) x := by
  have d : RegularOn y.dot (scope I Ω) := r.cds_univ o [_]
  rw [← labJac_mean d o hx]
  refine jacobianWithin_congr ?_
  exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    (eventually_of_mem (o.mem_nhds hx) fun _ h => dot_mute r o h)

namespace Look

variable {R : 𝓡 → ℝ} (h : Look s I Ω R y)
include h

theorem pose (o : IsOpen (scope I Ω)) : Portrait s I Ω y.Y :=
  h.Y.portrait o h.tight h.decay (fun x hx => (h.cost x hx).F)

variable [Separated k]

theorem pose_t (hs : s.Ok) (o : IsOpen (scope I Ω)) : Portrait s I Ω y.dot :=
  (h.Y.derive hs o (1, 0, 0)).portrait o
    (h.tight.derive hs (Real.exp_pos _) _)
    h.decay_dot (fun x hx => (h.cost x hx).dF)

theorem clear (P : Patch s Ω) (o : IsOpen (scope I Ω)) : Clear s I Ω y where
  image := (h.pose o).resolve
  jacobian := (h.pose o).jac P
  mean _ hx := labJac_mean h.Y.reg o hx
  frame x hx i j := ((h.pose o).jacobian P i j).band x hx
  dot x hx := by
    rw [dot_mute h.Y.reg o hx]
    exact (h.pose_t P.screen o).resolve.near x hx
  dF x hx := by
    rw [Ft_mute h.Y.reg o hx]
    exact ((h.pose_t P.screen o).jac P).near x hx

end Look

/-! ## The launch

Use the scalar potential throughout. Spatial derivative fees also
cover the vorticity Jacobian.
-/

def ear (i : Fin 3) : Fin 3 := ![1, 0, 0] i

def sign (i : Fin 3) : ℤ := ![1, -1, 0] i

namespace Stage.Launch
variable {l : Stage}

theorem η_apply (h : l.Launch s) (x : Pt) (i) :
    still l.η x i = sign i * side (ear i) (still l.stream) x := by
  have r : RegularAt (still l.stream) x := h.signal.reg.regAt (by simp)
  let L : 𝓡 →L[𝓡] AsymptoticVector3 := ContinuousLinearMap.smulRight
    (ContinuousLinearMap.id _ _) (asymptoticUnitVec 2)
  let g : Pt → AsymptoticVector3 := fun y => L (still l.stream y)
  have e (v) : dirDerivWithin univ v (fun p => g (x.1, p, x.2.2)) x.2.1 =
      dirDerivWithin univ (0, v, 0) (still l.stream) x • asymptoticUnitVec 2 :=
    (label_dirDerivWithin (r.clm L) v).trans (r.cdr.dirDerivWithin_clm L _)
  change ccurl _ (fun p => g (x.1, p, x.2.2)) _ i = _
  rw [ccurl_apply, e, e]
  fin_cases i <;> simp [ear, sign, side, step, asymptoticUnitVec]

theorem stream_track (h : l.Launch s) : Track s univ univ (still l.stream) price :=
  h.signal.track (by simp) (fun x _ => h.decay x)

variable [Separated k]

theorem η_track (hs : s.Ok) (h : l.Launch s) (i) :
    Track s univ univ (fun x => still l.η x i) (price * bill 875) := by
  simp only [h.η_apply]
  exact (h.stream_track.side_all hs h.sharp _).mul_const
    (IsUltrametricDist.norm_intCast_le_one _ _)

theorem η_sharp (hs : s.Ok) (h : l.Launch s) (i) :
    Rates s univ univ (bill 875) (fun x => still l.η x i) := by
  simp only [h.η_apply]
  exact (h.sharp.derive hs (Real.exp_pos _) _).mul_const _

theorem η_side (hs : s.Ok) (h : l.Launch s) (i j) :
    Track s univ univ (side j (fun x => still l.η x i))
      (price * bill 875 * bill 875) :=
  (h.η_track hs i).side_all hs (h.η_sharp hs i) j

theorem band (hs : s.Ok) (h : l.Launch s) : Band s l.η := by
  have t := h.η_track hs
  exact {
    resolve := .pi fun i => (t i).resolve (by trop [])
    rates := Rates.pi fun i => h.η_sharp hs i
    size x := (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i =>
      ((t i).size (x := (0, x)) (by simp)).trans (by trop [])
    live x ne := (h.live x ne).imp le_of_lt le_of_lt
  }

end Stage.Launch

/-! ## Muting the probe -/

theorem Ready.mute {R : 𝓡 → ℝ} {l : Stage} [Separated k]
    (r : Ready s I Ω R y l) :
    Mute s I Ω y l where
  toClear := r.look.clear r.patch (scope_open r.isOpen r.patch.isOpen)
  band := r.launch.band r.patch.screen

end PressureFeedback.VR

end

end OAI.MathematicalPhysics.NavierStokes
