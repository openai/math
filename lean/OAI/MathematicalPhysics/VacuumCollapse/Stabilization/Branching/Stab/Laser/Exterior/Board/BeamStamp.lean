module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.BeamSleeve
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

/-!
# Bounds for waves on sleeves

Here are some conveniences for the (unscaled) smooth jet bounds, with
weights, of the exterior wave solver. We need both high and low tests,
as for screens; and have to reconcile norms on fixed overlaps with the
rules of the matching game.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genInjectivity false
set_option genSizeOf false

variable {θ : Turf}

/-! ## Jets with weights -/

section
variable {X F : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def Runs (β : Budget) (U : Set X) (w : Hy (X → ℝ)) (f : Hy (X → F)) : Prop :=
  ∀ x : Hy X, Ev (x ∈ U) → AllJetAt β (w x) f x

def RunStd (U : Set X) (w : X → ℝ) (f : X → F) : Prop :=
  Runs .base U w f

/-- Jet bounds with high and low tests. -/
structure Stamp (β : Budget) (U : Set X) (w : Hy (X → ℝ)) (f : Hy (X → F)) : Prop where
  hi : Runs β U w f
  lo : Ev (RunStd U w f)

variable {β : Budget} {U : Set X} {w : Hy (X → ℝ)} {f g : Hy (X → F)}

lemma runs_iff : Runs β U w f ↔ Tests (.flat U w) β 1 f := by
  simp only [tests_flat, Runs, one_mul]

lemma stamp_iff :
    Stamp β U w f ↔ (Screen.window (.flat U w)).Ok β 1 f :=
  ⟨fun h => ⟨runs_iff.mp h.hi, h.lo.mono runs_iff.mp⟩,
   fun h => ⟨runs_iff.mpr h.hi, h.lo.mono runs_iff.mpr⟩⟩

lemma runStd_iff {w : X → ℝ} {f : X → F} :
    RunStd U w f ↔
      ∀ k : ℕ, ∃ C, ∀ x ∈ U, ContDiffAt ℝ k f x ∧ jnorm k f x ≤ C * |w x| := by
  refine (runs_iff.trans tests_std_iff).trans (forall_congr' fun _ => exists_congr fun _ => ?_)
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩,
    by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

lemma RunStd.cd {w : X → ℝ} {f : X → F} (h : RunStd U w f)
    (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ f x :=
  contDiffAt_infty.mpr fun k => ((runStd_iff.mp h k).choose_spec x hx).1

lemma Stamp.cd (h : Stamp β U w f) : Ev (∀ x ∈ U, ContDiffAt ℝ ∞ f x) :=
  h.lo.mono RunStd.cd

lemma stamp_unit_iff :
    Stamp β U 1 f ↔ GlobalK.BoundedOn β U f := by
  constructor
  · intro h
    refine ⟨h.hi, h.cd, h.lo.mono fun h k => ?_⟩
    obtain ⟨C, hC⟩ := runStd_iff.mp h k
    exact ⟨C * |1|, fun x hx => (hC x hx).2⟩
  · intro h
    refine ⟨h.jet, ?_⟩
    filter_upwards [h.smooth, h.bounded] with _ h b
    refine runStd_iff.mpr fun k => ?_
    obtain ⟨C, hC⟩ := b k
    exact ⟨C, fun x hx => ⟨contDiffAt_infty.mp (h x hx) k,
      by simpa only [Pi.one_apply, abs_one, mul_one] using hC x hx⟩⟩

lemma Runs.congr (h : Runs β U w f) (ho : IsOpen U) (e : Ev (EqOn g f U)) :
    Runs β U w g := by
  intro x hx
  apply (h x hx).congr
  filter_upwards [e, hx] with _ e hx
  exact (ho.eventually_mem hx).mono fun _ hx => e hx

lemma Stamp.congr (h : Stamp β U w f) (ho : IsOpen U) (e : Ev (EqOn g f U)) :
    Stamp β U w g := by
  refine ⟨h.hi.congr ho e, ?_⟩
  filter_upwards [h.lo, e] with _ h he using Runs.congr h ho (.of_forall fun hx => he hx)

lemma Stamp.add (h : Stamp β U w f) (h' : Stamp β U w g) :
    Stamp β U w (f + g) := by
  refine ⟨fun x hx => (h.hi x hx).add (h'.hi x hx), ?_⟩
  filter_upwards [h.lo, h'.lo] with _ h h'
  exact fun x hx => (h x hx).add (h' x hx)

lemma Stamp.sub (h : Stamp β U w f) (h' : Stamp β U w g) :
    Stamp β U w (f - g) := by
  refine ⟨fun x hx => (h.hi x hx).sub (h'.hi x hx), ?_⟩
  filter_upwards [h.lo, h'.lo] with _ h h'
  exact fun x hx => (h x hx).sub (h' x hx)

lemma Stamp.zero : Stamp β U w (fun _ => (0 : F)) :=
  ⟨fun _ _ => .zero, .of_forall fun _ _ => .zero⟩

end

/-! ## Phase and amplitude stamps on sleeves -/

variable {B : Board θ} {z : Hy ℂ} {pin silent : Bool} {β : Budget}

structure PhaseStamp (B : Board θ) (pin : Bool) (β : Budget) (z : Hy ℂ)
    (p : Hy (PhRaw B.count)) : Prop where
  rule : Ev (B.PhaseRule pin z p)
  limit (i) : Stamp β univ 1 (p.2 i)
  sleeve (i s) :
    Stamp β (B.sleeve i s 12) (B.rayFee z B.beamGain) (B.phaseTail p i s)

lemma phaseStamp_iff {p : Hy (PhRaw B.count)} :
    B.PhaseStamp pin β z p ↔ (B.phaseTrack pin z).Ok β 1 p := by
  rw [phaseTrack, Screen.ok_and, Screen.ok_require, Screen.ok_all]
  refine ⟨fun h => ⟨h.rule, fun i => ?_⟩, fun h => ⟨h.1, fun i => ?_, fun i s => ?_⟩⟩
  · exact Screen.ok_and.mpr ⟨Screen.ok_pull.mpr (stamp_iff.mp (h.limit i)),
      Screen.ok_all.mpr fun s => Screen.ok_pull.mpr (stamp_iff.mp (h.sleeve i s))⟩
  · have h' := Screen.ok_pull.mp (Screen.ok_and.mp (h.2 i)).1
    exact stamp_iff.mpr h'
  · have h' := Screen.ok_pull.mp (Screen.ok_all.mp (Screen.ok_and.mp (h.2 i)).2 s)
    exact stamp_iff.mpr h'

def rayFeeA (B : Board θ) (z : ℂ) (d : ℝ) (w : Pad) := B.rayFee z d w.1

structure AmpStamp (B : Board θ) (silent : Bool) (β : Budget) (z : Hy ℂ)
    (a : Hy (AmpRaw B.count)) : Prop where
  rule : Ev (B.AmpRule silent z a)
  signal (i) : Stamp β univ 1 (a.2 i)
  sleeve (i s) :
    Stamp β (padded (B.sleeve i s 12)) (B.rayFeeA z B.beamRemainder) (B.ampTail a i)

lemma ampStamp_iff {a : Hy (AmpRaw B.count)} :
    B.AmpStamp silent β z a ↔ (B.ampTrack silent z).Ok β 1 a := by
  rw [ampTrack, Screen.ok_and, Screen.ok_require, Screen.ok_all]
  refine ⟨fun h => ⟨h.rule, fun i => ?_⟩, fun h => ⟨h.1, fun i => ?_, fun i s => ?_⟩⟩
  · exact Screen.ok_and.mpr ⟨Screen.ok_pull.mpr (stamp_iff.mp (h.signal i)),
      Screen.ok_all.mpr fun s => Screen.ok_pull.mpr (stamp_iff.mp (h.sleeve i s))⟩
  · have h' := Screen.ok_pull.mp (Screen.ok_and.mp (h.2 i)).1
    exact stamp_iff.mpr h'
  · have h' := Screen.ok_pull.mp (Screen.ok_all.mp (Screen.ok_and.mp (h.2 i)).2 s)
    exact stamp_iff.mpr h'

lemma Duty.widen {w v} {a} (h : B.Duty w a) (hle : w ≤ v) : B.Duty v a where
  field hx hn := h.field hx fun hh => hn (rays_le hle hh)
  signal i l hs := h.signal i l (hle.trans hs)

private lemma exists_thin {v : ℝ} (hv : 0 < v) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ v := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hv
  exact ⟨n, hn.le⟩

lemma thin_ok {a : Hy (AmpRaw B.count)} {A : Hy ℝ} :
    B.thinDuty.Ok β A a ↔ ∀ v : ℝ, 0 < v → Ev (B.Duty v a) := by
  refine Screen.ok_each.trans ⟨fun h v hv => ?_, fun h _ => h _ (by positivity)⟩
  obtain ⟨n, hn⟩ := exists_thin hv
  exact (h n).mono fun h => h.widen hn

lemma phase_ok {p : Hy (Duo (PhRaw B.count))} :
    (B.phaseRaw pin z).Ok β 1 p ↔
      (∀ j, B.PhaseStamp pin β z (p j)) ∧
      Ev (Repeats z (tx B.P 0) B.E (fun j => (p j).1)) :=
  phaseRaw_ok.trans (and_congr_left' (forall_congr' fun _ => phaseStamp_iff.symm))

lemma weak_amp_ok {a : Hy (Duo (AmpRaw B.count))} :
    (B.weakAmp silent z).Ok β 1 a ↔
      (∀ j, B.AmpStamp silent β z (a j)) ∧
      Ev (Repeats z (tx B.P 0, 0) (padded B.E) (fun j => (a j).1)) :=
  weakAmp_ok.trans (and_congr_left' (forall_congr' fun _ => ampStamp_iff.symm))

lemma amp_ok {a : Hy (Duo (AmpRaw B.count))} :
    (B.ampRaw silent z).Ok β 1 a ↔
      (∀ j, B.AmpStamp silent β z (a j)) ∧
      Ev (Repeats z (tx B.P 0, 0) (padded B.E) (fun j => (a j).1)) ∧
      ∀ j, ∀ v : ℝ, 0 < v → Ev (B.Duty v (a j)) := by
  rw [ampRaw, Screen.ok_and, weak_amp_ok, Screen.ok_tup, and_assoc]
  exact and_congr_right' (and_congr_right' (forall_congr' fun _ => thin_ok))

/-! ## The high estimates in families -/

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

section
variable (B : Board θ) (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set X)

/-- High estimates on phase data. -/
structure PhaseBounds (pin : Bool) (p : Hy (X → Duo (PhRaw B.count))) : Prop where
  rule (j) : Ev (∀ r ∈ U, B.PhaseRule pin z (p r j))
  echo : Ev (∀ r ∈ U, Repeats z (tx B.P 0) B.E (fun j => (p r j).1))
  limit (j i) {r : Hy X} : Ev (r ∈ U) → ∀ l : Hy Label,
    AllJetAt β A (fun v : X × Label => (p v.1 j).2 i v.2) (r, l)
  sleeve (j) {i s} {r : Hy X} : Ev (r ∈ U) →
    {y : Hy Sp} → Ev (y ∈ B.sleeve i s 12) →
      AllJetAt β (A * B.rayFee z B.beamGain y)
        (fun v : X × Sp => B.phaseTail (p v.1 j) i s v.2) (r, y)

/-- High estimates on amplitude data. -/
structure AmpBounds (silent : Bool) (a : Hy (X → Duo (AmpRaw B.count))) : Prop where
  rule (j) : Ev (∀ r ∈ U, B.AmpRule silent z (a r j))
  echo : Ev (∀ r ∈ U, Repeats z (tx B.P 0, 0) (padded B.E) (fun j => (a r j).1))
  signal (j i) {r : Hy X} : Ev (r ∈ U) → ∀ v : Hy (Label × ℝ),
    AllJetAt β A (fun q : X × Label × ℝ => (a q.1 j).2 i q.2) (r, v)
  sleeve (j) {i s} {r : Hy X} : Ev (r ∈ U) →
    {y : Hy Sp} → Ev (y ∈ B.sleeve i s 12) → ∀ t : Hy ℝ,
      AllJetAt β (A * B.rayFee z B.beamRemainder y)
        (fun v : X × Pad => B.ampTail (a v.1 j) i v.2) (r, y, t)

end

variable {A : Hy ℝ} {U : Set X}

lemma phase_bounds {p : Hy (X → Duo (PhRaw B.count))}
    (h : (B.phaseRaw pin z).family β A U p) :
    B.PhaseBounds β A z U pin p where
  rule j := (h.1 j).1
  echo := h.2
  limit j i r hr l := by
    have hz : Exterior.Family (.unit univ) β A U (fun r => (p r j).2 i) := ((h.1 j).2 i).1
    exact family_unit.mp hz r hr l (.of_forall trivial)
  sleeve j i s r hr y hy :=
    ((h.1 j).2 i).2 s r hr ⟨id, y, _⟩ (hy.mono fun hy => ⟨y, hy, rfl⟩)

lemma amp_bounds {a : Hy (X → Duo (AmpRaw B.count))}
    (h : (B.weakAmp silent z).family β A U a) :
    B.AmpBounds β A z U silent a where
  rule j := (h.1 j).1
  echo := h.2
  signal j i r hr v := by
    have hz : Exterior.Family (.unit univ) β A U (fun r => (a r j).2 i) := ((h.1 j).2 i).1
    exact family_unit.mp hz r hr v (.of_forall trivial)
  sleeve j i s r hr y hy t :=
    ((h.1 j).2 i).2 s r hr ⟨id, (y,t), _⟩ (hy.mono fun hy => ⟨(y,t), hy, rfl⟩)

variable {f : Hy (X → Duo (FlashRaw B.count))}

lemma flash_bounds (h : (B.weakFlash pin silent z).family β A U f) :
    B.PhaseBounds β A z U pin (fun r j => (f r j).1) ∧
    B.AmpBounds β A z U silent (fun r j => (f r j).2) :=
  ⟨phase_bounds h.1, amp_bounds h.2⟩

lemma flash_thin (h : (B.flashRaw pin silent z).family β A U f)
    {v : ℝ} (hv : 0 < v) (j) :
    Ev (∀ r ∈ U, B.Duty v (f r j).2) := by
  obtain ⟨n, hn⟩ := exists_thin hv
  have hd : Ev (∀ r ∈ U, B.Duty (1 / ((n : ℝ) + 1)) (f r j).2) := h.2.2 j n
  exact hd.mono fun h _ hr => (h _ hr).widen hn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
