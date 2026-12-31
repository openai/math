module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Solver.Wage
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Days and shifts

In the clearance solver (Paper III RX).
Work after setting an angle offset, in the day ledger.
Shifts are at fixed angular **offset** (not fixed angle).
They carry day prices; also freshness provided they are themselves
fresh.
-/

open OAI.Analysis.AsymptoticField Tropical
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Solver

open Analysis.AsymptoticField MovingDomain Cadence StressInverse Set Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

-- Common hypotheses.

wvariable Booking
variable [HarmonicTransfer.FarApart]
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
variable {l : Stock} {h : Hour} {A B : ℝ}

-- Make the depth bounds and stock height available to trop.
omit [HarmonicTransfer.FarApart] in
@[scoped trop_rule]
theorem depth (t) : Trop.Trigger (depthProfile t)
    (1 ≤ depthProfile t ∧ depthProfile t ≤ carat 0.29) :=
  ⟨Booking.one t, Booking.top t⟩

omit [Scale] [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [RP.BannerID] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart] in
@[scoped trop_rule]
theorem tall (l : Stock) : Trop.Trigger l.Z (slim ≤ l.Z) := l.tall

abbrev paper (Z : 𝓡 → ℝ) : Emulsion := ⟨lodge.W, lodge.clock, Z⟩

/-- An aperture ledger length, general enough to also cover the daily
angular ledger at depth-dependent vertical rate (the album).
The solver runs at a fixed stock; the corresponding folio has constant rate. -/
structure Folio where
  Z : 𝓡 → ℝ
  recd : Recording RP.banner (paper Z)

def Stock.folio (l : Stock) : Folio := ⟨_, (Booking.studio l.tall).record⟩
def albumLeaf : Folio := ⟨_, Booking.albumOK⟩

-- Common domain; naming this and spelling out the common clock can
-- avoid expensive kernel comparisons across folios.
def Hour.room (h : Hour) : Set ST :=
  {p | p ∈ lodge.S ∧ lodge.clock.same h.t p.1}

namespace Folio

variable (m : Folio)

abbrev page := paper m.Z
abbrev lines := m.page.lines
abbrev day (h : Hour) := m.lines.day h.t
abbrev Fresh (f : Reel PolarPhase.KP E) := VorticityClearance.Fresh RP.banner m.page.L f

section

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart]

theorem ok : m.lines.OK := m.recd.lines
theorem dayOK (h : Hour) : (m.day h).OK := m.ok.day h.time
theorem tall (h : Hour) : waxX ≤ m.Z h.t := (m.recd.lens _ h.time).width.tall
theorem pos (h : Hour) : 0 < m.Z h.t := (Real.exp_pos _).trans_le (m.tall h)

theorem rules {f : Reel PolarPhase.KP E} (hf : m.Fresh f) : ReelRules RP.banner m.page f :=
  m.recd.book.rules hf

theorem improve {f : Reel PolarPhase.KP E} (hf : m.Fresh f) (σ : Pitch)
    (ha : 0 ≤ A) (ht : MovingDomain.Timely (m.day h) (f σ) A) :
      MovingDomain.LineExtensionBound (m.day h) (f σ) A :=
  (((m.rules hf).filed σ).day _).improve (m.dayOK h) ha ht

theorem bounds {f : Reel PolarPhase.KP E} (hf : m.Fresh f) :
    ∃ A, ∀ h σ, MovingDomain.LineExtensionBound (m.day h) (f σ) A :=
  let ⟨A, ha, u⟩ := hf.bound m.recd.turn
  ⟨A, fun _ σ => m.improve hf σ ha fun _ hp => u σ _ hp.1⟩

theorem cdH {f : ST → E} (hf : MovingDomain.LineExtensionBound (m.day h) f A) {i} (hi : i ≠ 2) :
    MovingDomain.LineExtensionBound (m.day h)
      (dirDerivWithin univ (0, asymptoticUnitVec i) f) (A * waxX) := by
  refine (hf.dirDerivWithin_space_day m.ok h.time _).mono (mul_le_mul_of_nonneg_left ?_ hf.nonneg)
  exact (norm_cap_asymptoticUnitVec_eq (by positivity) (m.tall h) hi).le

theorem cdZ {f : ST → E} (hf : MovingDomain.LineExtensionBound (m.day h) f A) :
    MovingDomain.LineExtensionBound (m.day h)
      (dirDerivWithin univ (0, asymptoticUnitVec 2) f) (A * m.Z h.t) := by
  refine (hf.dirDerivWithin_space_day m.ok h.time _).mono (mul_le_mul_of_nonneg_left ?_ hf.nonneg)
  exact norm_cap_asymptoticUnitVec_le (by positivity) (m.tall h) _

end

def grows (n : Folio) : Prop := ∀ h : Hour, m.Z h.t ≤ n.Z h.t

variable {m} {n : Folio}

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart] in
theorem carries (mn : m.grows n) (h : Hour) :
    MovingDomain.Carries (n.day h).sheet (m.day h).sheet id := by
  refine Sheet.Sub.carries ⟨Subset.refl h.room, ?_⟩
  rintro p hp v (hw | ⟨hv, hv'⟩)
  · have w : v.2 = 0 ∧ v.1 ∈ lodge.clock.width p.1 := hw
    exact Or.inl w
  · let k : Hour := ⟨p.1, hp.1.1⟩
    exact Or.inr ⟨hv, (cap_mono (Real.exp_pos _) (m.tall k) (mn k) _).trans_lt hv'⟩

end Folio

/-! ## Turning, or shifting in stage labels -/

abbrev toll := (rate 502)⁻¹

/-- Spatial shift. -/
def turn (u : Vec) (p : ST) := (p.1, p.2 + u p)

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : MovingDomain.Sheet X}

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.Material.Farm] [RP.BannerID] [Playbill.FinalID]
  [CoupledStages.StageGeometry] [Booking] [HarmonicTransfer.FarApart] in
theorem cap_day {Z C} (pz : 0 < Z) {u : X → AsymptoticVector3}
    (hu : MovingDomain.LineExtensionBound S u A)
      (hb : MovingDomain.LineExtensionBound S (fun x => u x 2) B)
    (ha : waxX * A ≤ C) (hz : Z * B ≤ C) :
    MovingDomain.LineExtensionBound S (cap waxX Z ∘ u) C := by
  refine LineExtensionBound.pi ((mul_nonneg pz.le hb.nonneg).trans hz) fun i => ?_
  simp only [Function.comp_apply, cap]
  split
  · subst i
    exact ((LineExtensionBound.const S _).mul hb).mono (by rwa [Geo.norm_rod pz])
  · exact ((LineExtensionBound.const S _).mul (hu.apply i)).mono
      (by rwa [Geo.norm_rod (by positivity)])

/-- Shift fresh at receiving folio n; paid daily in displacement measured
in day units of source folio m. -/
structure Nudge (m n : Folio) (u : Film) : Prop where
  grows : m.grows n
  fresh : n.Fresh u
  price (h σ) : MovingDomain.LineExtensionBound (n.day h) (cap waxX (m.Z h.t) ∘ u σ) toll

variable {m n : Folio}

namespace Nudge
variable {u : Film} (nu : Nudge m n u)
include nu

section

omit [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking]

theorem offset (h σ) : MovingDomain.Offset (n.day h).sheet (m.day h).sheet id (turn (u σ)) toll :=
  (Folio.carries nu.grows h).offset_day m.ok h.time (nu.price h σ) (by tfast)

theorem carries (h σ) : MovingDomain.Carries (n.day h).sheet (m.day h).sheet (turn (u σ)) :=
  (nu.offset h σ).carries (Folio.carries nu.grows h) (by tfast)

theorem maps (σ) : MapsTo (turn (u σ)) lodge.S lodge.S :=
  fun p hp => ((nu.carries ⟨p.1, hp.1⟩ σ).maps (n.ok.day_mem hp)).1

theorem small (σ) {p} (hp : p ∈ lodge.S) :
    ‖u σ p‖ < waxX⁻¹ ∧ ‖u σ p 2‖ < (m.Z p.1)⁻¹ :=
  let h : Hour := ⟨p.1, hp.1⟩
  (cap_lt (by positivity) (m.tall h)).mp
    (((nu.price h σ).bound (n.ok.day_mem hp)).trans_lt (by tfast))

theorem yard [YardLaws] (σ) {p} (hp : p ∈ lodge.S) (r) :
    (turn (u σ) p).2 ∈ PressureFeedback.yard r ↔ p.2 ∈ PressureFeedback.yard r := by
  have h : ‖(turn (u σ) p).2 - p.2‖ ≤ waxX⁻¹ := by
    simpa [turn] using (nu.small σ hp).1.le
  exact ⟨fun hy => YardLaws.stable hy (by rw [norm_sub_rev]; exact h.trans (by tfast)),
    fun hx => YardLaws.stable hx (h.trans (by tfast))⟩

/-- Pull through a turn: use `carries` for temporal estimates (on a
day), `shift` from the aperture calculus on a slice. -/
theorem pull {f : Reel PolarPhase.KP E} (hf : m.Fresh f) :
    n.Fresh (fun σ => f σ ∘ turn (u σ)) := by
  obtain ⟨C, bd⟩ := m.bounds hf
  refine n.recd.book.build (A := C) ?_ ?_ ?_
  · have joint := (n.rules nu.fresh).joint
    have j : RegularOn (fun p : Pitch × ST => (p.1, turn (u p.1) p.2)) (univ ×ˢ lodge.S) := by
      unfold turn; fun_prop
    exact ((m.rules hf).joint.comp j (fun _ hp => ⟨trivial, nu.maps _ hp.2⟩)).ni
  · intro σ p hp
    let h : Hour := ⟨p.1, hp.1⟩
    exact ((nu.carries h σ).pull (bd h σ)).timely (n.dayOK h) p (n.ok.day_mem hp)
  · intro t ht
    exact ((m.recd.lens t ht).book.rules ((m.rules hf).good t ht)).shift
      (n.recd.lens t ht).width (nu.grows ⟨t, ht⟩) ((n.rules nu.fresh).good t ht)
      (fun σ x hx => (nu.small σ (p := (t, x)) ⟨ht, hx⟩).1)
      (fun σ x hx => (nu.small σ (p := (t, x)) ⟨ht, hx⟩).2)

end

end Nudge

omit [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
theorem raise {f : Reel PolarPhase.KP E} (mn : m.grows n) (hf : m.Fresh f) : n.Fresh f :=
  Fresh.mono hf subset_rfl (fun _ _ => subset_rfl) fun p hp v hv =>
    let k : Hour := ⟨p.1, hp.1⟩
    (cap_mono (Real.exp_pos _) ((show H ≤ waxX by tfast).trans (m.tall k)) (mn k) v).trans_lt hv

/-! ## Horizontal inverse

For the material-label change. We only need inversion through
prices and freshness on **one** folio. As opposed to the relabeling
engine there is no vertical component and it suffices to iterate in
the small horizontal shell (keeping freshness).
-/

abbrev flutter := (rate 503)⁻¹

def shell : Set AsymptoticVector3 := {x | ‖x‖ ≤ flutter ∧ x 2 = 0}

/-- Horizontal displacement to undo a turn. -/
def undo (u : Vec) (p : ST) : AsymptoticVector3 :=
  Classical.epsilon fun x => x ∈ shell ∧ -u (p.1, p.2 + x) = x

/-- Small horizontal turn. -/
structure Glide (l : Stock) (u : Film) : Prop where
  fresh : l.folio.Fresh u
  day (h σ) : MovingDomain.LineExtensionBound (l.day h) (u σ) flutter
  level (σ) : ∀ p ∈ lodge.S, u σ p 2 = 0

namespace Glide

variable {u v : Film} (hu : Glide l u)
include hu

theorem nudge : Nudge l.folio l.folio u where
  grows _ := le_rfl
  fresh := hu.fresh
  price h σ :=
    cap_day (l.folio.pos h) (hu.day h σ)
      ((LineExtensionBound.zero _).congr fun p hp => hu.level σ p hp.1)
      (by tfast) (by rw [mul_zero]; positivity)

omit [HarmonicTransfer.FarApart] in
theorem out (σ) {p} (hp : p ∈ lodge.S) : -u σ p ∈ shell := by
  constructor
  · rw [norm_neg]
    exact (hu.day ⟨p.1, hp.1⟩ σ).bound (l.ok.day_mem hp)
  · rw [Pi.neg_apply, hu.level σ p hp, neg_zero]

theorem after (hv : Glide l v) : Glide l (fun σ p => -u σ (turn (v σ) p)) :=
  ⟨by
      have f : Fresh RP.banner l.ledger (fun σ p => u σ (turn (v σ) p)) :=
        hv.nudge.pull hu.fresh
      change Fresh RP.banner l.ledger (fun σ p => -u σ (turn (v σ) p))
      spool [f],
    fun h σ => ((hv.nudge.carries h σ).pull (hu.day h σ)).neg,
    fun σ _ hp => (hu.out σ (hv.nudge.maps σ hp)).2⟩

variable [YardLaws]

omit hu [RP.BannerID] [Playbill.FinalID] [CoupledStages.StageGeometry] [Booking] in
private theorem near {p : ST} (hp : p ∈ lodge.S) {x} (hx : x ∈ shell) :
    (p.1, p.2 + x) ∈ lodge.S :=
  ⟨hp.1, YardLaws.stable hp.2 (by rw [add_sub_cancel_left]; exact hx.1.trans (by tfast))⟩

private theorem step (σ) {p : ST} (hp : p ∈ lodge.S)
    {x y} (hx : x ∈ shell) (hy : y ∈ shell) :
    ‖-u σ (p.1, p.2 + x) - -u σ (p.1, p.2 + y)‖ ≤ toll * ‖x - y‖ := by
  let h : Hour := ⟨p.1, hp.1⟩
  have e : MovingDomain.LineExtensionBound (l.day h).sheet
    (fun _ => cap waxX l.Z (x - y)) (waxX * ‖x - y‖) :=
    cap_day (l.folio.pos h) (.const _ _) ((LineExtensionBound.zero _).congr
      fun _ _ => show (x - y) 2 = 0 by simp [hx.2, hy.2]) le_rfl (by rw [mul_zero]; positivity)
  have s : waxX * ‖x - y‖ < 1 := by trop [hx.1, hy.1]
  have b := ((hu.day h σ).neg.shift_day_sub (g := fun _ => x - y) l.ok h.time e s).bound
    (l.ok.day_mem (p := (p.1, p.2 + y)) (near hp hy))
  dsimp only at b
  rw [add_assoc, add_sub_cancel] at b
  exact b.trans (by trop)

theorem inverse (σ) {p} (hp : p ∈ lodge.S) :
    undo (u σ) p ∈ shell ∧
    -u σ (turn (undo (u σ)) p) = undo (u σ) p := by
  let f : AsymptoticVector3 → AsymptoticVector3 := fun x => -u σ (p.1, p.2 + x)
  suffices ∃ x ∈ shell, f x = x from Classical.epsilon_spec this
  have hc : IsClosed shell :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (continuous_apply 2) continuous_const)
  have z : 0 ∈ shell := ⟨by rw [norm_zero]; positivity, rfl⟩
  have hm : MapsTo f shell shell := fun _ hx => hu.out σ (near hp hx)
  obtain ⟨x, hx, e, -⟩ := exists_fix_norm hc.isComplete z hm
    (show toll < 1 by tfast) (fun _ hx _ hy => hu.step σ hp hx hy)
  exact ⟨x, hx, e⟩

theorem left (σ) {p} (hp : p ∈ lodge.S) : undo (u σ) (turn (u σ) p) = -u σ p := by
  have m := hu.nudge.maps σ hp
  obtain ⟨hx, e⟩ := hu.inverse σ m
  have b := hu.step σ m hx (hu.out σ hp)
  rw [turn] at e
  rw [e, show ((turn (u σ) p).1, (turn (u σ) p).2 + -u σ p) = p from
      Prod.ext rfl (by simp [turn])] at b
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by trop [b]))

/-- Iterate to approximate `inverse` at uniform geometric rate.
(The iterates themselves are shifts, via `after`.) -/
theorem reversed : Glide l (fun σ => undo (u σ)) := by
  have app (n : ℕ) : ∃ v, Glide l v ∧
      ∀ σ, ∀ p ∈ lodge.S, ‖undo (u σ) p - v σ p‖ ≤ toll ^ n * flutter := by
    induction n with
    | zero =>
      refine ⟨0, ⟨Fresh.const 0, fun _ _ => (LineExtensionBound.zero _).mono
        (by positivity), fun _ _ _ => rfl⟩,
        fun σ p hp => ?_⟩
      simpa using (hu.inverse σ hp).1.1
    | succ n ih =>
      obtain ⟨v, hv, b⟩ := ih
      refine ⟨_, hu.after hv, fun σ p hp => ?_⟩
      rw [← (hu.inverse σ hp).2, pow_succ', mul_assoc]
      exact (hu.step σ hp (hu.inverse σ hp).1
        ⟨by simpa using (hv.out σ hp).1, hv.level σ p hp⟩).trans
          (mul_le_mul_of_nonneg_left (b _ _ hp) (by positivity))
  have find (ε) (h : 0 < ε) :=
    MovingDomain.exists_power_small (show 0 ≤ toll by positivity) (by tfast) flutter h
  refine ⟨Fresh.of_approx (A := flutter) l.record.turn ?_,
    fun h σ => LineExtensionBound.of_approx ?_,
    fun σ _ hp => (hu.inverse σ hp).1.2⟩
  · intro ε he
    obtain ⟨n, -, hn⟩ := find ε he
    obtain ⟨v, hv, b⟩ := app n
    exact ⟨v, hv.fresh, (fun σ p hp =>
      (hv.day ⟨p.1, hp.1⟩ σ).timely (l.dayOK _) p (l.ok.day_mem hp)),
      (fun _ _ hp => (b _ _ hp).trans hn)⟩
  · intro ε he
    obtain ⟨n, -, hn⟩ := find ε he
    obtain ⟨v, hv, b⟩ := app n
    exact ⟨_, (hv.day h σ).mono (le_add_of_nonneg_right he.le), fun _ hp => (b _ _ hp.1).trans hn⟩

theorem invOn (σ) : InvOn (turn (undo (u σ))) (turn (u σ)) lodge.S lodge.S := by
  constructor
  · intro p hp
    refine Prod.ext rfl ?_
    rw [turn]
    dsimp only
    rw [hu.left σ hp]
    simp [turn]
  · intro p hp
    refine Prod.ext rfl ?_
    rw [turn]
    dsimp only
    rw [neg_eq_iff_eq_neg.mp (hu.inverse σ hp).2]
    simp [turn]

end Glide

/-! ## Derivative pricing through horizontal turns -/

namespace Glide

variable {C : ℝ}
variable {f : ST → E} {u : Film} {σ : Pitch}

/-- The error commuting a derivative with a horizontal turn uses
horizontal derivatives only. -/
theorem dirDerivWithin_turn (g : Glide l u)
    (hf : MovingDomain.LineExtensionBound (l.day h) f A) (w : ST) :
    EqOn (dirDerivWithin univ w (f ∘ turn (u σ))) (fun p =>
      dirDerivWithin univ w f (turn (u σ) p) +
        (dirDerivWithin univ w (u σ) p 0 • dirDerivWithin univ
          (0, asymptoticUnitVec 0) f (turn (u σ) p) +
         dirDerivWithin univ w (u σ) p 1 • dirDerivWithin univ
           (0, asymptoticUnitVec 1) f (turn (u σ) p))) (l.day h).dom := by
  intro p hp
  have r := dayAt (g.day h σ) hp
  let v := dirDerivWithin univ w (u σ) p
  have z : v 2 = 0 := by
    refine (r.cdr.dirDerivWithin_apply 2 w).symm.trans ?_
    exact (dirDerivWithin_congr_open (l.openDay h) hp (g := fun _ => 0)
      (fun _ hx => g.level σ _ hx.1) w).trans (dirDerivWithin_const ..)
  have d : HasRegularDerivAlongAt p w (turn (u σ))
    (w + (v 0 • (0, asymptoticUnitVec 0) + v 1 • (0, asymptoticUnitVec 1))) := by
    refine (HasRegularDerivAlongAt.id.fst.prod
      (HasRegularDerivAlongAt.id.snd.add (r.cdat w))).of_eq ?_
    refine Prod.ext (by simp) (add_left_cancel_iff.mpr ?_)
    change v = _
    ext i
    fin_cases i <;> simp [asymptoticUnitVec, z]
  have a := dayAt hf ((g.nudge.carries h σ).maps hp)
  refine (d.after _ a).eqn.trans ?_
  rw [dirDerivWithin_add_dir, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]

/-- Sharper pricing of a derivative (model cases: vertical, temporal)
is preserved through a horizontal turn, up to paying the derivative of
the turn times a horizontal derivative of the field. -/
theorem dirDerivWithin_price (g : Glide l u) (hf : MovingDomain.LineExtensionBound (l.day h) f A)
    {w} (hv : MovingDomain.LineExtensionBound (l.day h) (dirDerivWithin univ w f) B)
    (hg : MovingDomain.LineExtensionBound (l.day h) (dirDerivWithin univ w (u σ)) C) :
    MovingDomain.LineExtensionBound (l.day h)
      (dirDerivWithin univ w (f ∘ turn (u σ))) (max B (C * (A * waxX))) := by
  have carry := g.nudge.carries h σ
  have row (i) (hi : i ≠ 2) := (hg.apply i).smul (carry.pull (l.folio.cdH hf hi))
  exact ((carry.pull hv).add ((row 0 (by decide)).add_same
    (row 1 (by decide)))).congr (g.dirDerivWithin_turn hf w)

end Glide

end PressureFeedback.VorticityClearance.Solver

end

end OAI.MathematicalPhysics.NavierStokes
