module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.Analysis.VectorCalculus.RayIntegrals
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.Analysis.AsymptoticField.MovingDomain.KernelSeparationPaths
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Day geometry from slices

From an `Issued` certificate of rates throughout one day (a
time class with its part of ledger domain):

* Spacetime jet bounds convert to loans by width slack.
* Control pair drift along arcs.
* Get all `Ribbon`, `Tape` and temporal pair estimates, and
  given additional slice data also `RibbonH` (`RibbonTheory`).

Also exposes the loan argument (`Issued.Mark.loan`).
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "ST" => 𝓡 × AsymptoticVector3
local notation "PathY" => ST → AsymptoticVector3

namespace Issued

variable {L : Ledger AsymptoticVector3} {Y : PathY} {Ω : Set AsymptoticVector3} {t : 𝓡} {d P r x : ℝ}
variable (h : Issued L Y t Ω d P r x)

-- The cylinder S includes the day D and supports spacetime jet bounds.
local notation "S" => (Set.prod (L.clock.same t) Ω)
local notation "D" => (L.day t)

/-! ## Spacetime jets -/

include h

lemma dpos : 0 < d := zero_lt_one.trans_le h.depth

lemma pos : 0 < P := zero_lt_one.trans h.price

lemma le_sq : P ≤ P ^ 2 := le_self_pow₀ h.price.le (by decide)

lemma sq_le : P ^ 2 ≤ P ^ 64 := pow_le_pow_right₀ h.price.le (by decide)

lemma rpos : 0 < r := (h.ok.clock.pos h.mem).trans h.span

lemma op : IsOpen S := by
  have k := h.ok.clock
  refine IsOpen.prod ?_ (h.hero t (k.refl h.mem)).place.op.isOpen
  exact isOpen_iff_mem_nhds.mpr fun _ hs =>
    (k.same_nhds (k.mem h.mem hs)).mono fun _ => k.trans h.mem hs

lemma day_ok : (D).OK := h.ok.day h.mem

lemma incl : (D).dom ⊆ S := fun p hp => ⟨hp.2, h.sub p hp⟩

lemma det (p) (hp : p ∈ S) : (frame Y p).det = 1 :=
  (h.hero _ hp.1).place.vol _ hp.2

lemma det0 (p) (hp : p ∈ S) : (frame Y p).det ≠ 0 := by simp [h.det p hp]

lemma fb_det (p) (hp : p ∈ S) : (fb Y d p).det = 1 := by simp [fb, h.det p hp]

lemma dir_time {s w} (hs : L.clock.same t s) (hw : w ∈ L.clock.width s) :
    ‖w‖ ≤ L.clock.span t :=
  h.ok.clock.norm_le h.mem (by rwa [← h.ok.clock.width_eq h.mem hs])

lemma dir_box {s v} (hs : L.clock.same t s) (hv : ‖L.cap s v‖ < 1) :
    v ∈ box d (x / P ^ 64) :=
  h.cap v (by rw [← h.ok.cap_eq h.mem hs]; exact hv.le)

/-- A little room beyond the actual test lenses, from width slack. -/
lemma dilates {p v} (hp : p ∈ (D).dom) (hv : v ∈ (D).sheet.dir p) :
    ∃ c : 𝓡, 1 < ‖c‖ ∧ c • v ∈ cone d r x := by
  rcases hv with ⟨e, hw⟩ | ⟨e, hw⟩
  · obtain ⟨c, hc, hb⟩ := exists_dilator ((h.dir_time hp.2 hw).trans_lt h.span)
    refine ⟨c, hc, ?_, ?_⟩
    · rw [Prod.smul_fst, norm_smul]; exact hb.le
    · rw [Prod.smul_snd, e, smul_zero]; exact zero_box h.dpos h.width_pos.le
  · have hp0 := pow_pos h.pos 64
    obtain ⟨c, hc⟩ := exists_norm_col_eq hp0
    refine ⟨c, hc.symm ▸ one_lt_pow₀ h.price (by decide), ?_, ?_⟩
    · rw [Prod.smul_fst, e, smul_zero, norm_zero]; exact h.rpos.le
    · have a := smul_box c (h.dir_box hp.2 hw)
      rwa [hc, mul_div_cancel₀ _ hp0.ne'] at a

lemma horiz (hx : P⁻¹ ≤ x) {i} (hi : i ≠ 2) : asymptoticUnitVec i ∈ box d (x * P) :=
  box_mono h.dpos ((inv_le_iff_one_le_mul₀ h.pos).mp hx) (box_horizontal h.dpos hi)

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Regularity and uniform jets on the cylinder. -/
public structure Mark (_ : Issued L Y t Ω d P r x) (f : ST → E) (A : ℝ) : Prop where
  reg : RegularOn f S
  jet : ∀ p ∈ S, JetBound (cone d r x) f p A

variable {h} {f : ST → E} {A B : ℝ} {p : ST}

lemma Mark.bound (hf : h.Mark f A) (hp : p ∈ S) : ‖f p‖ ≤ A := (hf.jet _ hp).norm

lemma Mark.mono (hf : h.Mark f A) (hle : A ≤ B) : h.Mark f B :=
  ⟨hf.reg, fun _ hp => (hf.jet _ hp).mono hle⟩

lemma Mark.ray (hf : h.Mark f A) {v} (hr : Ray D p v) {c : 𝓡}
    (hc : 1 < ‖c‖) (hv : c • v ∈ cone d r x) :
    Geo.Gleam c (fun s => f (p + s • v)) :=
  Geo.Gleam.ray hf.reg (fun s hs => h.incl (hr.stays s hs))
    (fun s hs => hf.jet _ (h.incl (hr.stays s hs))) hc hv

/-- Because of width slack, interpolate along every test ray:
the small pointwise bound lifts to a small arc budget. -/
lemma Mark.improve [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    (hf : h.Mark f A) (hb : 0 ≤ B) (hle : ∀ p ∈ S, ‖f p‖ ≤ B) :
    LineExtensionBound D f B := by
  refine LineExtensionBound.mk' hb (hf.reg.ni.mono h.incl) fun p v hr => ?_
  obtain ⟨c, hc, hv⟩ := h.dilates hr.mem (hr.mem_dir h.day_ok.sheet)
  exact (hf.ray hr hc hv).fare fun s hs => hle _ (h.incl (hr.stays s hs))

/-- Jet budget becomes loan budget (through the day lenses). -/
public lemma Mark.loan [ModelVectorSpace E E₀] [FiniteDimensional 𝓡 E]
    (hf : h.Mark f A) (ha : 0 ≤ A) :
    LineExtensionBound D f A := hf.improve ha fun _ => hf.bound

lemma Mark.space [ModelVectorSpace E E₀] (hf : h.Mark f A) (hb : 0 < B)
    {v} (hv : v ∈ box d (x * B)) : h.Mark (dirDerivWithin univ (0, v) f) (B * A) := by
  refine ⟨hf.reg.cds_univ h.op [_], fun p hp => ?_⟩
  have r' := inv_pos.mpr hb
  have bs := smul_box (rod B⁻¹) hv
  rw [norm_rod r', mul_comm x B, inv_mul_cancel_left₀ hb.ne'] at bs
  rw [mul_comm, ← div_inv_eq_mul]
  exact jet_dirDerivWithin (hf.jet _ hp) r' ⟨by simpa using h.rpos.le, bs⟩

end

/-! Collecting marked fields from slice data -/

lemma position : h.Mark Y P :=
  ⟨h.regular, fun _ hp => (h.hero _ hp.1).position _ hp.2⟩

lemma velocity : h.Mark (MovingDomain.dot Y) P :=
  ⟨h.regular.timeDot h.op, fun _ hp => (h.hero _ hp.1).velocity _ hp.2⟩

lemma accel : h.Mark (MovingDomain.dot (MovingDomain.dot Y)) P :=
  ⟨h.velocity.reg.timeDot h.op, fun _ hp => (h.hero _ hp.1).accel _ hp.2⟩

lemma grad : h.Mark (strain Y) P :=
  ⟨reg_strain h.regular h.op h.det0, fun _ hp => (h.hero _ hp.1).grad _ hp.2⟩

lemma dotGrad : h.Mark (MovingDomain.dot (strain Y)) P :=
  ⟨h.grad.reg.timeDot h.op, fun _ hp => (h.hero _ hp.1).dotGrad _ hp.2⟩

lemma markFrame : h.Mark (fb Y d) P :=
  ⟨reg_fb h.regular h.op d, fun _ hp => (h.hero _ hp.1).frame _ hp.2⟩

lemma curl : h.Mark (skew Y) P :=
  ⟨h.grad.reg.transpose.sub h.grad.reg, fun _ hp =>
    let q := h.grad.jet _ hp
    q.transpose.sub_same q⟩

lemma markFrame_dot : h.Mark (fb (MovingDomain.dot Y) d) (P ^ 2) := by
  refine ⟨reg_fb h.velocity.reg h.op d, fun p hp => ?_⟩
  rw [sq]
  refine ((h.grad.jet p hp).matMul (h.markFrame.jet p hp)).congr ?_
  filter_upwards [h.op.mem_nhds hp] with q hq using (strain_fb (h.det0 q hq) d).symm

/-!
## Pair drift for a day

For each test direction, we need a small Lipschitz bound
(measured in physical coordinates) on the directional derivative of Y.
For time directions we have the velocity bound from the slice hypothesis.
For spatial directions, use the collar calculus and estimate physical
derivatives by commuting (`pair_space`; we do this for a more general field Z).
Then Gronwall on the real slit: a pair displacement along parallel rays
varies little relative to itself. By interpolation lifting real-slit estimates
to Fare estimates (`Gleam` from width slack), we get sharp arc stability
for pairs (`gentle`) and promote Lipschitz bounds on other fields to temporal arc
pair estimates (`lips`).
-/

section

/-- Daywise pair estimate. -/
def Pair (_ : Issued L Y t Ω d P r x) (Z : PathY) (A : ℝ) :=
  ∀ s, L.clock.same t s → PairBound Ω (freeze Y s) (freeze Z s) A

variable {h} {Z : PathY} {A B : ℝ}

lemma Pair.mono (hz : h.Pair Z A) (hle : A ≤ B) :
    h.Pair Z B :=
  fun _ hs _ ha _ hb => (hz _ hs _ ha _ hb).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

variable (h)

lemma invY (p) (hp : p ∈ S) : ‖(fb Y d p)⁻¹‖ ≤ P ^ 2 :=
  inv_sq_le (h.fb_det p hp) (h.markFrame.bound hp)

section
variable [CollarTheory]

/-- Spatial derivative: pair estimate via cutoff. -/
lemma pair_space (hz : RegularOn Z S) (hb : h.Mark (fb Z d) (P ^ 2))
    (hB : 0 < B) {v} (hv : v ∈ box d (x * B)) :
    h.Pair (dirDerivWithin univ (0, v) Z) (P ^ 5 * B) := by
  have hp := h.pos
  intro s hs
  refine CollarTheory.cutoff (A := 1) (inv_pos.mpr hp) (by positivity)
    (by simp) (h.hero _ hs).place.toIsChange ?_
    ((hz.cds_univ h.op [(0, v)]).holdLeft hs) ?_ ?_
  · intro a ha b hba
    exact (h.hero _ hs).margin a ha (by simpa [Metric.mem_ball, dist_eq_norm] using hba)
  · intro a ha
    have m : (s, a) ∈ S := ⟨hs, ha⟩
    -- Physical derivative test. Frame ratio, after commuting derivatives,
    -- can still be estimated in normalized coordinates.
    change ‖frame (dirDerivWithin univ (0, v) Z) (s, a) * (frame Y (s, a))⁻¹‖ ≤ _
    rw [← bar_ratio d]
    have b := (hb.space hB hv).bound m
    rw [dirDerivWithin_fb (hz.regAt (h.op.mem_nhds m))] at b
    refine (norm_matMul_le_of_le b (h.invY _ m)).trans ?_
    trop [h.price, hB]
  · intro a ha
    have m : (s, a) ∈ S := ⟨hs, ha⟩
    rw [one_mul]
    -- Size test (for pairs outside local margin). Direction v from a
    -- label box gives a gain that offsets inverse frame.
    change ‖dirDerivWithin univ (0, v) Z (s, a)‖ * ‖(frame Y (s, a))⁻¹‖ ≤ _
    rw [← frame_mulVec (hz.regAt (h.op.mem_nhds m))]
    trop [bar_mulVec_box h.dpos (hb.bound m) hv, norm_inv_of_bar h.depth (h.invY _ m),
      h.price, h.width_pos, h.width_le, h.dpos, hB]

lemma pair_dir {p v} (hp : p ∈ (D).dom) (hv : v ∈ (D).sheet.dir p) :
    h.Pair (dirDerivWithin univ v Y) P⁻¹ := by
  rcases v with ⟨w, v⟩
  rcases hv with ⟨(rfl : v = 0), hw⟩ | ⟨(rfl : w = 0), hw⟩
  · intro s hs a ha b hb
    have he (x : AsymptoticVector3) : freeze
      (dirDerivWithin univ (w, 0) Y) s x = w • MovingDomain.dot Y (s, x) := by
      rw [MovingDomain.dot, ← dirDerivWithin_smul_dir]
      simp [freeze]
    rw [he, he, ← smul_sub, norm_smul]
    trop [(h.hero _ hs).lip _ ha _ hb, h.dir_time hp.2 hw, h.span_small, h.price]
  · have hb := h.dir_box hp.2 hw
    rw [div_eq_mul_inv] at hb
    exact (h.pair_space h.regular (h.markFrame.mono h.le_sq)
      (inv_pos.mpr (pow_pos h.pos _)) hb).mono (by trop [h.price])

end

variable {s : 𝓡} {a b : AsymptoticVector3} {v : ST}

/-- Separation vector along parallel rays. -/
def chord (Y : PathY) (s : 𝓡) (a b : AsymptoticVector3) (v : ST) (z : 𝓡) :=
  Y ((s, a) + z • v) - Y ((s, b) + z • v)

lemma der {p} (hr : Ray D p v) {z} (hz : z ∈ slit) :
    HasDerivAt (fun z => Y (p + z • v)) (dirDerivWithin univ v Y (p + z • v)) z := by
  refine hasDerivAt_dirDerivWithin_comp ?_ (hasDerivAt_add_smul z p v)
  exact (h.regular.regAt (h.op.mem_nhds (h.incl (hr.stays z hz)))).diff

variable {h}

lemma Mark.chord (hz : h.Mark Z A)
    (ha : Ray D (s, a) v) (hb : Ray D (s, b) v) :
    ∃ c, Geo.Gleam c (chord Z s a b v) := by
  obtain ⟨c, hc, hv⟩ := h.dilates ha.mem (ha.mem_dir h.day_ok.sheet)
  exact ⟨c, (hz.ray ha hc hv).sub (hz.ray hb hc hv)⟩

lemma Pair.chord (hz : h.Pair Z A)
    (ha : Ray D (s, a) v) (hb : Ray D (s, b) v) {j} (hj : j ∈ slit) :
    ‖chord Z s a b v j‖ ≤ A * ‖chord Y s a b v j‖ :=
  let ma := h.incl (ha.stays j hj)
  hz _ ma.1 _ ma.2 _ (h.incl (hb.stays j hj)).2

variable (h) [CollarTheory]

/-- Gronwall on the real slit's chord process. -/
lemma drift (ha : Ray D (s, a) v) (hb : Ray D (s, b) v) {j} (hj : j ∈ slit) :
    ‖chord Y s a b v j‖ ≤ ‖chord Y s a b v 0‖ ∧
    ‖chord Y s a b v j - chord Y s a b v 0‖ ≤ P⁻¹ * ‖chord Y s a b v 0‖ := by
  have hs := ordConnected_slit.uIcc_subset zero_mem_slit hj
  obtain ⟨_, hf⟩ := h.position.chord ha hb
  have hd := h.pair_dir ha.mem (ha.mem_dir h.day_ok.sheet)
  have hp := inv_pos.mpr h.pos
  have e : P⁻¹ * ‖j - 0‖ ≤ P⁻¹ := by
    rw [sub_zero]
    exact mul_le_of_le_one_right hp.le (norm_le_of_slit hj)
  obtain ⟨l, r⟩ := (hf.reg.ni.mono hs).small_gronwall
    (fun _ hz => ((h.der ha (hs hz)).sub (h.der hb (hs hz))).hasDerivWithinAt)
    (fun _ hz => hd.chord ha hb (hs hz)) hp.le (e.trans_lt (inv_lt_one_of_one_lt₀ h.price))
  exact ⟨l, r.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))⟩

lemma gentle (ha : Ray D (s, a) v) (hb : Ray D (s, b) v) :
    Fare (fun j => chord Y s a b v j - chord Y s a b v 0)
      (P⁻¹ * ‖chord Y s a b v 0‖) := by
  obtain ⟨_, hf⟩ := h.position.chord ha hb
  exact (hf.sub (.const hf.wide _)).fare fun _ hj => (h.drift ha hb hj).2

/-- Real pair bound becomes temporal arc pair bound. -/
lemma lips (hz : h.Mark Z B) (hl : h.Pair Z A) (hA : 0 ≤ A) :
    Ledger.Lips D Y Z A := by
  refine ⟨hA, fun {s a b} ma mb w hw => ?_⟩
  have ha := h.day_ok.time_ray ma hw
  have hb := h.day_ok.time_ray mb hw
  obtain ⟨_, hf⟩ := hz.chord ha hb
  have e := hf.fare fun _ hj =>
    (hl.chord ha hb hj).trans (mul_le_mul_of_nonneg_left (h.drift ha hb hj).1 hA)
  unfold chord at e
  simpa using e

end

/-! ## Collecting estimates -/

lemma inverse :
    LineExtensionBound D (fun p => (fb Y d p)⁻¹) (P ^ 2) :=
  (h.markFrame.loan h.pos.le).inv_unit_det fun p hp => h.fb_det p (h.incl hp)

lemma tape {G} (hg : P ^ 2 ≤ G) : Tape D Y d G := by
  have gp := h.le_sq.trans hg
  refine ⟨(h.markFrame.loan h.pos.le).mono gp, h.inverse.mono hg, ?_⟩
  exact h.curl.improve (div_nonneg (h.pos.le.trans gp) h.dpos.le) fun _ hp =>
    ((h.hero _ hp.1).curl _ hp.2).trans (div_le_div_of_nonneg_right gp h.dpos.le)

variable [CollarTheory]

lemma slip : Ledger.Slip D Y := by
  intro s a b ha hb v hv
  have p := h.gentle (h.day_ok.sheet.ray ha hv) (h.day_ok.sheet.ray hb hv)
  exact (Keel.const (chord Y s a b v 0)).perturb_rel p (inv_lt_one_of_one_lt₀ h.price)

lemma first {G V} (hg : P ^ 64 ≤ G) (hv : P ^ 64 * d ^ 2 ≤ V) :
    Ribbon D Y G V ∧ Ledger.Lips D Y (MovingDomain.dot Y) G ∧ Tape D Y d G := by
  have p := h.pos.le
  have hp := h.le_sq.trans h.sq_le
  have g := hp.trans hg
  refine ⟨⟨(h.position.loan p).mono g, (h.velocity.loan p).mono g,
    (h.accel.loan p).mono g, (h.grad.loan p).mono g, (h.dotGrad.loan p).mono g,
    (h.curl.loan p).mono g, ?_, ?_, h.slip⟩, ?_, h.tape (h.sq_le.trans hg)⟩
  · have i := inv_sq_le (det_scale d) (norm_scale_le h.depth)
    exact ((((h.markFrame.loan p).mono hp).matMul
      ((LineExtensionBound.const _ _).mono i)).mono hv).congr
      fun _ _ => (bar_unscale d _).symm
  · have i := (norm_scale_le h.depth).trans (le_self_pow₀ (n := 2) h.depth (by decide))
    rw [mul_comm] at hv
    exact ((((LineExtensionBound.const _ _).mono i).matMul (h.inverse.mono h.sq_le)).mono hv).congr
      fun _ _ => (scale_inv_bar d _).symm
  · have hb : h.Pair (MovingDomain.dot Y) P := fun _ hs => (h.hero _ hs).lip
    exact h.lips h.velocity (hb.mono g) (p.trans g)

omit [CollarTheory] in
lemma congr_lips {U Z : PathY} {G} (hu : Ledger.Lips D Y U G) (he : EqOn Z U S) :
    Ledger.Lips D Y Z G := by
  refine ⟨hu.nonneg, fun {s a b} ha hb w hw => (hu.fare ha hb w hw).congr fun j hj => ?_⟩
  have e (x : AsymptoticVector3) (hx : (s, x) ∈ (D).dom) : Z (s + j * w, x) = U (s + j * w, x) :=
    he (h.incl (h.day_ok.time_mem hx (h.day_ok.clock.same_slit (h.day_ok.time hx) hw hj)))
  exact congrArg₂ (· - ·) (e _ ha) (e _ hb)

variable {G : ℝ} (hx : P⁻¹ ≤ x) (hg : P ^ 64 ≤ G)
include hx hg

lemma fine_lips {Z : PathY} (hz : h.Mark Z P) (hb : h.Mark (fb Z d) (P ^ 2))
    {i} (hi : i ≠ 2) : Ledger.Lips D Y (dh i Z) G := by
  have hv := h.horiz hx hi
  have cost : P ^ 5 * P ≤ G := by trop [h.price, hg]
  exact h.lips (hz.space h.pos hv) ((h.pair_space hz.reg hb h.pos hv).mono cost)
    ((pow_nonneg h.pos.le _).trans hg)

lemma fine (hf : ∀ s, L.clock.same t s → HeroFine Y Ω s d P) :
    RibbonH D Y d G := by
  have sqBudget := h.sq_le.trans hg
  have gd := div_le_div_of_nonneg_right (h.le_sq.trans sqBudget) h.dpos.le
  have gd0 := (div_nonneg h.pos.le h.dpos.le).trans gd
  constructor <;> intro i hi
  · exact (h.markFrame.space h.pos (h.horiz hx hi)).improve gd0 fun _ hp =>
      ((hf _ hp.1).hFrame i hi _ hp.2).trans gd
  · exact (h.grad.space h.pos (h.horiz hx hi)).improve gd0 fun _ hp =>
      ((hf _ hp.1).hGrad i hi _ hp.2).trans gd
  · exact h.fine_lips hx hg h.position (h.markFrame.mono h.le_sq) hi
  · exact h.congr_lips (h.fine_lips hx hg h.velocity h.markFrame_dot hi) fun _ hp =>
      (h.position.jet _ hp).reg.dirDerivWithin_comm _ _
  · exact ((h.dotGrad.space h.pos (h.horiz hx hi)).loan (mul_nonneg h.pos.le h.pos.le)).mono
      ((sq P).symm.trans_le sqBudget)

end Issued

omit [Scale] in
public theorem ribbon_theory [CollarTheory] : RibbonTheory where
  issue h hg hv := h.first hg hv
  fine h hf hx hg := h.fine hx hg hf

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
