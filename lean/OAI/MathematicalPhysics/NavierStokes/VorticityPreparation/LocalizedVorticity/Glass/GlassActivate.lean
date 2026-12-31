module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.Response
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.Proof
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lift
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.FluxVolterraEquation
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-!
# Activating the measurement cable

This is the central part of our detector; here, local coordinates.
We run all six strokes without interruption (even at the level of
the reference execution). We also sharpen the tail estimates to be
able to cut tightly at the end; we simply go through the motions a
second time, applying passive estimates with more modest parameter
settings.

Now to listen to the cable. In exact weather we *first* use a dark
mark, evolving linearly with only heat in the labels; holomorphy
in the mark handles comparison back to the active run
(keeping the measurement inlet packets fixed). We superpose lanes.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Glass

open Block Block.Cert
open scoped Finance StrokePay
attribute [local trop_rule] Cell.regRad.eq_def

namespace Venue
variable (v : Venue)

abbrev capIn := v.E ^ (1e-9 : ℝ)
abbrev capOut := v.E ^ (1e-8 : ℝ)
abbrev radius := v.c.N ^ (0.5 : ℝ)
abbrev tint := v.E ^ (-50 : ℝ)
abbrev fee := v.tint * v.p.unit

end Venue

variable {ι : Type} {v : Venue} [Fintype ι]

/-! ## The cable -/

namespace Tail
abbrev q (p : Cell) := p.N ^ (-0.001 : ℝ)
abbrev Law (p : Cell) := Passive.Law (q p) (p.V ^ 20)
end Tail

abbrev count (v : Venue) := v.h ^ (-3 : ℝ) * v.E ^ (-120 : ℝ)

/-- Resources. -/
structure Console (v : Venue) (ι : Type) [Fintype ι] where
  P : Program v
  y : ι → R3
  bank : Bank v.p v.R y
  aligned (i) : ∃ k : ℤ, y i 2 = v.H * k
  card : (Fintype.card ι : ℝ) = count v
  cut : PocketCut v.p v.R
  tail : Tail.Law v.p

namespace Console
variable (D : Console v ι)

lemma site (i) : v.Site (D.y i) := ⟨D.bank.inside i, D.aligned i⟩

lemma fits (i) : v.p.Fits (D.y i) v.p.regRad :=
  D.bank.seated.fits_cut D.cut.toCutSpace (by pay) i

def parts (n) := (D.P.step n).block v.p (kind n) v.gate

def block := Block.fold v.p tick D.parts 6

def cable := v.p.cut D.block.score D.y D.y id v.radius

abbrev Inlet (v : Venue) (w : Wire ι) := w.Valid v.p v.p.regRad v.capIn
abbrev RoomOK (v : Venue) := Env.Allowed v.p (Icc (tick 0) (tick 6))

def load := v.p.packWire D.y

def bundle (e w) := Block.actual v.p D.block.score e D.y (D.load w)

abbrev path (e w) := (D.bundle e w).w

lemma first (e w i) : D.path e w i (tick 0) = v.p.pack (D.y i) (w.f i) :=
  tested_start v.c.toRoom D.block.score e (D.load w) i

/-- Success on the block, also with access to the progress invariant
on each of the six strokes. -/
structure Run (e w) : Prop where
  inlet : Inlet v w
  ready : v.p.ReadyOn v.Site D.y (D.load w)
  success : Block.Success v.p v.rig.work D.block e (D.load w)
  see (n) : n < 6 → (D.P.step n).Progress v.p (kind n) v.rig.pay.P v.gate v.rig.work
    (tick (n+1)) (D.bundle e w)

variable [ImpulseTheory]

lemma run [Chamber.ViscousTheory] {e w} (he : RoomOK v e) (hw : Inlet v w) :
    D.Run e w := by
  have ready : v.p.ReadyOn v.Site D.y (D.load w) :=
    { D.cut.ready D.bank.seated hw (by pay) (by pay) (subset_univ _) with region := D.site }
  have seat : v.Site ≤ v.p.SeatedIn v.gate := fun _ => Venue.Site.seated
  let q := (2 * v.E ^ (1e-18 : ℝ)) ^ 6
  have asm : Assembly v.p v.Site v.rig.work q tick D.parts 6 :=
    assemble_crude (by decide)
      (fun n _ => (D.P.core n).reliable (by pay) (D.P.cue n).stretch seat
        (fun _ hy => D.P.holds hy n))
      (fun _ _ => rfl) (fun _ _ => rfl)
  have cap : ((6 : ℕ) + 1 : ℝ) * q ^ 3 ≤ v.p.allowance := by unfold q; pay
  have hd : tick 6 - tick 0 ∈ Icc (v.p.V ^ (-5 : ℝ)) 1 := by
    unfold tick span start
    norm_num
    pay
  have win := asm.reliable.activate v.engine.smooth cap hd he ready
  refine ⟨hw, ready, win, fun n hn => ?_⟩
  obtain ⟨live, starts⟩ := asm.openPart (live_actual he ready win.session.toRunPrefix)
    (starts_actual asm.reliable.one_le cap ready) hn
  exact Stroke.progress (D.P.core n) (live.enlarge seat) (starts.mono le_rfl (by unfold q; pay))

end Console

/-! ## Tail propagation -/

open scoped CutPay

namespace Tail

abbrev rate (v : Venue) := v.c.N ^ (0.1 : ℝ)
abbrev jump (v : Venue) := Real.exp (-rate v)
abbrev rim (v : Venue) (n : ℕ) := 10 ^ n * (v.h * v.c.N ^ (0.25 : ℝ))
abbrev cost (v : Venue) := v.E ^ (1e-17 : ℝ)

variable {P : Program v} {n : ℕ}

lemma boost (hn : n < 6) : 1 ≤ (10 : ℝ) ^ n ∧ (10 : ℝ) ^ n ≤ 10 ^ 6 :=
  ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) hn.le⟩

private lemma quiet (hn : n < 6) (h : (P.step n).Noise v.p (kind n) v.gate)
    {y} (hy : v.Site y) :
    Passive.Quiet v.c.V (P.F n) (tick n) (tick (n+1)) y
      (rim v n + rim v n) (q v.p ^ 6 * rim v n / rate v) := by
  have nle := boost hn
  have sub : closedBall y (rim v n + rim v n) ⊆ v.gate :=
    (closedBall_subset_closedBall (by pay [nle])).trans hy.room
  by_cases hot : n = 3
  · refine Or.inr ⟨?_, fun t ht x hx =>
      (h.frozen (ite_eq_left hot) _ _ sub (by pay) (by pay [nle]) t ht x hx).trans (by pay)⟩
    refine (norm_le_norm_sub_add _ _).trans ((add_le_add_left
      (((P.cue n).hot hot).calibrated y hy.gate) _).trans ?_)
    rw [norm_smul, norm_one]
    pay
  · exact Or.inl fun t ht x hx => norm_le_jetNorm.trans
      ((h.shear (ite_eq_right hot) t ht x (sub hx)).trans (by pay))

structure Safe (v : Venue) (n : ℕ) (M : ℝ) (y : R3) (f : VF) : Prop where
  sup : SupLe f M
  tail (x) : rim v n ≤ perDist v.c.L y x → ‖f x‖ ≤ M * jump v

private theorem advance [ImpulseTheory]
    (k : Law v.p) (hn : n < 6) {B : Bundle ι}
    (h : (P.step n).Progress v.p (kind n) v.rig.pay.P v.gate v.rig.work (tick (n+1)) B)
    {i} (hy : v.Site (B.z i)) {M} (hf : Safe v n M (B.z i) (B.w i (tick n))) :
    Safe v (n+1) (cost v * M) (B.z i) (B.w i (tick (n+1))) := by
  let S := P.step n
  have hf' : Safe v n M (B.z i) (S.label B i S.a) := by
    rw [Stroke.label, h.core.id_start, pullVec_id]
    exact hf
  have hm := hf.sup.nonneg
  have est := k (h.setup.mono (by unfold Stroke.q0; pay) (by unfold Stroke.q0; pay) le_rfl)
    (h.evolves i)
  have stretch (z) : ‖B.w i S.b (S.F S.b z)‖ ≤
      v.E ^ (1e-18 : ℝ) * ‖S.label B i S.b z‖ :=
    (S.F.norm_of_pullVec S.b _ z).trans
      (mul_le_mul_of_nonneg_right ((P.cue n).stretch z) (norm_nonneg _))
  constructor
  · intro x
    obtain ⟨z, rfl⟩ := (S.F.bijective S.b).surjective x
    pay [hm, stretch z, est.sup hf'.sup z]
  intro x hx
  obtain ⟨z, rfl⟩ := (S.F.bijective S.b).surjective x
  have nle := boost hn
  have hz : rim v n + rim v n ≤ perDist v.c.L (B.z i) z := by
    refine h.frame.per.perDist_transfer (by pay) S.b
      (fun a ha => (dist_triangle _ a _).trans_lt ?_) hx
    rw [show rim v (n+1) = 10 * rim v n by rw [rim, pow_succ', mul_assoc]]
    have room : a ∈ v.inner (B.z i) :=
      closedBall_subset_closedBall (by pay [nle]) (ball_subset_closedBall ha)
    pay [nle, P.close hy n room, mem_ball.mp ha]
  have outside := est.outside (m := rate v) (by pay [nle])
    (by rw [add_sub_cancel_left]; exact ⟨by pay [nle], by pay [nle]⟩)
    (by pay [nle]) ⟨by pay, by pay⟩
    (by rw [add_sub_cancel_left]; exact quiet hn h.frame.noise hy)
    (by pay [hm]) hf'.tail hf'.sup z hz
  pay [hm, stretch z, outside]

end Tail

namespace Console

variable {D : Console v ι} {e : Env} {w : Wire ι}
variable [ImpulseTheory]

open Tail in
private lemma Run.safe (h : D.Run e w) (i n) (hn : n ≤ 6) :
    Safe v n (cost v ^ n * v.capIn) (D.y i) (D.path e w i (tick n)) := by
  induction n with
  | zero =>
    rw [D.first, pow_zero, one_mul]
    have s := (h.inlet.packet i).supp
    refine ⟨(D.fits i).sup_pack s (h.inlet.sup i), fun z hz => ?_⟩
    rw [(D.fits i).pack_eq_zero s (by pay [hz]), norm_zero]
    pay
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact advance D.tail hn (h.see n hn) (D.site i) (ih (le_of_lt hn))

open Tail in
lemma Run.goes (h : D.Run e w) :
    GoesTo v.p.toRoom (v.p.received D.block.score e D.y w) id
      (v.p.port ∘ D.y) v.radius (v.p.expTail 0.0091) := by
  intro i x hx far
  have hy : v.h * (v.radius / 2) ≤ dist x (D.y i) := far i rfl
  have slack : Real.log v.p.V + v.p.N ^ (0.0091 : ℝ) ≤ rate v := by pay
  exact ((h.safe i 6 le_rfl).tail x (le_perDist_of_box hx
    (by pay [(D.site i).loc]) (by pay [hy]))).trans
      (by pay [lin% slack, Real.exp_log (by pay : 0 < v.p.V)])

lemma Run.valid (h : D.Run e w) : (D.cable.out e w).Valid v.p v.radius v.capOut where
  packet i := by
    rw [cable, Cell.cut_f]
    exact Port.extract_isPacket _ (by pay) (h.success.session.exit_well i).toSol
  sup i := by
    rw [cable, Cell.cut_f]
    exact (Port.sup_extract _ (by pay) (h.success.session.exit_well i).cont
      (fun _ _ => (h.safe i 6 le_rfl).sup _)).mono (by pay [D.cut.cash.bog])
  coeff b i := (h.inlet.coeff b i).trans (by pay)

lemma works [Chamber.ViscousTheory] (D : Console v ι) :
    D.cable.Works v.p v.rig.pay v.rig.work v.p.groupBudget (v.p.port ∘ D.y)
      (v.p.port ∘ D.y) (Inlet v) := by
  have seat := D.bank.seated
  have hp : D.block.score.Performs v.rig.pay :=
    performs_fold v.good.pay (fun _ _ => rfl) (fun _ _ => rfl)
      fun n _ => (D.P.play n).performs
  refine D.cut.works D.block seat (D.cut.destination seat ⟨by pay, by pay⟩) hp
    (by pay) (by pay) (fun _ hw => hw) ?_
  intro e w he hw
  have h := D.run he hw
  exact ⟨h.success, h.goes⟩

end Console

/-! ## Listening -/

namespace Console
variable {D : Console v ι} {e : Env} {w : Wire ι} {φ : VF}

abbrev lane (D : Console v ι) (e w φ i t) :=
  D.P.reading (D.path e w i t) φ

namespace Run

lemma cont (h : D.Run e w) (i j) {t} (ht : t ∈ tips j) :
    Continuous (D.path e w i t) :=
  (((h.see _ (atTip_lt j)).live.fields i).slice (tips_interval j ht)).cont

lemma sample (h : D.Run e w) (i n) (hn : n < 6) (t) (ht : t ∈ interval n) :
    Sample v (D.y i) (D.P.label (D.path e w i) n t) :=
  have s := (h.see n hn).cut ht
  ⟨s.well i, D.site i, s.size i, s.tail i⟩

variable [ImpulseTheory]

/-- Under pure viscosity variation with no measurement source,
the total perturbation velocity vanishes. -/
lemma quiet (h : D.Run e w) {ζ} (pure : Pure v.c e ζ) (zero : ∀ i, w.c i = 0) (i) :
    D.P.Quiet (D.y i) (D.path e w i) (1 + ζ) where
  sample := h.sample i
  diff n hn := by
    have s := h.see n hn
    refine D.P.diffusion s.setup (s.evolves i) (fun t ht => ?_)
    have time := schedule_sub (interval_sub hn ht)
    refine ⟨?_, ?_⟩
    · rw [← pure.pulse _ time, Env.ζ, add_sub_cancel]
      rfl
    change pullVec _ ((D.P.step n).perturb _ _) = _
    have dark (j) : (D.bundle e w).c j = 0 := zero j
    have calm : (D.bundle e w).e.w t = 0 := pure.vel time
    have pullVec_zero (F) : pullVec F (0 : VF) = 0 := by funext; simp [pullVec]
    simp [(s.cut ht).forcing, calm, Stroke.grain, dark,
      Stroke.response, pullVec_zero, biotSavart_zero]

lemma bound (h : D.Run e w) (test : ProbeForm v φ) (i j) {t} (ht : t ∈ tips j) :
    ‖D.lane e w φ i t‖ ≤ v.E ^ (0.1 : ℝ) :=
  D.P.tip_bound test j ht (h.sample i _ (atTip_lt j) t (tips_interval j ht))

end Run

/-! ## Perturbing the active mark -/

/-- Varying only active source strength (the false-indexed ink). -/
def mark (w : Wire ι) (a : ℂ) : Wire ι where
  f := w.f
  ink
    | false => fun i => a * w.c i
    | true => w.ink true

omit [Fintype ι] in
lemma mark_one (w : Wire ι) : mark w 1 = w := by
  cases w
  unfold mark
  congr
  funext b i
  cases b
  · exact one_mul _
  · rfl

structure Tune (v : Venue) (e : Env) (w : Wire ι) : Prop where
  room : RoomOK v e
  inlet : Inlet v w
  full (i) : w.c i = v.fee

namespace Tune

variable [ImpulseTheory] [Chamber.ViscousTheory]
variable (h : Tune v e w) (D)
include h

lemma play : D.Run e w := D.run h.room h.inlet

lemma disk {a} (ha : a ∈ ball 0 v.tint⁻¹) : D.Run e (mark w a) := by
  refine D.run h.room ⟨h.inlet.packet, h.inlet.sup, ?_⟩
  rintro (_ | _) i
  · change ‖a * w.c i‖ ≤ _
    rw [h.full, norm_mul, Complex.norm_of_nonneg (by pay : 0 ≤ v.fee)]
    pay [mem_ball_zero_iff.mp ha]
  · exact h.inlet.coeff true i

lemma hol (i) {t} (ht : t ∈ Icc (tick 0) (tick 6)) (y) :
    DifferentiableOn ℂ (fun a => D.path e (mark w a) i t y) (ball 0 v.tint⁻¹) :=
  (ArrayRun.disk (fun _ ha => (h.disk D ha).success.session) isOpen_ball
    (fun _ _ => near_of_ζ h.room.ν h.room.viscosity (by pay) (by pay))
    (fun _ _ => h.room.speed)
    (fun _ ha => (h.disk D ha).ready.well) (fun _ ha => (h.disk D ha).ready.bound)
    ⟨fun _ _ _ => differentiableOn_const _, fun _ => differentiableOn_const _⟩
    ⟨fun i x => differentiableOn_const ((D.load w).f i x),
      fun i => differentiableOn_id.mul (differentiableOn_const (w.c i))⟩).2 i t ht y

lemma hol_lane (test : ProbeForm v φ) (i j) {t} (ht : t ∈ tips j) :
    DifferentiableOn ℂ (fun a => D.lane e (mark w a) φ i t) (ball 0 v.tint⁻¹) := by
  have time := Ioo_subset_Icc_self (tips_scheduled j ht)
  unfold lane Program.reading pair
  simp only [Complex.real_smul]
  refine DifferentiableOn.const_mul (DifferentiableOn.const_mul ?_ _) _
  exact hol_samplePair isOpen_ball test.silk.continuous
    (fun _ ha => (h.disk D ha).cont i j ht)
    (fun _ ha => (((h.disk D ha).see _ (atTip_lt j)).cut (tips_interval j ht)).field i)
    (h.hol D i time)

lemma perturb (test : ProbeForm v φ) (i j) {t} (ht : t ∈ tips j) :
    ‖D.lane e w φ i t - D.lane e (mark w 0) φ i t‖ ≤ v.E ^ (-40 : ℝ) := by
  have p := Holo.dist_le (by pay) (h.hol_lane D test i j ht)
    (fun _ ha => (h.disk D ha).bound test i j ht)
    (mem_ball_zero_iff.mpr (by pay : ‖(1 : ℂ)‖ < _))
  rw [mark_one, dist_zero_right, dist_eq_norm] at p
  exact p.trans (by pay)

end Tune

open Meter

def Calibrated (D : Console v ι) (s : ℂ) (w : Wire ι) : Prop :=
  ∀ i, ‖initial v (D.y i) (v.p.pack (D.y i) (w.f i)) horizontal - s‖ ≤ v.c.N ^ (-0.9 : ℝ)

lemma Tune.read [ImpulseTheory] [Chamber.ViscousTheory]
    (h : Tune v e w) (test : ProbeForm v φ) {s} (cal : D.Calibrated s w)
    (i) {f : ℝ → ℂ} (close : ∀ j, ∀ t ∈ tips j, ‖f t - D.lane e w φ i t‖ ≤ v.E ^ (-40 : ℝ)) :
    Reading v.c v.E e s f := by
  have near (j) : ∀ t ∈ tips j, ‖f t - D.lane e (mark w 0) φ i t‖ ≤ v.E ^ (-30 : ℝ) :=
    fun t ht => (norm_sub_le_norm_sub_add_norm_sub ..).trans
      ((add_le_add (close j t ht) (h.perturb D test i j ht)).trans (by pay))
  have q {ζ} (p : Pure v.c e ζ) :=
    (h.disk D (mem_ball_self (by pay))).quiet p (fun _ => zero_mul _) i
  refine ⟨fun j t ht => (norm_le_norm_sub_add ..).trans
    ((add_le_add (close j t ht) ((h.play D).bound test i j ht)).trans (by pay)),
    ?_, fun p _ a _ b _ c => (q p).signal test near a b c⟩
  intro _ p t ht
  have a := (q p).first test near ht
  rw [D.first] at a
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add a (cal i)).trans (by pay))

/-! ## Listening on all lanes -/

open scoped BigOperators

lemma reading_average {c E} {s : ℂ} {f : ι → ℝ → ℂ} {r : ℝ → ℂ}
    [Nonempty ι]
    (h : ∀ i, Reading c E e s (f i))
    (mean : ∀ j, ∀ t ∈ tips j, r t = 𝔼 i, f i t) :
    Reading c E e s r := by
  have bound (g : ι → ℂ) (B) (hg : ∀ i, ‖g i‖ ≤ B) : ‖𝔼 i, g i‖ ≤ B :=
    (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le Finset.univ_nonempty fun _ _ => hg _)
  exact
    { bound := fun j t ht => by
        rw [mean j t ht]
        exact bound _ _ (fun i => (h i).bound j t ht)
      first := fun pure t ht => by
        rw [mean _ t ht, ← Finset.expect_const (ι := ι) Finset.univ_nonempty s,
          ← Finset.expect_sub_distrib]
        exact bound _ _ (fun i => (h i).first pure t ht)
      signal := fun pure t ht u hu v hv => by
        rw [mean _ v hv, mean _ u hu, mean _ t ht, ← Finset.expect_sub_distrib,
          Finset.mul_expect, Finset.mul_expect, ← Finset.expect_sub_distrib]
        exact bound _ _ (fun i => (h i).signal pure t ht u hu v hv) }

def gain (D : Console v ι) :=
  D.P.K / count v / v.fee / v.h ^ 4

lemma gain_range (D : Console v ι) :
    D.gain ∈ Icc (v.c.V ^ (0.9999 : ℝ)) (v.c.V ^ (1.0001 : ℝ)) := by
  unfold gain
  exact ⟨by pay, by pay⟩

lemma Run.audio (h : D.Run e w) (full : ∀ i, w.c i = v.fee) (test : ProbeForm v φ)
    (j) {t} (ht : t ∈ tips j) :
    readout v.c.L D.gain φ (D.cable.record e w) t = 𝔼 i, D.lane e w φ i t := by
  have total : D.cable.record e w t = (v.fee : ℂ) • ∑ i, D.path e w i t := by
    refine ((h.see _ (atTip_lt j)).live.total _ (tips_interval j ht)).trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • D.path e w i t) (full i)
  have card : (Fintype.card ι : ℂ) = count v := by exact_mod_cast D.card
  calc
    _ = (D.P.K : ℂ) / count v / v.fee * pair v (D.cable.record e w t) φ := by
      rw [readout, gain, pair, Complex.real_smul]
      push_cast
      ring
    _ = _ := by
      have ne : (v.fee : ℂ) ≠ 0 := by exact_mod_cast (by pay : v.fee ≠ 0)
      unfold lane Program.reading
      rw [total, pair_smul_left, ← mul_assoc, div_mul_cancel₀ _ ne,
        pair_sum_left (fun i => h.cont i j ht) test.silk.continuous,
        Finset.expect_eq_sum_div_card, Finset.card_univ, card, ← Finset.mul_sum, div_mul_eq_mul_div]

/-- Use averaging, even adding a common perturbation in each lane. -/
theorem listen [ImpulseTheory] [Chamber.ViscousTheory]
    (h : Tune v e w) (test : ProbeForm v φ) {s} (cal : D.Calibrated s w)
    {r : ℝ → ℂ} (near : ∀ j, ∀ t ∈ tips j,
      ‖r t - readout v.c.L D.gain φ (D.cable.record e w) t‖ ≤ v.E ^ (-40 : ℝ)) :
    Reading v.c v.E e s r := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by
    exact_mod_cast (show (0 : ℝ) < (Fintype.card ι : ℝ) by rw [D.card]; pay))
  let err t := r t - readout v.c.L D.gain φ (D.cable.record e w) t
  refine reading_average (f := fun i t => err t + D.lane e w φ i t)
    (fun i => h.read test cal i (fun j t ht => by rw [add_sub_cancel_right]; exact near j t ht)) ?_
  intro j t ht
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← (h.play D).audio h.full test j ht]
  exact (sub_add_cancel ..).symm

end Console
end VorticityPreparation.LocalizedVorticity.Glass

end

end OAI.MathematicalPhysics.NavierStokes
