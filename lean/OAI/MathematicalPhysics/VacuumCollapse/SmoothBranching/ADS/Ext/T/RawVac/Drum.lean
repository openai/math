module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Strings

/-!
# Mean equation

We feed an effective stress packet to the soft solver. The packet that
would give exact coupling (`target`) is defined by differencing density
before and after adding the hard metric. We compute the principal part,
fixed by the tune. This calculation needs to see the tilt of momentum due to
angular winding; we do WKB on both the fiber and meridian derivatives.

The remainder of the packet is a slot (`Drum`). The stress calculation
ensures that updating the slot to produce `target` gives a gain.

Companion to ADS, “From transverse states to a vacuum metric.”
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Band Scale Tempo

open ZoomCalc hiding box
open scoped Matrix ComplexConjugate Jazz
open Filter R Ricci
open Horn hiding drift

variable [Request] [Design] [Block] [Radii.Spec] [Arts]

/-! ## Summing fundamentals -/

def theme (f : Fin 2 → R) := ∑ i, (f i + conj (f i))

section
variable {x : R} {f : Fin 2 → R} {p : ℝ}

@[tune_rule] lemma price_theme (h : Price p f) : Price p (theme f) := by
  unfold theme; tune_price [h]; price []

@[tune_rule] lemma real_theme : Echo false false (theme f) := by
  apply Echo.real_iff.mpr; simp [theme,add_comm]

variable [FourierTheory]

lemma note_theme_pos (h : ∀ i, Chord (solo i 1) (f i)) (k : Key) :
    note k.mode (theme f) = ∑ i, note k.mode (f i) := by
  rw [theme,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, (h i).cj.other (Key.apart (.line i 1) k).symm, add_zero]

lemma note_theme_line (h : ∀ i, Chord (solo i 1) (f i)) (i) :
    note (solo i 1) (theme f) = f i := by
  change note (Key.line i 1).mode _ = _
  rw [note_theme_pos h,Finset.sum_eq_single i]
  · exact (h i).self
  · intro l _ n
    apply (h l).other; intro e
    have : Key.line i 1 = .line l 1 := Key.inj e
    exact n (by cases this; rfl)
  · simp

lemma note_theme_else (h : ∀ i, Chord (solo i 1) (f i)) {k : Key}
    (n : ∀ i, k ≠ .line i 1) :
    note k.mode (theme f) = 0 := by
  rw [note_theme_pos h]
  exact Finset.sum_eq_zero fun i _ => (h i).other (fun e => n i (Key.inj e))

lemma note_theme_zero (h : ∀ i, Chord (solo i 1) (f i)) : note 0 (theme f) = 0 := by
  rw [theme,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_add,note_cj,neg_zero,(h i).other (solo_ne _ _).symm,map_zero,add_zero]

lemma theme_vs (h : ∀ i, Chord (solo i 1) (f i)) (g : Echo false false x) :
    note 0 (theme f * x) = theme (fun i => conj (f i) * note (solo i 1) x) := by
  rw [theme,Finset.sum_mul,map_sum,theme]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul,map_add,(h i).mul_note,(h i).cj.mul_note,
      map_mul,cj_note,g.real,zero_sub,zero_sub,neg_neg,starRingEnd_self_apply,add_comm]

lemma theme_pair (h : ∀ i, Chord (solo i 1) (f i)) {g}
    (t : ∀ i, Chord (solo i 1) (g i)) :
    note 0 (theme f * theme g) = theme (fun i => conj (f i) * g i) := by
  simp only [theme_vs h real_theme, note_theme_line t]

variable [IntegrationTheory]

lemma price_of_positive (g : Echo false false x)
    (b : Price p (note 0 x)) (t : ∀ k : Key, Price p (note k.mode x)) :
    Price p x := by
  apply price_of_note
  intro k
  refine Key.cases k b t (fun l => ?_)
  simpa only [cj_note,g.real] using price_conj (t l)

lemma compare_theme (g : Echo false false x) (h : ∀ i, Chord (solo i 1) (f i))
    (b : Price p (note 0 x))
    (t : ∀ i, Price p (note (solo i 1) x - f i))
    (u : ∀ k : Key, (∀ i, k ≠ .line i 1) → Price p (note k.mode x)) :
    Price p (x - theme f) := by
  refine price_of_positive (g.sub real_theme) ?_ (fun k => ?_)
  · simpa only [map_sub,note_theme_zero h,sub_zero]
  · rw [map_sub]
    by_cases n : ∃ i, k = .line i 1
    · obtain ⟨i,rfl⟩ := n
      rw [Key.mode,note_theme_line h]; exact t i
    · push Not at n
      rw [note_theme_else h n,sub_zero]; exact u k n

end

section
variable [Ridge] [Ridge.Valid] [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
variable {j : Center} {S : Session j}

lemma Session.Good.cost_tail (g : S.Good) (k : Key)
    (n : ∀ i, k ≠ .line i 1) :
    Price (loudVal+1.7*hVal) (S.part k) := by
  cases k with
  | line i m => exact g.high i (fun e => n i (by rw [e]))
  | blend k => exact (g.blend_price k).mono (by tune_time)

-- Useful also for the Ward test: compare a linear measurement on
-- the hard metric to a given fundamental model.

lemma Session.Good.cost_theme (g : S.Good) (L : Mat → R)
    (real : Echo false false (L S.hard))
    (soft : ∀ {p X}, Price p X → Price p (L X))
    (pick : ∀ k, note k (L S.hard) = L (band k S.hard))
    {p} (cap : p ≤ loudVal + 1.7*hVal) {f}
    (chord : ∀ i, Chord (solo i 1) (f i))
    (line : ∀ i, Price p (L (S.part (.line i 1)) - f i)) :
    Price p (L S.hard - theme f) := by
  apply compare_theme real chord
  · rw [pick,g.zero]; exact soft .zero
  · intro i; rw [pick,g.line]; exact line i
  · intro k n; rw [pick,g.positive]; exact soft ((g.cost_tail k n).mono cap)

end

/-! ## Leading packet, and drum slot -/

/-- Soft density normalization in period units. -/
def strength : K := 4*K.pi * (hZ^2 * τZ^3)^2

abbrev strengthVal := 2*loudVal + 2*τVal

abbrev drumVal : ℝ := hVal + 0.9*τVal - 2*τVal

omit [Arts] [Radii.Spec] in
@[tune_rule] lemma exact_strength : ExactPrice strengthVal strength := by
  unfold strength; tune_exact []; tune_time

omit [Arts] [Radii.Spec] in
@[tune_rule] lemma price_strength : Price strengthVal strength := exact_strength.price

/-- Admissible shape of a packet. -/
structure Drum (X : Mat) : Prop where
  real : Paired false X
  fixed (a b) : Chord 0 (X a b)
  thin (a b) : Thin (X a b)
  symm : X.IsSymm

namespace Ricci.Paired
variable {v : Bool} {X Y : Mat}

lemma add (x : Paired v X) (y : Paired v Y) : Paired v (X+Y) :=
  fun a b => (x a b).add (y a b)
lemma sub (x : Paired v X) (y : Paired v Y) : Paired v (X-Y) :=
  fun a b => (x a b).sub (y a b)
lemma scale (x : Paired v X) (c : K) : Paired v (c • X) :=
  fun a b => (x a b).smulK c
lemma choir (v) : Choir (Paired v) where
  zero _ _ := .zero
  line x y c := (x.scale c).add y
  closed h g a b :=
    (Echo.choir _ _).closed (fun p => (h p).mono (fun _ e => e a b)) fun n => g n a b

end Ricci.Paired

namespace Drum
variable {X Y : Mat}

lemma add (x : Drum X) (y : Drum Y) : Drum (X+Y) :=
  ⟨x.real.add y.real, fun a b => (x.fixed a b).add (y.fixed a b),
    fun a b => (x.thin a b).add (y.thin a b), x.symm.add y.symm⟩

lemma sub (x : Drum X) (y : Drum Y) : Drum (X-Y) :=
  ⟨x.real.sub y.real, fun a b => (x.fixed a b).sub (y.fixed a b),
    fun a b => (x.thin a b).sub (y.thin a b), x.symm.sub y.symm⟩

lemma scale (x : Drum X) (c : K) : Drum (c • X) :=
  ⟨x.real.scale c, fun a b => (x.fixed a b).smulK c,
    fun a b => (x.thin a b).smulK c,x.symm.smul c⟩

lemma choir [FourierTheory] : Choir Drum where
  zero := ⟨(Paired.choir _).zero, fun _ _ => .zero, fun _ _ => .zero,Matrix.isSymm_zero⟩
  line x y c := (x.scale c).add y
  closed {s x} h g :=
    have l a b : Convs (fun n => s n a b) (x a b) :=
      fun p => (h p).mono (fun _ e => e a b)
    ⟨(Paired.choir _).closed h (fun n => (g n).real),
      fun a b => (Chord.choir _).closed (l a b) fun n => (g n).fixed a b,
      fun a b => Thin.choir.closed (l a b) fun n => (g n).thin a b,
      Matrix.ext fun a b => (l b a).uniq
        (by rw [show (fun n => s n b a) = (fun n => s n a b) from
          funext fun n => (g n).symm.apply a b]; exact l a b)⟩

end Drum

variable [Ridge]

namespace Tune

def foghorn (M : Tune) (j : Center) : Mat :=
  Matrix.of fun a b => ∑ i, M.shape i.rev * ray j i a * ray j i b

def packet (M : Tune) (j : Center) (X : Mat) :=
  M.foghorn j + mon drumVal • X

variable {M : Tune} {X : Mat}

@[tune_rule] lemma Good.price_foghorn [Ridge.Valid] (h : M.Good) (j) :
    Price (-(2*τVal)) (M.foghorn j) := by
  unfold foghorn; tune_price [h]; tune_time

lemma Good.price_packet [Ridge.Valid] (h : M.Good) (x : Price 0 X) (j) :
    Price (-(2*τVal)) (M.packet j X) := by
  unfold packet; tune_price [h,x]; tune_time

lemma Good.foghorn (h : M.Good) (j) : Drum (M.foghorn j) where
  real a b := by rw [Tune.foghorn,Matrix.of_apply]; tune_play []
  fixed a b := by rw [Tune.foghorn,Matrix.of_apply]; tune_play [h]
  thin a b := by
    rw [Tune.foghorn,Matrix.of_apply]
    exact Thin.sum fun _ _ => ((h.thin_shape _).mul_right _).mul_right _
  symm := Matrix.ext fun _ _ => by
    simp only [Matrix.transpose_apply,Tune.foghorn,Matrix.of_apply]
    apply Finset.sum_congr rfl; intros; exact mul_right_comm ..

lemma Good.packet (h : M.Good) (x : Drum X) (j) : Drum (M.packet j X) :=
  (h.foghorn j).add (x.scale _)

lemma Rev.foghorn (h : M.Rev) (j) : Paired true (M.foghorn j) := by
  intro a b; rw [Tune.foghorn,Matrix.of_apply]; tune_play [h]

lemma Rev.packet (h : M.Rev) (x : Paired true X) (j) :
    Paired true (M.packet j X) := (h.foghorn j).add (x.scale _)

@[tune_rule] lemma Moving.foghorn [ArcTheory] {M} (h : Moving M) (j) :
    Arc (fun t => (M t).foghorn j) := by unfold Tune.foghorn; tune_play [h]

@[tune_rule] lemma Moving.packet [ArcTheory] {M X} (h : Moving M) (x : Arc X) (j) :
    Arc (fun t => (M t).packet j (X t)) := by unfold Tune.packet; tune_play [h,x]

end Tune

variable [Ridge.Valid] [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]
variable {j : Center} {S : Session j}

namespace Session

def send (S : Session j) :=
  band 0 (signal (main j S.δ) S.field - signal (main j S.δ) S.metric)

/-- Mean packet that would exactly account for the hard oscillations here. -/
def target (S : Session j) :=
  strength⁻¹ • dual S.send

/-- Mean correction update. -/
def thump (S : Session j) :=
  mon (-drumVal) • (S.target - S.tune.foghorn j)

omit [Ridge.Valid] in
lemma thump_exact (S : Session j) :
    S.tune.packet j S.thump = S.target := by
  rw [Tune.packet,thump,smul_smul,← mon_add,add_neg_cancel,mon_zero,one_smul,add_sub_cancel]

omit [Ridge.Valid] in
lemma sent (S : Session j) : S.send = strength • dual S.target := by
  rw [target,LinearMap.map_smul_of_tower,dual_dual,smul_inv_smul₀ exact_strength.ne_zero]

namespace Good
variable (g : S.Good)
include g

lemma paired_send {v} (p : Paired v S.field) (q : Paired v S.metric) :
    Paired v (dual S.send) :=
  have f := g.slow.toGood.paired_up p (g.slow.toGood.paired_wave p (g.on.sound j))
  have m := g.proper.paired_up q (g.proper.paired_wave q (g.on.sound j))
  eta_slow.toGood.paired_up (echo_eta v)
    (show Paired v S.send from fun a b => (f.sub m a b).average)

lemma target : Drum S.target := by
  have s := g.on.sound j
  have e : ∀ a b, Same (S.field a b) (S.metric a b) := by
    intro a b; rw [metric,Matrix.add_apply,Same]
    simpa using (g.soft_hard a b).neg
  have h := Same.signal g.slow.toGood g.proper e s
  have m : Drum (dual S.send) :=
    { real := g.paired_send g.real g.real_metric
      fixed := eta_slow.chord_up (chord_band _ _)
      thin := thin_codec _ _ _ (fun a b => Thin.note (h a b) 0)
      symm := eta_slow.toGood.up_symm (Matrix.ext fun a b => congrArg (note 0)
        (((g.slow.toGood.up_symm (g.slow.toGood.wave_symm _)).sub
          (g.proper.up_symm (g.proper.wave_symm _))).apply a b)) }
  exact m.scale _

lemma thump : Drum S.thump := (g.target.sub (g.tune.foghorn j)).scale _

lemma thump_rev (r : S.Rev) : Paired true S.thump :=
  (((g.paired_send r.field (g.reverse_metric r)).scale _).sub (r.tune.foghorn j)).scale _

end Good

@[tune_rule] lemma Moves.thump {S : K → Session j} (g : Moves S) :
    Arc (fun t => (S t).thump) := by
  have f := fun t ht => (g.good t ht).slow.toGood
  have m := fun t ht => (g.good t ht).proper
  have s := moving_main g.detune j
  have a : Arc (fun t => (S t).send) :=
    arc_band (Audio.sub (arc_up g.field f (arc_wave s g.field f))
      (arc_up g.metric m (arc_wave s g.metric m))) _
  have b : Arc (fun t => dual (S t).send) :=
    arc_up (.const _) (fun _ _ => eta_slow.toGood) a
  unfold Session.thump target; tune_play [b,g]

end Session

/-! ## WKB -/

namespace Session

/-- Connection of a single positive fundamental at principal order. -/
def lead (S : Session j) (i : Fin 2) :=
  Plane.chordLink i (slur j i) (S.aim i 1) (snap j i)

def stack (S : Session j) : Link :=
  fun a b c => theme (fun i => S.lead i a b c)

abbrev hush : ℝ := loudVal+hVal+τVal

namespace Good
variable (g : S.Good)
include g

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory]

@[tune_rule] lemma price_lead (i) : Price loudVal (S.lead i) :=
  Plane.price_link i (slur_size j i) (g.price_aim _ _) (price_snap j i)

@[tune_rule] lemma price_stack : Price loudVal S.stack := by
  unfold stack; tune_price [g]; tune_time

omit [Ridge.Valid] in
lemma chord_lead (i) :
    ∀ a b c, Chord (solo i 1) (S.lead i a b c) := by
  have hp := Plane.chord_phase i (chord_slur j i)
  have hl : ∀ a b, Chord (solo i 1) (Plane.lift i (slur j i) (S.aim i 1) a b) := by
    simp only [Plane.lift]
    tune_play [g]
  simp only [lead,Plane.link_formula,EE.christ,Matrix.smul_apply,smul_eq_mul,ee_half]
  tune_play [hp,hl]

end

section WKB
variable (i : Fin 2)

local notation "k₁" => (Key.line i 1)
local notation "F" => S.fret k₁
local notation "P" => Plane.lift i (slur j i) (S.aim i 1)
local notation "T" => emb (S.aim i 1)
local notation "z₁" => z j S.δ i (solo i 1)
local notation "D" => Horn.peak j S.δ i

private lemma drift_piece (a b) :
    Price (loudVal+τVal) (D (mer b) (pane F b a) -
      z₁ * (tiltField j i b * (T b a))) := by
  have h := Horn.drift (i := i) (g.chord_fret k₁ (mer b) (mer a))
    (g.price_fret k₁ (mer b) (mer a)) j S.δ b
  rw [← pane_apply F, mul_assoc] at h
  refine Price.sub_trans h ?_
  tune_price +contrast [g,g.pane_control i 1,(g.on.snap_diff j i).sub_symm]
  tune_time

private lemma drift_shift (a) :
    Price (loudVal+τVal)
      (F (ux i) (mer a) + ∑ b, tiltField j i b * T b a) := by
  have c :
    z₁ * F (ux i) (mer a) + (∑ b, D (mer b) (pane F b a)) - D (mer a) (Solo.tr F) =
      S.cord k₁ (mer a) := congrFun (g.cross k₁) (mer a)
  have h : Price (loudVal+τVal)
      (z₁ * (F (ux i) (mer a) + ∑ b, tiltField j i b * T b a)) := by
    rw [mul_add,Finset.mul_sum,show z₁ * F (ux i) (mer a) + _ = S.cord k₁ (mer a) + D (mer a) (Solo.tr F)
          - ∑ b, (D (mer b) (pane F b a) - z₁ * (tiltField j i b * T b a)) from ?_]
    · tune_price [g,g.trace i 1,g.cord_size k₁,g.drift_piece i a]; tune_time
    · rw [← c,Finset.sum_sub_distrib]; abel
  have t := g.on.high j (solo_pos i 1).ne'
  have e := t.inv_price.mul h
  rw [← mul_assoc,mul_comm _ z₁,t.mul,one_mul,zero_add] at e
  exact e

private lemma wkb_metric : Price hush (S.part k₁ - P) := by
  have ga : Gauge i (S.part k₁) := S.part_gauge k₁
  have gb := Plane.gauge i (slur j i) (S.aim i 1)
  have gauge : Gauge i (S.part k₁ - P) :=
    ⟨ga.symm.sub gb.symm,fun a => by rw [Matrix.sub_apply,ga.row,gb.row,sub_zero]⟩
  refine price_blocks gauge ?_ (fun a => ?_) ?_
  · rw [map_sub,S.part_screen,Plane.pane_lift]
    exact (g.pane_control i 1).mono (by tune_time)
  · simp only [Matrix.sub_apply,part,return_um,Plane.lift_um,slur,
      sub_neg_eq_add,mul_assoc,← Finset.mul_sum,← mul_add]
    tune_price [g.drift_shift i a]; tune_time
  · simp only [Matrix.sub_apply,part,return_uu,Plane.lift_uu,Plane.lift_um]
    tune_price [g]; tune_time

private lemma wkb_wave :
    Price hush (gamma (main j S.δ) eta (S.part k₁) - S.lead i) ∧
    Price hush (drift (main j S.δ) (gamma (main j S.δ) eta (S.part k₁))) :=
  Plane.wkb (g.on.sound j) (slur_size j i) (price_snap j i)
    (g.price_part _) (g.chord_part _) (g.wkb_metric i)
    (fun h c a => (g.on.drift (i := i) c h j a).mono (by tune_time))

end WKB

local notation "D" => main j S.δ
local notation "Γ" => gamma D S.field⁻¹ S.field
local notation "Λ" => lip D S.field⁻¹ S.hard Γ

private lemma flat {p X} (h : Price p X) : Price p (gamma D eta X) :=
  (price_gamma (g.on.sound j) price_eta h).mono (by rw [zero_add])

private lemma echo_flat : ∀ a b c, Echo false false (gamma D eta S.hard a b c) :=
  echo_gamma (g.on.sound j) (echo_eta false) S.real_hard

private lemma pick_flat (k a b c) :
    note k (gamma D eta S.hard a b c) = gamma D eta (band k S.hard) a b c :=
  commute_band (L := fun X => gamma D eta X a b c)
    (fun _ _ => by rw [gamma_add]; rfl)
    0 (fun h => by rw [add_zero]; exact g.flat h a b c)
    (fun h => chord_gamma (g.on.sound j) chord_eta h a b c) k S.hard

private lemma wkb_stack : Price hush (gamma D eta S.hard - S.stack) :=
  fun a b c => g.cost_theme (fun X => gamma D eta X a b c)
    (g.echo_flat a b c) (fun h => g.flat h a b c) (fun k => g.pick_flat k a b c)
    (by tune_time) (fun i => g.chord_lead i a b c) (fun i => (g.wkb_wave i).1 a b c)

private lemma drift_note (k A a b) :
    note k (drift D A a b) =
      drift D (fun i l m => note k (A i l m)) a b := by
  simp only [drift,Matrix.of_apply,two_mul,map_add,map_sum,map_sub,(g.on.sound j).note]

private lemma wkb_drift : Price hush (drift D (gamma D eta S.hard)) := by
  intro a b
  suffices Price hush (drift D (gamma D eta S.hard) a b - theme (fun _ => 0)) by
    simpa [theme]
  refine g.cost_theme (fun X => drift D (gamma D eta X) a b)
    ?_ (fun h => price_drift (g.on.sound j) (g.flat h) a b) (fun k => ?_)
    (by tune_time) (fun _ => .zero) (fun i => ?_)
  · rw [drift,Matrix.of_apply]; tune_play [g,g.echo_flat]
  · simp only [g.drift_note,g.pick_flat]
  · rw [sub_zero]; exact (g.wkb_wave i).2 a b

omit [Ridge.Valid] in
lemma field_gamma : Price loudVal Γ := by
  have h (a b c) : Price (hVal+εVal+hVal+τVal) (D a (S.field b c)) := by
    rw [← sub_zero (D _ _),← Solo.der_eta a b c,← map_sub]
    exact main_calm ((g.slow.fixed b c).sub (chord_eta _ _)) (g.near b c) j S.δ a
  unfold gamma EE.christ
  simp only [EE.CoordD.dm_apply,ee_half]
  tune_price [h,g.slow.inv]; tune_time

private lemma field_ric : Price hush (wave D S.field) := by
  have c := chord_gamma (g.on.sound j) g.slow.fixed_inv g.slow.fixed
  have h := fun a b c' d => main_calm (c a b c') (g.field_gamma a b c') j S.δ d
  unfold wave ric drift
  tune_price [g.field_gamma,h]; tune_time

omit [Ridge] [Ridge.Valid] [ElemTheory] [IntegrationTheory] [FourierTheory] in
lemma inv_near : Price (hVal+εVal) (S.field⁻¹ - eta) := by
  simpa only [eta_inv] using g.slow.inv_sub eta_slow.toPoise g.near

private lemma lip_size : Price loudVal Λ := by
  tune_price [g,g.slow.inv,g.field_gamma]; tune_time

private lemma flat_diff : Price hush (Λ - gamma D eta S.hard) := by
  rw [lip,add_sub_right_comm]
  apply Price.add
  · tune_price (cap := hush) +contrast [g,g.inv_near]; tune_time
  · tune_price [g,g.slow.inv,g.field_gamma]; tune_time

local notation "lin" => key D S.field⁻¹ S.field S.hard
local notation "quad" => nix D S.field⁻¹ S.field S.hard S.hard

private lemma key_quiet : Price hush lin := by
  have h : Price hush (drift D Λ) := by
    simpa using (diff_drift (g.on.sound j) g.flat_diff).add g.wkb_drift
  simp only [key,twist]
  tune_price [g.field_gamma,g.lip_size,h]; tune_time

lemma price_quad : Price (loudVal + loudVal) quad :=
  price_nix (g.on.sound j) g.slow.inv g.slow.price g.price_hard g.price_hard

lemma taylor :
    Price (3*loudVal) (wave D S.metric - wave D S.field - lin - quad) := by
  rw [metric]
  exact Ricci.taylor (g.on.sound j) g.slow.toGood g.proper g.price_hard

private lemma hard_ric : Price hush (wave D S.metric) := by
  have t := (g.taylor.mono (show hush ≤ 3*loudVal by tune_time)).add
    (g.price_quad.mono (by tune_time))
  simpa using (t.add g.key_quiet).add g.field_ric

abbrev aftertone := loudVal + (loudVal + hVal + τVal)

private lemma key_mean : band 0 lin = 0 := by
  rw [band_key (g.on.sound j) g.slow,g.zero]
  have h := key_add D S.field⁻¹ S.field 0 0
  rw [add_zero] at h
  exact (add_eq_left.mp h.symm)

private lemma mean_drift {B : Link} (b : Price (loudVal+loudVal) B) :
    Price aftertone (band 0 (drift D B)) := by
  have h := fun a c d e => main_calm (chord_note 0 _) (price_note (b a c d) 0) j S.δ e
  intro a c; rw [band_apply,g.drift_note,drift,Matrix.of_apply]
  tune_price [h]; tune_time

private lemma mean_quad :
    Price aftertone (band 0 (quad - double S.stack S.stack)) := by
  have d := diff_double g.price_stack g.lip_size
    (g.flat_diff.sub_trans g.wkb_stack) (g.flat_diff.sub_trans g.wkb_stack)
  have e : Price (loudVal+loudVal) (Ricci.tilt S.field⁻¹ S.hard Λ) := by
    tune_price [g,g.lip_size,g.slow.inv]; tune_time
  simp only [nix,twist,add_sub_assoc,map_add]
  tune_price [g.mean_drift e,g.field_gamma,e,d]; tune_time

section
omit [ArcTheory] [ElemTheory] [IntegrationTheory]

omit [Ridge.Valid] in
private lemma stack_stress (a b) :
    band 0 (double S.stack S.stack) a b =
      theme (fun i =>
        double (fun e c d => conj (S.lead i e c d)) (S.lead i) a b) := by
  have e := fun l m n k p q =>
    theme_pair (fun i => g.chord_lead i l m n) (fun i => g.chord_lead i k p q)
  simp only [band_apply,double,stack,Matrix.of_apply,two_mul,map_add,map_sum,map_sub,e]
  have add (f g : Fin 2 → R) : theme (fun i => f i + g i) = theme f + theme g := by
    simp only [theme,map_add,Finset.sum_add_distrib]; abel
  have sub (f g : Fin 2 → R) : theme (fun i => f i - g i) = theme f - theme g := by
    simp only [theme,map_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]; abel
  have sum (f : Fin 2 → Ix → R) : theme (fun i => ∑ l, f i l) =
      ∑ l, theme (fun i => f i l) := by
    simp only [theme,map_sum,← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  simp only [add,sum,sub]

omit [FourierTheory] in
private lemma lead_stress (i a b) :
    double (fun e c d => conj (S.lead i e c d)) (S.lead i) a b =
      -half * r strength * (S.tune.shape i.rev * ray j i a * ray j i b) := by
  have cr (z : K) : conj (r z) = r z := (Echo.real_const z).real
  have h : conj (Horn.snap j i) * Horn.snap j i = r ((carrier j i)^2) := by
    have t : conj Screen.ii = -Screen.ii := Screen.turn_cj 0
    have u : Screen.ii ^ 2 = -1 := Screen.turn_sq 0
    rw [Horn.snap,map_mul,t,cr,map_pow]
    linear_combination - (r (carrier j i)) ^ 2 * u
  have f : ∑ s, conj (S.aim i 1 s) * S.aim i 1 s =
      r (S.gain i ^ 2) * S.tune.voice.crowd i := by
    rw [← g.tune.crowd_score,Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t : S.aim i 1 s = r (S.gain i) * S.tune.score i 1 s := rfl
    rw [t,map_mul,cr,mul_mul_mul_comm,pow_two,map_mul]
    rfl
  have t : carrier j i ^ 2 * S.gain i ^ 2 = strength * S.tune.scale i.rev := by
    rw [carrier,g.gain_sq,strength]
    have e := (Round.kAct_exact j i).ne_zero
    field_simp
  rw [lead,Plane.stress _ _ (fun p => (echo_ray false j i p).real), h, f, Tune.shape,Fin.rev_rev]
  simp only [ray,show S.tune.scale i.rev • S.tune.voice.crowd i =
    r (S.tune.scale i.rev) * S.tune.voice.crowd i from rfl]
  have u := congrArg r t
  rw [map_mul,map_mul] at u
  linear_combination
    - half * Plane.phase i (slur j i) a * Plane.phase i (slur j i) b * S.tune.voice.crowd i * u

private lemma stress :
    band 0 (double S.stack S.stack) = -(strength • S.tune.foghorn j) := by
  ext1 a b
  rw [g.stack_stress,theme,Tune.foghorn,Matrix.neg_apply,Matrix.smul_apply,Matrix.of_apply,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Echo false false
      (-half * r strength * (S.tune.shape i.rev * ray j i a * ray j i b)) := by
    tune_play []
  rw [g.lead_stress,e.real,← two_mul,← mul_assoc,← mul_assoc 2,mul_neg,two_half,
    neg_mul,one_mul,neg_mul]
  rfl

end

local notation "N" => (strength • S.tune.foghorn j)

private lemma mean_wave :
    Price aftertone (band 0 (wave D S.field - wave D S.metric) - N) := by
  have t := (price_band g.taylor 0).mono (show aftertone ≤ 3*loudVal by tune_time)
  rw [map_sub,map_sub,g.key_mean,sub_zero] at t
  have e := t.sub_trans (by
    have h := g.mean_quad
    rw [map_sub,g.stress] at h
    exact h)
  rw [← neg_sub (wave D S.metric), map_neg,← neg_neg N,← neg_sub']
  exact e.neg

private lemma send_cost :
    Price aftertone (S.send - dual N) := by
  refine Price.sub_trans (b := up S.field (band 0 (wave D S.field - wave D S.metric))) ?_ ?_
  · rw [send,← g.slow.band_up,← map_sub,signal,signal,map_sub (up _),sub_sub_sub_cancel_left]
    exact price_band (g.slow.toGood.diff_up g.proper
      (show Price loudVal (S.field - S.metric) by simpa [metric] using g.price_hard.neg)
      g.hard_ric) _
  · have t := g.slow.toGood.price_up g.mean_wave
    rw [map_sub] at t
    refine t.sub_trans ?_
    have p : Price (strengthVal - 2*τVal) N := by tune_price [g]; tune_time
    exact (g.slow.toGood.diff_up eta_slow.toGood g.near p).mono (by tune_time)

theorem thump_cost : Price 1 S.thump := by
  have h : Price aftertone (dual S.send - N) := by
    rw [← dual_dual N, ← map_sub]
    exact eta_slow.toGood.price_up g.send_cost
  have t := (Price.mon (-drumVal)).smul (exact_strength.inv.price.smul h)
  rw [smul_sub _ (dual _),inv_smul_smul₀ exact_strength.ne_zero] at t
  exact t.mono (by tune_time)

end Good
end Session

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac
