module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Booth.Answer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Take
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Chorus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Structure


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.GaugeSpace
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ShearAmplifier.Apt.Booth

open Analysis.AsymptoticField Set
open FinalInsertion NonlinearStack Cadence Sharp Cell MovingDomain
open BufferedCylinder (Day Hall)
open scoped FastCol Estimates
open scoped Matrix Matrix.Norms.Elementwise

open DifferentialLayer
open Modes (harmonic quarterWave turnQuarter)
open Real (exp)

/-! ## Maps on the harmonic: decoding -/

variable [Scale]

/-- Extract a mode of positive absolute frequency, in twice-real convention. -/
def sample (x y : 𝓡) := (2 : 𝓡)⁻¹ • (x • (1 : 𝓒) - y • cI)

lemma sampled {m : 𝓡} (h : m ≠ 0) {f : 𝓡 → 𝓡} {a}
    (e : ∀ ξ, f ξ = harmonic m ξ a) (ξ) :
    f ξ = harmonic m ξ (sample (f 0) (f (quarterWave m))) := by
  have y : f 0 = 2 * cre a := by simp [e, Modes.harmonic_apply]
  have z : f (quarterWave m) = 2 * -cim a := by
    simp [e, Modes.harmonic_apply, turnQuarter h, cre_mul]
  rw [sample, y, z, mul_smul, mul_smul, ← smul_sub, inv_smul_smul₀ (by norm_num),
    neg_smul, sub_neg_eq_add,
    show _ + _ = a by simpa [Algebra.smul_def] using cre_add_cim a, e]

variable [p : Params] [Room] [Stage] [Gates]

def step (ξ : 𝓡) : FinalInsertion.Ang := Pi.single probeAxis ξ

lemma at_step (z : Position) (ξ y) :
    atXY z ξ y = (z.1, (atXY z 0 y).2 + step ξ) := by
  refine Prod.ext rfl ?_
  simpa [step, probeAxis, ← Pi.single_smul'] using
    congrArg Prod.snd (filmSeat.place_x z xy_ne 0 y ξ)

def raw (n : ℕ) (x : Room.world.Sym) (z : Position) (t y : 𝓡) :=
  sample (fld x (t, atXY z 0 y)) (fld x (t, atXY z (quarterWave n) y))

variable [Recipe]

/-- Masked coefficient, read on whole probe lines. -/
def decode (n : ℕ) (x : Room.world.Sym) := dom.indicator (raw n x)

lemma norm_decode (n) (x : Room.world.Sym) (z t y) :
    ‖decode n x z t y‖ ≤ ‖x‖ := by
  by_cases h : z ∈ dom
  · rw [decode, indicator_of_mem h, raw, sample]
    have v ξ : ‖fld x (t, atXY z ξ y)‖ ≤ ‖x‖ := x.norm_apply_le _
    trop [v 0, v (quarterWave n)]
  · simp [decode, h]

lemma decode_add (n) (x y) : decode n (x + y) = decode n x + decode n y := by
  funext z t v
  by_cases h : z ∈ dom
  · simp [decode, h, raw, sample, fld, add_smul, add_sub_add_comm, smul_add]
  · simp [decode, h]

lemma decode_smul (n) (a : 𝓡) (x) : decode n (a • x) = a • decode n x := by
  funext z t v
  by_cases h : z ∈ dom
  · simp [decode, h, raw, sample, fld, mul_smul, ← smul_sub]
    exact smul_comm ..
  · simp [decode, h]

/-- Lag source on a line from the through-space. -/
def feed (n : ℕ) (x : LoudState) (z : Position) : SeedResponse.Lag :=
  fun t y => (fun i => decode n (x.1 i) z t y, decode n x.2 z t y)

lemma norm_feed (n x z t y) : ‖feed n x z t y‖ ≤ ‖x‖ :=
  max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (norm_decode ..).trans ((norm_le_pi_norm _ i).trans (le_max_left ..)))
    ((norm_decode ..).trans (le_max_right ..))

lemma feed_add (n x y) : feed n (x + y) = feed n x + feed n y := by
  funext z t v
  simp [feed, decode_add]
  rfl

lemma feed_smul (n) (a : 𝓡) (x) : feed n (a • x) = a • feed n x := by
  funext z t v
  simp [feed, decode_smul]
  rfl

-- Group lemmas by stage of crew setup.

/-! ## Maps on the harmonic: emission -/

/-- Emit coefficient by harmonic in X, read at Y (twice-real convention). -/
def lamp (n : ℕ) (f : Position → Cloth 𝓒) :=
  filmSeat.light Room.world n f

/-- State and tuning launch, in coefficients. -/
structure Cue where
  state : Position → SeedResponse.Lag
  seed : Position → Row

abbrev Cue.launch (s : Cue) (z : Position) (_ : 𝓡) := s.seed z

/-- Emit solution, including scalar vertical launch. -/
def emit (n : ℕ) (s : Cue) : Button :=
  (Pi.single 2 (lamp n s.launch), filmSeat.lightLag Room.world n s.state)

omit [Recipe] in
lemma seed_at (n s) : (emit n s).1 2 = lamp n s.launch := by simp [emit]

/-! ## The phase -/

/-- A visit to the line (live or not). -/
abbrev KVisit := SeedResponse.Visit filmSeat Room.world

omit p [Stage] [Gates] [Recipe] in
lemma angle {z : Position} {t} (hq : (t, z) ∈ Room.world.S) (a) :
    (t, z.1, z.2 + a) ∈ Room.world.S := ⟨hq.1, hq.2.1, trivial⟩

variable [InsertionBounds] [Opened]

omit [Recipe] in
lemma doors : filmSeat.Open Room.world where
  world := Opened.ok
  ne := xy_ne

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
  [Encore] [Material.Farm] [LaunchLabels.Address]
variable [Location] [HarmonicTransfer.FarApart]

omit [Recipe] [InsertionBounds] [Opened] in
lemma probe : 1 ≤ ‖Room.world.da filmSeat.X‖ := by
  simp only [Location.da, ite_eq_left (show 17 ≤ filmSeat.X from (by decide : (17 : Fin 19) ≤ 18))]
  trop [lin% p.B_pos 765]

omit [Recipe] [InsertionBounds] [Opened] in
lemma broadcast (n : ℕ) : filmSeat.Broadcast Room.world n :=
  ⟨le_trans (by trop []) probe, natCast_mem _ _⟩

variable [Marker] [Capsular] [Tuned]

/-- Phase price on the pantry plan (static disc test). -/
lemma phase_bill (n : ℕ) :
    plan.Bill (fun q => cchar 1 n (q.2.2 18)) 1 := by
  have h : Room.world.Nice (fun q => cchar 1 n (q.2.2 18)) :=
    Room.world.nice_cchar filmSeat.X (broadcast n).int (broadcast n).pitch
  refine bill_static (g := fun z => cchar 1 n (z.2 18))
    (NearlyInternalOn.cchar 1 (NearlyInternalOn.const (n : 𝓡))
      (NearlyInternalOn.id.snd.apply filmSeat.X))
    ?_ (fun _ _ => (norm_cchar ..).le)
  intro z hz v hv
  obtain ⟨_, j⟩ := h.jet
  have step : ‖Room.world.cap (0, v.2)‖ ≤ 1 :=
    max_le (by simp [World.cap]) (le_trans (le_max_right ‖Room.dxStatic * v.1‖ _) hv)
  exact (DiscMap.of_cjet Opened.ok.region h.reg j
    (show (Room.world.start, z) ∈ Room.world.S from ⟨Opened.ok.start, hz⟩)
    (Recut.motion step)).disc

/-!
## Decoding is legal

Read an incoming absolute harmonic by two phase samples. Lane-wise
the coefficient gives a strip, with price inherited from the K pantry.
Its support uses the gates: off the final aperture the source
is constant in X, hence zero.
-/

variable [Keeper]
variable {n : ℕ}

section
variable {z : Position} {t : 𝓡} {x : Room.world.Sym}
variable (hn : 0 < n) (hp : Pure n x) (hg : keep x)
include hn hp hg

omit [Recipe] [InsertionBounds] [Opened] [FarApart] [Marker] [Capsular] [Tuned] [Keeper] in
/-- Positive mode is supported on live lines: use its sign change. -/
lemma hush (ht : t ∈ stage) (hz : z ∈ floor) (h : z ∉ filmSeat.live) : fld x (t, z) = 0 := by
  obtain ⟨a, e⟩ := hp t (world_in ht) z.1 hz.1 z.2
  have v : fld x (t, z) = 2 * cre a := by simpa [fld, Modes.harmonic_apply] using e 0
  let q := quarterWave n
  have mem : z ∈ Gates.main 16 (step (q + q)) := by
    by_contra bad
    refine h ⟨hz, _, fun k hk => ?_, by simp [step, probeAxis], bad⟩
    exact Pi.single_eq_of_ne (by rintro rfl; exact hk rfl) _
  have turn : cchar 1 n q = cI := turnQuarter (by positivity)
  have u : fld x (t, z) = -(2 * cre a) := calc
    _ = fld x (t, z.1, z.2 + step (q + q)) :=
      (hg.1.2 (t, z) ⟨world_in ht, hz⟩ 16 _ mem).symm
    _ = _ := (e _).trans (by simp [Modes.harmonic_apply, cchar_add, turn])
  exact eq_zero_of_neg_eq <| (congrArg Neg.neg v).trans u.symm

omit [Recipe] [Opened] [FarApart] [Marker] [Capsular] [Keeper] in
lemma hush_at (ht : t ∈ stage) (hz : z ∈ floor) (h : z ∉ filmSeat.live) (ξ y) :
    fld x (t, atXY z ξ y) = 0 :=
  hush hn hp hg ht ⟨hz.1, trivial⟩ fun l => h ⟨hz, live_of_place hz l.2⟩

omit [Opened] [FarApart] [Capsular] in
lemma track_back (ht : t ∈ stage) (hz : z ∈ floor) (ξ y) :
    fld x (t, atXY z ξ y) = harmonic n ξ (decode n x z t y) := by
  by_cases h : z ∈ dom
  · rw [decode, indicator_of_mem h]
    obtain ⟨a, e⟩ := hp t (world_in ht) z.1 hz.1 (atXY z 0 y).2
    exact sampled (f := fun ξ => fld x (t, atXY z ξ y)) (a := a)
      (by positivity) (fun ξ => (at_step z ξ y).symm ▸ e ξ) ξ
  · rw [hush_at hn hp hg ht hz (fun l => h (live_full l)), decode, indicator_of_notMem h]
    exact (map_zero _).symm

end

omit [Opened] [FarApart] [Capsular] in
/-- On any visit, even off the live lines, feed gives exactly the coefficients. -/
lemma src_notes (hn : 0 < n) {x r} (hp : DifferentialLayer.SPred (Pure n) x) (h : Heard x r)
    (z : KVisit) : z.Notes n x (feed n x z.q z.t z.y) :=
  let ht := hours.subset z.time
  have hz : z.q ∈ floor := ⟨z.loc, trivial⟩
  ⟨fun i ξ => track_back hn (hp.1 i) (h.through.1 i) ht hz ξ z.y,
   fun ξ => track_back hn hp.2 h.through.2 ht hz ξ z.y⟩

variable [GridOK] [WindingPlacement.Interlude] [Screen] [Lights] [Loom.MarkerTiming] [PantryAPI]

/-- Purge dead lines without harming the sampled coefficient in the world
and without disturbing its family rates. -/
lemma decode_mode {x : Room.world.Sym} (hn : 0 < n) (hp : Pure n x) (hg : keep x)
    {i j r} (cost : ((stock false).test i j).B x r) :
    LiveMode (decode n x) (exp r) := by
  refine patch ok.valid ?_ ?_ ?_
  · have v := ok.read (stock_bill cost) (all_loops x)
    exact ((View.Rate.const _ _).smul (((v 0).smul (.const _ _)).sub
      ((v _).smul (.const _ _)))).mono (by trop [])
  · intro z u hf s t ht
    funext y
    have e ξ : fld x (t, atXY u ξ y) = fld x (t, atXY z ξ y) := by
      have h : (t, atXY z ξ y) ∈ Room.world.S := ⟨world_in ht, hf.mem.1, trivial⟩
      apply s.read hf.mem ξ y (fun z => fld x (t, z))
      · intro k
        simpa [SymbolAlgebra.ea, Banner.e] using all_loops x k _ (house_eq.symm.subset h)
      exact fun _ => hg.1.2 _ h
    rw [raw, raw, e, e]
  · intro z hf h t ht
    funext y
    simp [raw, hush_at hn hp hg ht hf.mem h, sample]

lemma feed_mode (hn : 0 < n) {x r} (hp : DifferentialLayer.SPred (Pure n) x) (h : Heard x r) :
    LiveMode (feed n x) (exp r) :=
  Strip.prod
    (Strip.pi fun i => decode_mode hn (hp.1 i) (h.through.1 i) (h.fee.1 i))
    (decode_mode hn hp.2 h.through.2 h.fee.2)

/-!
## Legal emission

Price, purity and gates of a harmonic, under strip hypotheses on its coefficient.
-/

variable {C D : ℝ}

namespace Strip

open SymbolAlgebra

variable {f g : Position → Cloth 𝓒}

section
variable {A : Set Position} (h : Strip plan true A f C) {t : 𝓡} {z : Position}
include h

lemma on (n) (hq : (t, z) ∈ Room.world.S) :
    lamp n f (Room.world.here (t, z)) =
      harmonic n (X z) (filmSeat.field f (t, z)) :=
  h.inks.light Opened.ok (broadcast n) hq

lemma note (n : ℕ) (z : KVisit) : z.Note n (lamp n f) (f z.q z.t z.y) :=
  h.inks.note z (broadcast n)

lemma pitch (n : ℕ) : filmSeat.Pitch n (lamp n f) := fun z => ⟨_, h.note n z⟩

lemma osc_lamp (hn : 0 < n) : Osc (lamp n f) :=
  (h.pitch n).tone doors (broadcast n).int (by positivity)

lemma pure_lamp (n) : Pure n (lamp n f) := by
  intro t ht x hx θ
  obtain ⟨u, e⟩ := (h.pitch n).plays doors ht (q := (x, θ)) hx
  exact ⟨u, congrFun e⟩

/-- Emission read on diagonal. -/
lemma lit (n) (hq : (t, z) ∈ Room.world.S) :
    lamp n f (Room.world.here (t, z)) = harmonic n (X z) (f z t (Y z)) :=
  (h.on _ hq).trans (by rw [h.diag (hours.subset hq.1)])

lemma quiet (n) (hq : (t, z) ∈ Room.world.S) (hz : z ∉ A) :
    lamp n f (Room.world.here (t, z)) = 0 := by
  rw [h.lit _ hq, h.mute hz (hours.subset hq.1)]
  exact map_zero _

lemma panel (n) (hq : (t, z) ∈ Room.world.S) {i a} (hi : i ≠ 16) (hg : z ∈ Gates.main i a) :
    lamp n f (Room.world.here (t, z.1, z.2 + a)) = lamp n f (Room.world.here (t, z)) := by
  rw [h.lit _ hq, h.lit _ (angle hq a), h.shift (.panel rfl hi hg) (hours.subset hq.1)]
  simp [X, Y, no_last hq.2 hg hi]

/-- Price of emission, via the strip issue argument with phase. -/
lemma flashes (n) : plan.Bill (fld (lamp n f)) C :=
  have r := ((ok.pull (phase_bill n)).mul h.rate).clm cre
    (N := C) (fun _ e => by trop [e, h.rate.nonneg])
  (ok.issue ((View.Rate.const _ (2 : 𝓡)).mul r)
    (fun _ hq hp => h.quiet _ (house_eq.subset hq) (fun hz => hp (h.fit hz)))
    (fun hf _ ht => h.lit _ ⟨world_in ht, hf.mem⟩)).mono (by trop [h.rate.nonneg])

lemma cost_lamp (n i j) {r} (c : C ≤ exp r) : ((stock false).test i j).B (lamp n f) r :=
  paid ((h.flashes n).mono c) (h.pure_lamp n).safe

lemma norm_lamp (n) (b : ∀ z t, t ∈ stage → ∀ y, ‖f z t y‖ ≤ D) :
    ‖lamp n f‖ ≤ D := by
  refine Opened.ok.norm_le.mpr fun ⟨t, z⟩ hq => ?_
  rw [h.lit _ hq]
  exact (Modes.norm_harmonic_le ..).trans (b _ _ (hours.subset hq.1) _)

end

variable (h : LiveMode f C)
include h

/-- If only on the live lines, use the final gate property as well. -/
lemma keep_lamp (n) : keep (lamp n f) := by
  refine ⟨⟨fun k hk => (not_le.mpr (Fin.castSucc_lt_last _) hk).elim, ?_⟩, ?_⟩
  · rintro ⟨t, z⟩ hq i a hg
    by_cases hi : i ≠ 16
    · exact h.panel n hq hi hg
    obtain rfl : i = 16 := not_not.mp hi
    by_cases e : a = 0
    · simp [e]
    have ok := Tuned.ok false
    have s : (z.1, z.2 + a) ∈ Gates.main 16 a :=
      ok.cylinder hq.2.1 hg (fun k hk => by simp [ok.shift hq.2.1 hg _ hk.ne])
    rw [h.quiet _ (angle hq a) (fun hl => e (Keeper.probe _ hl.1 hl.2 _ s)),
      h.quiet _ hq (fun hl => e (Keeper.probe _ hl.1 hl.2 _ hg))]
  · intro q hq ho
    exact h.quiet _ hq fun l =>
      zero_ne_one ((Keeper.halos.compact _ hq.2 ho).symm.trans (Keeper.halo_full _ l.1 l.2))

lemma lin_lamp (n) (g' : LiveMode g D)
    {k L} (k' : LiveMode k L) {a b : 𝓡}
    (e : ∀ z t, t ∈ stage → ∀ y, k z t y = a • f z t y + b • g z t y) :
    lamp n k = a • lamp n f + b • lamp n g := by
  refine Opened.ok.ext fun ⟨t, z⟩ hq => ?_
  rw [A.add_apply, A.smul_apply, A.smul_apply, h.lit _ hq, g'.lit _ hq, k'.lit _ hq,
    e _ _ (hours.subset hq.1), map_add, map_smul, map_smul]
  rfl

end Strip

/-! ## Emitting a cue -/

/-- State and seed qualify as strips with live support. -/
structure ReadyCue (s : Cue) (C : ℝ) : Prop where
  state : LiveMode s.state C
  seed : LiveMode s.launch C

namespace ReadyCue

variable {s : Cue} (h : ReadyCue s C)
include h

omit [Opened] [Material.Farm] [LaunchLabels.Address] [Location] [FarApart] [Marker] [Capsular] [Tuned]
  [Keeper] [GridOK] [WindingPlacement.Interlude] [Screen] [Lights] [Loom.MarkerTiming] [PantryAPI] in
lemma all_emit {P} (hp : P (0 : Room.world.Sym))
    (w : ∀ {g}, LiveMode g C → P (lamp n g)) :
    KPred P (emit n s) := by
  refine ⟨fun i => ?_, fun i => w (h.state.fst.component i), w h.state.snd⟩
  by_cases e : i = 2
  · rw [e, seed_at]; exact w h.seed
  simpa [emit, e] using hp

lemma emit_norm (n) (hD : 0 ≤ D)
    (b : ∀ z, Within stage (s.state z) D ∧ ∀ y, ‖s.seed z y‖ ≤ D) :
    ‖emit n s‖ ≤ D := by
  refine max_le ?_ (max_le ((pi_norm_le_iff_of_nonneg hD).mpr ?_) ?_)
  · simpa [emit, Pi.norm_single] using h.seed.norm_lamp n fun z _ _ => (b z).2
  · exact fun i => (h.state.fst.component i).norm_lamp n fun z t ht y =>
      (norm_le_pi_norm _ i).trans ((le_max_left ..).trans ((b z).1 t ht y))
  · exact h.state.snd.norm_lamp n fun z t ht y =>
      (le_max_right ..).trans ((b z).1 t ht y)

lemma emit_lin (n) {u w : Cue} {L} (d : ReadyCue u D) (k : ReadyCue w L) {a b : 𝓡}
    (e : ∀ z t, t ∈ stage → ∀ y,
      w.state z t y = a • s.state z t y + b • u.state z t y)
    (m : ∀ z y, w.seed z y = a • s.seed z y + b • u.seed z y) :
    emit n w = a • emit n s + b • emit n u := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have r := h.seed.lin_lamp n d.seed k.seed (fun z _ _ => m z)
    funext i
    by_cases g : i = 2
    · simpa [g, emit] using r
    · simp [g, emit]
  · exact funext fun i =>
      (h.state.fst.component i).lin_lamp n (d.state.fst.component i) (k.state.fst.component i)
        (fun z t ht y => congrArg (·.1 i) (e z t ht y))
  · exact h.state.snd.lin_lamp n d.state.snd k.state.snd
      (fun z t ht y => congrArg Prod.snd (e z t ht y))

lemma emit_pure (n) : KPred (Pure n) (emit n s) :=
  h.all_emit (pure_zero n) (fun m => m.pure_lamp n)

/-- So an emitted cue solving the Lag equation has full tap status
(given launch shape and sufficient price budget). This works for
both forced and kernel solutions. -/
lemma sound [Shelf] (hn : 0 < n) {x r} (c : C ≤ exp r)
    (base : n ≠ 1 → ∀ z, s.seed z = 0)
    (solved : lag (emit n s).2 = x + ((emit n s).1, 0)) :
    Sound x (emit n s) r where
  osc := h.all_emit (map_zero _) (fun m => m.osc_lamp hn)
  through := h.all_emit (Stack.Structure.compact_inv
    ((Tuned.setup false)).toStructure 17).zero (fun m => m.keep_lamp n)
  fee :=
    have pay := h.all_emit (n := n) (P := fun f => ∀ i j, ((stock false).test i j).B f r)
      (fun _ _ => Gauge.zero _) (fun m i j => m.cost_lamp n i j c)
    ⟨fun i => pay.1 i _ _, fun i => pay.2.1 i _ _, pay.2.2 _ _⟩
  solved := solved
  launch := by rw [seed_at]; rfl
  static := by
    rw [seed_at]
    refine Opened.ok.ext fun ⟨_, _⟩ hq => ?_
    rw [Opened.ok.initial _ hq, h.seed.lit _ hq, h.seed.lit _ ⟨Opened.ok.start, hq.2⟩]
  primary := by
    by_cases e : n = 1
    · rw [e]; exact (h.emit_pure 1).1 2
    have norm := h.seed.norm_lamp n (D := 0)
      (fun z _ _ y => norm_le_zero_iff.mpr (congrFun (base e z) y))
    rw [seed_at, norm_le_zero_iff.mp norm]
    exact pure_zero 1

end ReadyCue

/-!
## Tuned cue
-/

open SeedResponse (Lag)
variable {w : Cue} {f : Position → Lag}

/-- Lag solution at one mode and price. -/
structure TunedCue (n : ℕ) (f : Position → Lag) (w : Cue) (C : ℝ) : Prop where
  mode : ReadyCue w C
  plays {z} : Full z →
    (scene z).Sounding stage n (f z) (w.state z) (w.seed z)

namespace TunedCue
variable (h : TunedCue n f w C)
include h

lemma clip : filmSeat.Clip n (emit n w).2 w.state :=
  h.mode.state.inks.clip (broadcast n)
    (fun _ m _ ht => congrFun (h.mode.state.mute m.2 (hours.subset ht)))

omit [Opened] [Location] [Capsular] [Tuned] [GridOK] [PantryAPI] in
lemma primary (ne : n ≠ 1) (z) : w.seed z = 0 := by
  by_cases hz : Full z
  · exact (h.plays hz).primary ne
  · exact h.mode.seed.off hz entire.start

omit [Opened] [FarApart] [Capsular] [Tuned] [GridOK] [WindingPlacement.Interlude]
  [Screen] [Lights] [Loom.MarkerTiming] [PantryAPI] in
/-- On a live visit we have the Lag equation with the tuned correction. -/
lemma beat (z : KVisit) (l : z.Live) :
    let s := f z.q z.t z.y
    (scene z.q).film.Beat Room.world.start z.t z.y (w.state z.q)
      (s.1 + Pi.single 2 (w.seed z.q z.y)) s.2 (((n : 𝓡) : 𝓒) * SeedResponse.Stage.j) := by
  have read := h.plays (live_full l)
  have t := hours.subset z.time
  have e : Room.world.start = (scene z.q).start := Location.start
  have j : ((n : 𝓡) : 𝓒) * SeedResponse.Stage.j = (Cell.harmonic n).j := by
    simp [Pitch.j, Cell.harmonic, SeedResponse.Stage.j]; ring
  dsimp only
  rw [j, e]
  exact read.beat _ t _

lemma norm_cue {M} (nn : 0 ≤ M) (a : ∀ z, Within stage (f z) M) :
    ‖emit n w‖ ≤ ShearAmplifier.cap 811.9 * M := by
  have le : 0 ≤ ShearAmplifier.cap 811.9 * M := by trop [nn]
  refine h.mode.emit_norm n le fun z => ?_
  by_cases hz : Full z
  · exact (h.plays hz).price (a z)
  · constructor
    · intro _ ht _
      rw [h.mode.state.off hz ht]
      exact norm_zero.trans_le le
    · rw [show w.seed z = _ from h.mode.seed.off hz entire.start]
      exact fun _ => norm_zero.trans_le le

end TunedCue

/-!
## On screen
-/

variable [StationLaw] [Zoned] [Cheque] [Haul.Shipper]
variable [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet] [Issued] [LongitudeLaw]
variable [EdgeProfile] [Shaped] [Profiled] [Shelf] [Commissioned]
variable [BatteryTheory] [VelocityTheory]
attribute [local instance] record

open LocalProgram Broadcast

section
open Shelf

omit [Opened] [GridOK] [PantryAPI] in
lemma clasp_read (z : KVisit) (l : z.Live) (x) :
    Clasp (scene z.q) (z.place x) z.t z.y :=
  (negative l).clasp x z.y z.t z.time

omit [GridOK] [PantryAPI] in
/-- Screen for playback: geometry on the line including both angles. -/
lemma screen : filmSeat.Screen (score false) Broadcast.film
    (DifferentialLayer.gram (lead 17)) (DifferentialLayer.beta (lead 17)) where
  toOpen := doors
  ok := Tuned.ok false
  slots _ := Master.slot_eq_last.trans or_comm
  probe := probe
  wx z l x := (clasp_read z l x).wx false
  wy z l x := (clasp_read z l x).wy false
  gram z l x := by
    have h : z.readM x (lead 17).1 = (Broadcast.film z.q).F z.t z.y :=
      (clasp_read z l x).frame
    rw [SeedResponse.Stage.G, ← h, DifferentialLayer.gram,
      SeedResponse.Visit.readM, Matrix.map_mul]; rfl
  skew z l x := (clasp_read z l x).post

end

/-- Through-line Lag equation from the mode solution. Uses screen tape
calculus. Only needs active geometry on live lines, checking RHS dark
elsewhere. -/
lemma TunedCue.sounding (h : TunedCue n f w C) (hn : 0 < n) {r} (c : C ≤ exp r) {x : LoudState}
    (src : ∀ z : KVisit, z.Notes n x (f z.q z.t z.y))
    (mode : LiveMode f D) :
    Sound x (emit n w) r := by
  refine h.mode.sound hn c h.primary ?_
  have rhs (z : KVisit) : z.Notes n (x + ((emit n w).1, 0))
      ((f z.q z.t z.y).1 + Pi.single 2 (w.seed z.q z.y), (f z.q z.t z.y).2) :=
    ⟨(src z).1.add (SeedResponse.Visit.Chord.single (h.mode.seed.note n z) 2),
      by simpa using (src z).2⟩

  refine h.clip.equation_general screen ?_ (fun z l => ⟨_, _, h.beat z l, rhs z⟩)
  refine SeedResponse.Seat.dark_of_notes (m := n) fun z e => ?_
  have notes := rhs z
  have ht := hours.subset z.time
  rw [mode.mute e ht, show w.seed z.q = _ from h.mode.seed.mute e ht] at notes
  simpa using! notes

/-!
## Striking the key
-/

variable [MarkerLaw] [FamilyTheory]

lemma plays_here : PlaysHere plan := ⟨ok.valid, pays, Full.plays⟩

/-- For taps use lane solutions without the tuning readout. -/
def response (n : ℕ) (f : Position → Lag) : Cue where
  state z t y := (answer n f z t y).1
  seed z y := (answer n f z onset y).2.1

/-- Response qualifies already strip-wise (before emission in X). -/
lemma tuned (hn : 0 < n) (m : LiveMode f D) :
    TunedCue n f (response n f) (rate * D) where
  mode :=
    let r := plays_here.strip_answer hn m
    ⟨r.fst, r.snd.fst⟩
  plays hz := by
    simp only [response, answer_full hz]
    exact hz.plays.beat hn (m.wrap hz) (m.bdd hz)

/-- Resonant strike in a single positive mode. -/
def strike (n : ℕ) (f) := emit n (response n f)

lemma strike_lin {g : Position → Lag} (hn : 0 < n)
    (hf : LiveMode f C) (hg : LiveMode g D) (a b : 𝓡) :
    strike n (a • f + b • g) = a • strike n f + b • strike n g := by
  have e := plays_here.add_answer hn hf hg a b
  simp only [IsScalarTower.algebraMap_smul] at e
  have k := (hf.smul a).add (hg.smul b)
  exact (tuned hn hf).mode.emit_lin n (tuned hn hg).mode (tuned hn k).mode
    (fun z t ht y => congrArg Prod.fst (congrFun (e z ht) y))
    (fun z y => congrArg (·.2.1) (congrFun (e z entire.start) y))

/-- Uniform mode-by-mode tap, ready for real Fourier synthesis. -/
lemma beats : Beats := by
  constructor
  intro n hn
  refine ⟨fun x => strike n (feed n x), ?_, ?_⟩
  · constructor
    · intro x r hp h
      have m := feed_mode hn hp h
      exact (tuned hn m).sounding hn (by trop []) (src_notes hn hp h) m
    · intro x y r px hx py hy
      rw [feed_add]
      simpa using strike_lin hn (feed_mode hn px hx) (feed_mode hn py hy) 1 1
    · intro a x r hp h
      have m := feed_mode hn hp h
      rw [feed_smul]
      simpa using strike_lin hn m m a 0
  · intro x r hp h
    have k := tuned hn (feed_mode hn hp h)
    exact ⟨k.mode.emit_pure n,
      (k.norm_cue (norm_nonneg x) (fun z t _ => norm_feed n x z t)).trans (by trop [])⟩

/-!
## Actuator rotor
-/

/-- Playback carrier on band lines (not just live). -/
def rotor (z : Position) (_ : 𝓡) (y : 𝓡) := (gain / 2) • (ray true z).m y

section

omit [BatteryTheory] [VelocityTheory]

lemma rotor_spin : Strip plan true band rotor (‖gain / 2‖ * rate) :=
  (seat_ray true).smul _

lemma rotor_carrier {t z} (h : (t, z) ∈ Room.world.S) :
    carrier z = lamp 1 rotor (Room.world.here (t, z)) := by
  rw [rotor_spin.on 1 h, Nat.cast_one]
  rfl

lemma spin_nice : Nice carrier :=
  have ht := world_in (clock_dom ▸ epoch.stop)
  let k := Tuned.heading false
  (k.slice ht (Tuned.wide false) (rotor_spin.flashes 1).loan.filed).congr k.ok
    fun _ hz => rotor_carrier ⟨ht, hz⟩

lemma spin_diag {z} (hz : z ∈ floor) :
    carrier z = Modes.harmonic 1 (X z) ((gain / 2) • (veil z • (scene z).duo.plus.m (Y z))) :=
  have h : (Room.world.start, z) ∈ Room.world.S := ⟨Opened.ok.start, hz⟩
  (rotor_carrier h).trans ((rotor_spin.lit 1 h).trans (by rw [Nat.cast_one]; rfl))

lemma spin_off {z} (hz : z ∈ floor) (h : veil z = 0) : carrier z = 0 := by
  rw [spin_diag hz, h, zero_smul, smul_zero, map_zero]

end

/-- Admissibility from pantry-plan emission and separate amplitude limit. -/
lemma spinning : Spinning where
  nice := spin_nice
  limit z hz := by
    by_cases h : veil z = 0
    · rw [spin_off hz h]; trop []
    rw [spin_diag hz]
    apply le_trans (Modes.norm_harmonic_le ..)
    trop [veil_le (z := z), (full_band (veil_mem h)).plays.pair.pm (Y z)]
  compact z hz ho := spin_off hz ((indicator_of_mem hz _).trans (Keeper.halos.compact z hz ho))
  mono z hz :=
    let ⟨a, e⟩ := rotor_spin.pure_lamp 1 _ Opened.ok.start _ hz.1 z.2
    ⟨a, fun ξ => (rotor_carrier (angle ⟨Opened.ok.start, hz⟩ _)).trans (e ξ)⟩
  gate z hz _ a hi hg := by
    rw [rotor_carrier ⟨Opened.ok.start, hz⟩, rotor_carrier (angle ⟨Opened.ok.start, hz⟩ a)]
    exact rotor_spin.panel 1 ⟨Opened.ok.start, hz⟩ hi hg

/-!
## Stem profile

Take the two-ray seed of the calibration, still at pre-seeding scale.
Give it rates, again through strips.
-/

variable [Antenna] [Loud]

abbrev stemTape := tape 0

omit [BatteryTheory] [VelocityTheory] in
/-- Strip recipe for a component from the two rays. -/
lemma blend {f g : Position → Cloth 𝓒}
    (u : Strip plan true band f rate) (v : Strip plan true band g rate) :
    LiveMode (fun z t y => stemTape.left z * f z t y + stemTape.right z * g z t y)
      (ShearAmplifier.cap 812.57) := by
  let a := played Loud.plus
  let b := played Loud.minus
  refine ⟨live_band, ?_, ?_, ?_⟩
  · exact ((a.rate.ofReal.mul u.rate).add ((amp.rate.mul
      (b.rate.mul (.const _ _)).ofReal).mul v.rate)).mono (by trop [])
  · intro z w hz s t ht
    funext y
    have plus : stemTape.plus w = stemTape.plus z := congrFun (a.still hz s ht) y
    have minus : stemTape.minus w = stemTape.minus z := congrFun (b.still hz s ht) y
    have m : (stemTape.duo w).amp = (stemTape.duo z).amp := congrFun (amp.still hz s ht) y
    simp only [SeedResponse.Tape.left, SeedResponse.Tape.right,
      plus, minus, m, u.still hz s ht, v.still hz s ht]
  · intro z h t ht
    funext y
    have plus : stemTape.plus z = 0 := congrFun (a.mute h ht) y
    have minus : stemTape.minus z = 0 := congrFun (b.mute h ht) y
    simp [SeedResponse.Tape.left, SeedResponse.Tape.right, plus, minus]

def stemCue : Cue := ⟨stemTape.writeZ, fun z => stemTape.writeM z 0⟩

omit [Opened] [Location] [FarApart] [Capsular] [Tuned] [Keeper] [GridOK]
  [WindingPlacement.Interlude] [Screen] [Lights] [Loom.MarkerTiming] [PantryAPI] [StationLaw]
  [Zoned] [Cheque] [Haul.Shipper] [Master.Law] [VorticityPreparation.LaunchDepth.Cabinet]
  [Issued] [LongitudeLaw] [EdgeProfile] [Shaped] [Profiled] [Shelf] [Commissioned]
  [BatteryTheory] [VelocityTheory] [MarkerLaw] [FamilyTheory] [Loud] in
lemma stem_emit :
    emit 1 stemCue = (stemTape.launch Room.world, stemTape.nominal Room.world) := by
  rw [emit, lamp, Nat.cast_one]
  rfl

omit [BatteryTheory] [VelocityTheory] in
lemma stem_ready : ReadyCue stemCue (ShearAmplifier.cap 812.57) where
  seed := blend (seat_ray true) (seat_ray false)
  state :=
    Strip.prod (Strip.pi fun i =>
      blend ((lag_ray true).fst.component i) ((lag_ray false).fst.component i))
      (blend (lag_ray true).snd (lag_ray false).snd)

lemma stem_show : stemTape.Shows Room.world Broadcast.film where
  ink := ink (Play.zero zero_le_one)
  plus_wave _ h := (negative h.2).waves.plus
  minus_wave _ h := (negative h.2).waves.minus
  off _ h :=
    ⟨congrFun ((played Loud.plus).mute h.2 entire.start) 0,
     congrFun ((played Loud.minus).mute h.2 entire.start) 0⟩

abbrev tune : Stem := ⟨emit 1 stemCue⟩

attribute [local instance] tune

/-- First kernel solution, using tape equation. -/
lemma grown : Grown where
  sounds := stem_ready.sound Nat.one_pos le_rfl (fun h => (h rfl).elim)
    (by rw [zero_add, stem_emit]; exact stem_show.equation screen)
  primary := stem_ready.emit_pure 1

lemma recorded : RecordedFilm where
  reels := ⟨scene, Recut.reel⟩
  nominal _ := congrArg Prod.snd stem_emit

end PressureFeedback.ShearAmplifier.Apt.Booth

/-! ## Assembly -/

namespace PressureFeedback.ShearAmplifier.Apt
open FinalInsertion NonlinearStack Sharp Cadence MovingDomain Cell

theorem crew [BatteryTheory] [FamilyTheory] [VelocityTheory] [PantryAPI] :
    WStep (Opened Location Cheque Tuned Capsular StationLaw Keeper HarmonicTransfer.FarApart
      GridOK Lights Haul.Shipper Loom.MarkerTiming MarkerLaw
      Master.Law Issued LongitudeLaw Shaped Profiled Commissioned
      Zoned Loud)
      (Broadcast Spinning Stem Grown Beats Casting : RecordedFilm) := by
  filter_upwards with p
  intros
  exact ⟨Booth.record, Booth.spinning, Booth.tune, Booth.grown, Booth.beats,
    Booth.casting, Booth.recorded⟩

end PressureFeedback.ShearAmplifier.Apt

end

end OAI.MathematicalPhysics.NavierStokes
