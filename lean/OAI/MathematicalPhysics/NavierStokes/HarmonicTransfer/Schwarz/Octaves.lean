module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pages
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Horn.ConstructionAndEquations
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Inflating with symmetries and widths

We now carry synchronization, vanishing and low-frequency properties
through the series for the collar. All are needed for either splitting
or returning feedback. This gives all the estimates needed of inflation
on both self data and through data.

We aggregate several kinds of bounds:

* `Score`: optionally ask for low rates; prescribe a mute region
  (use for the handoff overlap, also for the axial cutoff).
* `Phrase`: corresponding property of cylinder packet traces.
  Run through Taylor recurrence by differentiation; only needs
  qualitative bounds at this stage.
* `Sings`: corresponding *quantitative* property on the top fields.
  Indeed the input low rates let us use global size bounds even
  to price jets; get through change of frame and series.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Schwarz

open Analysis.AsymptoticField ThroughLayer FiberEquations Gauge
open scoped FastPack

namespace Horn

variable [Scale]

section

open ExteriorPotential Set Filter
open scoped Topology

variable {s : Segment}

/-! ## A trace condition -/

/-- Ask for vanishing on an open set of the cylinder and optionally also
low rates. -/
structure Score where
  mute : Set (𝓡 × 𝓡)
  open_mute : IsOpen mute
  slow : Prop

variable {m : Score}

/-- At the coefficient level, without reality. -/
structure Thread (m : Score) (f : ∀ s : Segment, TrigonometricField s.slab) : Prop where
  sync : TrigonometricField.Sync Early (f .pre) (f .full)
  mute (s : Segment) : TrigonometricField.ZeroOn m.mute (f s)
  t (s : Segment) : m.slow → (f s).Rate (1, 0) (fun x => s.tFreq x.1)
  z (s : Segment) : m.slow → (f s).Rate (0, 1) (fun x => s.zFreq x.1 x.2)

structure Phrase (m : Score) (f : Trace) : Prop where
  real (s : Segment) : star (f s) = f s
  line (i) : Thread m (fun s => f s i)

namespace Thread

variable {f g : ∀ s : Segment, TrigonometricField s.slab}

theorem add (hf : Thread m f) (hg : Thread m g) :
    Thread m (fun s => f s + g s) where
  sync := hf.sync.add hg.sync
  mute s := (hf.mute s).add (hg.mute s)
  t s h := (hf.t s h).add (hg.t s h)
  z s h := (hf.z s h).add (hg.z s h)

theorem smul (hf : Thread m f) (a : 𝓒) :
    Thread m (fun s => a • f s) where
  sync := hf.sync.smul _
  mute s x h e := by rw [TrigonometricField.smul_apply, hf.mute s x h e, smul_zero]
  t s h := (hf.t s h).smul a
  z s h := (hf.z s h).smul a

theorem pd (hf : Thread m f) (v) : Thread m (fun s => TrigonometricField.pd v (f s)) where
  sync := hf.sync.pd isOpen_early _
  mute s := (hf.mute s).pd m.open_mute _
  t s h := (hf.t s h).pd s.rate_t_slab v
  z s h := (hf.z s h).pd s.rate_z_slab v

end Thread
namespace Phrase

variable {f g : Trace}

theorem add (hf : Phrase m f) (hg : Phrase m g) :
    Phrase m (fun s => f s + g s) where
  real s := by rw [star_add, hf.real, hg.real]
  line i := (hf.line i).add (hg.line i)

theorem smul (hf : Phrase m f) {a : 𝓒} (ha : star a = a) :
    Phrase m (fun s => a • f s) where
  real s := by rw [star_smul, ha, hf.real]
  line i := (hf.line i).smul a

theorem neg (hf : Phrase m f) : Phrase m (fun s => -f s) := by
  simpa only [neg_one_smul] using hf.smul (a := -1) (by simp)

theorem sub (hf : Phrase m f) (hg : Phrase m g) :
    Phrase m (fun s => f s - g s) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem dz (hf : Phrase m f) : Phrase m (fun s => Packet.dz (f s)) where
  real s := by rw [Packet.dz, ← Packet.pd_star, hf.real]
  line i := (hf.line i).pd _

theorem da (hf : Phrase m f) : Phrase m (fun s => Packet.da (f s)) where
  real s := by rw [← Packet.da_star, hf.real]
  line i := (hf.line i).smul _

theorem red (hf : Phrase m f) : Phrase m (fun s => Packet.red (f s)) where
  real s := by rw [← Packet.red_star, hf.real]
  line i := by
    simp_rw [Packet.red_apply]
    by_cases hi : Label.m i = 0
    · simp_rw [ite_eq_left hi]; exact ((hf.line i).pd _).smul _
    · simp_rw [ite_eq_right hi]; exact hf.line i

theorem jet (hf : Phrase m f) (hs : m.slow) (i) {x} (hx : x ∈ s.slab.dom) :
    JetBound (s.directions x) (f s i) x ‖f s‖ :=
  (Segment.jet ((hf.line i).t _ hs) ((hf.line i).z _ hs) hx).mono ((f s).norm_apply_le i)

end Phrase

abbrev denom (n : ℕ) := (n + 1 : 𝓒)⁻¹

theorem denom_real (n) : star (denom n) = denom n := by simp [denom]

theorem phrase_taylor {q : ∀ s, Pair s}
    (hp : Phrase m (fun s => (q s).pot)) (hw : Phrase m (fun s => (q s).flux)) (n d) :
    Phrase m (fun s => taylorFrom (seed (q s)) n d) := by
  induction n generalizing d with
  | zero =>
    change Phrase m (fun s => seed (q s) d)
    cases d
    · simp_rw [seed_z]; exact hp.dz
    · simp_rw [seed_a]; exact hp.da
    · exact hw

  | succ n ih =>
    change Phrase m (fun s => taylorStep n (taylorFrom (seed (q s)) n) d)
    cases d <;> simp only [taylorStep, two_mul]
    · exact (ih _).dz.smul (denom_real n)
    · exact ((ih _).da.smul (denom_real n)).sub ((ih _).add (ih _))
    · exact (((ih _).dz.neg.sub (ih _).da).smul (denom_real n)).sub ((ih _).add (ih _))

/-! ## Joint control at the widths of the core -/

variable [EmissionCurve]

structure Sings (m : Score) (f : ∀ s, TopFld s) (M : ℝ) : Prop where
  chord : TopChord f
  mute (s : Segment) : TrigonometricField.ZeroOn {p | (enter p).1 ∈ m.mute} (f s)
  jet (s : Segment) : m.slow → ∀ p ∈ s.skin.sky.dom, Core p.1.1.2 →
    JetBound (slant s p.1) (f s) p M

namespace Sings

variable {M N : ℝ} {f g : ∀ s, TopFld s}

theorem mono (h : Sings m f M) (le : M ≤ N) : Sings m f N :=
  ⟨h.chord, h.mute, fun s k p hp hx => (h.jet s k p hp hx).mono le⟩

theorem add (h : Sings m f M) (k : Sings m g M) :
    Sings m (fun s => f s + g s) M where
  chord := h.chord.add k.chord
  mute s := (h.mute s).add (k.mute s)
  jet s a p hp hx := (h.jet s a p hp hx).add_same (k.jet s a p hp hx)

theorem mul (h : Sings m f M) (c : TopChord g) (w : ∀ s, Wide (g s) N) :
    Sings m (fun s => g s * f s) (N * M) where
  chord := c.mul h.chord
  mute s := (h.mute s).mul_left _
  jet s a p hp hx := (w s _ hp).mul (h.jet s a p hp hx)

theorem div (h : Sings m f M) (n : ℕ) :
    Sings m (fun s => denom n • f s) M where
  chord := by
    have k := h.chord.smul ((n : 𝓡) + 1)⁻¹
    simp_rw [← algebraMap_smul 𝓒 ((n : 𝓡) + 1)⁻¹, map_inv₀, map_add, map_natCast, map_one] at k
    exact k
  mute s p hp e := by rw [TrigonometricField.smul_apply, h.mute s p hp e, smul_zero]
  jet s a p hp hx := ((JetBound.const (denom n)).mul (h.jet s a p hp hx)).mono
    (by rw [norm_factor, one_mul])

theorem series (F : ℕ → ∀ s, TopFld s)
    (hs : ∀ s, HasSum (fun i => F i s) (f s)) (h : ∀ i, Sings m (F i) M) :
    Sings m f M where
  chord := Chord.series F (fun i => (h i).chord) hs
  mute s p hp e := ((TrigonometricField.evL p).hasSum (hs s)).unique
    (hasSum_zero.congr_fun fun i => (h i).mute s p hp e)
  jet s a p hp hx := TrigonometricField.jet_of_hasSum (hs s) hp fun i => (h i).jet s a p hp hx

end Sings

variable [Params] [FarApart] [EmissionCurve.Props]

theorem phrase_board {f : Trace} (hf : Phrase m f) {M} (h : ∀ s, ‖f s‖ ≤ M) :
    Sings m (fun s => board (f s)) M where
  chord := {
    trig _ := board_trig _
    real s := TrigonometricField.ext fun _ hp => by
      rw [TrigonometricField.star_apply, board_apply _ hp, ← Packet.eval_star, hf.real]

    periodic s p hp hp' := by
      have e : enter (p + EmissionCurve.per • Frame.ez) = enter p := by
        change enter (p + EmissionCurve.per • ((((0, 1), 0), 0) : FaceTop)) = _
        simp [enter, boost, EmissionCurve.periodic_z _]
      rw [board_apply _ hp, board_apply _ hp', e]
    sync p hp he := by
      have hp' := Double.pre (a := fun s => s.skin.sky) hp he
      rw [board_apply _ hp, board_apply _ hp']
      exact Packet.eval_congr fun i =>
        (hf.line i).sync _ ((pass _).mapsTo hp').1 ((pass _).mapsTo hp).1 he
  }
  mute s p hp e := by
    rw [board_apply _ hp]
    exact (Packet.eval_congr fun i => (hf.line i).mute s _ ((pass _).mapsTo hp).1 e).trans
      (map_zero (Packet.eval (b := s.slab) (enter p).1 (enter p).2))
  jet s a p hp hx :=
    TrigonometricField.jet_pull (m := pass s) hp (enter_wide hp hx)
      (Packet.restore_jet ((pass _).mapsTo hp)
        fun i => (hf.jet a i ((pass _).mapsTo hp).1).mono (h s))

abbrev Chorus (m : Score) (a : Sky) (M : ℝ) :=
  ∀ k : Air.Key, Sings m (fun s => k.get (a s)) M

theorem chorus {q : ∀ s, Pair s}
    (hp : Phrase m (fun s => (q s).pot)) (hw : Phrase m (fun s => (q s).flux)) {M}
    (bp : ∀ s, ‖(q s).pot‖ ≤ M) (bv : ∀ s, ‖seed (q s)‖ ≤ M) :
    Chorus m (fun s => sound (q s)) M := by
  have hm := (norm_nonneg _).trans (bp .pre)
  have hc n d : Sings m (fun s => board (taylorFrom (seed (q s)) n d)) (‖K‖ ^ n * M) :=
    phrase_board (phrase_taylor (q := q) hp hw n d) fun s =>
      Balcony.norm_coeff (fun k => (norm_le_pi_norm (seed (q s)) k).trans (bv s)) n d

  have ht n d (k : ℕ) (hk : n ≤ k) :
      Sings m (fun s => (liftY s) ^ k * board (taylorFrom (seed (q s)) n d)) M := by
    refine ((hc n d).mul (chord_liftY.pow k) (fun _ _ hp => (wide_liftY _ hp).pow k)).mono ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left hm ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one Column.reach_pos.le Column.reach_lt_one.le hk)
      (pow_nonneg (norm_nonneg _) _)).trans ?_)
    rw [← mul_pow]
    exact pow_le_one₀ ratio_pos ratio_lt.le
  have hj : Sings m (fun s => J (q s) .w) M := Sings.series
    _ (fun s => (reach s).hasSum_prim ..) fun n => (ht n .w (n + 1) (Nat.le_succ n)).div n
  have hv d : Sings m (fun s => V (q s) d) M :=
    Sings.series _ (fun s => (reach s).hasSum_val ..) fun n => ht n d n le_rfl
  have hr d := ((hv d).mul chord_rad (fun _ => wide_rad)).mono (one_mul _).le
  have cut (f) (h : Sings m f M) :=
    (h.mul chord_coat (fun _ => wide_coat)).mono (one_mul _).le
  intro k
  cases k
  · exact cut _ ((phrase_board hp bp).add hj)
  · exact cut _ (hr .w)
  · exact cut _ (hv .z)
  · exact cut _ (hr .a)

end

open ExteriorPotential Set

/-! ## Which score to use

By default we mute at handoff; for highs we also need a version
with muting outside their compact support instead. -/

def rest (slow : Prop) : Score where
  slow := slow
  mute := {x | Overlap x.1}
  open_mute := Overlap.openSet.preimage continuous_fst

def treble : Score where
  slow := False
  mute := {x | scalePowerNorm 0.094 < ‖x.2‖}
  open_mute := isOpen_lt continuous_const continuous_snd.norm

theorem rest_quick {f : Trace} (hf : Piece.Fit f) :
    Phrase (rest False) f :=
  ⟨hf.real, fun i => ⟨fun x _ => hf.sync i x, fun s => hf.blank s i,
    fun _ h => h.elim, fun _ h => h.elim⟩⟩

theorem rest_slow {f : Trace} (hf : Piece.Fit f) (hs : ∃ M, f.Small M) :
    Phrase (rest True) f :=
  ⟨hf.real, fun i =>
    let k s := Segment.rates_iff.mpr (hs.imp fun _ h => h s i)
    ⟨fun x _ => hf.sync i x, fun s => hf.blank s i, fun s _ => (k s).1, fun s _ => (k s).2⟩⟩

theorem rest_fits {f : Trace} (hf : f.Fits) : Phrase (rest False) f :=
  rest_quick ⟨hf.real, hf.sync, hf.blank⟩

theorem treble_high {f : Trace} (hf : Piece.Fit f)
    (hv : ∀ (s : Segment) i x, x ∈ s.slab.dom → scalePowerNorm 0.094 ≤ ‖x.2‖ → f s i x = 0) :
    Phrase treble f :=
  ⟨hf.real, fun i => ⟨fun x _ => hf.sync i x, fun s x h e => hv s i x h (le_of_lt e),
    fun _ h => h.elim, fun _ h => h.elim⟩⟩

theorem piece_power [ExRad] {side} {p : Piece side} (hp : p.Good) (s) :
    power (p.trace s) ≤ cost 0.2 :=
  max_le ((mul_le_mul_of_nonneg_left (hp.red_le s) (norm_nonneg _)).trans (by tfast))
    ((hp.radial_le s).trans (by tfast))

theorem air_zero {s : Segment} {S} {a : s.Sky}
    (h : ∀ k : Air.Key, ∀ x ∈ S, ∀ h ∈ Column.heightTile.dom, k.get a (x, h) = 0) :
    s.column.AirEq S a 0 :=
  ⟨h .pot, h .r, h .z, h .a⟩

section

variable [EmissionCurve] [Params] [FarApart] [EmissionCurve.Props]
attribute [local instance] maker

theorem winds [PagesTheory] (q : ∀ s, Pair s)
    (hp : Phrase (rest False) (fun s => (q s).pot))
    (hw : Phrase (rest False) (fun s => (q s).flux))
    {M v} (bp : ∀ s, ‖(q s).pot‖ ≤ M)
    (bv : ∀ s, power (q s) ≤ v) (l : v ≤ M) :
    Winds (fun s => sound (q s)) M v :=
  let u s := (seed_le _).trans (bv s)
  let c := chorus (q := q) hp hw bp (fun s => (u s).trans l)

  { chord := ⟨(c .pot).chord, (c .r).chord, (c .z).chord, (c .a).chord⟩
    blank := fun s => air_zero fun k x hx h hh =>
      (c k).mute s (x, h) ⟨hx.1, hh⟩ hx.2
    vac := fun _ => sound_vac _
    pot := fun s => (sound_pot _).trans
      (max_le (bp s) ((le_max_right ..).trans ((bv s).trans l)))
    vel := fun s => (sound_vel _).trans (u s) }

variable [ExRad] {side : Side} {p : Piece side}

theorem piece_winds' [PagesTheory] (hp : p.Good) :
    Winds p.air (cost 5) (cost 0.2) :=
  winds p.trace (rest_quick hp.pot) (rest_quick hp.radial)
    hp.pot_le (piece_power hp) (by tfast)

theorem record {m : Score} (hp : p.Good)
    (a : Phrase m p.pot) (b : Phrase m p.radial) : Chorus m p.air (cost 5) :=
  chorus (q := p.trace) a b hp.pot_le
    (fun s => ((seed_le _).trans (piece_power hp s)).trans (by tfast))

theorem fine_low' (hp : p.Low) (s) : ∀ x ∈ (Segment.zone s Core),
    Fine (p.air s) x (cost 5) := by
  have c := record hp.toGood
    (rest_slow hp.pot hp.pot_rate) (rest_slow hp.radial hp.radial_rate)
  intro x hx
  exact Air.Key.all_of_get fun k h hh => (c k).jet s trivial (x, h) ⟨hx.1, hh⟩ hx.2

theorem high_zero' (hp : p.High) (s : Segment) :
    s.column.AirEq (s.zone Far) (p.air s) 0 := by
  have c := record hp.toGood
    (treble_high hp.pot (fun s i x hx h => (hp.vanish s i x hx h).1))
    (treble_high hp.radial (fun s i x hx h => (hp.vanish s i x hx h).2))
  refine air_zero fun k x hx h hh => ?_
  have hm : (x, h) ∈ s.skin.sky.dom := ⟨hx.1, hh⟩
  by_cases hs : Shy x.1.2
  · have hv : (enter (x, h)).1 ∈ treble.mute := by
      have hl : ‖boost x.1.1 x.1.2 - bar x.1.2‖ < ‖bar x.1.2‖ :=
        (boost_sub hx.1.1.1 hs).trans_lt (lt_of_lt_of_le (by tfast) hx.2)
      change scalePowerNorm 0.094 < ‖boost _ _‖
      rw [um_eq_of_near hl]
      exact lt_of_lt_of_le (by tfast) hx.2
    exact (c k).mute _ _ hm hv
  · have e : k.get (p.air s) = coat s * k.get (raw (p.trace s)) := by cases k <;> rfl
    rw [e, TrigonometricField.mul_apply, coat_zero hm hs, zero_mul]

end

variable [EmissionCurve]

theorem add_winds {a b} {M m} (h : Winds a M m) (k : Winds b M m) :
    Winds (a + b) M m where
  chord := h.chord.add k.chord
  blank s := (h.blank s).add_blank (k.blank s)
  vac s := (h.vac s).add (k.vac s)
  pot s := um_add (h.pot s) (k.pot s)
  vel s := um_add (h.vel s) (k.vel s)

variable [Params] [FarApart] [EmissionCurve.Props] [PagesTheory]
attribute [local instance] maker

theorem inflateAPI : InflateAPI where
  inflate_vac _ p := sound_vac p
  inflate_ring _ := sound_ring
  inflate_graph p := sound_graph p
  piece_winds := piece_winds'
  fine_low := fine_low'
  high_zero := high_zero'

  self_winds {_ d} hd i := by
    have e : d.self i = (d.low i).air + (d.high i).air :=
      funext fun s => congrFun (d.split s) i
    rw [e]
    exact add_winds (piece_winds' (hd.low i).toGood) (piece_winds' (hd.high i).toGood)
  common_winds {_ c} hc := by
    refine winds c.pair (rest_fits hc.pot) (rest_fits hc.flux).red hc.potSmall.bound
      (v := cost (-1.5)) (fun s => max_le ?_ ?_) (by tfast)
    · exact (mul_le_mul_of_nonneg_left (hc.gradSmall.bound s) (norm_nonneg _)).trans (by tfast)
    · exact (Packet.red_bound (c.flux s)).trans
        ((mul_le_mul_of_nonneg_left (hc.fluxSmall.bound s) (norm_nonneg _)).trans (by tfast))

end Horn

public section

theorem step_inflate [FiberEquations.PagesTheory] :
    WStep (FarApart EmissionCurve.Props)
      (Inflator : InflateAPI) := by
  filter_upwards
  intros
  exact ⟨Horn.maker, Horn.inflateAPI⟩

end
end HarmonicTransfer.Schwarz

end

end OAI.MathematicalPhysics.NavierStokes
