module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Show.Gig
public import OAI.NumberTheory.Langlands.BlochKato.SR.Solist
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.Analysis.Langlands.Age.Score.Kernel
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.FPi

/-!
# Mixing trial sensors using the mic tables

SR §§26,34 endpoint and tightness assays. Common calculation for
both: mixed objective readings, spectral pickup and track replies.
-/

@[expose] public noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab _root_.MeasureTheory
open scoped GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

open scoped RealInnerProductSpace

section

variable {R : Render a} {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {c : Mic R μ} {u : T.Rep a}

lemma sings (r : R.Sound) (h : c.Audible u) (d) :
    Sings T.U (start R u) d c.total ⟪c.grad u, d⟫ where
  lip := by
    obtain ⟨L, hL⟩ := h.lip
    exact ⟨L, fun i x y => by rw [abs_sub_comm]; exact hL i x y⟩
  grad := by
    refine ⟨_, ?_, rfl⟩
    simp only [start, r.pt]
    exact h.grad

lemma sings_zero (r : R.Sound) (h : c.Audible u) :
    Sings T.U (start R u) 0 c.total 0 := by simpa using sings r h 0

lemma sings_basis (r : R.Sound) (h : c.Audible u) (j) :
    Sings T.U (start R u) (basis R j) c.total (c.grad u j) := by
  apply (sings r h (basis R j)).congr (fun _ _ => rfl)
  rw [real_inner_comm, ← (basis R).repr_apply_apply]
  simp [basis]

end

variable {A : Arena T} {o v : Bool} {t : ℝ} {h : Harvest T.music v t}
  {P : Poster A o a h} {N : ℕ+} {s : ℝ} {x : A.g.X a} {u : T.Rep a}

/-- Common facts: a running poster plus scores. -/
structure Band (P : Poster A o a h) (N : ℕ+) (s : ℝ)
    (x : A.g.X a) (u : T.Rep a) : Prop where
  venue : A.toVenue.Good
  rig : (P.run N).Sound
  plays : P.Plays N s x u
  room : A.toVenue.HasRoom h

namespace Band

variable (d : Band P N s x u)
include d

lemma core i : ((P.run N).E i).CoreLaw := (d.venue.sound o i).toCoreLaw

lemma rel (i z) : ((P.run N).plan i).rel.rel z =
    ∑ j : h.I, (h.pod j).f (T.blur i z) • (P.run N).leg i (some j) (T.record i z) := by
  have h' := d.rig.rel i z
  rw [Fintype.sum_option] at h'
  have e : (P.run N).q.slotAge none (T.blur i z) = 0 := rfl
  rw [e, zero_smul, zero_add] at h'
  exact h'

lemma rel_at (i z j) (mem : T.blur i z ∈ (h.pod j).coat.band) :
    ((P.run N).plan i).rel.rel z =
      (h.pod j).f (T.blur i z) • (P.run N).leg i (some j) (T.record i z) := by
  rw [d.rel]
  refine Fintype.sum_eq_single j fun k ne => ?_
  have e : (h.pod k).f (T.blur i z) = 0 :=
    Classical.byContradiction fun hn => Set.disjoint_left.mp (h.apart ne) ((h.pod k).supp _ hn) mem
  rw [e, zero_smul]

lemma rel_off (i z) (off : ∀ j, T.blur i z ∉ (h.pod j).coat.band) :
    ((P.run N).plan i).rel.rel z = 0 := by
  rw [d.rel]
  refine Finset.sum_eq_zero fun j _ => ?_
  have e : (h.pod j).f (T.blur i z) = 0 :=
    Classical.byContradiction fun hn => off j ((h.pod j).supp _ hn)
  rw [e, zero_smul]

private lemma stem_off (i y z j) (off : T.blur i z ∉ (h.pod j).coat.band) :
    (P.run N).stem j i y z = 0 := by
  have e : (P.run N).q.ages j (T.blur i z) = 0 :=
    Classical.byContradiction fun hn => off ((h.pod j).supp _ hn)
  rw [Render.stem, e, zero_smul]
  exact (d.core i).rel.zero_right ..

lemma Jrel (i y z) :
    ((P.run N).E i).Jrel ((P.run N).plan i).rel y z = ∑ j : h.I, (P.run N).stem j i y z := by
  rw [Engine.Jrel]
  by_cases mem : ∃ j, T.blur i z ∈ (h.pod j).coat.band
  · obtain ⟨j, hm⟩ := mem
    rw [d.rel_at i z j hm, Fintype.sum_eq_single j]
    · rfl
    intro k ne
    exact d.stem_off _ _ _ _ fun m => Set.disjoint_left.mp (h.apart ne) m hm
  · push Not at mem
    rw [d.rel_off _ _ mem, (d.core i).rel.zero_right]
    exact (Finset.sum_eq_zero fun j _ => d.stem_off _ _ _ _ (mem j)).symm

lemma pitch_sum (b i y) :
    (∫ z, (if b then Age.u z else 1) * ((P.run N).E i).Jrel ((P.run N).plan i).rel y z
      ∂TimeGroup.kappa (T.Gr i)) =
    ∑ j : h.I, ((P.run N).pitch b j).total i y := by
  simp_rw [d.Jrel, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ => (d.plays.pitch b j).integrable i y

lemma song_sum (f : Age B.C.base.G) (hf : T.music.M.Test f) (i y) :
    ((P.run N).E i).spectral ((P.run N).plan i).rel (B.C.pull (T.k i) f) y =
    ∑ j : h.I, ((P.run N).song f j).total i y := by
  have ker (z) : (T.surface i).score.K (B.C.pull (T.k i) f) z =
      T.music.M.K f (T.blur i z) :=
    (B.C.compatible S (T.k i)).K hf z
  simp_rw [Engine.spectral, ker, d.Jrel, Finset.mul_sum, Finset.sum_mul]
  exact integral_finsetSum _ fun j _ => (d.plays.song f j).integrable i y

lemma chord_sum (b i y k) :
    (∑ᶠ q, ∫ z, ((P.run N).E i).Jaxis b (((P.run N).plan i).axis b k) y q z ∂phaseMeasure _ q) =
    A.s.P * ((P.run N).chord b k).total i y := by
  rw [finsum_eq_single _ A.p]
  · have same (z) : ((P.run N).E i).Jaxis b (((P.run N).plan i).axis b k) y A.p z =
        ((P.run N).chord b k).read i y z := by
      change ((P.run N).E i).Jaxis b (((P.run N).pad i).axis b k) y (P.run N).A.p z = _
      rw [Engine.Jaxis, d.rig.anchor]; rfl
    simp_rw [same]
    have law : ENNReal.ofReal (logPrime A.p) • A.axisLaw i = phaseMeasure (T.Gr i) A.p :=
      (A.light i).axis_scale
    rw [d.venue.prime, ← law, integral_smul_measure,
      ENNReal.toReal_ofReal (logPrime_pos _).le]
    rfl
  · intro q ne
    have van (z) : ((P.run N).E i).Jaxis b (((P.run N).plan i).axis b k) y q z = 0 := by
      change ((P.run N).E i).Jaxis b (((P.run N).pad i).axis b k) y q z = _
      rw [Engine.Jaxis, d.rig.away _ _ _ _ ne]
      exact ((d.core i).axis b q).zero_right ..
    simp [van]

lemma ordinary (b) :
    Sings T.U (start (P.run N) u) 0 (fun i => ((P.run N).E i).ordinary ((P.run N).plan i) b) 0 := by
  have pitch : Sings T.U (start (P.run N) u) 0
      (fun i y => ∑ j : h.I, ((P.run N).pitch b j).total i y) (∑ _ : h.I, 0) :=
    Sings.sum fun j => sings_zero d.rig (d.plays.pitch b j)
  have axis : Sings T.U (start (P.run N) u) 0
      (fun i y => ((P.run N).L b).avg (fun k => A.s.P * ((P.run N).chord b k).total i y))
      (((P.run N).L b).avg (fun _ => A.s.P * 0)) :=
    Sings.avg fun k => (sings_zero d.rig (d.plays.chord b k)).pre _
  apply (pitch.add axis).congr
  · intro i y
    simp_rw [(d.core i).read (d.rig.valid i), d.pitch_sum, d.chord_sum]
    rfl
  · simp [Lottery.avg_const]

lemma credit (j) :
    Sings T.U (start (P.run N) u) (basis (P.run N) ((P.run N).priv j))
      (fun i => ((P.run N).E i).spectral ((P.run N).plan i).rel (B.C.pull (T.k i) (h.pod j).f))
      (((P.run N).song (h.pod j).f j).grad u ((P.run N).priv j)) := by
  have c : Sings T.U (start (P.run N) u) (basis (P.run N) ((P.run N).priv j))
      (fun i y => ∑ k : h.I, ((P.run N).song (h.pod j).f k).total i y)
      (∑ k : h.I, ((P.run N).song (h.pod j).f k).grad u ((P.run N).priv j)) :=
    Sings.sum fun k => sings_basis d.rig (d.plays.song _ k) _
  apply c.congr
  · exact fun i y => (d.song_sum _ (h.pod j).tile.test i y).symm
  · refine Fintype.sum_eq_single j fun k ne => ?_
    apply d.plays.song_cross
    exact fun eqn => ne (Sum.inl.inj (Sum.inr.inj eqn)).symm

end Band

section

variable (P N u)

private lemma kernel0 (i : T.I) :
    (T.surface i).score.Test 0 ∧ (T.surface i).score.K 0 = 0 := by
  have k : (T.surface i).score.Kernel 0 0 := .of_null (Age.Score.null_zero _)
  exact ⟨k.test, k.K_eq (B.C.score_valid S (T.k i)).toSound⟩

/-- No spectral pickup. -/
def quiet : Record (P.run N) where
  test _ _ := 0
  fee _ := 0
  credit _ := 0

lemma quiet_spectral : (quiet P N).spectral = 0 := by simp [Record.spectral, quiet]

def solo {Y} [Zero Y] (f : h.I → Y) : (P.run N).Tag → Y :=
  Sum.elim (fun _ => 0) (Sum.elim f (fun _ => 0))

/-- Use each private slot itself as spectral pickup on its meter. -/
def album : Record (P.run N) where
  test k i := solo P N (fun j => B.C.pull (T.k i) (h.pod j).f) k
  fee := solo P N fun j => ‖T.music.M.vec (h.pod j).f‖^2
  credit := solo P N fun j => ((P.run N).song (h.pod j).f j).grad u ((P.run N).priv j)

lemma album_spectral : (album P N u).spectral = ∑ j,
    (((P.run N).song (h.pod j).f j).grad u ((P.run N).priv j) -
      ‖T.music.M.vec (h.pod j).f‖^2 / 2) := by
  simp [Record.spectral, album, solo, Render.Tag, Fintype.sum_sum_type]

end

lemma Band.quiet (d : Band P N s x u) : (quiet P N).Valid u where
  good _ := d.venue.good
  test _ i := (kernel0 i).1
  fee _ _ := by simp [Show.quiet]
  ordinary := d.ordinary
  credit _ := by
    refine Sings.zero.congr (fun i y => ?_) rfl
    simp [Engine.spectral, Show.quiet, (kernel0 i).2]

lemma Band.album (d : Band P N s x u) : (album P N u).Valid u where
  good _ := d.venue.good
  test k i := by
    rcases k with k | j | k
    · exact (kernel0 i).1
    · exact (B.C.compatible S (T.k i)).test (h.pod j).tile.test
    · exact (kernel0 i).1
  fee k i := by
    rcases k with k | j | k
    · exact d.quiet.fee (.inl k) i
    · have eqn := (B.C.compatible S (T.k i)).inner (h.pod j).f (h.pod j).f
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at eqn
      exact eqn
    · exact d.quiet.fee (.inr (.inr k)) i
  ordinary := d.ordinary
  credit k := by
    rcases k with k | j | k
    · exact d.quiet.credit (.inl k)
    · exact d.credit j
    · exact d.quiet.credit (.inr (.inr k))

section

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} {map : α → β}
  {f g : α → ℝ} {a b : ℝ}

private def HasAvg (μ : Measure α) (f : α → ℝ) (a : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = a

private lemma HasAvg.pull {f : β → ℝ} (h : HasAvg ν f a)
    (m : MeasurePreserving map μ ν) : HasAvg μ (fun x => f (map x)) a := by
  obtain ⟨i, rfl⟩ := h
  refine ⟨m.integrable_comp_of_integrable i, ?_⟩
  rw [← m.map_eq] at i ⊢
  exact (integral_map m.measurable.aemeasurable i.aestronglyMeasurable).symm

private lemma HasAvg.scale (h : HasAvg μ f a) (hb : 0 ≤ b) :
    HasAvg (ENNReal.ofReal b • μ) f (b * a) :=
  ⟨h.1.smul_measure (by simp),
    by rw [integral_smul_measure, ENNReal.toReal_ofReal hb, h.2, smul_eq_mul]⟩

private lemma HasAvg.pre (h : HasAvg μ f a) (b) :
    HasAvg μ (fun x => b * f x) (b * a) :=
  ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]⟩

private lemma HasAvg.add (h : HasAvg μ f a) (k : HasAvg μ g b) :
    HasAvg μ (fun x => f x + g x) (a + b) :=
  ⟨h.1.add k.1, by rw [integral_add h.1 k.1, h.2, k.2]⟩

private lemma HasAvg.sub (h : HasAvg μ f a) (k : HasAvg μ g b) :
    HasAvg μ (fun x => f x - g x) (a - b) :=
  ⟨h.1.sub k.1, by rw [integral_sub h.1 k.1, h.2, k.2]⟩

private lemma HasAvg.congr (h : HasAvg μ f a) (eqn : f =ᵐ[μ] g) : HasAvg μ g a :=
  ⟨h.1.congr eqn, (integral_congr_ae eqn.symm).trans h.2⟩

end

private lemma micAvg {R : Render a} {Ω : T.I → Type} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {c : Mic R μ} (aud : c.Audible u) i y :
    HasAvg (μ i) (c.read i y) (c.total i y) := ⟨aud.integrable .., rfl⟩

/-- Clip data: a trial at each slot for a fixed ticket. -/
structure Clip (P : Poster A o a h) (N : ℕ+) where
  target : h.I → (P.run N).Ray
  bill : ℝ
  w : h.I → (P.run N).Tag → ℝ

namespace Clip

variable (c : Clip P N) (s : ℝ) (k : Tickets (P.run N)) (u : T.Rep a)

/-- Meter reply in pitch units: this already accounts for integration with
slotLaw (total measure core area), not normalized to probability. -/
def feedback (j) (i) :=
  ((P.run N).shout (h.core j) s (c.target j)).grad u i -
    ((h.core j).area * ((P.run N).chord false k.1).grad u i +
      s * ((h.core j).area * ((P.run N).chord true k.2).grad u i) +
      (P.echoLeg N s j).grad u i)

/-- Likewise, track pay in pitch units, before dividing by ray parameter. -/
def pay (j) :=
  (∑ i, (c.w j i * c.feedback s k u j i - (h.core j).area * (c.w j i)^2 / 2)) -
  (h.core j).area * c.bill / 2

structure Valid {s : ℝ} (hs : 0 < s) (k : Tickets (P.run N)) (u : T.Rep a) : Prop where
  loud (j) : (P.run N).Loud (h.core j) s (c.target j) u
  can (j i z) : z ∈ A.slot h j i →
    CanTilt (T.E i).X.rate ((((P.run N).plan i).cell k).s.beam z)
      ((T.surface i).factors (fan A.p hs).mesh z)
      (fun _ => c.target j i z) (c.bill / s)

def track (j : h.I) : Track (P.run N) where
  event := A.slot h j
  target := c.target j
  mass := A.s.P * (h.core j).area
  bill := c.bill
  w := c.w j
  reply i := c.feedback s k u j i / (h.core j).area

lemma win (j) : (c.track s k u j).win s = A.s.P * c.pay s k u j / s := by
  have g := (h.core j).area_pos.ne'
  simp only [Track.win, Track.pay, track, reward, pay]
  congr 1
  rw [mul_assoc]; congr 1
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    field_simp
  ring

end Clip

namespace Band

variable (d : Band P N s x u)
include d

lemma cell_horiz (k : Tickets (P.run N)) (i z) :
    (((P.run N).plan i).cell k).s.axis false A.p z =
      (P.run N).axis i false k.1 (T.mark i z) := by
  rw [(d.rig.valid i).cell_axis]
  exact d.rig.anchor ..

lemma cell_vert (k : Tickets (P.run N)) (i z) :
    (((P.run N).plan i).cell k).s.axis true A.p z =
      (P.run N).axis i true k.2 (T.mark i z) := by
  rw [(d.rig.valid i).cell_axis]
  exact d.rig.anchor ..

lemma cell_leg (k : Tickets (P.run N)) (j i z) (m : z ∈ A.slot h j i) :
    let w := A.pose (h.core j) i z
    (((P.run N).plan i).cell k).s.rel w =
      (h.pod j).f (T.blur i w) • (P.run N).leg i (some j) (T.record i w) := by
  intro w
  rw [(d.rig.valid i).cell_rel]
  exact d.rel_at _ _ _ ((h.pod j).nest.sub (A.pose_mem _ _ m))

lemma cell_other (k : Tickets (P.run N)) (j i z) (m : z ∈ A.slot h j i)
    {n} (ne : n ≠ (A.window (some (h.core j))).idx i z) :
    (((P.run N).plan i).cell k).s.rel (T.leg i n z) = 0 := by
  rw [(d.rig.valid i).cell_rel]
  apply d.rel_off
  intro k hit
  exact A.isolation d.room (h.belt_sub j) m ne (h.sub k hit)

lemma pull (k : Tickets (P.run N)) (j i y z) (m : z ∈ A.slot h j i) :
    ((P.run N).E i).pull (((P.run N).plan i).cell k).s y A.p s z =
      ((P.run N).chord false k.1).read i y z.1 + s * ((P.run N).chord true k.2).read i y z.2 +
      (P.echoLeg N s j).read i y (A.pose (h.core j) i z) := by
  rw [Engine.pull, Engine.Jaxis, Engine.Jaxis, d.cell_horiz, d.cell_vert,
    finsum_eq_single _ ((A.window (some (h.core j))).idx i z)]
  · rw [Engine.Jrel]
    erw [d.cell_leg k j i z m]
    rfl
  intro n ne
  rw [Engine.Jrel]
  erw [d.cell_other k j i z m ne]
  rw [(d.core i).rel.zero_right, mul_zero]

private lemma avg {c : Clip P N} {hs : 0 < s} {k} (v : c.Valid hs k u) (j i y) :
    HasAvg ((legMeasure (T.Gr i) A.p).restrict (A.slot h j i))
      ((c.track s k u j).delta s k i y)
      (A.s.P *
        (((P.run N).shout (h.core j) s (c.target j)).total i y -
        ((h.core j).area * ((P.run N).chord false k.1).total i y +
          s * ((h.core j).area * ((P.run N).chord true k.2).total i y) +
          (P.echoLeg N s j).total i y))) := by
  have co := d.room.fits_core j
  have wing (b k) := ((micAvg (d.plays.chord b k) i y).scale (h.core j).area_pos.le).pull
    (A.wing co i b)
  have echo := (micAvg (d.plays.echoLeg j) i y).pull (A.film_leg co i)
  rw [d.venue.prime, ← A.film_factor]
  apply HasAvg.scale _ (logPrime_pos _).le
  refine ((micAvg (v.loud j).audible i y).sub
    (((wing false k.1).add ((wing true k.2).pre s)).add echo)).congr ?_
  exact (A.film_mem _ _).mono fun z m => by
    rw [Track.delta, d.pull k j _ _ _ m]
    rfl

lemma track {c : Clip P N} {hs : 0 < s} {k} (v : c.Valid hs k u) (j) :
    (c.track s k u j).Valid u hs k where
  event := A.slot_meas h j
  meas := (v.loud j).meas
  bounded := (v.loud j).bdd
  can := v.can j
  mass i := by
    change (legMeasure ..).real (A.slot h j i) = A.s.P * (h.core j).area
    rw [d.venue.prime]
    exact (A.valid (d.room.fits_core j)).mass i
  int i y := (d.avg v j i y).1
  reply l := by
    have wing (b k) := (sings_basis d.rig (d.plays.chord b k) l).pre (h.core j).area
    have echo := sings_basis d.rig (d.plays.echoLeg j) l
    apply (((sings_basis d.rig (v.loud j).audible l).sub
      (((wing false k.1).add ((wing true k.2).pre s)).add echo)).pre A.s.P).congr
    · exact fun i y => (d.avg v j i y).2.symm
    change A.s.P * c.feedback s k u j l =
      A.s.P * (h.core j).area * (c.feedback s k u j l / (h.core j).area)
    rw [mul_assoc, mul_div_cancel₀ _ (h.core j).area_pos.ne']

/-- Trial pay summed over slots and selected tickets. -/
theorem audition {C} (cap : Ceiling (P.run N) u C)
    {b : Record (P.run N)} (hb : b.Valid u)
    {Z : Type} [Fintype Z] {ticket : Z → Tickets (P.run N)}
    (inj : Function.Injective ticket) {c : Z → Clip P N}
    {hs : 0 < s} (valid : ∀ z, (c z).Valid hs (ticket z) u) :
    (A.s.P * ∑ z, (Tickets (P.run N)).w (ticket z) *
      (∑ j, (c z).pay s (ticket z) u j)) / s ≤ C - b.spectral := by
  have hc := cap.audition hb inj (fun z => (c z).track s (ticket z) u) hs
    (fun z => d.track (valid z)) (fun _ => d.room.slots)
  simp_rw [Clip.win, ← Finset.sum_div, ← Finset.mul_sum, ← mul_div_assoc,
    mul_left_comm _ A.s.P, ← Finset.sum_div, ← Finset.mul_sum] at hc
  exact hc

end Band

end OAI.NumberTheory.Langlands.BlochKato.SR.Show

/-!
# Pivots for the ray tilts

SR §§26,34. Joint readings and CanTilt witnesses for
both endpoint auditions (`Launch.valid`, `Probe.valid`), their prices
and ceiling after paying small taxes (`rounds`).
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open EN Lab _root_.MeasureTheory
open scoped GroupTheory.Langlands.FastLie

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

abbrev Lane (T : Screen B S) (i : T.I) := block B (T.k i)

lemma speed_one (T : Screen B S) :
    speed n * Fintype.card (Entries n) = 1 := by
  have hn := T.cast.n_pos
  simp [Entries, speed, ← sq, show (n : ℝ) ≠ 0 by positivity]

lemma lane_rate (run : T.Running) (i) :
    (T.E i).X.rate (Lane T i).lab = 1 := by
  have p := Parts.fpi (fun _ : Entries n => Lab.ofFinite (B.D.W (T.k i)))
  calc
    _ = _ := Tone.rate_parts (T.E i).X p
    _ = _ := by simpa [run.rate, mul_comm _ (speed n)] using speed_one T

section
variable {A A' : Lab finiteKit} {X : Type} (f : A → X)

private lemma single_zero : Tone.single f 0 = 0 := by
  funext x y
  simp [Tone.single]

lemma smul_one (s) : s • Tone.single f 1 = Tone.single f s := by
  funext x y
  change s * _ = _
  by_cases h : f x = f y <;> simp [Tone.single, h]

lemma carry {s} (hs : 0 ≤ s) :
    (Tone.single f s).product (0 : Tone A') =
      Tone.single (A := A.prod A') (fun x => f x.1) s := by
  funext x y
  by_cases h : x.1 = y.1
  · simp [Tone.product, Tone.single, h]
  by_cases g : f x.1 = f y.1 <;>
    simp [Tone.product, Tone.single, h, g, hs]

end

lemma read_add {k} (M : Reel.Read B.D n m k) (x y : hidden B k) :
    blockRead (B := B) M (x+y) =
      blockRead (B := B) M x + blockRead (B := B) M y :=
  Matrix.mulVec_add ..

lemma read_zero {k} (M : Reel.Read B.D n m k) :
    blockRead (B := B) M 0 = 0 :=
  Matrix.mulVec_zero _

section

variable (R : Render a) (tag : R.Tag) (i) (z : R.A.Face i)

lemma d_add (x y) :
    R.dRow tag i z (x+y) = R.dRow tag i z x + R.dRow tag i z y := by
  dsimp only [Render.dRow]
  erw [read_add]
  exact add_add_add_comm (R.channel i tag x) (R.channel i tag y) _ _

lemma c_add (x y) :
    R.cRow tag i z (x+y) = R.cRow tag i z x + R.cRow tag i z y := by
  dsimp only [Render.cRow]
  erw [read_add]
  exact add_add_add_comm (R.channel i tag x) (R.channel i tag y) _ _

private lemma horizontal (j) :
    R.axis i false (.inl j) (T.mark i z.1) =
      Tone.single (R.dRow (R.stake false j) i z) R.A.s.d := by
  simp only [Render.axis, Bool.xor_false]; rfl

private lemma vertical (j) :
    R.axis i true (.inl j) (T.mark i z.2) =
      Tone.single (R.cRow (R.stake true j) i z) R.A.s.d := by
  simp only [Render.axis, Bool.xor_true]; rfl

/-- Arbitrary three distinct channel values, hidden variable zero. -/
private lemma tune {a₁ a₂ a₃ : R.Tag} (n12 : a₁ ≠ a₂) (n13 : a₁ ≠ a₃) (n23 : a₂ ≠ a₃)
    (D : a.ι → T.Letter i) (p q r : T.Block i) :
    ∃ x : R.full i, x.1.1 = 0 ∧ x.1.2 = D ∧ R.channel i a₁ x = p ∧
      R.channel i a₂ x = q ∧ R.channel i a₃ x = r := by
  refine ⟨((0,D), fun (k,e) => (if a₁ = k then p else if a₂ = k then q else r) e), rfl, rfl,
    ?_, ?_, ?_⟩ <;> funext e <;> simp [Render.channel, n12, n13, n23]

end

namespace Band

variable {A : Arena T} {o v : Bool} {t : ℝ} {h : Harvest T.music v t}
  {P : Poster A o a h} {N : ℕ+} {s : ℝ} {x : A.g.X a} {u : T.Rep a}

/-- The only nonzero leg beam has raw temperature age. -/
private lemma strings (d : Band P N s x u) {I X : Type} [Fintype I]
    (hs : 0 < s) (k : Tickets (P.run N)) (j i z) (m : z ∈ A.slot h j i)
    (D C L : (P.run N).full i → T.Block i) (aux : I → (P.run N).full i → T.Block i)
    (vert : Bool) {da ca ta bill : ℝ} {g : (P.run N).full i → X}
    (dh : 0 ≤ da) (ch : 0 ≤ ca) (th : 0 ≤ ta)
    (dadd : ∀ x y, D (x+y) = D x + D y)
    (cadd : ∀ x y, C (x+y) = C x + C y)
    (ladd : ∀ x y, L (x+y) = L x + L y)
    (auxadd : ∀ k x y, aux k (x+y) = aux k x + aux k y)
    (onto : ∀ p q r (vals : I → T.Block i),
      ∃ x, D x = p ∧ C x = q ∧ L x = r ∧ ∀ k, aux k x = vals k)
    (dread : (P.run N).axis i false k.1 (T.mark i z.1) = Tone.single D da)
    (cread : (P.run N).axis i true k.2 (T.mark i z.2) = Tone.single C ca)
    (lread : (P.run N).leg i (some j) (T.record i (A.pose (h.core j) i z)) = Tone.single L 1)
    (obs : ∀ x y, g x = g y ↔
      D x = D y ∧ (vert → C x = C y) ∧ L x = L y ∧ ∀ k, aux k x = aux k y)
    (charge : ∀ z', z' ∈ (h.core j).band →
      (ta-da)^2 + ((if vert then ta else 0) - s * ca)^2 +
      (ta - min 1 (s * Age.u z') * (h.pod j).f z')^2 + Fintype.card I * ta^2 = bill) :
    CanTilt (T.E i).X.rate ((((P.run N).plan i).cell k).s.beam z)
      ((T.surface i).factors (fan A.p hs).mesh z)
      (fun _ => Tone.single g ta) (bill/s) := by
  let w := T.blur i (A.pose (h.core j) i z)
  have nn : 0 ≤ (h.pod j).f w := (h.pod j).tile.nonneg w
  refine bandMute ((P.run N).full i) (Lane T i) (note A.p hs) (oneNote _ _)
    (lane_rate d.venue.toRunning i)
    ((A.window (some (h.core j))).idx i z) D C L aux vert dh ch nn th
    dadd cadd ladd auxadd onto ?_ ?_ ?_ ?_ obs ?_
  · exact (d.cell_horiz k i z.1).trans dread
  · exact (d.cell_vert k i z.2).trans cread
  · refine (d.cell_leg k j i z m).trans ?_
    rw [lread, smul_one]
  · exact fun _ => d.cell_other k j i z m
  change ((ta - 1 * da)^2 + ((if vert then ta else 0) - s * ca)^2 +
      (ta - min 1 (s * Age.u w) * (h.pod j).f w)^2 + Fintype.card I * ta^2) / s ≤ _
  rw [one_mul, charge w (A.pose_mem _ _ m)]

end Band

/-- Test two tags, or three. -/
def test2 {D : Type} [DecidableEq D] (i j : D) (a b : ℝ) (k : D) :=
  if k = i then a else if k = j then b else (0 : ℝ)

def test3 {D : Type} [DecidableEq D] (i j l : D) (a b c : ℝ) (k : D) :=
  if k = l then c else test2 i j a b k

namespace Launch

variable (s : Solo T) {N : ℕ+}

def ticket (y : s.A.s.Ticket N) : Tickets (s.r N) := (.inr true, y)

def stick : s.A.s.Ticket N → (s.r N).Stake
  | .inl j => j
  | .inr _ => (0, ⟨0, N.pos⟩)

def temp : s.A.s.Ticket N → ℝ
  | .inl _ => s.A.s.d
  | .inr _ => 0

def clip (y : s.A.s.Ticket N) : Clip s.poster N where
  target := s.target N
  bill := 6*s.α^2 + (s.ray * temp s y)^2
  w j := test3 (s.ν N j) (s.C N) ((s.r N).stake true (stick s y))
    (2*s.α) (2*s.α) (-(s.ray * temp s y))

lemma d_add (i z) (x y) :
    s.dRow N i z (x+y) = s.dRow N i z x + s.dRow N i z y := by
  dsimp only [Solo.dRow]
  erw [read_add]
  exact add_add_add_comm _ _ x.1.2 y.1.2

lemma launch_add (i g x y) :
    s.read i g (x+y) = s.read i g x + s.read i g y := by
  dsimp only [Solo.read, Screen.tilde]
  erw [read_add, add_add_add_comm _ _ x.1.2 y.1.2]
  exact add_add_add_comm _ _ x.2 y.2

lemma onto (v : (s.r N).Stake) (j i z p q r a) :
    ∃ x, s.dRow N i z x = p ∧
      (s.r N).cRow ((s.r N).stake true v) i z x = q ∧
      s.rRow N j i z x = r ∧ s.cRow N i z x = a := by
  obtain ⟨x, hx, hp, hq, hr, ha⟩ := tune (s.r N) i
    (a₁ := (s.r N).stake true v) (a₂ := s.ν N j) (a₃ := s.C N)
    (by nofun) (by nofun) (by nofun) p q (r-p) a
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [Solo.dRow, hx, hp, read_zero, zero_add]
  · rw [Render.cRow, hq, hx, read_zero, add_zero]
  · dsimp only [Solo.rRow, Solo.read, Render.take, Screen.tilde]
    erw [hp, hx, read_zero, zero_add]
    change p + (s.r N).channel i (s.ν N j) x = r
    rw [hr, add_sub_cancel]
  · rw [Solo.cRow, Render.cRow, ha, hx, read_zero, add_zero]

lemma ray_pos (ha : 0 < s.α) : 0 < s.ray := div_pos ha s.h.pos

lemma valid {R δ x u} (ha : 0 < s.α) (c : s.Concert R δ) (h : s.Score N δ x u)
    (d : Band s.poster N s.ray x u) (y : s.A.s.Ticket N) :
    (clip s y).Valid (ray_pos s ha) (ticket s y) u where
  loud := h.loud
  can j i z m := by
    have hy : 0 ≤ temp s y := by cases y; exact s.A.s.dpos.le; exact le_rfl
    change CanTilt _ _ _ (fun _ => Tone.single (A := ((s.r N).full i).lab)
      (fun a => (s.dRow N i z a, s.cRow N i z a, s.rRow N j i z a)) (2*s.α)) _
    refine d.strings (ray_pos s ha) (ticket s y) j i z m
      (s.dRow N i z) ((s.r N).cRow ((s.r N).stake true (stick s y)) i z)
      (s.rRow N j i z) (fun _ : Unit => s.cRow N i z) false ha.le hy (by positivity)
      (d_add s i z) (c_add _ _ _ _) ?_ (fun _ => c_add _ _ _ _) ?_ ?_ ?_ rfl ?_ ?_
    · intro a b
      exact launch_add s i _ ((s.r N).take i (s.ν N j) a) ((s.r N).take i (s.ν N j) b)
    · intro p q r vals
      obtain ⟨a,hp,hq,hr,hv⟩ := onto s (stick s y) j i z p q r (vals ())
      exact ⟨a,hp,hq,hr,fun _ => hv⟩
    · exact carry (A := (T.reg i s.kit).lab) (A' := ((s.r N).array i).lab)
        (fun x : T.reg i s.kit =>
          blockRead (B := B) (s.A.read s.o i (T.mark i z.1)) x.1 + x.2) ha.le
    · rcases y with k | (_|_)
      · exact vertical (s.r N) i z k
      · exact (single_zero _).symm
      · exact (single_zero _).symm
    · intro a b
      simp [and_comm]
    · intro w hw
      have t : Age.u w * (s.h.pod j).f w = s.t := (s.h.pod j).plateau _ hw
      have r : s.ray * s.t = s.α := div_mul_cancel₀ _ s.h.pos.ne'
      rw [min_eq_right (c.contact j _ hw), mul_assoc s.ray (Age.u w), t, r]
      simp [clip]
      ring

end Launch

namespace Probe

variable (s : Duet T) {N : ℕ+}

def select (a : Bool) (k : (s.r N).Stake) : s.A.s.Ticket N :=
  if a then .inl k else .inr false

def ticket (a b : Bool) (k l : (s.r N).Stake) : Tickets (s.r N) :=
  (select s a k, select s b l)

def temp (a : Bool) := if a then s.A.s.d else 0

def dw (a) := refrain T.d - temp s a
def cw (b) := refrain T.d - 1/2 * temp s b

def clip (a b : Bool) (k l : (s.r N).Stake) : Clip s.poster N where
  target j := s.target N j k l
  bill := dw s a ^ 2 + cw s b ^ 2
  w _ := test2 (s.D N k) (s.C N l) (dw s a) (cw s b)

lemma padd (i g x y) : s.read i g (x+y) = s.read i g x + s.read i g y := by
  dsimp only [Duet.read, Screen.O]
  erw [read_add, smul_add]
  exact add_add_add_comm x.2 y.2 _ _

lemma onto (k l : (s.r N).Stake) (j i z p q r) :
    ∃ x, s.dRow N k i z x = p ∧ s.cRow N l i z x = q ∧ s.rRow N j i z x = r := by
  obtain ⟨x, hx, _, hp, hq, hr⟩ := tune (s.r N) i
    (a₁ := s.D N k) (a₂ := s.C N l) (a₃ := s.ν N j)
    (by nofun) (by nofun) (by nofun) 0 p q r
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [Duet.dRow, Render.dRow, hp, hx, read_zero, add_zero]
  · rw [Duet.cRow, Render.cRow, hq, hx, read_zero, add_zero]
  · dsimp only [Duet.rRow, Duet.read, Render.take, Screen.O]
    rw [hx, read_zero, smul_zero, add_zero]
    exact hr

lemma valid {C u} (c : s.Concert C) (h : s.Score N C u)
    (d : Band s.poster N (1/2) s.seat u) (a b : Bool) (k l : (s.r N).Stake) :
    (clip s a b k l).Valid (show 0 < (1:ℝ)/2 by norm_num) (ticket s a b k l) u where
  loud j := h.loud j k l
  can j i z m := by
    have pos (a) : 0 ≤ temp s a := by cases a; exact le_rfl; exact s.A.s.dpos.le
    change CanTilt _ _ _ (fun _ => Tone.single (A := ((s.r N).full i).lab)
      (fun x => (s.dRow N k i z x, s.cRow N l i z x, s.rRow N j i z x)) (refrain T.d)) _
    refine d.strings (by norm_num) (ticket s a b k l) j i z m
      (s.dRow N k i z) (s.cRow N l i z) (s.rRow N j i z)
      (I := Empty) Empty.elim true (pos a) (pos b) s.h.pos.le
      (d_add _ _ _ _) (c_add _ _ _ _) ?_ (by nofun) ?_ ?_ ?_ rfl ?_ ?_
    · intro x y
      exact padd s i _ ((s.r N).take i (s.ν N j) x) ((s.r N).take i (s.ν N j) y)
    · intro p q r _
      obtain ⟨x,hp,hq,hr⟩ := onto s k l j i z p q r
      exact ⟨x,hp,hq,hr,by nofun⟩
    · cases a
      · exact (single_zero _).symm
      · exact horizontal (s.r N) i z k
    · cases b
      · exact (single_zero _).symm
      · exact vertical (s.r N) i z l
    · intro x y
      simp
    · intro w hw
      have t : 1 * (s.h.pod j).f w = refrain T.d := (s.h.pod j).plateau _ hw
      rw [min_eq_left (c.contact j _ hw), t]
      simp [clip, dw, cw]

end Probe

/-! ## Prices -/

lemma cantus (A : Venue T) (o l) {α} (ha : 0 ≤ α) :
    (A.cantus o l α).Warm (α^2) := by
  refine ⟨Entries n, inferInstance, α, ha, by rw [speed_one T, mul_one], fun i g => ?_⟩
  refine ⟨(fun x => blockRead (B := B) (A.read o i g) x.1 + x.2), ?_, ?_, rfl⟩
  · exact fun y => ⟨(0,y), by simp [read_zero]⟩
  · intro x y
    dsimp only
    erw [read_add]
    exact add_add_add_comm _ _ x.2 y.2

lemma patch {v t} (p : Pod T.music v t) : Patch T p.f where
  hue := p.color
  nonneg := p.tile.nonneg
  short := by
    refine ⟨p.coat.lo, p.coat.hi, lt_of_le_of_lt p.thin (by norm_num), fun z hz => ?_⟩
    by_contra ne
    exact hz (Set.Ioo_subset_Icc_self (p.supp z ne).1)

private lemma drill {v t} {h : Harvest T.music v t} {A : Arena T} {o}
    (P : Poster A o a h) {M} (w : P.axis.Warm M) : P.edit.Drill where
  vacant := rfl
  quiet := rfl
  speed _ := rfl
  axis := ⟨_, w⟩
  patch j := patch _
  apart := by
    intro i j ne
    ext z
    change min ((h.pod i).f z) ((h.pod j).f z) = 0
    by_cases nz : (h.pod i).f z = 0
    · rw [nz]; exact min_eq_left ((h.pod j).tile.nonneg z)
    have je : (h.pod j).f z = 0 := by
      by_contra jz
      exact Set.disjoint_left.mp (h.apart ne) ((h.pod i).supp _ nz) ((h.pod j).supp _ jz)
    rw [je]; exact min_eq_right ((h.pod i).tile.nonneg z)

lemma Launch.finite {t} (h : Harvest T.music true t) :
    ∃ L, ∀ j z, (h.pod j).f.sig z ≤ L := by
  choose C nn step using fun j => (h.pod j).f.regular.bound
  obtain ⟨L,hL⟩ := (Set.finite_range C).bddAbove
  refine ⟨L, fun j z => le_trans ((le_abs_self _).trans (step j z)) ?_⟩
  refine (mul_le_of_le_one_right (nn j) ?_).trans (hL (Set.mem_range_self j))
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

def launchPrice {t} (h : Harvest T.music true t) (a : T.R) (L : ℝ) :=
  ∑ j, (T.music.cost (h.pod j).f - T.price * (T.size a + Fintype.card h.I) * L^2)

lemma Launch.buy (s : Solo T) (ha : 0 < s.α) (price : s.A.toVenue.Prices)
    {L} (bound : ∀ j z, (s.h.pod j).f.sig z ≤ L) :
    s.A.Buys s.o s.poster.edit (launchPrice s.h s.kit L) :=
  price.launch (drill s.poster (cantus _ _ _ ha.le))
    (fun _ _ => ⟨id, fun _ _ => rfl, fun _ => rfl⟩) bound

def probePrice {v t} (h : Harvest T.music v t) :=
  ∑ j, T.music.cost (h.pod j).f

lemma Probe.buy (s : Duet T) (r : T.Running) (price : s.A.toVenue.Prices) :
    s.A.Buys s.o s.poster.edit (probePrice s.h) := by
  have ax : s.poster.axis.Warm 0 := by
    refine ⟨Empty, inferInstance, 0, le_rfl, by simp, fun i g => ?_⟩
    exact ⟨0, fun _ => ⟨0, Subsingleton.elim ..⟩, fun _ _ => Subsingleton.elim ..,
      (single_zero _).symm⟩
  refine price.probe (drill _ ax) (v := false) ?_ ?_
  · intro j i
    refine ⟨(fun g y => T.twist i false B.d g • T.O i s.o g y), ?_, fun _ => rfl⟩
    exact ⟨B.d, ⟨le_rfl, r.colors⟩, 1, false, by simp⟩
  · intro j z
    have h : 1 * (s.h.pod j).f z ≤ 19*T.d/20 := (s.h.pod j).cover z
    change (s.h.pod j).f z ≤ _
    linarith [r.d_pos]

/-! ## Cheap taxes, using many stake copies -/

private lemma copies (s : Stakes) (a b : ℝ) {δ} (δp : 0 < δ) :
    ∃ N : ℕ+, s.tax N a b ≤ δ := by
  let f := ∑ j : Fin (s.K+1), stakeW s.C j ^ 2
  obtain ⟨n, hn⟩ := exists_nat_gt ((a^2+b^2)*f / δ)
  use ⟨n+1, by omega⟩
  change (a^2+b^2) / ↑(n+1:ℕ) * f ≤ δ
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm,
    mul_comm δ, ← div_le_iff₀ δp, mul_comm f]
  exact hn.le.trans (by norm_cast; omega)

lemma rounds [Assay.Law] {v t} {h : Harvest T.music v t} {A : Arena T} {o}
    (P : Poster A o a h) (cap : A.Capital) {χ} (price : A.Buys o P.edit χ)
    {δ α β x r} (δp : 0 < δ) (gr : h.grit ≤ δ)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1)
    (slope : ((A.edited o P.edit).mix α β).SlopeLe x r) :
    ∃ N : ℕ+, Ceiling (P.run N) (fun i => A.rep i x)
      ((r^2 + 4*δ) / (4 * α * β) - χ) := by
  have leg : P.edit.tax α β ≤ h.grit := by
    refine Finset.sum_le_sum fun j _ => ?_
    let f := (h.pod j).f
    have hp := Age.H_nonneg (h.pod j).tile.nonneg
    have vp := Age.V_nonneg (h.pod j).tile.nonneg
    change 1^2 * (α * Age.H f + β * Age.V f)^2 ≤ _
    rw [one_pow, one_mul]
    exact pow_le_pow_left₀ (add_nonneg (mul_nonneg ha.le hp) (mul_nonneg hb.le vp))
      (add_le_add (mul_le_of_le_one_left hp ha') (mul_le_of_le_one_left vp hb')) 2
  obtain ⟨N, hN⟩ := copies A.s α β δp
  use N
  intro _ _ g v
  apply (ceiling cap price.valid price.pays ha hb slope N P.extra g v).trans
  apply sub_le_sub_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  change r^2 + 2*(P.edit.tax α β + A.s.tax N α β) ≤ _
  linarith

/-! ## Accounting for clips -/

section

variable {D : Type} [Fintype D] [DecidableEq D]

lemma sum_test2 {i j : D} (ne : i ≠ j) (a b t : ℝ) (r : D → ℝ) :
    (∑ k, (test2 i j a b k * r k - t * test2 i j a b k ^ 2 / 2)) =
      (a*r i - t*a^2/2) + (b*r j - t*b^2/2) := by
  have eqn (k) : test2 i j a b k * r k - t * test2 i j a b k ^ 2 / 2 =
      (if k = i then a*r i - t*a^2/2 else 0) +
      (if k = j then b*r j - t*b^2/2 else 0) := by
    by_cases ki : k = i
    · simp [test2, ki, ne]
    by_cases kj : k = j
    · simp [test2, kj, Ne.symm ne]
    simp [test2, ki, kj]
  simp_rw [eqn, Finset.sum_add_distrib]
  simp

lemma sum_test3 {i j l : D} (ne : i ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (a b c t : ℝ) (r : D → ℝ) :
    (∑ k, (test3 i j l a b c k * r k - t * test3 i j l a b c k ^ 2 / 2)) =
      (a*r i - t*a^2/2) + (b*r j - t*b^2/2) + (c*r l - t*c^2/2) := by
  have eqn (k) : test3 i j l a b c k * r k - t * test3 i j l a b c k ^ 2 / 2 =
      (test2 i j a b k * r k - t * test2 i j a b k ^ 2 / 2) +
      (if k = l then c*r l - t*c^2/2 else 0) := by
    by_cases kl : k = l
    · simp [test2, test3, kl, li, lj]
    simp [test3, kl]
  simp_rw [eqn]
  rw [Finset.sum_add_distrib, sum_test2 ne]
  simp

end

lemma joint_w (R : Render a) (x y) :
    (Tickets R).w (x,y) =
      R.A.s.w R.N R.q.fill x * R.A.s.w R.N 0 y := rfl

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
