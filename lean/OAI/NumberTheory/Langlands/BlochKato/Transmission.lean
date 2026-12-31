module

public import OAI.NumberTheory.Langlands.BlochKato.Toll
public import OAI.NumberTheory.Langlands.BlochKato.Breeze
public import OAI.NumberTheory.Langlands.BlochKato.Aperture
public import OAI.NumberTheory.Langlands.BlochKato.Broadcast
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Radiance
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneContinuous
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.BlochKato.Surface.FootAPI

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup ArithmeticIntersections.Packet
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {K : Kit F}

/-!
## Tilted channels through wind
-/

section

variable {p : Nat.Primes} {m : Mesh} {C : Script.Chart B A}

omit [Scene F] [Gates F] in
lemma Generator.Channel.meas (u : Channel F m p)
    (v : ∀ j, F.Voice (legMeasure G p) (u.cut j) (u.pt j)) (x) (hx : F.Regular x) :
    AEStronglyMeasurable (u.curve x) (legMeasure G p) :=
  Curve.valueEquiv.symm.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
    (AEMeasurable.of_eval (fun j => ((v j).pre hx).aemeasurable)).aestronglyMeasurable

namespace Kit

open Generator

@[expose]
noncomputable def signal (K : Kit F) (w : Place A) (t : Bend G m p A)
    (M : F.Model) (a : ℝ) : Channel F m p where
  cut j x z := K.radar.shadeAt p j (K.tuning w t j) x z - K.radar.pull p j z x M
  pt j x z := K.radar.shadePt p j (K.tuning w t j) x z - K.radar.pullPt p j z x M
  fee := a

namespace Valid

variable (k : K.Valid)
include k

lemma tuning_bounded [StabilizeAPI] [Fam.SweepAPI] (w : Place A)
    {t : Bend G m p A} {s : Script B.D A} (ht : t.Valid K.X.rate s) (j) :
    Radar.BoundedGoal p (K.tuning w t j) where
  meas := (k.cart.isometry_draw w).continuous.comp_stronglyMeasurable
    ((Tone.stronglyMeasurable_state _).comp_measurable (ht.wash j).meas)
  bdd := by
    obtain ⟨d,hd⟩ := (ht.wash j).state K.X
    refine ⟨d, fun z => ?_⟩
    rw [tuning, ← k.cart.draw_zero w, k.cart.dist_draw]
    exact hd z

variable [Fam.OrdinaryAPI] [Scope.SunAPI]

lemma signal_bot (hp : p ∈ B.good) (w : Place A) (t : Bend G m p A) (M a) :
    (K.signal w t M a).curve ⊥ = 0 := by
  have := k.cart.sound
  funext z
  rw [Channel.curve, Pi.zero_apply, EmbeddingLike.map_eq_zero_iff]
  funext j
  have r := k.radar
  simp [signal, Radar.shadeAt, Radar.shade, r.dark_bot hp j.pos,
    (r.ray_valid hp j.pos _).J_bot, Radar.pull, Surface.rayPull, Gauge.J,
    ((r.axis_laws _ hp).reads _).valid.J_bot, (r.rel_laws.reads _).valid.J_bot]

variable [Scope.RoomAPI] [Scope.MeasAPI] [Fam.BasicAPI] [Fam.PaintAPI] [Fam.AxisAPI]
  [Fam.RRAPI] [Slate.API] [SecondCountableTopology G]
  [Fam.SweepAPI] [StabilizeAPI]

lemma signal_air {w : Place A} {S : K.Snap A} (v : S.Valid) (e : S.Exact w)
    (hp : p ∈ B.good) (h : C.Good)
    {t : Bend G m p A} (ht : t.Valid K.X.rate C.script)
    {a} (ha : K.tollable w C S (p := p) (m := m) t a)
    {y} (hy : (S.cast C y).Tame) :
    (K.signal w t (S.cast C y) a).OnAir K.radar (S.cast C y) t.active := by
  have := k.cart.sound
  let u := K.signal w t (S.cast C y) a
  have voice j : F.Voice (legMeasure G p) (u.cut j) (u.pt j) :=
    (k.radar.voice_shade hp j.pos (k.tuning_bounded w ht j)).sub
      (k.radar.toCore.voice_pull hp j.pos.le hy.box)
  exact ⟨voice,k.deposit v e hp h ht hy ha _ (fun _ _ => rfl)
    (Filter.EventuallyEq.of_eq (k.signal_bot hp ..)) (u.meas voice)⟩

end Valid
end Kit
end

/-!
## Ray fee and response capture
-/

section

namespace Kit.Valid

variable [SecondCountableTopology G]
  [Fam.AxisAPI] [Fam.RRAPI] [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]
  [Slate.API] [Fam.SweepAPI] [StabilizeAPI] [Cart.FreeAPI]
  [Fam.BasicAPI] [Fam.OrdinaryAPI] [Fam.PaintAPI] [Scope.SunAPI] [Scope.RoomAPI] [Scope.MeasAPI]

lemma broadcasting (k : K.Valid) (b : K.Castable) (e : K.Eyes) : K.Broadcasting := by
  have := k.cart.sound
  intro A w J v g p hp m C h t ht y
  obtain ⟨a,fee,ha⟩ := tolls h ht v
  have hy n := b.cast_tame (v.valid n) h y
  refine ⟨fun n => K.signal w t ((J n).cast C y) (a n),
    fun n => k.signal_air (v.valid n) (g n) hp h ht (ha n) (hy n), fee, ?_⟩
  intro x hx j
  obtain ⟨D,hD⟩ := B.bounded_foot (p := p) j.pos.le h.total_age_compact
  refine ⟨_,integrable_const (dist x 0 * D), fun ε hε => ?_⟩
  filter_upwards [v.accurate h hε] with n hn
  filter_upwards [(v.valid n).margin_pull k h hn y x e hp j.pos.le (hy n).box] with z hz
  simp only [signal, Radar.shadePt, tuning, dark, Engine.leak,
    (e.sees_ray hp j.pos).J, k.dim_draw hp j.pos hx w]

  have u (x y r s : ℝ) : |x + y - r - (x + (y - s))| = |r - s| := by
    rw [abs_sub_comm r]
    congr 1
    ring
  rw [show K.engine.ray = K.ray from rfl, u, ← mul_assoc, mul_comm ε]
  exact hz.trans (mul_le_mul_of_nonneg_left (abs_le.mp (hD z)).2 (mul_nonneg dist_nonneg hε.le))

end Kit.Valid
end

end OAI.NumberTheory.Langlands.BlochKato
