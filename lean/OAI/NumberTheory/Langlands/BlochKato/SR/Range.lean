module

public import OAI.NumberTheory.Langlands.BlochKato.SR.StagePorts
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Spot illumination and leg wiring

Stage-facing tools for reading the relative leg. At any pitch a roof
can be focused on the leg by a ribbon window; conversely the pose leg
of a roof is itself pitched and wired. Here the Cast has trivial
paint, so the wiring is unconditional at every pitch.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Lantern

variable {I : Type} {U : UFrame I} (l : Lantern T U)

lemma list_congr {g g' z} (h : l.list g z) (e : ∀ᶠ i in U.f, g i = g' i) :
    l.list g' z where
  scalar r j _ ht _ _ ha a :=
    (h.scalar r j ht ha a).congr' (e.mono fun i eq => by simp only [eq])
  op r j _ ht _ _ ha a :=
    (h.op r j ht ha a).congr' (e.mono fun i eq => by simp only [eq])
  row r j _ ht _ _ ha a :=
    (h.row r j ht ha a).congr' (e.mono fun i eq => by simp only [eq])

lemma Timbre.congr {l : Lantern T U} {o g g' z}
    (h : l.Timbre o g z) (e : ∀ᶠ i in U.f, g i = g' i) :
    l.Timbre o g' z := by
  cases o
  · exact l.list_congr h e
  · exact l.list_congr h (e.mono fun _ eq => congrArg (·⁻¹) eq)
end Lantern

namespace Rig

variable {I : Type} {U : UFrame I} (p : Rig T U) {z : T.music.Time}

abbrev legNote (j : p.LegIx) := p.record j.1 j.2
abbrev poseNote (r : Ribbon T.music) (j : p.FaceIx) :=
  p.record j.1 (p.pose r j.1 j.2)

variable {p}

lemma Resonant.chord (h : p.Resonant) (o : Bool) {r : Ribbon T.music}
    {v : p.FaceSpot (some r)} (fit : p.Fits (some r))
    (hz : p.Near r v z) {s} (hs : 0 < s) :
    (p.ray o s v).Timbre o (p.poseNote r) z := by
  obtain ⟨k,e⟩ := fit.leg v
  have l : Tendsto (p.position k) v.f (𝓝 z) :=
    hz.congr' (e.mono fun i eq => congrArg (p.blur i.1) eq)
  exact (h.timbre o hs (T.cast.paint _) l).congr (e.mono fun i eq =>
    congrArg (p.record i.1) eq.symm)

lemma Good.direct (h : p.Good) (o : Bool) {w : p.LegSpot} (hz : p.Pitch w z) :
    (p.leg o w).Illuminated ∧ (p.leg o w).Timbre o p.legNote z := by
  have hit : Hits T.U (fun i => TimeGroup.kappa (T.Gr i)) w.u (fun i => p.i i.1)
      (fun i => i.2) := by
    intro a ha
    have l : Tendsto (fun i => TimeGroup.kappa (T.Gr i) {x | (⟨i,x⟩ : _) ∉ a})
        T.U.f (𝓝 0) := ha
    apply w.le_tail
    exact l.comp h.tends
  have a : Tendsto (fun j : p.LegIx => j.2.1.toAdd) w.f (𝓝 z.1.toAdd) :=
    (continuous_fst.tendsto z).comp hz
  exact ⟨(h.over w).legAt o (fun i => i.2) hit
    ⟨_,a.abs.eventually (ge_mem_nhds (lt_add_one _))⟩,
    (h.over w).timbre o hit (T.cast.paint _) hz⟩

end Rig
namespace Sky

variable (Y : Sky T)

abbrev berth (o : Bool) (w : Y.Spot) : Kiln T w.u Y.g where
  toLantern := Y.stage.leg o w
  forest := Y.forest.over w

structure Aimed (r) (v : Y.stage.FaceSpot (some r)) (w : Y.Spot)
    (z : T.music.Time) : Prop where
  pitch : Y.stage.Pitch w z
  band : z ∈ r.band
  focus : Y.stage.Focus r v w

lemma Aimed.near {Y : Sky T} {r v w z} (h : Y.Aimed r v w z) : Y.stage.Near r v z :=
  h.pitch.focus h.focus

namespace Ignited
variable {Y} (h : Y.Ignited) {w : Y.Spot} {z : T.music.Time}
include h

lemma aim (hz : Y.Sees w z) : ∃ r v, Y.Aimed r v w z := by
  let r : Ribbon T.music :=
    ⟨z.1.toAdd-1,z.1.toAdd+1,by linarith,z.2⟩
  have band : z ∈ r.band :=
    ⟨⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩,rfl⟩
  obtain ⟨v,e⟩ := (h.toStable.stage_fits _).lift (v := w) hz band
  exact ⟨_,_,hz,band,e⟩

lemma chord (o) {r v} (hz : Y.stage.Near r v z) :
    (Y.roof o v).Timbre o (Y.stage.poseNote r) z :=
  h.toStable.resonant.chord o (h.toStable.stage_fits _) hz zero_lt_one

lemma berth (o) (hz : Y.Sees w z) : (Y.berth o w).Lit :=
  ⟨(h.toStable.stage.direct o hz).1,h.toStable.forest.over w⟩

end Ignited
end Sky

namespace Sky

/-- Roof reward on a pose brush at temperature s. -/
abbrev reflected (Y : Sky T) (o : Bool) {r} (v : Y.stage.FaceSpot (some r))
    (t : Brush T (T.reg · a)) (s : ℝ) :=
  (Y.roof o v).score (Y.faceProbe r t s)

/-- Direct reward on a leg brush. -/
abbrev direct (Y : Sky T) (o : Bool) (w : Y.Spot) (t : Brush T (T.reg · a)) (s : ℝ) :=
  (Y.berth o w).score (Y.legProbe t s)

namespace Ignited

open Analysis.Langlands

variable {Y : Sky T} (h : Y.Ignited) {o : Bool} {w : Y.Spot} {z : T.music.Time}
    {r : Ribbon T.music} {v : Y.stage.FaceSpot (some r)}
include h

lemma echo {t : Brush T (T.reg · a)} {s M}
    (A : Y.Aimed r v w z) (hs : 0 < s)
    (g : t.Eligible o z s M) (x) :
    Y.reflected o v t (min 1 (Age.u z) * s) x =
      min 1 (Age.u z) * Y.direct o w t s x :=
  (h.toAzure.leg g hs).2 A.band A.focus A.pitch x

lemma calm (o) (w : Y.Spot) {t : Brush T (T.reg · a)} {M} (ht : t.Strength M)
    {s} (hs : 0 ≤ s) :
    Calm w.u (Y.berth o w).X (Y.legProbe t s) := by
  refine ⟨s * √M, Eventually.of_forall fun i => ?_⟩
  have := (h.toStable.stage.leg o w).watch.ok i
  have := this.cone
  unfold legProbe
  rw [Tone.state_smul _ (ht.good ..) hs]
  rw [dist_dilate_zero _ hs]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (ht.norm ..).le) hs

lemma declareLow {D} (L : Y.Stage o D)
    (A : Y.Aimed r v w z) {s} (hs : 0 < s)
    {t : Brush T (T.reg · L.a)} {M}
    (g : t.Eligible o z s M)
    {x y b}
    (low : let r := min 1 (Age.u z) * s
           r * b ≤ Y.reflected o v t r (L.asPoint y) - Y.reflected o v t r (L.asPoint x)) :
    L.Says t w x y b s := by
  dsimp only at low
  rw [h.echo A hs g,h.echo A hs g,←mul_sub,mul_assoc,
    mul_le_mul_iff_right₀ (lt_min zero_lt_one (Age.u_pos _))] at low
  intro k lt
  have e := h.berth o A.pitch
  exact (e.watch.reads (e.timber.metric _) (h.calm o w (h.toAzure.leg g hs).1 hs.le)
    (L.asPoint x) (L.asPoint y)).eventually (le_mem_nhds (lt.trans_le low))

end Ignited
end Sky
end OAI.NumberTheory.Langlands.BlochKato.SR
