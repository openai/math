module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Acoustics

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.API

/-! The Check. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

namespace Lab

open Studio CMP Local BKF Channel
open scoped LiftChain
variable {R : Type} [Ring R] (ι : Type)

lemma across_port_echo {S T : LiftChain R} {a b} {f : S ⟶l T}
    (eq : f.comp a = (b : T ⟶l T).comp f)
    (p : ℕ) :
    Echoes (across (I := ι) (port p a)) (across (port p b))
      (across (port p f)) :=
  fun z => funext fun i => port_square p eq (z i)

lemma gain_pi [Fintype ι] {S : LiftChain R} (f : S ⟶l S) (p : ℕ) :
    let B := Gauge.pi fun _ : ι => (S.cycles 0).gauge p
    B.Gain B 0 (across (port p f)) := by
  intro B x hx
  rw [Gauge.pi_ball]
  exact fun i => (f.cycles 0).gain_L p (hx i (Set.mem_univ _))

variable {ι} [Fintype ι] [DecidableEq ι]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {U : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime]

namespace Trio

variable {B : BandSet U p ι} {b : Board} {d : Holes} (T : Trio B b d)
    (P : Panel p)
local notation "G" => T.pilot

lemma echoX (e : Edge B.J) :
    Echoes ((G).z P e.x) ((G).zx P e)
      ((G).r P e ∘ₗ across ((G).vx e)) := by
  have k := across_port_echo ι (chain_amp B.g (B.vertex e.x (-drip K e.x d)).sees (B.root b d e).sees
    (T.lanes e (-drip K e.x d)).1 P.beatZ) p

  have h : Echoes ((G).zx P e) ((G).zx P e) ((G).r P e) :=
    via_comm (knob B.g (B.root b d e).sees) P.beatZ (Panel.ladder B.kit P.u P.b)
  exact h.comp k

lemma echoY (e : Edge B.J)
    (w : Echoes (across ((G).leaf e P.beatZ)) ((G).zy P e) ((G).move e)) :
    Echoes ((G).z P e.y) ((G).zy P e)
      ((G).move e ∘ₗ across ((G).vy e)) :=
by
  have k := across_port_echo ι (chain_amp B.g (B.vertex e.y (-drip K e.y d)).sees
    (T.leafEar e) (T.lanes e (-drip K e.y d)).2 P.beatZ) p
  exact w.comp k

lemma echoZ (e : Edge B.J) :
    Echoes ((G).zx P e) ((G).zx P e) ((G).zy P e) :=
  across_port_echo ι
    (f := amp B.g (T.nextEar e) P.beatZ) (a := amp B.g (B.root b d e).sees P.beatZ)
    (b := amp B.g (B.root b d e).sees P.beatZ)
    (amp_commute B.g (T.nextEar e) (B.root b d e).sees _ _).eq p

lemma second_gain (e : Edge B.J) :
    let b' := Gauge.pi fun _ : ι => (B.root b d e).ball
    b'.Gain b' 0 ((G).zy P e) :=
  gain_pi ι (amp B.g (T.nextEar e) P.beatZ) p

end Trio

end Lab


open Lab

lemma Soprano.frames_z {R V X I : Type} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
    {p : ℕ} [Fact p.Prime] (s : Soprano R p V) (d : Panel p) (f : X ≃ₗ[R] (I → V)) :
    Frames f f (s.z d f) (across (s.act d.beatZ)) :=
  s.z_eq f

open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Lab

local notation "d" => panel p b
local notation "c" => Route.cold (Bench.toRoute (F.bench b D))
local notation "𝕧" => g.near

variable (o : F.Opus b)

local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

lemma echoY (n : b.Fine) (e : Edge F.J) :
    Echoes ((G).z d e.y) ((G).zy d e)
      ((G).move e ∘ₗ Lab.across ((G).vy e)) := by
  have k := Ears.framed_echoes
    (h.travel_follows D n g.access.cold e (.inr rfl) (h.cue b e) (d).beatZ) p
  apply (T).echoY d e
  dsimp only [Trio.pilot,Pilot.zy,trio]
  exact k


def voices : (Q).Voice 𝕧 where
  x i := h.beat g i b.C ∅
  y e := h.beat g e.x b.B (b.rim K e)
  «c» e := h.beat g e.x b.B (b.part K e .mid)

lemma project (e : Edge F.J) :
    Echoes ((h.voices g).y e) ((h.voices g).c e) (g.project 𝕧 e) := by
  dsimp only [voices]
  exact h.beat_crop g (g.atB e) (h.grounds.crop p (g.view_le e .mid)
    (Bench.Site.long («Q» := Q) e).cut
    (Bench.Site.view («Q» := Q) e .mid).cut _)

def Tempo (F : Festival A p I) (b : Board) (D : ℝ≥0) :=
  tempoCost (panel p b) F.kit.w * (b.C*Real.log p) ≤
    (4*p-1 : ℝ)*D

lemma acoustics
    (n : b.Fine) (m : (panel p b).Placed b)
    {M : Matrix I I (Local.Light p)} (cnt : (panel p b).Counter F.kit M)
    (t : Tempo F b D) :
    Bench.Acoustics G d (b.C/p*Real.log p) (b.C*Real.log p)
      (h.voices g) (h.sing g) (h.play g) where
  vx i := (pipe F b D i ∅).frames_z d (h.ear g i b.C ∅)
  vy e := (pipe F b D e.x (b.rim K e)).frames_z d (h.ear g e.x b.B (b.rim K e))
  iso i := (h.listen_ok g (g.toRig.held.vx i)).iso
  stable e := ⟨_,(h.listen_ok g (g.toRig.held.y e)).iso,(T).second_gain d e⟩
  echoX := (T).echoX d
  echoY := h.echoY g o n
  echoZ := (T).echoZ d

  sendX := h.frame_left g o m
  sendY := h.frame_right g o
  entry e := ⟨_,h.frame_entry g o m e⟩
  east e := ⟨_,h.frame_east g o m e⟩
  west e := ⟨_,h.frame_west g o m e⟩
  restored i := ⟨_,h.frame_vertex g o m i⟩
  high_ok := cnt.high_ok
  low_ok := cnt.low_ok
  vertex i := by dsimp only [voices]; exact h.depth g m (g.toRig.held.vx i)
  edge e := by dsimp only [voices]; exact h.depth g m (g.toRig.held.y e)
  tip e := by dsimp only [voices]; exact h.depth g m (g.hand_tipB e)
  stile := by dsimp only [voices]; exact h.stile_leg g m cnt
  project := h.project g
  reflect := h.entry_line g m cnt
  up i := by dsimp only [voices]; exact h.climb g m (g.toRig.held.vx i)
  over e := by dsimp only [voices]; exact h.climb g m (g.toRig.held.y e)
  ratio := by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (band g.ready m).ratio
      (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  tempo := t



theorem encore (n : b.Fine) (m : (panel p b).Placed b)
    (t : Tempo F b D) (playOK : F.band.Played b) :
    ∃ s : Bench.Setlist g G, s.Active d ∧ s.Matches d ∧
      s.play = h.play g ∧ s.sing = h.sing g := by
  obtain ⟨_,cnt⟩ := playOK.counter
  exact (h.acoustics g o n m cnt t).encore

open Filter

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma tempo (F : Festival A p I) (b : Board) : ∀ᶠ D in atTop, Tempo F b D := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz : 0 < (4*p-1 : ℝ) := by linarith
  have t : Tendsto (fun D : ℝ≥0 => ((4*p-1 : ℝ)*D)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop hz
  exact t.eventually (eventually_ge_atTop (tempoCost (panel p b) F.kit.w * (b.C*Real.log p)))

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
