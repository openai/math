module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Frames

/-! Sing, play, swap. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN
open Studio CMP Local ENV BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Stabilizers K] [SecondCountableTopology K] [HasContact K]
  {A : Stage K} {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]
  {F : Festival A p I}

open scoped NNReal

open Lab
open scoped LiftChain

def Festival.band (F : Festival A p I) : BandSet (A.spools.warp p) p I :=
  ⟨F.kit,F.wing,F.g,F.J⟩

structure Festival.Opus (F : Festival A p I) (b : Board) where
  fee : Edge F.J → Holes
  small (e) : fee e ≤ 0
  flap (e : Edge F.J) : Matrix F.kit.Wide F.kit.Wide
    ((F.band.edge b e 0).line ⟶l (F.band.root b (fee e) e).line)

namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D

open Lab

local notation "d" => panel p b
local notation "c" => Route.cold (Bench.toRoute (F.bench b D))
local notation "𝕧" => g.near

local notation "B" => F.band

-- Decoder across cap map. Used also later with up.
local notation "u" => fun x => timer p (tack K x)

lemma frame_cap {x x' y L L'}
    (q : Cue F b x y L) (q' : Cue F b x' y L') (r) {a a'}
    (i : ∀ m, ((F.tier.patch y r b.C).F m).CapTo [u x] L a [u x'] L' a')
    (j : ∀ m, ((A.spools.warp p).F m).CapTo [u x] L a [u x'] L' a') :
    Frames ((h.cans q r a).ear p) ((h.cans q' r a').ear p)
      (port p ((F.tier.patch y r b.C).capMap i))
      (Lab.across (port p ((A.spools.warp p).capMap j))) := by
  apply Ears.frames_across
  intro k
  ext m z
  exact F.coat.decode_to y r b.C m (q.scalar m) (q'.scalar m) (i m) (j m) k z


variable (o : F.Opus b)

def aud (e : Edge F.J) (a : Holes) (r : ℝ) :
    ((((Q).socket e.y r (b.rim K e)).Tail a (𝕧).«u» e.x).L p) ≃ₗ[A.E.R]
      (I → (F.band.leaf b a e).signal) :=
  (h.cans (h.cue b e) r (-drip K e.y a)).ear p

def play (e : Edge F.J) : (Q).bank 𝕧 ((Q).y e) ≃ₗ[A.E.R]
    (I → (F.band.root b c e).signal) :=
  h.ear g e.x b.B (b.rim K e)

def sing (x : ↥F.J) : (Q).bank 𝕧 ((Q).vx x) ≃ₗ[A.E.R]
    (I → (F.band.vertex x (-drip K x c)).signal) :=
  h.ear g x b.C ∅


def trio (o : F.Opus b) : Trio B b c where
  nonneg := Finset.sum_nonneg (fun _ _ => Finsupp.single_nonneg.mpr D.2)
  pair := h.pair b
  move e := framed (h.aud g e c b.C) (h.play g e)
    (port p (((Q).travel e c c).cap (𝕧).u e.x))
  fee := o.fee
  small := o.small
  flap := o.flap

local notation "T" => h.trio g o
local notation "G" => Trio.pilot (h.trio g o)

lemma frame_move (e : Edge F.J) :
    Frames (h.aud g e c b.C) (h.play g e)
      (port p (((Q).travel e c c).cap (𝕧).u e.x))
      ((G).move e) :=
  frames _ _ _

lemma frame_right (e : Edge F.J) :
    Frames (h.sing g e.y) (h.play g e) (g.sendY 𝕧 e)
      ((G).move e ∘ₗ Lab.across ((G).vy e)) := by
  have w := Frames.lane
    (fun m => Fabric.capResTo _ [(𝕧).u.trig K e.y] (Set.empty_subset (b.rim K e)) _)
    (fun m => (g.toRig.turn e .c (𝕧).u m).capTo (-drip K e.y c))
    (h.frame_move g o e)
    (h.frame_cap (front F b _ _) (h.cue b e) b.C _
      ((T).lanes e _).2)
  exact w


variable (m : (panel p b).Placed b)
include m

lemma frame_entry (e : Edge F.J) :
    Frames (h.ear g e.x b.C (b.rim K e)) (h.play g e)
      ((Q).entry 𝕧 e) ((G).r d e) := by
  erw [Pilot.r,Panel.next,m.next_eq_rise F.band.kit b.C]
  exact Ears.frames_glide
    (h.jump_glide D (front F b e.x _) g.ready.c_lt_B.le c) p


lemma frame_left (e : Edge F.J) :
    Frames (h.sing g e.x) (h.play g e) ((Q).sendX 𝕧 e)
      ((G).r d e ∘ₗ Lab.across ((G).vx e)) := by
  have cap := h.frame_cap (front F b _ _) (front F b _ _) b.C
    (fun _ => Fabric.capResTo _ _ (Set.empty_subset _) _)
    ((T).lanes e (-drip K e.x c)).1
  have w := (h.frame_entry g o m e).comp cap
  exact w

private lemma frame_restore {x y L} (q : Cue F b x y L) :
    Frames ((h.cans q b.a _).ear p) ((h.cans q b.C _).ear p)
      (port p (((Q).jump y b.a b.C L c).cap (𝕧).u x))
      ((d).restore F.kit ((Lab.pole p _).comp (q.amp _))) := by
  rw [Panel.restore,m.restore_eq_rise F.kit b.C]
  exact Ears.frames_glide (h.jump_glide D q g.ready.a_lt_C.le c) p

lemma frame_vertex (x : ↥F.J) :
    Frames (h.ear g x b.a ∅) (h.sing g x)
      ((Q).restored 𝕧 x) ((G).v0 d x) := by
  rw [Bench.restored,(Q).restore_jump]
  exact h.frame_restore g m (front F b _ _)


lemma frame_east (e : Edge F.J) :
    Frames (h.ear g e.x b.a (b.rim K e)) (h.play g e)
      (port p (((Q).east e c).cap (𝕧).u e.x)) ((G).r0 d e) := by
  have w := Frames.compound (h := ((Q).enter e c).cap (𝕧).u e.x)
    (h.frame_entry g o m e) (h.frame_restore g m (front F b e.x (b.rim K e)))
  exact w

lemma frame_west (e : Edge F.J) :
    Frames (h.aud g e c b.a) (h.play g e)
      (port p (((Q).west e c c).cap (𝕧).u e.x)) ((G).t0 d e) := by
  have w := Frames.compound (h.frame_move g o e) (h.frame_restore g m (h.cue b e))
  exact w

end Festival.Hyp

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
