module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Ears
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Loft
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Musette
import OAI.NumberTheory.Langlands.BlochKato.TP.Couple
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Counter
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.ShaderQuotes

/-! Cab and jumps. -/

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
namespace Festival.Hyp
variable (h : F.Hyp)
  {b : Board} {D : ℝ≥0} (g : (F.bench b D).Cool (F.pass b))

local notation "Q" => F.bench b D


open scoped LiftChain
local notation "U" => A.spools.warp p
local notation "t" => fun n => timer p (tack K n)
local notation "S" => Shader.ofKit F.kit

structure Cue (F : Festival A p I) (b : Board) (x y : ℕ) (L : Set (Paint K)) : Prop where
  scalar (m) : ((A.spools.warp p).F m).CapGuard (t y) [t x] L
  patch (r m) : ((F.tier.patch y r b.C).F m).CapGuard (t y) [t x] L

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma front (F : Festival A p I) (b : Board) (x L) : Cue F b x x L :=
  ⟨fun _ => Fabric.capGuard_one _ _ _,fun _ _ => Fabric.capGuard_one _ _ _⟩

include h in
lemma cue (b : Board) (e : Edge F.J) : Cue F b e.x e.y (b.rim K e) :=
  ⟨fun m => (h.grounds.turn (p := p) b e (tuner p) m).guard,
    fun r m => (((h.patched e.y r b.C).chord m).coTimer' (tuner p)
      (side_nonneg K (b.win e)) (side_compact ..) (Set.mem_singleton _)).guard⟩

variable {x y : ℕ} {L : Set (Paint K)}

def Cue.amp (c : Cue F b x y L) (a : Paint K) :=
  F.g.capAct y fun m => (c.scalar m).capSeen a


def cans (c : Cue F b x y L) (r : ℝ) (a : Paint K) :
    Ears I ((F.tier.patch y r b.C).cap [t x] L a) ((U).cap [t x] L a) where
  read := h.seated.toCrew.decode y r b.C c.scalar a
  bij m := by
    simp only [Coat.Crew.decode_f]
    exact F.coat.decode_cycles_bij y r b.C m (c.scalar m)
      ((h.seated.ok y r b.C).good m) (c.patch r m) _ _

lemma hears (c : Cue F b x y L) (r a m z) :
    (h.cans c r a).hears m z = F.coat.cabin y r b.C m (c.scalar m) a z := by
  rfl

lemma jump_glide (D : ℝ≥0) (c : Cue F b x y L) {r s} (le : r ≤ s) (d) :
    (h.cans c r _).Glide (h.cans c s _) (c.amp _)
      (((F.bench b D).jump y r s L d).cap (tuner p) x)
      ((S).rise r b.C s b.C) := by
  have step : (S).Step r b.C s b.C := ⟨fun _ => le,fun _ => le_rfl⟩
  erw [Ears.glide_iff]
  intro m z
  rw [hears,hears]
  exact h.seated.raise_cap y step m (c.scalar m) _ _


variable (D)

lemma travel_follows {d d'} (n : b.Fine) (a : F.pass b d d') (e : Edge F.J)
    {z} (pin : z = e.x.val ∨ z = e.y.val)
    (c : Cue F b e.x z (b.rim K e)) (u) :
    (h.cans (h.cue b e) b.C _).Follows (h.cans (front F b _ (b.rim K e)) b.B _)
      (((Q).travel e d d').cap (tuner p) e.x)
      (c.amp _ u) (c.amp _ u) := by
  intro m x y
  simp only [hears]
  intro eq
  have k := h.seated.commute (h.priced n a e) (fare_le ..) m Set.Subset.rfl
    (.inl rfl) ((front F b _ _).scalar m) ((h.cue b e).scalar m)
    pin (c.scalar m) u eq
  rw [Fabric.Op.cut, Fabric.Op.restrict_refl] at k
  exact k


lemma west_follows {d d'} (n : b.Fine) (a : F.pass b d d') (e : Edge F.J) (u) :
    let c := front F b e.x (b.rim K e)
    (h.cans (h.cue b e) b.a _).Follows (h.cans c b.B _)
      (((Q).west e d d').cap (tuner p) e.x)
      (c.amp _ u) (c.amp _ u) := by
  intro c
  exact Ears.Follows.comp _ _ _
    (h.travel_follows D n a e (.inl rfl) c u)
    (Ears.glide_follows _ _ _
      (h.jump_glide D (h.cue b e) n.a_lt_C.le d)
      _ (fun _ => F.g.commute_capAct ..))

private lemma east_glide (n : b.Fine) (e : Edge F.J) (d) :
    let c := front F b e.x (b.rim K e)
    (h.cans c b.a _).Glide (h.cans c b.B _) (c.amp _)
      (((Q).east e d).cap (tuner p) e.x)
      ((S).rise b.C b.C b.B b.C * (S).rise b.a b.C b.C b.C) := by
  intro c
  exact Ears.glide_comp _ _ _ _
    (h.jump_glide D c n.c_lt_B.le d) (h.jump_glide D c n.a_lt_C.le d)


include h

lemma speed (m x) : (F.g.lit m x).Speed :=
  (h.vicinal.pair (Nat.ne_of_lt (Nat.lt_succ_self x))
    (e := 0) le_rfl HasCompactSupport.zero).lxSpeed m

lemma pair (b : Board) (e : Edge F.J) :
    (F.g.venue e.x e.y (b.ribbon K e)).PairGood :=
  h.vicinal.pair (fun h => e.ne (Subtype.ext h)) (side_nonneg K _) (side_compact ..)

private lemma reverse_matrix (n : b.Fine) :
    ((S).rise b.C b.C b.B b.C * (S).rise b.a b.C b.C b.C) *
      ((S).P b.a * (S).U b.B) = (S).B b.B • 1 := by
  have good := Shader.good_ofKit h.wing.under
  rw [←mul_assoc,mul_assoc _ _ ((S).P _)]
  have leg_self : leg p b.C b.C = 1 := Steps.ext fun _ => jump_self ..
  simp only [Shader.rise, leg_self, one_pow, one_smul]
  rw [good.posStep_mul_P (fun _ => n.a_lt_C.le),
    good.posStep_mul_P (fun _ => n.c_lt_B.le),good.P_mul_U]


variable {D}

theorem crossing (g : (F.bench b D).Cool (F.pass b)) (n : b.Fine) :
    (Q).Crossing (F.pass b) where
  east e d m γ := (h.east_button g e d m).lift γ
  block e := by
    have fast := (Shader.good_ofKit h.wing.under).fast_B b.B b.C
    refine ⟨_,fast.nonneg,?_⟩
    intro d d' a
    obtain ⟨v,hv,ker⟩ := musette (x := e.x) F.g h.seated.toCrew (h.grounds.flat (p := p))
      (h.speed ..) ((h.pair b e).lxReg 1)
      (h.cue b e).scalar ((h.cue b e).patch b.a)
      fast (-drip K e.y d)
    refine ⟨v,?_,ker⟩
    intro m x
    let w := (((Q).west e d d').tail (tuner p) e.x).f m
    refine Ears.glide_lift _ _ _ (h.east_glide D n e d') (h.reverse_matrix n)
      m (w x) (w (v.f m x)) (h.west_follows D n a e _ m x.val (v.f m x).val ?_)
    erw [hears,hears]
    exact funext fun i => hv m i x

end Festival.Hyp


end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
