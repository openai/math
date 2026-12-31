module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Voice
public import OAI.NumberTheory.Langlands.BlochKato.SR.Finale
public import OAI.NumberTheory.Langlands.BlochKato.SR.Storm

/-!
# Endpoint solo

SR §26, new endpoint assay. Direct saturation of Dmarker using a big vertical
leg load and stakes for leakage.

The first row reads Dmarker and is the desired horizontal gauge.
The second is a leg prescription, adding a private marker. The third
is C plus an auxiliary stake-level marker.

The vocabulary describes:

* The posters and ray target.
* `Solo.Score`: plays (flat differentiability and ordinary derivative
  table) and estimates at a point. The private leg marker has high
  discrepancy; so does the auxiliary.
* `Sky.Cue`: the endpoint score achievable with chosen parameters.
* `Sky.Lead`: storm conclusion, from scores via the assay.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Langlands

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

/-- One D marker -/
abbrev Screen.spotlight (T : Screen B S) (o : Bool) (l : Fin 20) : T.R :=
  centerKit n T.top o l

/-- Horizontal gauge for a single marker kit. -/
def Venue.cantus (A : Venue T) (o : Bool) (l : Fin 20) (α : ℝ) :
    Brush T (T.reg · (T.spotlight o l)) :=
  fun i g => Tone.single (A := (T.reg i _).lab)
    (fun x => blockRead (B := B) (A.read o i g) x.1 + x.2) α

/-- Unit-normalized axis score. -/
def Arena.flame (A : Arena T) (o : Bool) (l : Fin 20) (α : ℝ)
    (x : A.g.X (T.spotlight o l)) :=
  A.axis o (A.cantus o l α) x / α

namespace Render

variable (r : Render a)

/-- Rows for a phase-pair target. -/
abbrev Row := ∀ i : T.I, r.A.Face i → r.full i → T.Block i

abbrev channel (i : T.I) (tag : r.Tag) (x : r.full i) : T.Block i := fun e => x.2 (tag,e)

/-- A row indexed by the vertical reading label. -/
def cRow (tag : r.Tag) : r.Row :=
  fun i z x => r.channel i tag x +
    blockRead (B := B) (r.A.read (!r.o) i (T.mark i z.2)) x.1.1

def dRow (tag : r.Tag) : r.Row :=
  fun i z x => r.channel i tag x +
    blockRead (B := B) (r.A.read r.o i (T.mark i z.1)) x.1.1

/-- Heat three rows jointly (D,C,leg). -/
def triad (d c j : r.Row) (w : ℝ) : r.Ray :=
  fun i z => Tone.single (fun x => (d i z x, c i z x, j i z x)) w

end Render

/-- One endpoint performance. -/
structure Solo (T : Screen B S) where
  A : Arena T
  o : Bool
  l : Fin 20
  α : ℝ
  t : ℝ
  h : Harvest T.music true t
  privateLog : ℝ
  auxLog : ℝ
  fill : unitInterval

namespace Solo

variable (s : Solo T)

def ray := s.α / s.t

abbrev kit := T.spotlight s.o s.l

/-- Relative reading. -/
def read (i : T.I) (g : T.Label i) (x : T.plus i s.kit) : T.Block i :=
  T.tilde i s.o g x.1.1 + x.1.2 + x.2

abbrev poster : Poster s.A s.o s.kit s.h where
  fill := s.fill
  axis := s.A.cantus s.o s.l s.α
  leg i g := Tone.single (s.read i g) 1
  meter := ⟨s.o, .central _, 1, s.privateLog⟩
  extra := { Id := Unit, meter := fun _ => ⟨!s.o, .central _, 1, s.auxLog⟩ }

variable (N : ℕ+)

abbrev r := s.poster.run N

abbrev C : (s.r N).Tag := (s.r N).aux ()

abbrev ν (j : s.h.I) : (s.r N).Tag := (s.r N).priv j

def dRow : (s.r N).Row :=
  fun i z x => blockRead (B := B) (s.A.read s.o i (T.mark i z.1)) x.1.1 + x.1.2

abbrev cRow := (s.r N).cRow (s.C N)

def rRow (j : s.h.I) : (s.r N).Row :=
  fun i z x => s.read i (T.record i (s.A.pose (s.h.core j) i z))
    ((s.r N).take i (s.ν N j) x)

def target (j : s.h.I) : (s.r N).Ray :=
  (s.r N).triad (s.dRow N) (s.cRow N) (s.rRow N j) (2*s.α)

abbrev echo (j : s.h.I) := s.poster.echoLeg N s.ray j

abbrev voice (j : s.h.I) := (s.r N).shout (s.h.core j) s.ray (s.target N j)

structure Score (δ : ℝ) (x : s.A.g.X s.kit) (u : T.Rep s.kit) : Prop where
  plays : s.poster.Plays N s.ray x u
  loud (j) : (s.r N).Loud (s.h.core j) s.ray (s.target N j) u
  discrepancy (j) :
    (2*s.α - δ) * (s.h.core j).area ≤
      (s.voice N j).grad u (s.ν N j) - (s.echo N j).grad u (s.ν N j)
  aux :
    (2*s.α - δ) * s.h.yield ≤ ∑ j, (s.voice N j).grad u (s.C N)
  unused j k : (s.voice N j).grad u ((s.r N).stake true k) = 0

/-- Vertical leak penalty (in gain units *before dividing by ray
or multiplying by core volume*). -/
def tax (x : s.A.g.X s.kit) : ℝ :=
  (s.ray * s.A.s.d)^2 *
    ∑ j : Fin (s.A.s.K+1), s.A.s.π j.val * s.A.leak (!s.o) x (5*j.val)

structure Concert (R δ : ℝ) : Prop where
  room : s.A.toVenue.HasRoom s.h
  contact j z : z ∈ (s.h.core j).band → s.ray * Age.u z ≤ 1
  penalty x : dist x (s.A.g.o _) ≤ 2*R → s.tax x ≤ δ
  score : s.poster.edit.Valid →
    ∀ (N : ℕ+) x, dist x (s.A.g.o _) ≤ 2*R →
      ∀ u, s.A.Sees x u → s.Score N δ x u

end Solo

namespace Sky

variable (Y : Sky T)

/-- Endpoints: the achievable scores. -/
def Cue : Prop :=
  ∀ o l α, 0 < α → ∀ R, 0 < R → ∀ δ, 0 < δ →
    ∃ t, 0 < t ∧ ∃ cut L, ∀ h : Harvest T.music true t,
      h.belt.hi ≤ -cut → L ≤ h.yield →
        ∃ b c, ∀ᶠ p in Y.U.f, ∀ fill,
          Solo.Concert ⟨Y.A p, o, l, α, t, h, b, c, fill⟩ R δ

def Lead : Prop :=
  ∀ o l α, 0 < α → ∀ ε, 0 < ε → ε ≤ 1/4 → ∀ R, 0 < R →
    ∃ a b, 0 < a ∧ 0 < b ∧ a * bound n m + b * bound n m ≤ ε ∧
      ∀ᶠ p in Y.U.f,
        let A := Y.A p
        Squall ((A.G o).d _) (A.g.o _) (A.flame o l α) a b ε R

end Sky

end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Tightness duet

SR §34, changing campaign layout and terminal charging to suit
the single-core method of SR here.

Like `Solo`, this file describes the posters, target tone(s), and
achievable flat derivative scores (`Sky.Chorus`) as input to
the assay.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

def refrain (d : ℝ) := 19 * d / 20

/-- A tightness performance. -/
structure Duet (T : Screen B S) where
  A : Arena T
  o : Bool
  h : Harvest T.music false (refrain T.d)
  τ : ℝ

namespace Duet

variable (s : Duet T)

def shade : Shade T.top :=
  (Shade.nat (min B.d T.top) (min_le_right ..)).turn (!s.o)

def read (i : T.I) (g : T.Label i) (x : T.plus i T.nil) : T.Block i :=
  x.2 + T.twist i false B.d g • T.O i s.o g x.1.1

abbrev poster : Poster s.A s.o T.nil s.h where
  fill := 0
  axis := 0
  leg i g := Tone.single (s.read i g) 1
  meter := ⟨!s.o, s.shade, 1, s.τ⟩
  extra := Padding.none _

variable (N : ℕ+)

abbrev r := s.poster.run N
abbrev ν (j : s.h.I) : (s.r N).Tag := (s.r N).priv j
abbrev D (d : (s.r N).Stake) := (s.r N).stake false d
abbrev C (c : (s.r N).Stake) := (s.r N).stake true c

abbrev dRow (d) := (s.r N).dRow (s.D N d)
abbrev cRow (c) := (s.r N).cRow (s.C N c)

def rRow (j : s.h.I) : (s.r N).Row :=
  fun i z x => s.read i (T.record i (s.A.pose (s.h.core j) i z))
    ((s.r N).take i (s.ν N j) x)

/-- Target for a specified D and C stake. This is the same target whichever
stake(s) were selected by tickets. -/
def target (j : s.h.I) (d c : (s.r N).Stake) : (s.r N).Ray :=
  (s.r N).triad (s.dRow N d) (s.cRow N c) (s.rRow N j) (refrain T.d)

abbrev voice (j : s.h.I) (d c : (s.r N).Stake) := (s.r N).shout (s.h.core j) (1/2) (s.target N j d c)

abbrev solo (j) := (s.r N).song (s.h.pod j).f j

abbrev seat := s.A.g.o T.nil

/-- Losses in temperature units (total response shortfalls). -/
def loss (u : T.Rep T.nil) (j : s.h.I) (d c : (s.r N).Stake) (b : Bool) : ℝ :=
  (s.h.core j).area * refrain T.d -
    (s.voice N j d c).grad u (if b then s.C N c else s.D N d)

structure Score (B' : ℝ) (u : T.Rep T.nil) : Prop where
  plays : s.poster.Plays N (1/2) s.seat u
  loud j d c : (s.r N).Loud (s.h.core j) (1/2) (s.target N j d c) u
  spectral :
    ∑ j, (‖T.music.M.vec (s.h.pod j).f‖ ^ 2 - (s.solo N j).grad u (s.ν N j)) ≤ 1

  loss_nonneg j d c b : 0 ≤ s.loss N u j d c b
  absorption (j) (d c : (s.r N).Stake) : d.1.val ≤ c.1.val + 1 →
    s.loss N u j d c true ≤
      s.loss N u j d c false / 1000 +
      (s.h.core j).area * B' * Real.exp (-10 * c.1.val)

structure Concert (B' : ℝ) : Prop where
  room : s.A.toVenue.HasRoom s.h
  contact j z : z ∈ (s.h.core j).band → 1 ≤ (1/2) * Age.u z
  slope : s.poster.edit.Valid →
    ((s.A.edited s.o s.poster.edit).mix 1 1).SlopeLe s.seat (2 * bound n m + 1)
  score : s.poster.edit.Valid →
    ∀ (N : ℕ+) u, s.A.Sees s.seat u → s.Score N B' u

end Duet

namespace Sky

variable (Y : Sky T)

/-- Smoothness of stake response and the achievable scores. -/
structure Chorus : Prop where
  smooth p o r : DifferentiableAt ℝ ((Y.A p).J o ((Y.A p).g.o T.nil)) r
  nonneg p o r : 0 ≤ (Y.A p).leak o ((Y.A p).g.o T.nil) r
  boundary :
    ∃ cut, ∀ o (h : Harvest T.music false (refrain T.d)),
      cut ≤ h.belt.lo → ∃ τ B', 0 ≤ B' ∧
        ∀ᶠ p in Y.U.f, Duet.Concert ⟨Y.A p, o, h, τ⟩ B'

end Sky

/-- The two assay steps we need. -/
def Solist : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {Y : Sky T},
    Y.Ready → (Y.Cue → Y.Lead) ∧ (Y.Chorus → Y.Tight)

end OAI.NumberTheory.Langlands.BlochKato.SR
