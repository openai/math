module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Measurement

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Filter ValuedLattice

variable [M : World] [Arith M] [BandRules M]

abbrev boardGap {ρ : ★ ℝ} {b : ValuedLattice ρ} {A : Wire} (x y : b.Obj A) := gap x y

open Matrix in
/-- The full-pad calculus, with dictionary to raw rolls.
Use namespace functions (implicit `b`), not the underscore-suffixed fields. -/
structure PadCalculus (k : ★ ℝ) (a : ★ Arena) (t : Temp) extends RegisterModel (sLog k) a t where
  huge_k : Huge k
  Orb (I : Type) [FrameIx I] [Finite I] : Type 1
  [orbLattice {I : Type} [FrameIx I] [Finite I] : Lattice (Orb I)]
  [orbTally {I : Type} [FrameIx I] [Finite I] : ValuedOrder (Orb I)]
  [orbExists {I : Type} [FrameIx I] [Finite I] : Nonempty (Orb I)]
  Sound {I : Type} [FrameIx I] [Finite I] (x : Roll a t (ixOf I)) (X : Orb I) : Prop
  band_ {I : Type} [FrameIx I] [Finite I] (K : Band) (X : Orb I) : toRegisterModel.toValuedLattice.Obj (K.line I)
  tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : Orb I) (Y : Orb J) : Orb (I ⊕ J)
  stack_ {I : Type} [FrameIx I] [Finite I] (X : I → Orb Unit) : Orb I
  play_ {I : Type} [FrameIx I] [Finite I] (g : Matrix I I (★ ℂ)) (X : Orb I) : Orb I
  conj_ {I : Type} [FrameIx I] [Finite I] (X : Orb I) : Orb I
  scale_ {I : Type} [FrameIx I] [Finite I] (z : ★ ℂ) (X : Orb I) : Orb I

  restrict_band_ {I : Type} [FrameIx I] [Finite I] {J K : Band} (le : K ≤ J) (X : Orb I) :
    restrict K (band_ J X) = band_ K X
  eventually_gap_ {I : Type} [FrameIx I] [Finite I] (X Y : Orb I) :
    ∀ᶠ K in atTop, boardGap (band_ K X) (band_ K Y) = gap X Y
  band_tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (K : Band) (X : Orb I) (Y : Orb J) :
    band_ K (tensor_ X Y) = pair (band_ K X) (band_ K Y)
  ht_tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : Orb I) (Y : Orb J) : ht (tensor_ X Y) = ht X + ht Y
  band_stack_ {I : Type} [FrameIx I] [Fintype I] (K : Band) (X : I → Orb Unit) :
    band_ K (stack_ X) = rack (fun i => band_ K (X i))
  ht_stack_ {I : Type} [FrameIx I] [Fintype I] (X : I → Orb Unit) : ht (stack_ X) = ∑ i, ht (X i)

  play_one_ {I : Type} [FrameIx I] [Finite I] [DecidableEq I] (X : Orb I) : play_ 1 X = X
  play_mul_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g h : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (X : Orb I) : play_ (g*h) X = play_ g (play_ h X)
  gap_play_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X Y : Orb I) :
    gap (play_ g X) (play_ g Y) = gap X Y
  ht_play_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : Orb I) :
    ht (play_ g X) = ht X + 2 * zoom (sLog k) (sLog (cnorm g.det))
  play_tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {g : Matrix I I (★ ℂ)} {h : Matrix J J (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (X : Orb I) (Y : Orb J) :
    play_ (fromBlocks g 0 0 h) (tensor_ X Y) = tensor_ (play_ g X) (play_ h Y)
  band_integral_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] (K : Band) {g : Matrix I I (★ ℤ)} (hg : IsUnit g.det)
      (X : Orb I) :
    band_ K (play_ (g.map (algebraMap (★ ℤ) (★ ℂ))) X) = push (K.zMap g) (band_ K X)

  band_conj_ (K : Band) (I : Type) [FrameIx I] [Finite I] :
    ∃ f : Hom (K.line I) (K.line I), f.Bij ∧
      ∀ X : Orb I, band_ K (conj_ X) = push f (band_ K X)
  conj_conj_ {I : Type} [FrameIx I] [Finite I] (X : Orb I) : conj_ (conj_ X) = X
  ht_conj_ {I : Type} [FrameIx I] [Finite I] (X : Orb I) : ht (conj_ X) = ht X
  conj_play_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : Orb I) :
    conj_ (play_ g X) = play_ (g.map star) (conj_ X)
  conj_tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : Orb I) (Y : Orb J) :
    conj_ (tensor_ X Y) = tensor_ (conj_ X) (conj_ Y)

  scale_eq_play_ {I : Type} [FrameIx I] [Finite I] [DecidableEq I] (z : ★ ℂ) (X : Orb I) : scale_ z X = play_ (z • 1) X
  scale_le_ {I : Type} [FrameIx I] [Finite I] {z : ★ ℂ} (ne : z ≠ 0) (h : Subpower k (cnorm z)) (X : Orb I) :
    scale_ z X ≤ X
  band_scale_two_ {I : Type} [FrameIx I] [Finite I] (K : Band) (j : ★ ℤ) (X : Orb I) :
    band_ K (scale_ (2 ^ j : ★ ℝ) X) =
      pull (Band.rise (ixOf I) K (K.shift j)) (band_ (K.shift j) X)

  sound_for (I : Type) [FrameIx I] [Finite I] {x : Roll a t (ixOf I)} (h : x.Viable) :
    ∃ X : Orb I, Sound x X
  sound_exists_ {I : Type} [FrameIx I] [Finite I] (X : Orb I) : ∃ x, Sound x X
  sound_viable_ {I : Type} [FrameIx I] [Finite I] {x} {X : Orb I} (hx : Sound x X) : x.Viable
  sound_ht_ {I : Type} [FrameIx I] [Finite I] {x} {X : Orb I} (hx : Sound x X) : ht X = zoom (t.unit (sLog k)) x.length
  sound_gap_ {I : Type} [FrameIx I] [Finite I] {x y} {X Y : Orb I} (hx : Sound x X) (hy : Sound y Y) :
    gap X Y = zoom (t.unit (sLog k)) (x.D y)
  sound_band_ {I : Type} [FrameIx I] [Finite I] {x} {X : Orb I} (hx : Sound x X) (K : Band) :
    toRegisterModel.Rep (x.band K) (band_ K X)
  sound_near_ {I : Type} [FrameIx I] [Finite I] {x y} {X : Orb I} (hx : Sound x X) (hy : Sound y X) :
    x.Near (sLog k) y
  sound_band_eq_ {I : Type} [FrameIx I] [Finite I] {x y} {X Y : Orb I} (hx : Sound x X) (hy : Sound y Y)
      (h : x.Near (sLog k) y) {K : Band} (bd : K.Bounded (sLog k)) :
    band_ K X = band_ K Y
  sound_low_ {I : Type} [FrameIx I] [Finite I] {x y} {X Y : Orb I} (hx : Sound x X) (hy : Sound y Y) :
    Sound (x.low y) (X ⊓ Y)
  sound_high_ {I : Type} [FrameIx I] [Finite I] {x y} {X Y : Orb I} (hx : Sound x X) (hy : Sound y Y) :
    Sound (x.high y) (X ⊔ Y)
  sound_tensor_ {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] {x y} {X : Orb I} {Y : Orb J} (hx : Sound x X) (hy : Sound y Y) :
    Sound (x.tensor y) (tensor_ X Y)
  sound_stack_ {I : Type} [FrameIx I] [Finite I] (x : Files a t (ixOf I)) (X : I → Orb Unit)
      (hx : ∀ i, Sound (x (toIx I i)) (X i)) :
    Sound x.stack (stack_ X)
  sound_conj_ {I : Type} [FrameIx I] [Finite I] {x} {X : Orb I} (hx : Sound x X) : Sound x.conj (conj_ X)
  sound_play_ {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {x} {X : Orb I} (hx : Sound x X) (g : iMat ℂ I I)
      (hg : (asMat ℂ I I g).det ≠ 0) :
    Sound (x.play g) (play_ (asMat ℂ I I g) X)
  sound_scale_ {I : Type} [FrameIx I] [Finite I] {x} {X : Orb I} (hx : Sound x X) {z : ★ ℂ} (ne : z ≠ 0) :
    Sound (x.scale z) (scale_ z X)
  sound_hub_ {I : Type} [FrameIx I] [Finite I] {u : Belt a t (ixOf I)} (tight : u.Tight) (X : CircleFactor → Orb I)
      (hx : ∀ w, Sound (u w) (X w)) :
    ∃ X₀ : Orb I, Sound u.hub X₀ ∧
      ∃ᶠ K in atTop, toRegisterModel.Centers (fun w => band_ K (X w)) (band_ K X₀)

attribute [instance] PadCalculus.orbLattice PadCalculus.orbTally PadCalculus.orbExists

namespace PadCalculus
open Matrix
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : PadCalculus k a t}

def band {I : Type} [FrameIx I] [Finite I] (K : Band) (X : b.Orb I) : b.Obj (K.line I) :=
  b.band_ K X

def tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : b.Orb I) (Y : b.Orb J) : b.Orb (I ⊕ J) :=
  b.tensor_ X Y

def stack {I : Type} [FrameIx I] [Finite I] (X : I → b.Orb Unit) : b.Orb I :=
  b.stack_ X

def play {I : Type} [FrameIx I] [Finite I] (g : Matrix I I (★ ℂ)) (X : b.Orb I) : b.Orb I :=
  b.play_ g X

def conj {I : Type} [FrameIx I] [Finite I] (X : b.Orb I) : b.Orb I :=
  b.conj_ X

def scale {I : Type} [FrameIx I] [Finite I] (z : ★ ℂ) (X : b.Orb I) : b.Orb I :=
  b.scale_ z X

theorem restrict_band {I : Type} [FrameIx I] [Finite I] {J K : Band} (le : K ≤ J) (X : b.Orb I) :
    restrict K (band J X) = band K X :=
  b.restrict_band_ le X

theorem eventually_gap {I : Type} [FrameIx I] [Finite I] (X Y : b.Orb I) :
    ∀ᶠ K in atTop, gap (band K X) (band K Y) = gap X Y :=
  b.eventually_gap_ X Y

-- `ValuedOrder.ht` filling in ambient World from context.
scoped notation "tally" => (@ValuedOrder.ht inferInstance inferInstance _ inferInstance inferInstance)
@[simp] theorem band_tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (K : Band) (X : b.Orb I) (Y : b.Orb J) :
    band K (tensor X Y) = pair (band K X) (band K Y) :=
  b.band_tensor_ K X Y

@[simp] theorem ht_tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : b.Orb I) (Y : b.Orb J) : tally (tensor X Y) = tally X + tally Y :=
  b.ht_tensor_ X Y

theorem band_stack {I : Type} [FrameIx I] [Fintype I] (K : Band) (X : I → b.Orb Unit) :
    band K (stack X) = rack (fun i => band K (X i)) :=
  b.band_stack_ K X

theorem ht_stack {I : Type} [FrameIx I] [Fintype I] (X : I → b.Orb Unit) : tally (stack X) = ∑ i, tally (X i) :=
  b.ht_stack_ X

@[simp] theorem play_one {I : Type} [FrameIx I] [Finite I] [DecidableEq I] (X : b.Orb I) : play 1 X = X :=
  b.play_one_ X

theorem play_mul {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g h : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (X : b.Orb I) : play (g*h) X = play g (play h X) :=
  b.play_mul_ hg hh X

theorem gap_play {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X Y : b.Orb I) :
    gap (play g X) (play g Y) = gap X Y :=
  b.gap_play_ hg X Y

theorem ht_play {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : b.Orb I) :
    tally (play g X) = tally X + 2 * zoom (sLog k) (sLog (cnorm g.det)) :=
  b.ht_play_ hg X

theorem play_tensor {I J : Type} [FrameIx I] [FrameIx J] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {g : Matrix I I (★ ℂ)} {h : Matrix J J (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
      (X : b.Orb I) (Y : b.Orb J) :
    play (fromBlocks g 0 0 h) (tensor X Y) = tensor (play g X) (play h Y) :=
  b.play_tensor_ hg hh X Y

theorem band_integral {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] (K : Band) {g : Matrix I I (★ ℤ)} (hg : IsUnit g.det)
      (X : b.Orb I) :
    band K (play (g.map (algebraMap (★ ℤ) (★ ℂ))) X) = push (K.zMap g) (band K X) :=
  b.band_integral_ K hg X

theorem band_conj (b : PadCalculus k a t) (K : Band) (I : Type) [FrameIx I] [Finite I] :
    ∃ f : Hom (K.line I) (K.line I), f.Bij ∧
      ∀ X : b.Orb I, band K (conj X) = push f (band K X) :=
  b.band_conj_ K I

@[simp] theorem conj_conj {I : Type} [FrameIx I] [Finite I] (X : b.Orb I) : conj (conj X) = X :=
  b.conj_conj_ X

@[simp] theorem ht_conj {I : Type} [FrameIx I] [Finite I] (X : b.Orb I) : tally (conj X) = tally X :=
  b.ht_conj_ X

theorem conj_play {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)} (hg : g.det ≠ 0) (X : b.Orb I) :
    conj (play g X) = play (g.map star) (conj X) :=
  b.conj_play_ hg X

@[simp] theorem conj_tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] (X : b.Orb I) (Y : b.Orb J) :
    conj (tensor X Y) = tensor (conj X) (conj Y) :=
  b.conj_tensor_ X Y

theorem scale_eq_play {I : Type} [FrameIx I] [Finite I] [DecidableEq I] (z : ★ ℂ) (X : b.Orb I) : scale z X = play (z • 1) X :=
  b.scale_eq_play_ z X

theorem scale_le {I : Type} [FrameIx I] [Finite I] {z : ★ ℂ} (ne : z ≠ 0) (h : Subpower k (cnorm z)) (X : b.Orb I) :
    scale z X ≤ X :=
  b.scale_le_ ne h X

theorem band_scale_two {I : Type} [FrameIx I] [Finite I] (K : Band) (j : ★ ℤ) (X : b.Orb I) :
    band K (scale (2 ^ j : ★ ℝ) X) =
      pull (Band.rise (ixOf I) K (K.shift j)) (band (K.shift j) X) :=
  b.band_scale_two_ K j X

theorem sound_exists {I : Type} [FrameIx I] [Finite I] (X : b.Orb I) : ∃ x, b.Sound x X :=
  b.sound_exists_ X

theorem Sound.viable {I : Type} [FrameIx I] [Finite I] {x} {X : b.Orb I} (hx : b.Sound x X) : x.Viable :=
  b.sound_viable_ hx

theorem Sound.ht {I : Type} [FrameIx I] [Finite I] {x} {X : b.Orb I} (hx : b.Sound x X) : tally X = zoom (t.unit (sLog k)) x.length :=
  b.sound_ht_ hx

theorem Sound.gap {I : Type} [FrameIx I] [Finite I] {x y} {X Y : b.Orb I} (hx : b.Sound x X) (hy : b.Sound y Y) :
    gap X Y = zoom (t.unit (sLog k)) (x.D y) :=
  b.sound_gap_ hx hy

theorem Sound.band {I : Type} [FrameIx I] [Finite I] {x} {X : b.Orb I} (hx : b.Sound x X) (K : Band) :
    b.toRegisterModel.Rep (x.band K) (band K X) :=
  b.sound_band_ hx K

theorem Sound.near {I : Type} [FrameIx I] [Finite I] {x y} {X : b.Orb I} (hx : b.Sound x X) (hy : b.Sound y X) :
    x.Near (sLog k) y :=
  b.sound_near_ hx hy

theorem Sound.band_eq {I : Type} [FrameIx I] [Finite I] {x y} {X Y : b.Orb I} (hx : b.Sound x X) (hy : b.Sound y Y)
      (h : x.Near (sLog k) y) {K : Band} (bd : K.Bounded (sLog k)) :
    PadCalculus.band K X = PadCalculus.band K Y :=
  b.sound_band_eq_ hx hy h bd

theorem Sound.low {I : Type} [FrameIx I] [Finite I] {x y} {X Y : b.Orb I} (hx : b.Sound x X) (hy : b.Sound y Y) :
    b.Sound (x.low y) (X ⊓ Y) :=
  b.sound_low_ hx hy

theorem Sound.high {I : Type} [FrameIx I] [Finite I] {x y} {X Y : b.Orb I} (hx : b.Sound x X) (hy : b.Sound y Y) :
    b.Sound (x.high y) (X ⊔ Y) :=
  b.sound_high_ hx hy

theorem Sound.tensor {I J : Type} [FrameIx I] [FrameIx J] [Finite I] [Finite J] {x y} {X : b.Orb I} {Y : b.Orb J} (hx : b.Sound x X) (hy : b.Sound y Y) :
    b.Sound (x.tensor y) (tensor X Y) :=
  b.sound_tensor_ hx hy

theorem sound_stack {I : Type} [FrameIx I] [Finite I] (x : Files a t (ixOf I)) (X : I → b.Orb Unit)
      (hx : ∀ i, b.Sound (x (toIx I i)) (X i)) :
    b.Sound x.stack (stack X) :=
  b.sound_stack_ x X hx

theorem Sound.conj {I : Type} [FrameIx I] [Finite I] {x} {X : b.Orb I} (hx : b.Sound x X) : b.Sound x.conj (conj X) :=
  b.sound_conj_ hx

theorem Sound.play {I : Type} [FrameIx I] [Fintype I] [DecidableEq I] {x} {X : b.Orb I} (hx : b.Sound x X) (g : iMat ℂ I I)
      (hg : (asMat ℂ I I g).det ≠ 0) :
    b.Sound (x.play g) (play (asMat ℂ I I g) X) :=
  b.sound_play_ hx g hg

theorem Sound.scale {I : Type} [FrameIx I] [Finite I] {x} {X : b.Orb I} (hx : b.Sound x X) {z : ★ ℂ} (ne : z ≠ 0) :
    b.Sound (x.scale z) (scale z X) :=
  b.sound_scale_ hx ne

theorem sound_hub {I : Type} [FrameIx I] [Finite I] {u : Belt a t (ixOf I)} (tight : u.Tight) (X : CircleFactor → b.Orb I)
      (hx : ∀ w, b.Sound (u w) (X w)) :
    ∃ X₀ : b.Orb I, b.Sound u.hub X₀ ∧
      ∃ᶠ K in atTop, b.toRegisterModel.Centers (fun w => band K (X w)) (band K X₀) :=
  b.sound_hub_ tight X hx

end PadCalculus

end OAI.AlgebraicGeometry.ZilberPink.Grid
