module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Rotation
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Conjugate

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Filter

variable [M : World] [Arith M] [BandRules M] [BandLaw M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp} {b : Model k a t}

attribute [local instance low] ixOf_finite

open Matrix
variable [TurnEnv M] {I : Type} [FrameIx I]

open Classical in
def play (g : Matrix I I (★ ℂ)) (X : Orb b (ixOf I)) : Orb b (ixOf I) :=
  if h : ∃ Y, Sounds (turn g X.raw) Y then h.choose else X

open Classical in
def scale (I : Type) [FrameIx I] (z : ★ ℂ) (X : Orb b (ixOf I)) :=
  play (z • (1 : Matrix I I (★ ℂ))) X

omit [BandLaw M] [TurnEnv M] in
theorem scale_eq (I : Type) [FrameIx I] [DecidableEq I] (z : ★ ℂ) (X : Orb b (ixOf I)) :
    scale I z X = play (z • (1 : Matrix I I (★ ℂ))) X := by
  unfold scale
  rcases Subsingleton.elim (Classical.typeDecidableEq I) ‹DecidableEq I› with rfl
  rfl

variable [Fintype I] [DecidableEq I] {g : Matrix I I (★ ℂ)}

theorem sounds_play (hg : g.det ≠ 0) (X : Orb b (ixOf I)) :
    Sounds (turn g X.raw) (play g X) := by
  have h : ∃ Y : Orb b (ixOf I), Sounds (turn g X.raw) Y :=
    ⟨_, sound b ((TurnEnv.spec b.fit hg _).ok X.sounds.viable)⟩
  rw [play,dite_eq_left h]; exact h.choose_spec

theorem Sounds.turn_sound {x} {X : Orb b (ixOf I)} (hx : Sounds x X) (hg : g.det ≠ 0) :
    Sounds (turn g x) (play g X) := by
  have p := sounds_play hg X
  have q := sound b ((TurnEnv.spec b.fit hg _).ok hx.viable)
  exact (show orb b _ = play g X from le_antisymm
    (toll_zero.mp (by rw [q.toll_eq p,(TurnEnv.spec b.fit hg _).D,← hx.toll_eq X.sounds,toll_self]))
    (toll_zero.mp (by rw [p.toll_eq q,(TurnEnv.spec b.fit hg _).D,← X.sounds.toll_eq hx,toll_self]))) ▸ q

theorem Sounds.turn_inside {x} {X : Orb b (ixOf I)} (hx : Sounds x X) (g : iMat ℂ I I)
    (hg : (asMat ℂ I I g).det ≠ 0) : Sounds (x.play g) (play (asMat ℂ I I g) X) := by
  rw [← TurnEnv.as_play (I:=I) b.fit]
  exact hx.turn_sound hg

theorem Sounds.turn_scale {x} {X : Orb b (ixOf I)} (hx : Sounds x X) {z : ★ ℂ} (hz : z ≠ 0) :
    Sounds (x.scale z) (scale I z X) := by
  rw [← TurnEnv.scalar (I:=I) b.fit,scale_eq]
  exact hx.turn_sound (by simp [hz])

theorem play_one (X : Orb b (ixOf I)) : play (1 : Matrix I I (★ ℂ)) X = X :=
  (sounds_play (by simp) X).uniq (by rw [TurnEnv.one b.fit]; exact X.sounds)

theorem play_mul (hg : g.det ≠ 0) {h : Matrix I I (★ ℂ)} (hh : h.det ≠ 0) (X : Orb b (ixOf I)) :
    play (g*h) X = play g (play h X) := by
  refine (sounds_play (by simp [hg,hh]) X).uniq ?_
  rw [TurnEnv.mul b.fit hg hh]
  exact (sounds_play hh X).turn_sound hg

theorem gap_play (hg : g.det ≠ 0) (X Y : Orb b (ixOf I)) : gap (play g X) (play g Y) = gap X Y := by
  rw [gap_eq,gap_eq,(sounds_play hg X).toll_eq (sounds_play hg Y),(TurnEnv.spec b.fit hg _).D]
  rfl

theorem height_play (hg : g.det ≠ 0) (X : Orb b (ixOf I)) :
    height (play g X) = height X + 2 * zoom (sLog k) (sLog (cnorm g.det)) := by
  rw [(sounds_play hg X).height_eq,(TurnEnv.spec b.fit hg _).len X.sounds.viable,map_add,
    b.good.zoom_width_mul,two_mul,map_add,two_mul]
  rfl

theorem play_mirror [MirrorData M] (hg : g.det ≠ 0) (X : Orb b (ixOf I)) :
    mirror (play g X) = play (g.map star) (mirror X) := by
  refine ((sounds_play hg X).conj).uniq ?_
  rw [(TurnEnv.spec b.fit hg _).conj]
  refine (sounds_mirror X).turn_sound ?_
  rw [show (g.map star).det = starRingEnd _ g.det from ((starRingEnd _).map_det g).symm]
  exact (map_ne_zero _).mpr hg

theorem play_tensor [TensorData M] {J : Type} [FrameIx J] [Fintype J] [DecidableEq J]
    {h : Matrix J J (★ ℂ)} (hg : g.det ≠ 0) (hh : h.det ≠ 0) (X : Orb b (ixOf I)) (Y : Orb b (ixOf J)) :
    play (fromBlocks g 0 0 h) (tensor X Y) = tensor (play g X) (play h Y) := by
  refine ((sounds_tensor X Y).turn_sound (g := fromBlocks g 0 0 h)
    (by rw [det_fromBlocks_zero₂₁]; exact mul_ne_zero hg hh)).uniq ?_
  rw [TurnEnv.tensor b.fit hg hh]
  exact (sounds_play hg X).tensor (sounds_play hh Y)

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
