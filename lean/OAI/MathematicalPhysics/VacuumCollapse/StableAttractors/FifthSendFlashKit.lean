module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlash
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendThreads
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Target

/-!
# Flash properties

Core rules use `flashAux`, i.e., explicit drive argument. Even a flash
not using drive can be found with this method, supplying the zero
drive as done in `flash`.
Caps here are ordinary (before passing to width labels).
The glyph needs no support hypothesis. The main price estimate has
a small loss; sharper polarized statements via the leaf formula.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth

/-- Ordinary label band and cost. Same estimate as for token targets,
but here used in physical labels; basic lemmas in `Token.Target`. -/
abbrev Glyph.Good (x c : ℝ) : (ℋ Glyph) → Prop := Token.Target x c

end Fifth

namespace Ep

open Fifth

variable [Epoch]

/-- Glyph/drive ordinary cap ceiling for the flash kit. -/
abbrev flashTop : ℝ := 0.2 * m

/-- Inputs at common cap `x`: drive cost `p`, glyph cost `c`. -/
structure FlashData (x p c : ℝ) (e : ℋ LF) (d : ℋ Profile) (J : ℋ Glyph) : Prop where
  lo : z ≤ x
  hi : x ≤ flashTop
  lf : LFGood x 1.008 e
  drive : K.Rapid (x - a) p d
  good : Glyph.Good x c J

/-- Transmission estimates for one beam, bias or fast. Drive-linearity
is for the driven row; glyph-linearity in both cases. -/
structure FlashLaw (f : ℋ Fibre) (fast : ℋ Bool) (n : ℋ ℤ) : Prop where
  rapid {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) :
    K.Rapid (x - a) (c + min p 0 - 0.0002) (flashAux e d f fast n J)

  local_zero {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) (w : ℋ (X 3))
      (hJ : ∀ Y : ℋ (X 3), K.Bd (-0.8 * m) (Y - H.val⁻¹ • w) → K.Negl (J Y)) :
    K.Negl (flashAux e d f fast n J w)

  add {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) {c' : ℝ} {J' : ℋ Glyph}
      (hj : Glyph.Good x c' J') :
    K.Similar (flashAux e d f fast n (J + J'))
      (flashAux e d f fast n J + flashAux e d f fast n J')

  smul {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) {α : ℋ ℂ} (ha : K.Modt α) :
    K.Similar (flashAux e d f fast n (α • J))
      (α • flashAux e d f fast n J)

  drive_add {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) {p' : ℝ} {d' : ℋ Profile}
      (hd : K.Rapid (x - a) p' d') (hu : Ev (flashUses f fast = true)) :
    K.Similar (flashAux e (d + d') f fast n J)
      (flashAux e d f fast n J + flashAux e d' f fast n J)

  drive_smul {x p c : ℝ} {e : ℋ LF} {d : ℋ Profile} {J : ℋ Glyph}
      (h : FlashData x p c e d J) {α : ℋ ℂ} (ha : K.Modt α)
      (hu : Ev (flashUses f fast = true)) :
    K.Similar (flashAux e (α • d) f fast n J)
      (α • flashAux e d f fast n J)

  sync {x p c x' p' c' : ℝ} {e e' : ℋ LF} {d d' : ℋ Profile} {J J' : ℋ Glyph}
      (h : FlashData x p c e d J) (h' : FlashData x' p' c' e' d' J')
      {τ : RefTime} (hn : τ.has (mark n))
      (he : τ.Agrees lfView e e') (hd : Ev (flashUses f fast = true) → K.Similar d d')
      (hj : K.Similar J J') :
    K.Similar (flashAux e d f fast n J) (flashAux e' d' f fast (n + τ.epochs) J')

  plots {x p c : ℝ} {e : ℋ (ℝ → LF)} {d : ℋ (ℝ → Profile)} {J : ℋ (ℝ → Glyph)}
      {k : PlotKind}
      (h : ∀ t : ℋ ℝ, K.PlotDom k t → FlashData x p c (e t) (d t) (J t))
      (he : lfView.Plot k e) (hd : K.Plots k d) (hj : K.Plots k J) :
    K.Plots k (fun t => flashAux (e t) (d t) f fast n (J t))

  /-- Flashes with tangential plot structure. -/
  move {x : ℝ} (hx : z ≤ x ∧ x ≤ flashTop)
      {e : ℋ LF} (he : LFGood x 1.008 e)
      {p : ℝ} {d : ℋ Profile} (hd : K.Rapid (x - a) p d)
      {c : ℝ} {J : ℋ (ℝ → Glyph)}
      (hj : ∀ t : ℋ ℝ, K.Bd 0 t → Glyph.Good flashTop c (J t))
      {v : ℋ (X 3)} (hv : K.Fine (x - a) v)
      (hp : K.Plots .arc (fun t y => J t (y + H.val⁻¹ • t • v))) :
    K.Plots .arc (fun t w => flashAux e d f fast n (J t) (w + t • v))

/-- Transmission estimates for all active beams. -/
class FlashKit : Prop where
  law {f : ℋ Fibre} (hf : Ev (f ∈ fibres)) (fast : ℋ Bool) (n : ℋ ℤ) :
    FlashLaw f fast n

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
