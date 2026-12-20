module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Headset
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Dyestuff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater
namespace Run
variable (z : Run)

@[internal,trop_unfold] def loud := z.master * z.n

open Real in
lemma loud_fits [z.toPlayhouse.OffBook] {w : ℝˢ} (small : w ≤ 6 * z.loud) :
    ℙᵖ(2 * exp w < (2:ℝ)^P.dial.k) := by
  have l : w + 2 ≤ z.widthTape * z.n := by trop only [z.tape,z.facts,small]
  pstd with l
  have n : 0 < (P.n : ℝ) := P.stage.n_pos
  rw [Gate.Dial.width,div_mul_cancel₀ _ n.ne'] at l
  rw [←log_lt_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_exp]
  norm_num at l
  linarith only [l, Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

namespace Bench
variable {z} (b : z.Bench)

/-- Box bound on a listener's replayed signals. -/
@[internal] def Tight (w : ℝˢ) (f : z.Via b.R z.String) :=
  ℙᵇ(F.Tight x w f)

lemma tight_mono {w u f} (l : w ≤ u) (h : b.Tight w f) : b.Tight u f := by
  bstd with l h; exact h.mono l

abbrev Short := b.Tight z.loud
abbrev Mild := b.Tight (5 * z.loud)

lemma mild {f} (h : b.Short f) : b.Mild f :=
  b.tight_mono (by trop only [z.facts]) h

variable [z.toPlayhouse.OffBook]

lemma short_spool {k g f} (pr : z.Projects b.x (z.lot k) g)
    (p : Advert.Print f k)
    {a} (h : z.Size (f.width a)) :
    b.Short ((z.spool a).comp g) := by
  have le : (z.n : ℝˢ) * (f.width a - z.fold) ≤ z.loud := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by trop only [z.weather])).trans h.2)
      (by trop only [z.facts])
  apply b.tight_mono le
  have t := z.curtain
  bstd with pr p t; exact (F.released_blend pr p t a).range

lemma tight_diff {w f g} (low : w ≤ 5 * z.loud) (h : b.Tight w f) (k : b.Tight w g) :
    b.Tight (w+1) (f-g) ∧ b.dye (f-g) = b.dye f - b.dye g := by
  have t := z.loud_fits (w := w+1) (by trop only [low,z.facts])
  bstd with h k t; exact F.dye_sub h k t

variable [PrismAPI]

/-- Mild readers of the same pin value match in `Dye`. Their difference
 is pin-zero, thus eventually has silent color, and literal color subtraction
 holds by the box bound. -/
lemma paint_match (s) {f g} (h : b.Mild f) (k : b.Mild g)
    (e : z.C.act f b.a = z.C.act g b.a) :
    b.paint s (b.dye f) = b.paint s (b.dye g) := by
  rw [paint_eq, ←(b.tight_diff le_rfl h k).2]
  exact b.dye_soaked s (by simp [ZeroCue,e])

omit [PrismAPI] in
lemma dye_track {u v A f} (ok : z.cfg.Pass u v A) (h : b.Short f) :
    b.Mild ((z.base.track A).comp f) ∧
    b.dye ((z.base.track A).comp f) = b.belt (z.cfg.vert A) (b.dye f) := by
  have lo : z.loud + (NF.ht A + 2*z.cfg.overhead) ≤ 5*z.loud := by
    have h' := ok.covers
    unfold Params.ht at h'
    trop only [ok.left,ok.right,h',z.facts]
  have t := z.loud_fits (lo.trans (by trop only [z.facts]))
  rw [←z.motor.strut_table ok.ok,z.panel_strut]
  refine And.imp (b.tight_mono lo) id ?_
  have p := ok.ok
  bstd with p h t
  exact F.dye_track h p t
