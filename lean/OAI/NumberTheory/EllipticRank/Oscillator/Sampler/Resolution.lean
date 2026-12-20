module
public import OAI.NumberTheory.EllipticRank.Oscillator.Sampler.Radius

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {B C : Obj.{0}}

/-- Precision scale for the full-sampler theory. -/
@[trop_unfold] abbrev sampleS := QS 1080000

/-- Coarser scale for working with snipped samplers. -/
@[trop_unfold] abbrev snipS := QS 925

namespace Console
open Arena.Pt

variable [Oven V] (c : Console E V) {s t : Draw E B}

private abbrev trim := Qbits 1090000

private theorem tiny (x : WideArrow s) :
    sampleS.Tiny (c.width s (spool-trim)).val := by
  have e := c.fades x (show trim < spool from Qbits_strictMono (by decide))
  rw [← Q_pow_two] at e
  rtrop [c.width_spool x,info_draw (E:=E)]

theorem sample_twins (x : WideArrow s) (y : WideArrow t) (z : Twin s t) :
    (c.sample s).Near sampleS (c.sample t) := by
  have l : trim < spool := Qbits_strictMono (by decide)
  rtrop [c.tiny x,c.tiny y,c.low x x (.refl _) l,c.low x y z l,
    d_triangle (c.sample s) (c.line s (spool-trim) 0) (c.sample t),
    d_comm (c.sample s) (c.line s (spool-trim) 0),d_nonneg (c.sample s) (c.sample t)]

theorem sampled (x : WideArrow s) (h : hH s ≤ Q 922) :
    (c.play snip (samples s)).Near snipS (c.sample s) := by
  have l : snip < spool := Qbits_strictMono (by decide)
  have e := c.fades x l
  rw [← Q_pow_two] at e
  have w : snipS.Tiny (c.width s (spool-snip)).val := by
    rtrop [c.width_spool x]
  have p : (c.line s (spool-snip) 0).Near snipS (c.sample s) := by
    rtrop [c.low x x (.refl _) l, d_nonneg (c.line s (spool-snip) 0) (c.sample s)]
  rw [line,node,show spool-(spool-snip) = snip by standardize with l; omega] at p
  simp_rw [zero_add] at p
  unfold play
  simp_rw [show ∀ j, samples s j = coupons s (2^(spool-snip)*j) by standardize; intro; rfl]
  exact p

theorem sample_mod (x : WideArrow s) {u : Draw E C} (y : WideArrow u) :
    sampleS.Mod ((c.sample s).d (c.sample u)).val := by
  rtrop [c.sample_radius x,c.sample_radius y,info_draw (E:=E),
    d_triangle (c.sample s) c.center (c.sample u),d_comm c.center (c.sample u),
    d_nonneg (c.sample s) (c.sample u)]

omit [Oven V] in
theorem sample_same {u : Draw E C} (h : hSame s u) : c.sample s = c.sample u := by
  unfold sample play; congr 1; funext j
  rw [c.note_same (Y:=coupons u j) (by
    standardize with h; exact ⟨fun _ _ e => h.1 e,fun _ _ e => h.2 e⟩)]
