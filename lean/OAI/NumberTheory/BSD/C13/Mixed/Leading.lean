module

public import OAI.NumberTheory.BSD.C13.Frame.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.Split

variable {J : Scope} (S : Split J)

/-- Candidate leading (quadratic) term under scaling unrestricted variables. -/
def leading (d : Width → ℝ) (w : Width) : ℝ :=
  (d w + d (S.scale (-1) w)) / 2 - d (S.mm w)

structure HasLeading (d : Width → ℝ) : Prop where
  scale_shift {x w} (hx : S.pos x) (hw : S.pos w) (h : S.mm w = S.mm x) :
    ∃ a : ℝ, ∀ t : ℚ,
      d (x + (S.scale t w - S.mm w)) = d x + t * a + (t:ℝ)^2 * S.leading d w
  nonpos {x} (hx : S.pos x) (hu : S.uu x = 0) : S.leading d x ≤ 0

structure HasFlatLeading (T : Width) (d : Width → ℝ) : Prop where
  degree_second {x p} (hx : S.pos x) (ht : S.inTail T x) (hp : EStep J p) :
    d (x+p+p) - 2 * d (x+p) + d x =
      d (S.mm x + S.mm p + S.mm p) - 2 * d (S.mm x + S.mm p) + d (S.mm x)
  affine {x p} (hx : S.pos x) (ht : S.inTail T x) (hp : EStep J p) :
    S.leading d (x+p+p) + S.leading d x = 2 * S.leading d (x+p)

end OAI.NumberTheory.BSD.Split
