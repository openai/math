module

public import OAI.NumberTheory.BSD.C13.Light.Defs
public import OAI.NumberTheory.BSD.C06.LexCut.RWidth
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C13.Casting.Base
public import OAI.NumberTheory.BSD.C03.Slope.Conv

set_option autoImplicit false
@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C13.Amplify
variable {E : Geo} {I : Scope} {A : AC} {ι : Type} {S : Split I}
variable {F : BLex (widthChart E I) A}

/-- Well-behaved ambient data on the paired module.
All diagonal widths in the tail, all center parameters. -/
structure Base (P : Pairs S ι) (T : Width) (α γ : ℚ) (ν r : ℝ) (L : Light S F) :
    Prop where
  threshold : T = S.diag (P.coef (fun _ => α) (fun _ => γ))
  vert : 0 ≤ α
  horiz : 0 ≤ γ
  freq : 0 < ν
  factor : 0 < r
  lam : P.lam = L.lamp.lam
  refs : ∀ i, P.mu i ∈ L.lamp.refs
  lower : ∀ n i, ν ≤ ‖(L.mesh n).point i‖ ^ 2
  good : ∀ W, S.pos W → F.Good W
  rank : ∀ a c, S.inTail T (P.center a c 0) →
    (F.eval (P.center a c 0)).rank = r * S.vol (P.coef a c)
  conserved : ∀ a c, S.inTail T (P.center a c 0) →
    P.Conserved a c (fun W => (F.eval W).mass)
  call : ∀ a c, S.inTail T (P.center a c 0) →
    ∃ b, ∀ t, (F.eval (P.center a c t)).call 0 ≤ b
  slopes : ∀ a c, S.inTail T (P.center a c 0) →
    (F.eval (P.center a c 0)).SlopesGE 0

/-- Well-behaved vanishing cut system. -/
structure Fresh (P : Pairs S ι) (T : Width) (X : F.RCut) : Prop where
  good : ∀ W, S.inTail T W → X.Good W
  conserved : ∀ a c, S.inTail T (P.center a c 0) → P.Conserved a c X.degree

/-- Width centered with constant vertical and horizontal widths. -/
abbrev site (P : Pairs S ι) (a c : ℚ) (t : ι → ℚ) : Width :=
  P.center (fun _ => a) (fun _ => c) t

/-- The sampled stock of a labeled family of vanishing systems. -/
def stock {σ : Type} (cuts : σ → F.RCut) (W : Width) : Casting.Stock A σ where
  obj := F.eval W
  cut i := OrderDual.toDual ((cuts i).eval W)

class API : Prop where
  amplify {E : Geo} {I : Scope} {A : AC} [A.Tensor] [A.Ambient]
    {ι : Type} [Fintype ι] {S : Split I} {F : BLex (widthChart E I) A}
    {P : Pairs S ι} {T : Width} {α γ : ℚ} {ν r : ℝ} {L : Light S F}
    (b : Base P T α γ ν r L)
    {σ : Type} (cuts : σ → F.RCut) (hf : ∀ i, Fresh P T (cuts i))
    {a c a' c' : ℚ} (gain : Gain (Fintype.card ι) ν a c a' c')
    (va : (α:ℝ) < min (a:ℝ) (c/ν)) (vc : γ < c) (t : ι → ℚ) :
    (stock cuts (site P a' c' 0)).Trade (stock cuts (site P a c t)) 2 0

end OAI.NumberTheory.BSD.C13.Amplify
