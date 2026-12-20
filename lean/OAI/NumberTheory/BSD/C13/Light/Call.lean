module

public import OAI.NumberTheory.BSD.C13.Light.CallMono
public import OAI.NumberTheory.BSD.AG.Marks.Bridge
public import OAI.NumberTheory.BSD.AG.Grade.API
import OAI.NumberTheory.BSD.C06.Lex.WidthAct
import OAI.NumberTheory.BSD.C06.Lex.SquareChain
import OAI.NumberTheory.BSD.C03.Slope.PencilCall
import OAI.NumberTheory.BSD.C03.Degree

/-!
# Call convexity and mass affinity on pencil steps

For BSD. Together with monotonicity (reexported).
-/

public section

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR AG

variable [EncodeAPI] [stage.GradeAPI]
variable {E : Geo} {J : Scope} {A : AC}
variable (F : BLex (widthChart E J) A)
variable {x y z p : Width} {s t : MarkVal}

lemma mass_affine_of_acyclic [MarkAPI] (hx : F.IsAcyclic x) (hp : SquareStep J p) :
    2 * (F.eval (x+p)).mass = (F.eval x).mass + (F.eval (x+p+p)).mass := by
  obtain ⟨s,hs,t,ht,nb⟩ := hp.pencil E
  have h := A.degree_short (F.over.short_pencil hx.over hp.good hp.good hs ht nb)
  rw [A.degree_prod] at h
  rw [two_mul]
  exact h.symm

lemma Good.mass_affine [MarkAPI] {F : BLex (widthChart E J) A}
    (hx : F.Good x) (hp : SquareStep J p) :
    2 * (F.eval (x+p)).mass = (F.eval x).mass + (F.eval (x+p+p)).mass :=
  F.mass_affine_of_acyclic hx.isAcyclic hp

lemma callOn_pencil
    {X : (F.eval x).Cut} {Y : (F.eval y).Cut} {Z : (F.eval z).Cut}
    (hp : GoodWidthIn J p) (hxy : y = x+p) (hyz : z = y+p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hx : ∀ u, F.gen.act x y s u ∈ Y → F.gen.act x y t u ∈ Y → u ∈ X)
    (hs' : (F.gen.act y z s).map Y ≤ Z)
    (ht' : (F.gen.act y z t).map Y ≤ Z)
    (r : ℝ) :
    2 * (F.eval y).D.callOn Y r ≤ (F.eval x).D.callOn X r + (F.eval z).D.callOn Z r := by
  refine AC.Bundle.callOn_pencil (F.act x y s) (F.act x y t)
    (F.act y z (-t)) (F.act y z s) ?_ hx ?_ hs' r
  · subst y z
    exact F.over.lExact_pencil x hp hp hs ht nb
  · rw [F.act_fiber, F.gen.act_neg]
    exact Obj.Hom.map_le.mpr fun _ hu => Z.neg_mem (Obj.Hom.map_le.mp ht' hu)

lemma price_pencil
    {X : (F.eval x).Cut} {Y : (F.eval y).Cut} {Z : (F.eval z).Cut}
    (hp : GoodWidthIn J p) (hxy : y = x+p) (hyz : z = y+p)
    (hs : s ∈ marks E p) (ht : t ∈ marks E p) (nb : NoBase s t)
    (hx : ∀ u, F.gen.act x y s u ∈ Y → F.gen.act x y t u ∈ Y → u ∈ X)
    (hs' : (F.gen.act y z s).map Y ≤ Z)
    (ht' : (F.gen.act y z t).map Y ≤ Z)
    (gx : (F.eval x).Good X) (gy : (F.eval y).Good Y) (gz : (F.eval z).Good Z)
    (hl : 2 * len Y = len X + len Z) :
    2 * (F.eval y).price Y ≤ (F.eval x).price X + (F.eval z).price Z :=
  AC.Bundle.price_pencil_of_callOn gx gz gy hl (F.callOn_pencil hp hxy hyz hs ht nb hx hs' ht')

variable [MarkAPI] [LexLength]

lemma callOn_convex (X : F.gen.Cut) (hx : GoodWidthIn J x) (hp : SquareStep J p) (r : ℝ) :
    2 * (F.eval (x+p)).D.callOn (X.eval (x+p)) r ≤
      (F.eval x).D.callOn (X.eval x) r + (F.eval (x+p+p)).D.callOn (X.eval (x+p+p)) r := by
  obtain ⟨s,hs,t,ht,nb⟩ := hp.pencil E
  exact F.callOn_pencil hp.good rfl rfl hs ht nb
    (fun _ => X.mem_of_pencil hx (hx.add hp.good) rfl hs ht nb)
    (X.act_map_le ..) (X.act_map_le ..) r

lemma call_convex (hx : GoodWidthIn J x) (hp : SquareStep J p) (r : ℝ) :
    2 * (F.eval (x+p)).call r ≤ (F.eval x).call r + (F.eval (x+p+p)).call r :=
  F.callOn_convex ⊤ hx hp r

namespace RCut
variable {F}

lemma degree_convex (X : F.RCut) (hx : GoodWidthIn J x) (hp : SquareStep J p)
    (hl : 2 * X.len (x+p) = X.len x + X.len (x+p+p)) :
    2 * X.degree (x+p) ≤ X.degree x + X.degree (x+p+p) :=
  AC.Bundle.price_pencil_of_callOn
    (X.rational_eval x) (X.rational_eval (x+p+p)) (X.rational_eval (x+p))
    hl (F.callOn_convex X.toCut hx hp)

lemma degree_convex_of_good (X : F.RCut) (hx : X.Good x) (hp : SquareStep J p) :
    2 * X.degree (x+p) ≤ X.degree x + X.degree (x+p+p) :=
  X.degree_convex hx.valid hp (hx.len_affine hp)

end RCut
end OAI.NumberTheory.BSD.BLex
