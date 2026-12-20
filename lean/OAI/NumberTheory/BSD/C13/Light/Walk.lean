module

public import OAI.NumberTheory.BSD.C13.Light.Moment
public import OAI.NumberTheory.BSD.C13.Light.Blind
public import OAI.NumberTheory.BSD.C12.BLex.Width

@[expose] public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open ShaFiniteness Stage HeckeWeil.AR Filter
open scoped Topology

structure Split.Walks {E : Geo} {J : Scope} {A : AC}
    (S : Split J) (F : BLex (widthChart E J) A)
    (x : Width) (X : ∀ y, (F.eval y).Cut) : Prop where
  good : ∀ ⦃p⦄, GoodWidthIn S.u p → (F.eval (x+p)).Good (X (x+p))
  rank : ∀ ⦃p⦄, GoodWidthIn S.u p → len (X (x+p)) = len (X x)
  shift : ∀ ⦃p d⦄, GoodWidthIn S.u p → EStep S.u d →
    ∀ s ∈ marks E d, (F.gen.act (x+p) (x+p+d) s).map (X (x+p)) ≤ X (x+p+d)

namespace C13

lemma Mesh.call_def {E : Geo} {J : Scope} {A : AC}
    {F : BLex (widthChart E J) A} (M : Mesh F) (i : Fin M.n) (W : Width) (t : ℝ) :
    M.call i W t =
      (F.eval W).D.callBetween ((M.flag i.castSucc).eval W) ((M.flag i.succ).eval W) t := rfl

class ChargeAPI : Prop where
  tendsto_momentAt {E : Geo} {J : Scope} {A : AC} {S : Split J}
      {F : BLex (widthChart E J) A}
      (L : Light S F) (hb : F.gen.Blind S) {X : ∀ y, (F.eval y).Cut}
      {x p : Width} (hx : GoodWidthIn J x) (hX : S.Walks F x X)
      (hp : GoodWidthIn S.u p) :
      Tendsto (fun n => (L.mesh n).momentAt L.lamp x (X x) p)
        atTop (𝓝 ((F.eval (x+p)).price (X (x+p)) - (F.eval x).price (X x)))

namespace Light

export ChargeAPI (tendsto_momentAt)

variable [ChargeAPI]
variable {E : Geo} {J : Scope} {A : AC} {S : Split J}
variable {F : BLex (widthChart E J) A}
variable (L : Light S F) (hb : F.gen.Blind S)
include hb

lemma le_price_sub
    {X Y : ∀ y, (F.eval y).Cut} {x p : Width} (hx : GoodWidthIn J x)
    (hX : S.Walks F x X) (hY : S.Walks F x Y) (h : X x ≤ Y x)
    (hp : GoodWidthIn S.u p)
    {c : ℝ} (hc : ∀ n i, c ≤ L.lamp.g ((L.mesh n).point i) p) :
    c * (len (Y x) - len (X x)) ≤
      ((F.eval (x+p)).price (Y (x+p)) - (F.eval x).price (Y x)) -
      ((F.eval (x+p)).price (X (x+p)) - (F.eval x).price (X x)) :=
  ge_of_tendsto
    ((L.tendsto_momentAt hb hx hY hp).sub (L.tendsto_momentAt hb hx hX hp))
    (.of_forall fun n => (L.mesh n).le_momentAt_sub L.lamp x (X x) h (hc n))

end Light
end C13
end OAI.NumberTheory.BSD
