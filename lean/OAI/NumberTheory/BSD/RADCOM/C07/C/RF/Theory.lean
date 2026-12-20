module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Linear
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Defs

/-!
# Rebasing unary voters in restriction families

The analogous rotation operation of Unary/Defs, but:
* ballots in the restriction sheet;
* normalization by a neutral acting on the right;
* generic naturality and coupon at every generic vertex.

Derivable from the neutral voter operation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Rot

open Sheet Filter Topology
open scoped Quaternion

variable {W : Coh} [W.Here] {P : GoodSet} [W.RRegular P]

/-- Candidate reset of voters in R. -/
structure RStep (T : Tower) (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]
    (r : Recipe) (U : W.N.Ob) where
  act : Voter T (W.R P) r → Pen T (W.R P)
  supp (v) : (act v).supp = v.pen.supp
  dom (v) : (act v).dom = v.pen.dom
  obj (v d) : (act v).obj d = v.pen.obj d ⋆[W.ract P] U

variable [W.Linear KB] {T : Tower}

/-- Eventual laws, at every vertex. -/
structure Series (Y : Tests T W.G) (r : Recipe) (U : W.N.Ob)
    (l : Filter (RStep T W P r U)) : Prop where
  rank : U.rk = 1
  neBot : l.NeBot
  all {I : Type} {B : RStep T W P r U → I → Prop} :
    (∀ i, ∀ᶠ R in l, B R i) → ∀ᶠ R in l, ∀ i, B R i
  fine {v : Voter T (W.R P) r} : v.Valid → ∀ᶠ R in l, (R.act v).Fine
  natural {v w : Voter T (W.R P) r} {f i} :
    v.Valid → w.Valid → v.Hom w (W.gv P i) f →
    ∀ᶠ R in l, ((R.act v).push (W.gv P i)).Hom ((R.act w).push (W.gv P i))
      (fun d => f d * (W.νη.ob U).id)
  coupon {v : Voter T (W.R P) r} {c : Coupon T W.G} {i} :
    v.Valid → c.Valid (W.gv P i) v →
    ∀ᶠ R in l,
      (c.spect (W.νη.ob U)).Flat ((R.act v).push (W.gv P i)) ∧
      ∀ d ∈ c.D, ∀ z ∈ c.Z.supp, ∀ s : ℍ,
        Tendsto (c.patch (W.gv P i) Y v d z) atTop (𝓝 s) →
        (c.spect (W.νη.ob U)).gram Y ((R.act v).push (W.gv P i)) d r.x z = s

class RTheory : Prop where
  build {T : Tower} [T.Laws] {W : Coh} [W.Here] [W.Linear KB] {Y : Tests T W.G}
    (h : Y.Valid) (hu : Universal W.νη Y) (P : GoodSet) [W.RRegular P] (r : Recipe) :
    ∃ U l, Series (P := P) Y r U l

end OAI.NumberTheory.BSD.RADCOM.Rot
