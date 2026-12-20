module
public import OAI.NumberTheory.BSD.RADCOM.C02.Anchor
public import OAI.NumberTheory.BSD.RADCOM.C02.Lift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR Ent G

variable {s : Scale} {P : Type} {ν : P → ℝ} {T : Stage ν}

/-- A local coflow parallel to a nonnegative-temperature anchor.
This will be used with model lattices, moving by model translations. -/
structure Coflow (a : Anchored s T) (v : P) {A : Reg s}
    (x : ℝ → T.Y v (a.r A)) : Prop where
  speed {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    dist (x t) (x u) ^ 2 = A.rate * (t - u) ^ 2
  offset {t} (ht : 0 ≤ t) : dist (x t) (a.loc v A t) = size (x 0)

/-- Continuation along the anchors, into an entropy geometry.
Maps are extended with junk values outside the centers and (generically)
the finite-height locus. -/
structure Continuation (a : Anchored s T) (S : Sys s ν) where
  gen {A : Reg s} : T.X (a.r A) → S.G A
  loc (v) {A : Reg s} : T.Y v (a.r A) → S.L v A
  gen_size {A} {x : T.X (a.r A)} (hx : Center x) (hf : T.h x ≠ ⊤) :
    size (gen x) = size x
  height {A} {x : T.X (a.r A)} (hx : Center x) : S.h (gen x) ≤ T.h x
  loc_size (v) {A} {x : T.Y v (a.r A)} (hx : Center x) :
    size (loc v x) ≤ size x
  loc_anchor (v A) {t} (ht : 0 ≤ t) : loc v (a.loc v A t) = anchor t
  loc_act {v} {A B} (g : Gate A B) {x : T.Y v (a.r A)} (hx : Center x) :
    loc v (a.r.map g.up ▷ᵍ x) = g.act (loc v x)
  loc_tensor {v} {A B} {x : T.Y v (a.r A)} {y : T.Y v (a.r B)}
      (hx : Center x) (hy : Center y) :
    loc v (a.r.zip A B ▷ᵍ (x ⊗ᵍ y)) = loc v x ⊗ₑ loc v y
  loc_emits {v} {A B} {x : T.Y v (a.r A)} {y : T.Y v (a.r B)} {f : Value A B}
      (hx : Center x) (hy : Center y) (h : Emits a.r x f y) :
    Emit (loc v x) f (loc v y)
  coflow {v} {A} {x y : ℝ → T.Y v (a.r A)}
      (hx : Coflow a v x) (hy : Coflow a v y)
      (hx0 : Center (x 0)) (hy0 : Center (y 0))
      (hd : ∀ t, 0 ≤ t → dist (x t) (y t) = dist (x 0) (y 0)) :
    dist (loc v (x 0)) (loc v (y 0)) = dist (x 0) (y 0)
  solar (v) {A} {x : T.X (a.r A)} (hx : Center x) (hf : T.h x ≠ ⊤)
      (hd : ∀ t, 0 < t → size (loc v (T.R v (dil t x))) = t * size x)
      {t} (ht : 0 < t) :
    S.R v (dil t (gen x)) = loc v (T.R v (dil t x))

variable {S : Sys s ν}

/-- The lifted anchors still satisfy the control estimate in full spaces. -/
structure GaussianLift.Persistent (g : GaussianLift S T) : Prop where
  gen : AnchorLaws g.r (fun A t => g.gen (anch _ A t)) (0 ≤ ·)
  loc (v) : AnchorLaws g.r (fun A t => g.loc v (anch _ A t)) (0 ≤ ·)

end OAI.NumberTheory.BSD.RADCOM.C02
