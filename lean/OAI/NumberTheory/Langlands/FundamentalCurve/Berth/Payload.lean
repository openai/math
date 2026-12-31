module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Channel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.BinaryDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile

/-!
Data and target laws of packets, for abstract propagation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Berth

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {C : Ac.{0}}

/-- A finite observation of arrows; ages count from the head of the window. -/
structure Cabin (W : Wires A k) (j : W.C → C) (S : RankPP C) where
  view {X Y} : Mor X Y → S.pred (bip (j X) (j Y))
  age : ℝ → (X : W.C) → S.pred (j X)

variable {W : Wires A k} {j : W.C → C}

structure Cabin.Reads {S : RankPP C} (c : Cabin W j S) (χ : G.Pt) (d : ℝ) : Prop where
  age_zero (X) : c.age 0 X = ⊤
  older (X) {s t} (hs : 0 ≤ s) (h : s ≤ t) (ht : t ≤ d) : c.age t X ≤ c.age s X
  fn {X Y : W.C} {r : Mor X Y} (hr : W.Strict r) : S.IsFn (c.view r)
  carry {X Y : W.C} {r : Mor X Y} (hr : W.Strict r)
      {s} (hs : 0 ≤ s) (hd : s ≤ d) : S.image (c.view r) (c.age s X) ≤ c.age s Y
  view_aid (X) : c.view (aid X) = S.graph (aid _)
  view_add {X Y : W.C} {r s : Mor X Y} (hr : W.Strict r) (hs : W.Strict s) :
    c.view (r + s) = S.plus (c.view r) (c.view s)
  view_seq {X Y Z : W.C} {r : Mor X Y} {s : Mor Y Z} (hr : W.Strict r) (hs : W.Strict s) :
    c.view (r ≫ₐ s) = S.seq (c.view r) (c.view s)
  grade {X Y : W.C} {r : Mor X Y} (hr : W.Strict r)
      {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ d) :
    gap (S.image (c.view r) (c.age s X)) (c.age (s + t) Y) =
      t * W.score.q (A.inc χ) t r
  pole {X Y : W.C} (e : IsoA X Y) (he : W.Strict e.hom) (hi : W.rat e.inv)
      {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ d)
      (h : (↑(-t) : EReal) ≤ W.score.depth (A.inc χ) e.inv) :
    c.age t Y ≤ S.ran (c.view e.hom) ∧
      S.image (S.rev (c.view e.hom)) (c.age (s + t) Y) ≤ c.age s X

variable [G.Places]

structure Payload (W : Wires A k) (j : W.C → C) (γ : Ultrafilter G.Far) where
  S : RankPP C
  U : RankPP C
  σ : Obs S U
  tab : Pattern G.Z → (X : W.C) → S.pred (j X)
  fix {X Y : W.C} : Mor X Y → S.pred (bip (j X) (j Y))
  T : G.Z → G.Far → RankPP C
  cabin (a i) : Cabin W j (T a i)
  ch : Channel γ S T

namespace Payload

variable {γ : Ultrafilter G.Far} (p : Payload W j γ) {X Y : W.C}

/-- Duration corresponding to the given profile at an aperture. -/
abbrev pulse (H : Pattern G.Z) (a : G.Z) (i : G.Far) : ℝ := i.duration a * H a

abbrev mark (H : Pattern G.Z) (X : W.C) : Fam p.T (j X) :=
  fun a i => (p.cabin a i).age (pulse H a i) X

/-- Pose `(a / jump,1)` in the far observation. -/
abbrev pose (f : G.Z → G.Z → Mor X Y) : Fam p.T (bip (j X) (j Y)) :=
  fun a i => (p.cabin a i).view (f (a / i.jump) 1)

abbrev still (r : Mor X Y) : Fam p.T (bip (j X) (j Y)) :=
  fun a i => (p.cabin a i).view r

abbrev note (H : Pattern G.Z) (X : W.C) := p.σ.sp (p.tab H X)
abbrev fixed (r : Mor X Y) := p.σ.sp (p.fix r)

/-- Inner lift request fits inside the payload. -/
structure Fits (H P : Pattern G.Z) : Prop where
  prof : H.IsProfile
  le : H ≤ P

/-- Target payload laws. Note `stamp` is the only axiom specific to denominators. -/
structure Valid (D : W.Denoms) (P : Pattern G.Z) (χ : G.Pt) (v : ℝ) : Prop where
  prof : P.IsProfile
  pos : 0 < v
  scale : p.σ.scale = v
  reads (a i) : (p.cabin a i).Reads i.pt (pulse P a i)
  tab_rel {H} (h : Fits H P) (X) : p.ch.rel (p.tab H X) (p.mark H X)
  fix_rel {X Y : W.C} {r : Mor X Y} (hr : W.Strict r) : p.ch.rel (p.fix r) (p.still r)
  good {X Y : W.C} {r : Mor X Y} (hr : W.Strict r) : p.σ.GoodFn (p.fix r)
  erosion {H K} (h : Fits H P) (k : Fits K P) {B} (guard : H.Guard B K)
      (hv : ENNReal.ofReal v ≤ G.duration B χ) (X) : p.note K X ≤ p.note H X
  output {H} (h : Fits H P) {X Y : W.C} {r : Mor X Y} (hr : W.Strict r) :
    gap (p.U.ran (p.fixed r)) (p.note H Y) =
      v * H.mass * W.score.q (A.inc χ) v r
  moving {X Y : W.C} {r : Mor X Y} (hr : W.Strict r) :
    ∃ R, p.ch.rel R (p.pose (fun x _ => W.score.tr x r)) ∧ p.σ.deficit R = 0
  stamp {X Y : W.C} {F : Pattern G.Z} {d : G.Z → G.Z → Mor X Y}
      (hd : D.Has F d) (h : Fits F P) :
    ∃ R, p.ch.rel R (p.pose d) ∧ rk (p.U.ran (p.σ.sp R)) = v * rk (p.S.ran R)

end Payload

/-- Availability at each outer profile suffices (no coherence requested). -/
def Stock (D : W.Denoms) (j : W.C → C) (γ : Ultrafilter G.Far) : Prop :=
  ∀ (P : Pattern G.Z), P.IsProfile → ∀ χ v, 0 < v →
    ∃ p : Payload W j γ, p.Valid D P χ v

end OAI.NumberTheory.Langlands.FundamentalCurve.Berth
