module

public import OAI.NumberTheory.Langlands.BlochKato.Read

/-!
# Anchoring laws of a radar

Also a pointwise mixed lower bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Radar

open Section _root_.MeasureTheory Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable (R : Radar F)

structure AnchorLaws : Prop where
  anchor_track {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {M : F.Model} (hm : M.Tame) (hm0 : F.free ≤ M) :
    F.Track p s (R.anchor p s M)

  moor_free {p} (hp : p ∈ B.good) {s} (hs : 0 < s) :
    ∀ᵐ z ∂(legMeasure G p), R.moor p s z F.free = 0

  moor_le {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {M N : F.Model} (hm : M.Tame) (hn : N.Tame) (hm0 : F.free ≤ M) (h : M ≤ N) :
    ∀ᵐ z ∂(legMeasure G p), R.moor p s z M ≤ R.moor p s z N

  moor_line {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {d} (hd : 0 ≤ d) (hc : (B.age d).Compact) :
    ∀ᵐ z ∂(legMeasure G p), R.moor p s z (F.line d) = shift 0 (B.foot z s d)

  moor_rk {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {M : F.Model} (hm : M.Tame) (hm0 : F.free ≤ M) :
    ∀ᵐ z ∂(legMeasure G p), rk (R.moor p s z M) = R.pull p s z ⊤ M

  depth_nonneg {p} (hp : p ∈ B.good) {s} (hs : 0 < s)
      {M : F.Model} (hm : M.Tame) (hm0 : F.free ≤ M) {x} (hx : F.Regular x) :
    ∀ᵐ z ∂(legMeasure G p), 0 ≤ R.depth p s z x M

  /-- Mixed jet lower bound, simultaneously in ray slope. -/
  contact_le {M N : F.Model} (hm : M.Tame) (hn : N.Tame) (h : M ≤ N)
      {d} (hd : 0 ≤ d) (hc : (B.age d).Compact) {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂(legMeasure G p), ∀ {s}, 0 < s →
      ENNReal.ofReal (B.foot z s d / s * (R.pull p s z ⊤ N - R.pull p s z ⊤ M)) ≤
        R.j p z N.val (M.val ⊔ (twist (-d) N).val)

  /-- Sharp triangle cokernel upper bound (whole model). -/
  triangle_cok {M N : F.Model} (hm : M.Tame) (hn : N.Tame) (h : M ≤ N)
      {p} (hp : p ∈ B.good) :
    ∀ᵐ z ∂(legMeasure G p), ∀ {s}, 0 < s → ∀ {t}, 0 ≤ t →
      R.j p z N.val (M.val ⊔ F.triangle p s t N.val) ≤
        ENNReal.ofReal (t / s * (R.pull p s z ⊤ N - R.pull p s z ⊤ M))

end OAI.NumberTheory.Langlands.BlochKato.Radar
