module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Iris.Cover
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
# Compact elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Iris

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {C : Cell Plane} {t s b : ℝ}
variable {x y : M.A w t} {X Y Z : Raw p Ls}
variable {u : World D}

/-- Supported in a bounded vertical band. -/
def Bound (x : M.A w t) : Prop :=
  ∃ (a : Apt N) (C : Cell Plane), C.CompactVert ∧ (M.cuts w t a).On C x

/-- A compact representative, in a free extension. -/
structure Band (x : M.A w t) (v : World D) (X : Raw p Ls) : Prop extends Cover x v X where
  compact : v.Compact X

variable [Engine] [Nontrivial N] [Good M]

lemma Bound.sight_band (hx : Bound x) :
    ∃ v X, Band x v X ∧ v.Sight Set.univ X := by
  obtain ⟨a,C,k,o⟩ := hx
  obtain ⟨_,g⟩ := exists_grade x
  obtain ⟨_,r,l⟩ := exists_stripe k
  obtain ⟨v,h,X,⟨hi,lo⟩,e⟩ := stripe_poss g (by linarith) (o.mono l)
  exact ⟨_,_,⟨⟨h,hi.1.val.1,e⟩,_,_,_,_,hi.1,lo.1⟩, lo.2.cases hi.2⟩

lemma Bound.band (hx : Bound x) : ∃ v X, Band x v X :=
  let ⟨_,_,h,_⟩ := hx.sight_band
  ⟨_,_,h⟩

lemma Bound.map (hx : Bound x) (k : w ≤ v) : Bound (M.map k x) :=
  let ⟨_,_,c,o⟩ := hx
  ⟨_,_,c,on_map k o⟩

namespace Band

lemma refl (k : w.Compact X) : Band (M.val w t X) w X :=
  ⟨Cover.refl (k.live _),k⟩

lemma extend (h : Band x u X) (k : u.Free v) : Band x v X :=
  ⟨h.toCover.extend k,h.compact.extend k.le⟩

lemma trans (k : w.Free u) (h : Band (M.map k.le x) v X) : Band x v X :=
  ⟨h.toCover.trans k,h.compact⟩

lemma bounded (h : Band x v X) (a : Apt N) :
    ∃ C : Cell Plane, C.CompactVert ∧ (M.cuts w t a).On C x := by
  obtain ⟨_,c,d,l,r⟩ := h.compact.at_time t
  obtain ⟨c',k⟩ := exists_lt (min 0 c)
  obtain ⟨d',m⟩ := exists_gt (max 0 d)
  refine ⟨_,compactVert_stripe (lt_min_iff.mp k).1.ne (max_lt_iff.mp m).1.ne',?_⟩
  rw [← on_map_iff h.free,h.eq]
  exact (Good.on_left (l.mono le_rfl (lt_min_iff.mp k).2.le) a (lt_min_iff.mp k).1.ne).inf
    (Good.on_right (r.mono le_rfl (max_lt_iff.mp m).2.le) a _)

lemma bound (h : Band x v X) : Bound x :=
  let ⟨a⟩ := (inferInstance : Nonempty (Apt N))
  ⟨_,h.bounded a⟩

end Band

lemma Bound.proj (hx : Bound x) (a C) : Bound ((M.cuts w t a).proj C x) :=
  let ⟨_,_,h⟩ := hx.band
  let ⟨_,c,o⟩ := h.bounded a
  ⟨_,_,c,o.proj _⟩


variable {y' : M.A w s}

lemma Bound.transport (hx : Bound x) (s) : ∃ y : M.A w s, M.rel x y :=
  let ⟨_,_,c,o⟩ := hx
  Span.total c o _

lemma Band.rel (h : Band x v X) (k : M.rel x y') : Band y' v X := by
  have m := Span.map h.free.le k
  rw [h.eq] at m
  exact ⟨⟨h.free,h.compact.live _,Span.unique m (Good.rel_val h.compact ..)⟩,h.compact⟩

lemma Bound.rel (hx : Bound x) (k : M.rel x y') : Bound y' :=
  let ⟨_,_,h⟩ := hx.band
  (h.rel k).bound

end Iris

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
