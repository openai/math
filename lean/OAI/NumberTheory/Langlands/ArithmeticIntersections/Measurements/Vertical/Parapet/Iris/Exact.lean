module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Iris.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Exact

/-!
# Intrinsic exact value of readings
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

open Gauze Topology
open scoped RealInnerProductSpace

/-- Off-zero profile price. -/
def edge (a : Apt N) (x : M.A w t) (z : Plane) : EReal :=
  ⨅ (q : Plane) (_ : q ≠ 0), id (α := EReal) (WithBot.some (level a x q)) - ↑⟪z,q⟫

/-- Square-limit candidate. -/
def heart (a : Apt N) (x : M.A w t) : EReal :=
  ⨆ r, Value ((M.cuts w t a).proj (box r) x) (a.atTime t 0)

variable {z : Plane}
lemma le_edge : ↑b ≤ edge a x z ↔ ∀ q : Plane, q ≠ 0 → ↑(⟪z,q⟫+b) ≤ level a x q := by
  simp only [edge,le_iInf_iff]
  refine forall₂_congr fun q _ => ?_
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    add_comm,← EReal.coe_add]
  exact WithBot.coe_le_coe

private lemma at_eq : a.atTime t z = a.site (t • Complex.I + z) := by
  simp [Apt.atTime,Apt.site]

variable [Engine] [Nontrivial N] [Good M]

lemma Band.edge_eq (h : Band x v X) (a z) :
    edge a x z = contour M a v X (t • Complex.I + z) := by
  suffices ∀ b : ℝ, ↑b ≤ edge a x z ↔ ↑b ≤ contour M a v X (t • Complex.I + z) by
    by_contra n
    rcases lt_or_gt_of_ne n with k|k <;> obtain ⟨b,l,r⟩ := EReal.exists_between_coe_real k
    · exact l.not_ge ((this b).mpr r.le)
    · exact l.not_ge ((this b).mp r.le)
  intro b
  rw [le_edge,le_contour]
  refine forall₂_congr fun q _ => ?_
  have k := level_tilt (across a (Good.rel_val (M := M) h.compact 0 t)) q
  rw [sub_zero,← h.eq,level_free h.free a x] at k
  have e : eval (t • Complex.I + z,b) q = ⟪z,q⟫ + b + t*q.im := by
    unfold eval
    simp only [inner_add_left, real_inner_smul_left]
    rw [show ⟪Complex.I,q⟫ = q.im by simp]
    ring
  rw [e,← k]
  simp only [WithTop.coe_add]
  exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).symm

variable [Bose.SlabAPI]

lemma Band.square (h : Band x v X) (a : Apt N) (r) (z : Plane) :
    Value ((M.cuts w t a).proj (box r) x) (a.site z) =
      cutValue M a v X z (box r) := by
  obtain ⟨u,k,Y,g⟩ := Cut.choice M a h.compact (box_band r)
  rw [cutValue_eq h.compact k g]
  refine Band.value ⟨⟨h.free.trans k,g.hy.live _,?_⟩,g.hy⟩ _
  rw [Good.map_cuts,(h.extend k).eq]
  have hy := Good.rel_val (M := M) g.hy 0 t
  rw [g.eq] at hy
  exact Span.unique (SpectrumLaw.rel_proj _ _ (Good.rel_val g.hx ..)) hy

lemma Band.heart_eq (h : Band x v X) (a z) : heart a x = cusp M a v X z := by
  rw [cusp_eq z (t • Complex.I + 0)]
  simp only [heart,cusp,at_eq,h.square]


theorem heart_limit (a : Apt N) (hx : Bound x) (z) :
    Tendsto (fun r => Value ((M.cuts w t a).proj (box r) x) (a.atTime t z))
      atBot (𝓝 (heart a x)) := by
  obtain ⟨_,_,h⟩ := hx.band
  rw [h.heart_eq a (t • Complex.I + z)]
  simp only [at_eq,h.square]
  exact cusp_limit ..

theorem heart_ne_bot (a : Apt N) (hx : Bound x) : heart a x ≠ ⊥ := by
  obtain ⟨_,_,h⟩ := hx.band
  rw [h.heart_eq a 0]
  exact cusp_ne_bot h.compact

theorem exact_value (hx : Bound x) (a : Apt N) (z) :
    Value x (a.atTime t z) = min (heart a x) (edge a x z) := by
  obtain ⟨_,_,h⟩ := hx.band
  rw [at_eq,h.value,h.heart_eq _ 0,h.edge_eq]
  exact Gauze.exact_value _ h.compact _ _

theorem reading_bound (hx : Bound x) (r : Reading x (a.atTime t z) b) :
    ∀ q : Plane, q ≠ 0 → ↑(⟪z,q⟫+b) ≤ level a x q := by
  rw [← hx.le_value_iff, exact_value hx] at r
  exact le_edge.mp (le_min_iff.mp r).2


omit [Bose.SlabAPI] in
theorem reading_of_ae (hx : Bound x)
    (g : Grade x b ∨ ∃ C : Cell Plane, ¬C.IsCentral ∧ (M.cuts w t a).On C x)
    (k : ∀ᵐ q ∂volume, ↑(⟪z,q⟫ + b) ≤ level a x q) :
    Reading x (a.atTime t z) b := by
  obtain ⟨_,_,h⟩ := hx.band
  refine ⟨_,_,h,coarse_read h.live.isOpen (read_of_ae (M := M) h.compact z ?_ ?_)⟩
  · rw [← h.eq]
    simpa only [level_free h.free a x]
  · rw [← h.eq]
    rcases g with g|⟨_,c,o⟩
    · exact .inl (grade_map h.free.le g)
    · exact .inr ⟨_,c,on_map h.free.le o⟩

end Iris

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
