module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Crew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Ordinary
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.BookLemmas
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PFQuote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp.Upper

/-! Product formula via packet, grading, voucher. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp

open Filter
open scoped Ac NNReal
open Tensor (Format)

open Arith _root_.MeasureTheory

variable {R : Arith} [SlopeTensor R] {W : Set R.Place} [BandAPI R]
  [∀ v : W, v.val.Central]

variable {I N : Type}

namespace Crew

open Analysis.Langlands

variable [BatchAPI] {p : Mix W I N} (c : Crew p)
  {ι : Type} [Fintype ι] {t : Tour W ι}

variable {S L : Type} [Finite L] {A B : Ports (R.boundCat W)}
  {F : Format S L} {f : L → Mor A.obj B.obj}
  {z y : Config A.pos B.pos S L} {x : ι → Config A.pos B.pos S L}
  {D : L → R.Twist} {b : L → ι → ℝ} {fee : ℝ}

variable (h : t.Accepts 1 A B F f z y x D b fee)

include h

theorem pf_real (a : S → Apt N) (r s : ℝ) (q : ∀ i, p.world (t.spot i) → ℝ)
    (hi : ∀ i, Integrable (q i) (p.world (t.spot i)).law)
    (hs : c.system.gen.placed (A.paint 0) (B.paint 0) F a f y ≤ ↑s)
    (hq : ∀ i w, (c.system.loc (t.spot i) w).placed A B F a
      (fun l => atPlace (t.spot i) (f l)) (x i) ≤ ↑(q i w))
    (hr : t.bonus * s + (∑ i, t.wt i * ∫ w, q i w ∂(p.world (t.spot i)).law) + fee = t.total * r) :
    c.system.gen.placed (A.paint t.color) (B.paint t.color) F a f z ≤ ↑r := by
  erw [← value_seat_paint c.gen] at hs ⊢
  by_contra! he
  have ha : A.Good (genKit W).good := by rw [good_eq]; exact h.source
  have hb : B.Good (genKit W).good := by rw [good_eq]; exact h.target
  obtain ⟨u, hu, low⟩ := capture c.certified c.gen_issued ha hb (seat_runs a h.zruns _)
    h.zscores he
    ((Set.finite_range (fun i => seat a id (x i))).insert (seat a (fun _ => 0) y)) zero_lt_one
  apply low.ne'
  obtain ⟨bd, sp⟩ := bounded_packet h u.a
  apply c.law.pf t hu.safe _ _ bd sp
    ((budget W).ticket hu h.symmetric (fun l => (h.budget l).pays))
    a (horiz z.layout) _ _ (u.atConfig z r) (u.atConfig y s)
    (fun i w => u.atConfig (x i) (q i w))
    (horiz_pf h)
    (fun i => (u.integral (x i) (hi i)).1)
  · simp_rw [fun i => (u.integral (x i) (hi i)).2]
    exact u.quote_pf h r s _ hr
  · intro hbonus
    exact hu.pay c.gen_issued ha hb (Set.mem_insert _ _)
      (seat_runs a (h.yruns hbonus) _) h.yscores hs
  · intro i w
    exact c.pay_loc (t.spot i) w hu ha hb
      (s := seat a id (x i)) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      (seat_runs (C := (t.spot i).val.L) a (h.xruns i) id) (h.xscores i) (hq i w)

theorem pf (a : S → Apt N) :
    ↑t.total * wExtend (c.system.gen.placed (A.paint t.color) (B.paint t.color) F a f z) ≤
      ↑t.bonus * wExtend (c.system.gen.placed (A.paint 0) (B.paint 0) F a f y) +
      (∑ i, ↑(t.wt i) * c.system.expected (t.spot i) A B F a f (x i)) + ↑fee := by
  let s := floorAt (c.system.gen.placed (A.paint 0) (B.paint 0) F a f y)
  let q (n : ℕ) i w := floorAt ((c.system.loc (t.spot i) w).placed A B F a
    (fun l => atPlace (t.spot i) (f l)) (x i)) n
  let e i n := ∫ w, q n i w ∂(p.world (t.spot i)).law
  have hx (i) : (∀ n, Integrable (q n i) (p.world (t.spot i)).law) ∧
      Upper (e i) (c.system.expected (t.spot i) A B F a f (x i)) := by
    have ha : Allowed (C := (t.spot i).val.L) Bundle.BoundedSlopes
        (A.retime (x i).tin) (B.retime (x i).tout)
        ((x i).format F a) (x i).score (fun l => atPlace (t.spot i) (f l)) :=
      ⟨h.source, h.target, (h.xscores i).map _, h.xruns i⟩
    exact integral_upper ((c.regular (t.spot i)).lsc ha).measurable
      ((c.regular (t.spot i)).bounded ha)
  apply ((((upper_floorAt _).mul t.bonus_nonneg).add
    (Upper.sum _ fun i => (hx i).2.mul (t.wt_pos i).le)).add (Upper.const fee)).ge
  intro n
  let D := t.bonus * s n + (∑ i, t.wt i * e i n) + fee
  have hm := wExtend_mono (c.pf_real h a (D/t.total) (s n) (q n)
    (fun i => (hx i).1 n) (le_floorAt _ n) (fun i w => le_floorAt _ n)
    (mul_div_cancel₀ D t.total_pos.ne').symm)
  apply (mul_le_mul_of_nonneg_left hm (EReal.coe_nonneg.mpr t.total_pos.le)).trans_eq
  rw [wExtend_coe, ← EReal.coe_mul, mul_div_cancel₀ _ t.total_pos.ne']

omit h

variable [Tensor.WidthAPI] [Nontrivial N]

open Classical in
theorem core (cheap : c.system.gen.Cheap)
    (pairs : ∀ (a : Apt N) (x y : Plane), c.system.gen.width {a.site x, a.site y} = dist x y) :
    c.system.Core 1 := by
  have hw1 (a : Apt N) (s : Finset Plane) :
      c.system.gen.width (s.image a.site) = Tensor.meanWidth s := by
    rw [← c.gen_law.ordinary_width]
    convert (c.gen_law.ordinary_law cheap).width_eq_patch rfl a.site convex_univ
      ?_ s (Set.subset_univ _) using 3
    · intro x _ y _
      rw [Tensor.Price.gap, c.gen_law.ordinary_width]
      convert pairs a x y using 2
      congr
      exact Subsingleton.elim ..
  have hw2 (x y : Book N) : c.system.gen.width {x, y} = Book.distE x y := by
    obtain ⟨a, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := Book.exists_apt x y
    rw [pairs, Apt.distE_site]
  constructor
  · exact zero_lt_one
  · rw [← good_eq W]
    exact book c.certified c.gen_issued c.law.gen hw1 hw2
  · intro v w
    have eq : (c.loc v w).width = c.system.gen.width := c.width v w
    rw [← local_eq v]
    apply book c.certified (c.loc_issued v w) (c.law.loc v w)
    · rw [eq]; exact hw1
    · rw [eq]; exact hw2
  · rw [← good_eq W]
    exact homogeneous c.certified c.gen_issued c.law.radial
  · intro v w
    rw [← local_eq v]
    exact colorless c.certified (c.loc_issued v w) (c.law.paintless v w)
  · exact fun v => c.regular v
  · exact fun v w => c.width v w
  · intro v w L _ F s; exact c.agree v w
  · intro v w A B L _ F s f; exact c.dom v w
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact c.pf h

end Crew
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Comp
