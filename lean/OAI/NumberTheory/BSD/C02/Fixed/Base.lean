module

public import OAI.NumberTheory.BSD.C02.Fixed.Spray
public import OAI.NumberTheory.BSD.C02.Transfer.Shoe

@[expose] public noncomputable section

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C02

open HeckeWeil.AR

namespace Coda

variable {I : Type 1} {K : Type} [Field K] [CharZero K]
variable {cv : Canvas I K} [cv.toAtmos.Air] {D : Catalog Arena2}
variable (c : Coda cv D) (R : Rack D) {A : Slot}

/-- Point from a fixed comparison tensor. -/
def pt (x : CT A R.slot) : c.W R A.row :=
  c.point R (x.mist K cv.U)

/-- Raw-panel value input. -/
abbrev rawCard (x : CT A R.slot) :=
  c.kit.R.card R x.toCard

lemma gen_card (x : CT A R.slot) :
    c.B.Gen (c.rawCard R x) := by
  obtain ⟨b,h⟩ := x.exists_compare cv.toAtmos
  exact c.gen_compare R h

lemma pt_def (x : CT A R.slot) :
    c.pt R x = c.rep (c.rawCard R x) :=
  c.point_def R _

lemma len_pt (x : CT A R.slot) :
    len (c.pt R x) = c.B.v (c.rawCard R x) :=
  c.len_point (c.gen_card R x)

lemma pt_mono {x y : CT A R.slot} (h : x ≤ y) :
    c.pt R x ≤ c.pt R y := by
  rw [pt_def, pt_def]
  exact c.recov.rep_mono (c.gen_card R x) (c.gen_card R y) (c.kit.R.card_mono R h)

lemma pt_origin (A : Slot) :
    c.pt R (.origin A R.slot) = 0 := by
  rw [pt]
  change c.point R ((Card.origin A R.slot).mist K cv.U) = _
  rw [Card.mist_origin, c.point_origin]

lemma rawCard_shift (x : CT A R.slot) (t : ℝ) :
    c.rawCard R (x.shift t) = c.kit.R.P.shift (c.rawCard R x) t :=
  c.kit.R.card_shift R _ t

lemma rawCard_switch (x y : CT A R.slot) :
    c.rawCard R (x.switch y) = c.rawCard R x ⊔ c.rawCard R y :=
  c.kit.R.card_switch R _ _

lemma pt_shift (x : CT A R.slot) (t : ℝ) :
    c.pt R (x.shift t) = shift (c.pt R x) t := by
  rw [pt_def, pt_def, rawCard_shift]
  exact c.recov.rep_shift (c.gen_card R x) t

variable {B : Slot}

lemma rawCard_sum (x : CT A R.slot) (y : CT B R.slot) :
    c.rawCard R (x.sum y) = c.kit.R.P.sum (c.rawCard R x) (c.rawCard R y) :=
  c.kit.R.card_sum R _ _

lemma pt_sum (x : CT A R.slot) (y : CT B R.slot) :
    c.pt R (x.sum y) = c.W.sum (.const A B) (c.pt R x) (c.pt R y) := by
  rw [pt_def, pt_def, pt_def, rawCard_sum]
  exact c.recov.rep_sum _ (c.gen_card R x) (c.gen_card R y)

lemma pt_act (x : CT A R.slot) (M : Matrix B A ℚ) (hm : Card.Wide M)
    (g : Change cv.toAtmos A.row B.row)
    (h : ∀ i j k, g.hom i j k = (M j k : K)) :
    c.pt R (x.act M hm) = c.W.act g (c.pt R x) := by
  have hr : c.rawCard R (x.act M hm) = c.kit.R.P.act g (c.rawCard R x) :=
    c.kit.R.card_act R x.toCard M g.hom h
  rw [pt_def, pt_def, hr]
  exact c.recov.rep_act g (c.gen_card R x)

variable (S : Rack D)

lemma rawCard_prod (x : CT A R.slot) (y : CT B S.slot) :
    c.rawCard (R*S) (x.prod y) = c.kit.R.P.ten (c.rawCard R x) (c.rawCard S y) :=
  c.kit.R.card_prod R S _ _

lemma pt_prod (x : CT A R.slot) (y : CT B S.slot) :
    c.pt (R*S) (x.prod y) = c.W.ten (c.pt R x) (c.pt S y) := by
  rw [pt_def, pt_def, pt_def, rawCard_prod]
  exact c.recov.rep_ten (c.gen_card R x) (c.gen_card S y)

lemma pt_reix (x : CT A R.slot) (e : A ≃ B) (f : R.Iso S) :
    c.pt S (x.reix e f.perm) = c.W.perm (fun _ => e) (c.W.via f (c.pt R x)) := by
  change c.point S ((((x.mist K cv.U).remap f.perm).reindex (fun _ => e))) = _
  have h : c.Gen R (x.mist K cv.U) := c.gen_card R x
  rw [c.point_reindex (h.remap f), c.point_remap h]
  rfl

end Coda

namespace Shoe

open scoped RankCircuits

variable {b : Bench} {run : Run b} {D : Catalog Arena2} (s : Shoe run D)
variable {R : Rack D} {A : Slot}

/-- Profile across the samples. -/
abbrev Profile (R : Rack D) (A : Slot) :=
  ∀ ω, s.web ω R A.row

/-- Point profile of fixed comparison tensor. -/
abbrev pt (R : Rack D) (x : CT A R.slot) : s.Profile R A :=
  fun ω => (s.coda ω).pt R x

/-- Point profile from fixed comparison tensor. -/
def base (y : s.Profile R A) : Prop :=
  ∃ x, s.pt R x = y

/-- Lengths independent of sample on fixed comparison tensors. -/
def LenBase : Prop :=
  ∀ (R : Rack D) {A : Slot} (x : CT A R.slot) (ω ω' : s.mesh.Ω),
    len (s.pt R x ω) = len (s.pt R x ω')

/-- First grade on profiles. -/
def pr (A B : Slot) (y : s.Profile R (A+B)) : s.Profile R A :=
  fun ω => (s.coda ω).W.pr (.const A B) (y ω)

/-- Second grade on profiles. -/
def res (A B : Slot) (y : s.Profile R (A+B)) : s.Profile R B :=
  fun ω => (s.coda ω).W.res (.const A B) (y ω)

/-- Profile is a grade of a fixed comparison tensor. -/
def graded (y : s.Profile R A) : Prop :=
  ∃ (B C : Slot) (x : CT (B+(A+C)) R.slot),
    s.pr A C (s.res B (A+C) (s.pt R x)) = y

/-- Closure of graded profiles. -/
def common (y : s.Profile R A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ z, s.graded z ∧ ∀ ω, dist (y ω) (z ω) ≤ ε

lemma base_pt (R : Rack D) (x : CT A R.slot) : s.base (s.pt R x) :=
  ⟨_,rfl⟩

lemma common_of_graded {y : s.Profile R A} (h : s.graded y) : s.common y :=
  fun _ he => ⟨_,h,fun _ => (dist_self _).trans_le he.le⟩

lemma base_zero (R : Rack D) (A : Slot) :
    s.base (R := R) (A := A) (fun _ => 0) :=
  ⟨.origin A R.slot, funext fun ω => (s.coda ω).pt_origin R A⟩

lemma base_ten {S : Rack D} {B : Slot} {x : s.Profile R A} {y : s.Profile S B}
    (hx : s.base x) (hy : s.base y) :
    s.base (A := A*B) (fun ω => (s.web ω).ten (x ω) (y ω)) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨x.prod y, funext fun ω => (s.coda ω).pt_prod R S x y⟩

end Shoe

class FixedAPI : Prop where
  graded_of_base {b : Bench} {run : Run b} {D : Catalog Arena2}
    (s : Shoe run D) {R A} {x : s.Profile R A} :
    s.base x → s.graded x
  graded_pr {b : Bench} {run : Run b} {D : Catalog Arena2}
    (s : Shoe run D) {R} (A B) {x : s.Profile R (A+B)} :
    s.graded x → s.graded (s.pr A B x)
  graded_res {b : Bench} {run : Run b} {D : Catalog Arena2}
    (s : Shoe run D) {R} (A B) {x : s.Profile R (A+B)} :
    s.graded x → s.graded (s.res A B x)
  common_laws {b : Bench} {run : Run b} {D : Catalog Arena2}
    (s : Shoe run D) :
    s.LenBase → Assign.CommonLaws s.web s.common

end OAI.NumberTheory.BSD.C02
