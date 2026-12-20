module

public import OAI.NumberTheory.BSD.C05.Grid.Probe.Score
public import OAI.NumberTheory.BSD.C05.Grid.Sect.DTest
public import OAI.NumberTheory.BSD.C05.Grid.Sect.Basic
import OAI.NumberTheory.BSD.C05.Grid.Sect.Limit

/-!
# Star-shaped incidence tests

Take several tiny faces restricting to a common point. The test has one variable
at each leaf, and J variables at the root; each leaf must restrict to the specified
combination of root variables. When restrictions are monic, we express length in
terms of their image cuts.

As special cases we realize intersections and the score test (`Quad`).

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C05.Probe


open ShaFiniteness Stage Obj HeckeWeil.AR

variable {ι : Bool → Type}

/-- Tiny faces attached to a point. -/
structure Rooted (ι : Bool → Type) (I : Type) where
  root : PCFace ι
  leaf : I → PCFace ι
  reach i : leaf i ≤ root

namespace Rooted

open Classical

variable {I J : Type} (r : Rooted ι I) (m : I → J → ℤ)

/-- Restriction from leaf i equals root combination with coefficients m i. -/
abbrev test [Finite I] [Finite J] : DTest ι where
  Col := Sum I J
  Row := I
  src := Sum.elim r.leaf (fun _ => r.root)
  tgt := fun _ => r.root
  mat i := Sum.elim (fun k => if k = i then 1 else 0) (fun j => -m i j)
  incidence := by rintro _ (i|j) _; exact r.reach i; exact le_rfl

variable [∀ b, Finite (ι b)] {C : Stage} {M : MarkAlg}
variable (d : GDiag M ι C) (W : DWidth ι)

def image (i : I) : (d.cell r.root W).Cut :=
  (d.res (r.reach i) W).range

def Monic : Prop := ∀ i, Function.Injective (d.res (r.reach i) W)

variable [Fintype I] [Fintype J]

set_option backward.isDefEq.respectTransparency false in
theorem eqn (x : (r.test m).dom d W) (i : I) :
    (r.test m).eqn d W x i =
      d.res (r.reach i) W (x (.inl i)) - ∑ j, m i j • x (.inr j) := by
  let : Fintype (r.test m).Col := inferInstanceAs (Fintype (Sum I J))
  rw [DTest.eqn_apply, Fintype.sum_sum_type]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [DTest.entry_apply _ _ _ (r.reach i), show (r.test m).mat i (.inl i) = 1 by simp,
      one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [DTest.entry_apply _ _ _ le_rfl]
    change (-m i j) • d.res le_rfl W _ = -_
    rw [Rep.res_refl, neg_smul]
    rfl
  · intro k _ hk
    rw [DTest.entry_of_zero _ _ _ (by simp [hk])]
    rfl

abbrev outputs : C.Obj := C.pi (fun _ : J => d.cell r.root W)

def read : (r.test m).obj d W ⟶ₒ r.outputs (J := J) d W :=
  Hom.pi fun j => (r.test m).proj d W (.inr j)

variable {d W}

theorem read_spec (x : (r.test m).obj d W) (i : I) :
    d.res (r.reach i) W (x.val (.inl i)) = ∑ j, m i j • r.read m d W x j :=
  sub_eq_zero.mp (((r.eqn m d W x.val i).symm).trans (congrFun ((r.test m).solve x) i))

theorem injective_read (hm : r.Monic d W) : Function.Injective (r.read m d W) := by
  intro x y h
  refine Subtype.ext (funext ?_)
  rintro (i|j)
  · apply hm i
    rw [read_spec, read_spec, h]
  · exact congrFun h j

theorem mem_outputs (z : r.outputs (J := J) d W) :
    (∃ x, r.read m d W x = z) ↔ ∀ i, ∑ j, m i j • z j ∈ r.image d W i := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact Hom.mem_range.mpr ⟨_, r.read_spec m x i⟩
  · intro h
    choose y hy using fun i => Hom.mem_range.mp (h i)
    let x : (r.test m).dom d W
      | .inl i => y i
      | .inr j => z j
    refine ⟨⟨x, show (r.test m).eqn d W x = 0 from funext fun i => ?_⟩, rfl⟩
    rw [eqn]
    exact sub_eq_zero.mpr (hy i)

theorem test_vol (hm : r.Monic d W) {X : C.Obj} (K : X.Cut)
    (π : r.outputs (J := J) d W ⟶ₒ X) (hp : Function.Bijective π)
    (hk : ∀ y, π y ∈ K ↔ ∀ i, ∑ j, m i j • y j ∈ r.image d W i) :
    (r.test m).vol d W = len K := by
  let f := π ∘ₒ r.read m d W
  have hf : Function.Injective f := hp.1.comp (r.injective_read m hm)
  have he : f.range = K := by
    ext z
    obtain ⟨y,rfl⟩ := hp.2 z
    rw [hk, ← mem_outputs, Hom.mem_range]
    exact exists_congr fun _ => hp.1.eq_iff
  rw [← he, Hom.range, Hom.len_map_of_injective hf]
  rfl

@[implicit_reducible] def star : DTest ι := r.test (fun _ (_ : Unit) => 1)

theorem star_vol (hm : r.Monic d W) (K : (d.cell r.root W).Cut)
    (hk : ∀ y, y ∈ K ↔ ∀ i, y ∈ r.image d W i) :
    r.star.vol d W = len K := by
  apply test_vol _ _ hm K (eval _ ())
  · exact ⟨fun _ _ h => funext fun _ => h, fun z => ⟨fun _ => z,rfl⟩⟩
  · intro y
    simpa using hk (y ())

theorem test_le (d : GDiag M ι C) (W) :
    (r.test m).vol d W ≤ (∑ i, (d.cell (r.leaf i) W).vol) +
      ∑ _ : J, (d.cell r.root W).vol :=
  ((r.test m).vol_le_sum d W).trans_eq (Fintype.sum_sum_type _)

end Rooted

abbrev Leg := Bool × Fin 2
abbrev Quad (ι : Bool → Type) := Rooted ι Leg

namespace Quad

def coeff : Leg → Bool → ℤ
  | (false,0) => (cond · 0 1)
  | (false,1) => (cond · 1 0)
  | (true,0) => (cond · (-1) 1)
  | (true,1) => (cond · 0 1)

variable (q : Quad ι)

/-- The score test. -/
@[implicit_reducible] def score : DTest ι := q.test coeff

/-- Choose two legs. -/
@[implicit_reducible] def two (z w : Leg) : Rooted ι Bool where
  root := q.root
  leaf b := q.leaf (cond b w z)
  reach _ := q.reach _

variable [∀ b, Finite (ι b)] {C : Stage} {M : MarkAlg}
variable {d : GDiag M ι C} {W : DWidth ι}

local notation "A" => q.image d W (false,0)
local notation "B" => q.image d W (false,1)
local notation "H" => q.image d W (true,0)
local notation "D" => q.image d W (true,1)

theorem two_vol (z w : Leg) (hm : q.Monic d W) :
    (q.two z w).star.vol d W = len (q.image d W z ⊓ q.image d W w) := by
  apply Rooted.star_vol _ (fun b => hm (cond b w z))
  intro x
  rw [Bool.forall_bool]
  exact Iff.rfl

theorem star_vol (hm : q.Monic d W) :
    q.star.vol d W = len (A ⊓ D ⊓ B ⊓ H) := by
  apply Rooted.star_vol _ hm
  intro x
  simp only [Cut.mem_inf, Prod.forall, Bool.forall_bool, Fin.forall_fin_two]
  tauto

theorem score_vol (hm : q.Monic d W) :
    q.score.vol d W = len (sol A B H D) := by
  apply Rooted.test_vol _ _ hm _ ((eval _ false).prod (eval _ true))
  · constructor
    · intro x y h; funext b; cases b
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · rintro ⟨x,y⟩; exact ⟨(cond · y x),rfl⟩
  · intro y
    change (y false, y true) ∈ _ ↔ _
    simp [coeff, Fin.forall_fin_two, sub_eq_neg_add]
    tauto

theorem score_le {T : ℝ} (hroot : (d.cell q.root W).vol ≤ T)
    (hleaf : ∀ i, (d.cell (q.leaf i) W).vol ≤ T) :
    q.score.vol d W ≤ 6 * T := by
  refine (q.test_le coeff d W).trans ((add_le_add
    (Finset.sum_le_sum (fun i _ => hleaf i)) (Finset.sum_le_sum (fun _ _ => hroot))).trans_eq ?_)
  simp [Leg]
  ring

end Quad

/-! ## Pencil on the quotient by sections -/

variable [∀ b, Finite (ι b)] {C : Stage} {M : MarkAlg}
variable {d : GDiag M ι C} {U V W : DWidth ι} {f : DFace ι} {a b : FLbl M ι}

theorem seval_len {p : PCFace ι} {h : f ≤ p.val}
    (hp : Function.Injective (d.seval p h U)) :
    len (d.seval p h U).range = d.vol f U :=
  Hom.len_map_of_injective hp ⊤

/-- To come from sections, both multiples coming from sections suffices (assuming
injectivity at the last width). -/
theorem seval_both (hd : d.Pencils) (hab : a.Pencil b)
    (ha : U + a.deg = V) (hb : U + b.deg = V) (hl : V + b.deg = W)
    {p : PCFace ι} {h : f ≤ p.val} (hp : Function.Injective (d.seval p h W))
    {z : d.cell p U}
    (h₁ : (d.op p a).run U V z ∈ (d.seval p h V).range)
    (h₂ : (d.op p b).run U V z ∈ (d.seval p h V).range) :
    z ∈ (d.seval p h U).range := by
  obtain ⟨x,hx⟩ := Hom.mem_range.mp h₁
  obtain ⟨y,hy⟩ := Hom.mem_range.mp h₂
  let g : { _g : DFace ι // True } := ⟨f,trivial⟩
  have hxy : (d.sections.op g b).run V W x = (d.sections.op g a).run V W y := by
    apply hp
    rw [d.eval_op_apply g, d.eval_op_apply g, hx, hy, ← Hom.comp_apply, ← Hom.comp_apply,
      ← GOp.run_mul_right _ (d.op p a) ha, ← GOp.run_mul_right _ (d.op p b) hb,
      (d.op_commute p b a).eq]
  obtain ⟨w,wa,wb⟩ := (hd.sections g hab).lift ha hb hl hxy
  refine Hom.mem_range.mpr ⟨w, (hd p hab).joint.pair_injective ha hb (Prod.ext ?_ ?_)⟩
  · exact (d.eval_op_apply g a p h U V w).symm.trans ((congrArg _ wa).trans hx)
  · exact (d.eval_op_apply g b p h U V w).symm.trans ((congrArg _ wb).trans hy)

namespace Rooted

variable {I : Type} (r : Rooted ι I) {i j : I}

theorem image_len (hm : r.Monic d U) (i) :
    len (r.image d U i) = (d.cell (r.leaf i) U).vol :=
  Hom.len_map_of_injective (hm i) ⊤

theorem seval_le {h : f ≤ r.root.val} (hi : f ≤ (r.leaf i).val) :
    (d.seval r.root h U).range ≤ r.image d U i := by
  intro x hx
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨_,d.res_eval_apply hi (r.reach i) U y⟩

theorem image_closed (a) {x} (hx : x ∈ r.image d U i) :
    (d.op r.root a).run U V x ∈ r.image d V i := by
  obtain ⟨y,rfl⟩ := Hom.mem_range.mp hx
  exact Hom.mem_range.mpr ⟨_,d.res_op_apply (r.reach i) a U V y⟩

theorem intersection_pencil (hd : d.Pencils) (hab : a.Pencil b)
    (ha : U + a.deg = V) (hb : U + b.deg = V) (hl : V + b.deg = W)
    {h : f ≤ r.root.val}
    (hi : f ≤ (r.leaf i).val) (hj : f ≤ (r.leaf j).val)
    (hu : Function.Injective (d.seval r.root h U))
    (hv : Function.Injective (d.seval r.root h V))
    (hw : Function.Injective (d.seval r.root h W)) :
    len (r.image d U i ⊓ r.image d U j) + 2 * d.vol f V ≤
      d.vol f U + 2 * len (r.image d V i ⊓ r.image d V j) := by
  let g := GOp.pair (d.op r.root a) (d.op r.root b) U V V
  rw [two_mul, ← seval_len hv, ← Cut.len_prod, ← g.len_grade]
  apply add_le_add
  · rw [← seval_len hu]
    exact len_mono fun _ hx => seval_both hd hab ha hb hl hw hx.2.1 hx.2.2
  · rw [two_mul, ← Cut.len_prod]
    apply len_mono
    apply sup_le
    · exact Hom.map_le.mpr fun _ hx =>
        ⟨⟨r.image_closed a hx.1, r.image_closed a hx.2⟩,
          ⟨r.image_closed b hx.1, r.image_closed b hx.2⟩⟩
    · have e : (d.seval r.root h V).range ≤ _ := le_inf (r.seval_le hi) (r.seval_le hj)
      exact fun _ hx => ⟨e hx.1,e hx.2⟩

end Rooted
end OAI.NumberTheory.BSD.C05.Probe
