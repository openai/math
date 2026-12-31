module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Ramp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bastion.Extent

/-!
Polynomial head request and arm bounds at all taxes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

namespace Bastion

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {t b : ℝ}
variable {G : Plot M w a t} {x y : M.A v t} {τ : ℝ}

structure Run (G : Plot M w a t) (b : ℝ) (k : ℕ) where
  T : Rig w a (G.rack b k)
  ready : T.Ready
  pos : 0 < b

namespace Run

variable {k : ℕ} (R : Run G b k)

def Y := bundle R.T.c

def head (τ : ℝ) : D.Basket :=
  D.full (0,t) (G.raw R.Y) (b + G.n*τ)

def part (v : World D) (j : Bool) : M.A v t := M.val v t (R.T.c.x j)
def total (v : World D) : M.A v t := ∑ j, R.part v j

variable [Engine] [Nontrivial N] [Good M]

lemma data (h : R.T.c.over τ ≤ v) :
    v.Live t R.Y ∧ M.val v t R.Y = R.total v :=
  val_sum (M := M) (S := Finset.univ) fun j _ => ((R.T.rides τ j).live t).extend h

lemma legal (τ) : (R.T.c.over τ).Legal (R.head τ) :=
  (G.val_raw (R.T.c.le_over τ) (R.data le_rfl).1).1.isOpen.legal_full

lemma addon : R.T.AddOn R.head where
  legal _ := R.legal _
  taxes h := by
    unfold head
    rw [mul_zero,add_zero]
    exact taxes_full _ _ h

lemma from_head (P : R.T.Done R.head τ v) :
    Grade (G.value (R.total v)) (b + G.n*τ) := by
  obtain ⟨l,e⟩ := R.data P.over
  rw [← e,← G.val_raw_iff P.le l]
  have h : v.Has (D.full (0,t) (G.raw R.Y) (b + G.n*τ)) := P.head
  exact ⟨(G.val_raw P.le l).1,h.full.read⟩

section
variable (P : R.T.Active τ v)
include P

lemma leads (j q) (r : ℝ) :
    (↑r ≤ level a (R.part v j) q) ↔
      (↑(t*q.im + r) ≤ level a (M.val v 0 (R.T.c.x j)) q) := by
  rw [← level_tilt (across a (Good.rel_val (P.rides j).compact 0 t)),sub_zero,
    add_comm (t*q.im),WithTop.coe_add, WithTop.add_le_add_iff_right WithTop.coe_ne_top]
  rfl

lemma level_part (j q) (r : ℝ) (h : t*q.im + r ≤ G.ask b k q + τ) :
    ↑r ≤ level a (R.part v j) q :=
  (R.leads P j q r).mpr ((WithTop.coe_le_coe.mpr h).trans (P.yields R.ready M j q))

lemma grade (j : Bool) : Grade (R.part v j) τ :=
  (grade_iff a).mpr (.of_forall fun q => R.level_part P j q τ
    (by linarith [G.zero_le_ask b k q]))

lemma total_grade : Grade (R.total v) τ :=
  grade_sum fun j _ => R.grade P j


lemma part_proj (j : Bool) :
    (M.cuts v t a).proj (strip k j).cell (R.total v) = R.part v j := by
  have h (i) : (M.cuts v t a).On (strip k i).cell (R.part v i) :=
    (P.rides i).on ..
  rw [total,map_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · exact h j
  · exact fun i _ e => (h i).disjoint (strip_disjoint k e)

lemma part_off (j : Bool) :
    Grade (R.part v j - (M.cuts v t a).proj G.C (R.part v j)) (b+1+τ) := by
  refine (grade_iff a).mpr (.of_forall fun q => ?_)
  by_cases hq : q ∈ G.C
  · rw [← level_proj hq,map_sub,CellCuts.proj_proj,inf_idem,sub_self,level_zero]
    exact le_top
  · have h := R.level_part P j q (b+1+τ) (by linarith [G.exterior b k hq])
    rw [sub_eq_add_neg]
    exact (le_min h (by rw [level_neg]; exact h.trans (level_proj_le ..))).trans (level_add ..)
end


lemma taxed (P : R.T.Done R.head τ v) (ht : τ ≤ -b) (j) :
    Posted M a v (R.T.c.x j) (fun q => G.earn b k q + τ) := by
  have h := G.boost P.le (by linarith) (by linarith [R.pos])
    (R.total_grade P.toActive) (R.from_head P)
  have g := grade_proj a (strip k j).cell h
  rw [R.part_proj P.toActive] at g
  intro q
  change (↑(G.earn b k q + τ) : WithTop ℝ) ≤ _
  rw [Plot.earn,eval_vert,← max_add_add_right,WithTop.coe_max]
  refine max_le (P.yields R.ready M j q) ?_
  rw [add_assoc]
  exact (R.leads P.toActive ..).mp (level_base g _ _)

lemma lower : R.T.c.Floor (R.T.total R.head 0) (G.lo b k) :=
  R.addon.lower (M := M) (fun _ => G.rate_earn b k)
    ((eventually_le_atBot _).mono fun _ ht j _ P _ =>
      (R.taxed P ht j).mono (fun _ => min_le_right ..))

end Run

end Bastion

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
