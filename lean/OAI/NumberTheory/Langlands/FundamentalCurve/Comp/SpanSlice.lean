module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard.LoomYard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.RackPie

/-! Monomial slice kernels -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Shutter Toric MDS Audit
open Arith (Coherent)

variable {ι : Type} [Fintype ι]
variable {B : Base} [Coherent B.R]
variable {A C : B.R.Bundle}
open scoped Ac
variable {L : ℝ} (Y : Yard B L) (e : ι ↪ ℕ)

def Short (e : ι ↪ ℕ) (a : Shape) := ∀ j ∉ Set.range e, a j = 1

variable {e} {a b : Shape}

lemma Short.mult (h : Short e a) : a.mult = ∏ i, (a (e i) : ℝ) := by
  rw [Shape.mult, finprod_eq_prod_of_mulSupport_subset _ (s:=Finset.univ.map e),Finset.prod_map]
  intro j hj
  by_contra k
  have n : j ∉ Set.range e := by simpa using k
  exact hj (by change (a j : ℝ) = 1; rw [h j n,Rat.cast_one])

namespace Yard
variable (e) (f : Slice a b) (I : Box L) (w : ℝ)

lemma proj_full : (Y.jet.projSG f I w).push ⊤ = ⊤ := by
  have h := Y.laws.proj f I w 0 (.ofDyad 1) (b 0)
  change _ = (Y.axis _ _ _ _).pkt _ ((b 0 : ℝ)-0) at h
  erw [sub_zero,MDS.top (Y.axis b I w 0) _ le_rfl] at h
  exact top_unique (h.ge.trans ((Y.jet.projSG ..).push_mono le_top))

def outside := ⨆ i, Y.pkt a I w (e i) .origin (f.lo (e i)) ⊔
  Y.pkt a I w (e i) .infinity (f.hi (e i))

omit [Fintype ι] in
lemma outside_le : Y.outside e f I w ≤ (Y.jet.projSG f I w).ker := by
  refine iSup_le fun i => sup_le ?_ ?_
  all_goals
    rw [← Mor.pull_bot,← Mor.push_le_iff,pkt,Y.laws.proj, Slice.dropAt,sub_self]
    exact ((Y.axis ..).bot _ le_rfl).le

variable (P : ι → DyadRoot)

/-- Dyadic packets filling precisely the slice. -/
def pad (Y : Yard B L) (e : ι ↪ ℕ) (a b : Shape) (I : Box L) (w : ℝ) (P : ι → DyadRoot) :=
  (Y.rack e a I w).shape (Site.ofDyad ∘ P) (fun i => b (e i))

lemma pad_sup :
    Y.pad e a b I w P ⊔ Y.outside e f I w = ⊤ := by
  let s (i : ι) : Stencil (a (e i)) (Fin 3) := {
    pt := ![Site.origin,.ofDyad (P i),Site.infinity]
    d := ![(f.lo (e i) : ℝ),b (e i),f.hi (e i)]
    nn := by
      intro j
      fin_cases j
      · exact Rat.cast_nonneg.mpr (f.nonneg _)
      · exact (b.cast_pos _).le
      · exact Rat.cast_nonneg.mpr (f.hi_nonneg _)
    sum := by
      simp [Fin.sum_univ_succ,← add_assoc]
      exact_mod_cast f.eq (e i)
    inj := by
      intro j k h
      fin_cases j <;> fin_cases k <;> first | rfl | cases h }
  let p := (Y.rack e a I w).facets s
  refine top_unique (p.full.ge.trans (iSup_le fun j => ?_))
  by_cases h : j = fun _ => 1
  · subst j; exact le_sup_left
  obtain ⟨i,n⟩ : ∃ i, j i ≠ 1 := not_forall.mp (fun k => h (funext k))
  change (Y.rack ..).shape _ _ ≤ _
  refine le_sup_of_le_right (le_iSup_of_le i (iInf_le_of_le i ?_))
  dsimp only
  generalize j i = k at *
  fin_cases k
  · exact le_sup_left
  · exact (n rfl).elim
  · exact le_sup_right

variable {e}

lemma piece_rank (ha : Short e a) (P) {z} (l : ∀ i, z i ∈ Set.Icc 0 (a (e i) : ℝ))
    {U} (k : (Y.rack e a I w).Holds U) {m} (r : rk U = a.mult * m) :
    rk ((Y.rack e a I w).shape P z ⊓ U) = (∏ i, z i) * m := by
  erw [Rack.rank_inf _ k,r,Rack.share_eq _ _ l,← ha.mult,← mul_assoc,
    div_mul_cancel₀ _ a.mult_pos.ne']

lemma pad_push :
    (Y.jet.projSG f I w).push (Y.pad e a b I w P) = ⊤ := by
  have h := Y.proj_full f I w
  conv_lhs at h =>
    rw [← Y.pad_sup e f I w P,Mor.push_sup]
  have z := Y.outside_le e f I w
  rw [← Mor.pull_bot,← Mor.push_le_iff,le_bot_iff] at z
  rwa [z,sup_bot_eq] at h

omit [Coherent B.R] in
lemma slot_rank (a) : rk (⊤ : (Y.slot a I w).Cut) = a.mult * I.mass := by
  rw [Sb.rk_top]
  exact Y.rank ..

lemma pad_disjoint (ha : Short e a) (hb : Short e b) :
    Disjoint (Y.pad e a b I w P) (Y.jet.projSG f I w).ker := by
  have r : rk ((Y.jet.projSG f I w).push (Y.pad e a b I w P)) +
      rk (Y.pad e a b I w P ⊓ (Y.jet.projSG f I w).ker) = rk (Y.pad e a b I w P) :=
    (len _).sb_push_add _ _
  have k : rk (Y.pad e a b I w P) = b.mult * I.mass := by
    rw [hb.mult,← inf_top_eq (a := Y.pad ..), pad]
    exact Y.piece_rank _ _ ha _ (fun _ =>
      ⟨(b.cast_pos _).le,Rat.cast_le.mpr (f.len_le _)⟩) (Rack.holds_top _) (Y.slot_rank ..)
  rw [Y.pad_push,Y.slot_rank,k] at r
  rw [disjoint_iff]
  exact (eq_of_le_of_rk_ge bot_le (by rw [Sb.rk_bot]; linarith only [r])).symm

lemma ker_proj (ha : Short e a) (hb : Short e b) :
    (Y.jet.projSG f I w).ker = Y.outside e f I w := by
  have h := inf_sup_assoc_of_le (Y.pad e a b I w (fun _ => 1)) (Y.outside_le e f I w)
  rw [(Y.pad_disjoint f I w _ ha hb).symm.eq_bot,bot_sup_eq,Y.pad_sup,inf_top_eq] at h
  exact h.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Yard
