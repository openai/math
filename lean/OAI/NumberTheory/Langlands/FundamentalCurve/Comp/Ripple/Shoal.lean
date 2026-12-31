module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple.Canal
public import OAI.NumberTheory.Langlands.RankHomLimit
public import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Dyadic rectangle filling
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B]
variable {X Y Z : B.R.Bundle}


structure Raft (e : ℝ) where
  ζ : DyadRoot
  d : ℝ
  h : ℝ
  nd : 0 ≤ d
  nh : 0 ≤ h
  sum : d + h ≤ e

variable (s : Span B) (a : Canal X) (b : Canal Y) {e : ℝ}

def Raft.tile (r : Raft e) : (X.tensor Y).Cut :=
  (a.row r.ζ r.d).tensor (b.row r.ζ r.h)

def bank (e) := ⨆ r : Raft e, s.sp (X.tensor Y) (r.tile a b)

variable {s a b} (p : a.Good s) (q : b.Good s) {t : ℝ}

lemma tiled (ζ) {d h : ℝ} (l : 0 ≤ d) (m : 0 ≤ h) (n : d+h ≤ e) :
    s.L X Y (a.head s ζ d) ⊓ s.R X Y (b.head s ζ h) ≤ bank s a b e := by
  unfold Canal.head
  rw [←s.rect]
  exact le_iSup (fun r : Raft e => s.sp _ (r.tile a b)) ⟨ζ,d,h,l,m,n⟩

include q in
lemma project (z : 0 ≤ t) (u : t < e) {C : s.cuts X}
    {S : Set Site} (fin : S.Finite)
    (fresh : ∀ ζ, Site.ofDyad ζ ∉ S → C ⊔ a.head s ζ t = ⊤) :
    s.L X Y C ⊔ bank s a b e = ⊤ := by
  have w := congrArg (s.R X Y) (q.fresh fin (sub_pos.mpr u))

  simp only [RankHom.map_iSup,map_top] at w
  rw [eq_top_iff,←w]
  refine iSup_le fun ζ => iSup_le fun no => ?_
  rw [←top_inf_eq (s.R X Y _),←map_top (s.L X Y).toBoundedLatticeHom,←fresh ζ no]
  rw [s.distributeL _ _ (q.rat ..)]
  exact sup_le_sup inf_le_left (tiled _ z (sub_nonneg.mpr u.le) (by linarith))

include p q

lemma bank_L (z : 0 ≤ t) (l : t ≤ 1) (u : t < e) {P} (d : Dot P) :
    s.L X Y (a.wet s P (1-t)) ⊔ bank s a b e = ⊤ :=
  project q z u (Set.finite_singleton P) (fun _ no =>
    p.pair d (dot_root _) (Ne.symm no) z l)

lemma bank_R (z : 0 ≤ t) (l : t ≤ 1) (u : t < e) {P} (d : Dot P) :
    s.R X Y (b.wet s P (1-t)) ⊔ bank s a b e = ⊤ := by
  have w := congrArg (s.L X Y) (p.fresh (Set.finite_singleton P) (sub_pos.mpr u))
  simp only [RankHom.map_iSup,map_top] at w
  rw [eq_top_iff,←w]
  refine iSup_le fun ζ => iSup_le fun no => ?_
  have f := q.pair d (dot_root ζ) (Ne.symm no) z l
  rw [←top_inf_eq (s.L X Y _),←map_top (s.R X Y).toBoundedLatticeHom,←f]
  rw [s.distributeR _ _ (p.rat ..)]
  refine sup_le_sup inf_le_left ?_
  rw [inf_comm]
  exact tiled _ (sub_nonneg.mpr u.le) z (by linarith)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Ripple
