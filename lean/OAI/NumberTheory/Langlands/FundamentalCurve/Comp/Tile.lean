module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Terrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Socket

/-! Rank on a spectator. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} [Coherent R]
open Terrace

namespace Tile
variable (A E : R.Bundle)

lemma area (p q) (x) :
    diff (ambL A E p) (ambL A E q) (ambR A E x) =
      (rk q - rk p)*rk x := by
  unfold diff
  rw [inf_comm,amb_rk, inf_comm,amb_rk, sub_mul]

lemma covers {p c : A.Cut} {y : (A.tensor E).Cut} {x : E.Cut}
    (h : c.tensor x ≤ y) (k : ambL A E p ≤ y) :
    grCut (ambL A E p) (ambL A E (p ⊔ c)) (ambR A E x) ≤ y := by
  rw [grCut, inf_comm, amb_inf, Sb.sup_tensor]
  exact sup_le (sup_le ((amb_inf A E p x).ge.trans (inf_le_left.trans k)) h) k

lemma gain {p c : A.Cut} {y : (A.tensor E).Cut} {x : E.Cut}
    (h : c.tensor x ≤ grCut (ambL A E p) (ambL A E (p ⊔ c)) y) :
    (rk (p ⊔ c) - rk p)*rk x ≤ diff (ambL A E p) (ambL A E (p ⊔ c)) y := by
  rw [← area A E]
  have o := (ambL A E).monotone (show p ≤ p ⊔ c from le_sup_left)
  unfold diff
  rw [← rk_grCut_sub o, ← rk_grCut_sub o]
  exact sub_le_sub_right (rk_mono (covers A E h le_grCut)) _

def Part (x : A.Cut) (r : ℝ) := rk x = r * A.rank

lemma part_r {x r} (f : Part E x r) : Part (A.tensor E) (ambR A E x) r := by
  rw [Part, ← top_inf_eq (ambR A E x)]
  have e := amb_rk A E ⊤ x
  rw [map_top] at e
  rw [e,f,ext_rank,show rk (⊤ : A.Cut)=A.rank from Sb.rk_top _]
  ring

variable {A E} {X : R.Bundle}

lemma piece (i : Socket A E X) (x) {y r} (f : Part E y r) :
    rk (i.L x ⊓ i.Rr y) = r * rk (i.L x) := by
  rw [i.inf_L,i.rk_L,Socket.rect,Cable.kept i.hom_monic,
    ← amb_inf A E,amb_rk, f]
  ring

lemma fee {m u : E.Cut} {θ k} (fm : Part E m θ) (fu : Part E u k)
    (x : A.Cut) {j : (A.tensor E).Cut}
    (l : j ≤ ambR A E m) :
    rk j + (k-θ)*rk (ambL A E x) ≤ rk (j ⊔ x.tensor u) := by
  have a : j ⊓ x.tensor u ≤ x.tensor m := by
    rw [← amb_inf A E,← amb_inf A E]
    exact le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans l)
  have b := rk_mono a
  have c := rk_sup_add_rk_inf j (x.tensor u)
  rw [← amb_inf A E x m, amb_rk, fm] at b
  rw [show rk (x.tensor u)=_ from ((congrArg _ (amb_inf A E x u).symm).trans (amb_rk ..)),fu] at c
  rw [show rk (ambL A E x) = _ from ext_rk A E x]
  linarith only [b,c]

section
variable (A E) (U : R.Bundle)

/-- A socket to move between the two bracketings of a triple tensor. -/
def sock : Socket (A.tensor E) U (A.tensor (E.tensor U)) :=
  (Socket.plain E U).pref A

omit [Coherent R] in
lemma sock_rect (a : A.Cut) (x : E.Cut) (y : U.Cut) :
    (sock A E U).rect (a.tensor x) y = a.tensor (x.tensor y) := by
  rw [sock,Socket.pref_rect]
  congr 1
  exact Mor.aid_push _

lemma tail (y) :
    ambR A (E.tensor U) (ambR E U y) = (sock A E U).Rr y := by
  rw [ambR_eq,ambR_eq,Socket.R_eq,←sock_rect,←amb_inf A E,
    map_top,map_top,top_inf_eq]

lemma base (p) :
    ambL A (E.tensor U) p = (sock A E U).L (ambL A E p) := by
  rw [ambL_eq,Socket.L_eq,ambL_eq,sock_rect,←amb_inf E U,map_top,map_top,top_inf_eq]

lemma external {p q} (o : p ≤ q) (x) {y r} (f : Part U y r) :
    Holds (ambL A (E.tensor U) p) (ambL A (E.tensor U) q)
      ((sock A E U).L x) (ambR _ _ (ambR E U y)) r := by
  apply holds ((ambL _ _).monotone o)
  · rw [base A E U,base A E U,tail, grCut,←map_inf,←map_sup]
    exact piece _ _ f
  · rw [base A E U,tail]
    exact piece _ _ f

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Tile
