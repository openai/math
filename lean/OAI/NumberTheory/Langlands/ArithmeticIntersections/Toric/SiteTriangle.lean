module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive

/-! Ultrametric and rotation invariance for the chordal distance. -/
public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric

open _root_.NumberField

variable {F : LField} {ζ η : DyadRoot}

lemma DyadRoot.Over.mul (h : Over ζ F) (k : Over η F) : Over (ζ * η) F := by
  rw [Over,map_mul]
  exact F.subfield.mul_mem h k

lemma DyadRoot.Over.eval'_mul (h : Over ζ F) (k : Over η F) :
    eval' F (ζ * η) = eval' F ζ * eval' F η := by
  apply RingOfIntegers.ext
  apply F.emb.injective
  simp [(h.mul k).emb_eval',h.emb_eval',k.emb_eval']

namespace Site
variable {P Q : Site} (v : FinPlace F)

lemma Over.rotate_over (hp : P.Over F) (hz : DyadRoot.Over ζ F) : (P.rotate ζ).Over F := by
  cases P with
  | unit _ _ => exact over_unit.mpr (hz.mul (over_unit.mp hp))
  | _ => exact hp

private lemma den'_rotate (P : Site) : (P.rotate ζ).den' F = P.den' F := by
  cases P <;> rfl

private lemma num'_rotate (hp : P.Over F) (hn : P ≠ .infinity) (hz : DyadRoot.Over ζ F) :
    (P.rotate ζ).num' F = DyadRoot.eval' F ζ * P.num' F := by
  cases P with
  | infinity => contradiction
  | unit _ _ => simp [rotate,num',hz.eval'_mul (over_unit.mp hp),mul_left_comm]
  | _ => simp [rotate,num']

lemma dist_rotate (hz : DyadRoot.Over ζ F) (hp : P.Over F) (hq : Q.Over F) :
    Site.dist v (P.rotate ζ) (Q.rotate ζ) = Site.dist v P Q := by
  by_cases np : P = .infinity
  · subst P
    change Site.dist v .infinity _ = _
    simp only [dist,det',den'_rotate]
    simp [den']
  by_cases nq : Q = .infinity
  · subst Q
    change Site.dist v _ .infinity = _
    simp only [dist,det',den'_rotate]
    simp [den']
  have e : (P.rotate ζ).det' F (Q.rotate ζ) = DyadRoot.eval' F ζ * P.det' F Q := by
    simp only [det',den'_rotate,num'_rotate hp np hz,num'_rotate hq nq hz]
    ring
  simp only [dist,e]
  push_cast
  rw [map_mul,hz.abv_eval',one_mul]

lemma contact_rotate (hz : DyadRoot.Over ζ F) (hp : P.Over F) (hq : Q.Over F) :
    Site.contact v (P.rotate ζ) (Q.rotate ζ) = Site.contact v P Q := by
  simp [contact,dist_rotate v hz hp hq]

lemma dist_triangle (P : Site) {R : Site} (hr : R.Over F) (Q : Site) :
    dist v P Q ≤ max (dist v P R) (dist v R Q) := by
  obtain ⟨a,b,h⟩ := hr.isCoprime
  let c (S : Site) := a * S.num' F + b * S.den' F
  have eq : P.det' F Q = c Q * P.det' F R + c P * R.det' F Q := by
    rw [← one_mul (P.det' F Q),← h]
    dsimp only [c,det']
    ring
  rw [dist,eq]
  push_cast
  refine (v.isNonarchimedean _ _).trans (max_le_max ?_ ?_) <;>
    rw [map_mul] <;>
    exact mul_le_of_le_one_left (AbsoluteValue.nonneg ..) (v.abv_int_le_one _)

lemma dist_eq_of_close {R : Site} (hr : R.Over F)
    (hq : Q.Over F) (h : dist v R Q < dist v P R) :
    dist v P Q = dist v P R := by
  apply le_antisymm ((dist_triangle v P hr Q).trans (max_le le_rfl h.le))
  rcases le_max_iff.mp (dist_triangle v P hq R) with k|k
  · exact k
  rw [dist_comm _ Q] at k
  exact (not_lt_of_ge k h).elim

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Site
