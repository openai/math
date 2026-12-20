module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.RankCircuits.Flags.Hinge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

open Arena Tally
section
variable {G : Scale}

/-- Squared tail changes little on perturbing both points within shift brackets. -/
theorem shake_tail {A : Arena G} {U : A.Obj} {S D : G.R}
    {X Y X' Y' : U.Pt} (bx : X.box S) (by' : Y.box S)
    (ex : X.shift (-D) ≤ X' ∧ X' ≤ X.shift D)
    (ey : Y.shift (-D) ≤ Y' ∧ Y' ≤ Y.shift D)
    (d : 0 ≤ D) (s : D ≤ S)
    {a b : G.R} (al : |a| ≤ S) (eb : |a-b| ≤ D) :
    |X.tail Y a ^ 2 - X'.tail Y' b ^ 2| ≤ 40*S*D*U.mass := by
  have lo := pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.1 ey.2
    (le_refl b)) 2
  have hi := pow_le_pow_left₀ (Pt.tail_nonneg ..) (Pt.tail_mono _ _ _ _ ex.2 ey.1
    (le_refl b)) 2
  rw [abs_sub_le_iff]
  constructor
  · refine (sub_le_sub_left lo _).trans ?_
    flat X Y using bx,by'
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1 = (10*S)*(4*D) by ring]
    apply mul_le_mul <;> cash
  · refine (sub_le_sub_right hi _).trans ?_
    flat X Y using bx,by'
    rw [sq_sub_sq]
    clear lo hi
    rw [show 40*S*D*1 = (10*S)*(4*D) by ring]
    apply mul_le_mul <;> cash
end

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

def Close (X Y : V.Flag) :=
  X.box certRadius ∧ X.finePt.shift (-(G.res step)) ≤ Y.finePt ∧
    Y.finePt ≤ X.finePt.shift (G.res step)

theorem close_self {X : V.Flag} (hx : X.box certRadius) : Close X X := by
  have d : 0 ≤ G.res step := by rtrop
  refine ⟨hx, ?_, ?_⟩
  · simpa only [Pt.shift_zero] using
      (Pt.shift_mono (le_refl X.finePt) (neg_nonpos.mpr d))
  · simpa only [Pt.shift_zero] using Pt.shift_mono (le_refl X.finePt) d

theorem close_round {X : V.Flag} (hx : X.box certRadius) :
    Close X (X.round (grid G).ends) := by
  have box : X.Within (grid G).lo (grid G).hi := by rw [mesh.lo,mesh.hi]; exact hx
  obtain ⟨l,r⟩ := box.round_bounds (grid G).ends mesh.fine
  have e := Flag.finePt_mono l
  have d := Flag.finePt_mono r
  rw [Flag.finePt_shift,Scale.res_neg] at e
  rw [Flag.finePt_shift] at d
  exact ⟨hx,e,d⟩

theorem shake {X Y X' Y' : V.Flag}
    (cx : Close X X') (cy : Close Y Y')
    {a b : G.R} (al : |a| ≤ G.res certRadius) (eb : |a-b| ≤ G.res step) (k) :
    |hear k a X Y - hear k b X' Y'| ≤
      80 * G.res certRadius * G.res step * V.dim := by
  have d : 0 ≤ G.res step := by rtrop
  have s : G.res step ≤ G.res certRadius := by rtrop
  have sx := cx.1.finePt (by trop)
  have sy := cy.1.finePt (by trop)
  rw [← mass_fine]
  unfold hear
  split
  · refine le_trans (shake_tail sx sy cx.2 cy.2 d s al eb) ?_
    gcongr <;> cash
  · have e (U W : V.Flag) : U.d W ^ 2 =
        U.finePt.tail W.finePt 0 ^ 2 + W.finePt.tail U.finePt 0 ^ 2 := by
      simpa using! (U.finePt.tail_sum W.finePt 0).symm
    have z : |(0 : G.R)| ≤ G.res certRadius := by cash
    have w : |(0 : G.R)-0| ≤ G.res step := by cash
    rw [e,e]
    cash only [shake_tail sx sy cx.2 cy.2 d s z w, shake_tail sy sx cy.2 cx.2 d s z w]

/-- Lane-averaged statistic through accuracy unaffected. -/
theorem shake_avg (pos : 0 < V.dim)
    {X Y X' Y' : Track p → V.Flag}
    (cx : ∀ l, Close (X l) (X' l)) (cy : ∀ l, Close (Y l) (Y' l))
    {a b : G.R} (al : |a| ≤ G.res certRadius) (eb : |a-b| ≤ G.res step) (k)
    (lx : Legal X := by legal) (ly : Legal Y := by legal)
    (mx : Legal X' := by legal) (my : Legal Y' := by legal) :
    ((ravg fun l => hear k a (X l) (Y l))/V.dim).val =ₐ[accuracy.v]
      ((ravg fun l => hear k b (X' l) (Y' l))/V.dim).val := by
  have h : |(ravg fun l => hear k a (X l) (Y l))/V.dim -
      (ravg fun l => hear k b (X' l) (Y' l))/V.dim| ≤
      80 * G.res certRadius * G.res step := by
    rw [← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_le]
    constructor
    · focus_sum; intro l; exact (abs_le.mp (shake (cx l) (cy l) al eb k)).1
    · focus_sum; intro l; exact (abs_le.mp (shake (cx l) (cy l) al eb k)).2
  rtrop
