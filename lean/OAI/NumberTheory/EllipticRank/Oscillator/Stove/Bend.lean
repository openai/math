module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Frame

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

def bisect (x : Peg I → V.Pt) (p) :=
  (x (west p)).seg (x (east p)) (1/2)

open Classical in
def bend (x : Peg I → V.Pt) (p q) :=
  if q = p then bisect x p else x q

variable {x : Peg I → V.Pt} {p : Peg I}
variable {f : I → ℕˢ → V.Pt}

theorem frame_bend (h : Frame f x) (hp : hot p) : Frame f (bend x p) := by
  have := h.legal
  refine ⟨by unfold bend bisect; legal,fun q hq => ?_⟩
  rw [bend,ite_eq_right (show q ≠ p by rintro rfl; contradiction)]
  exact h.fixed _ hq

theorem saving (x : Peg I → V.Pt) (hp : hot p) :
    gauge (spot p) * (x p).d (bisect x p) ^ 2 ≤
      wireBill x (ipair p p) - wireBill (bend x p) (ipair p p) := by
  rw [wire_diag _ hp,wire_diag _ hp,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (gauge_nonneg _)
  unfold pairBill bend
  rw [ite_eq_left rfl,ite_eq_right (hot_ne hp).1,ite_eq_right (hot_ne hp).2,d_comm _ (bisect ..)]
  unfold bisect

  generalize x (west p) = a
  generalize x (east p) = b
  generalize x p = c
  have e z := d_seg_sq a b z (t:=1/2) (by cash) (by cash)
  cash [e a,e b,e c,d_self a,d_self b,d_comm c a,d_comm c b,d_comm a b,
    sq_nonneg ((a.seg b (1/2)).d c)]

variable {z : V.Pt} {R : topS.R}

theorem elsewhere (span : ∀ q, (x q).d z ≤ R)
    (u) (ne : u ≠ ipair p p) :
    wireBill (bend x p) u ≤ wireBill x u + gauge (spot p) * (8*R^2) / cQ 951 := by
  have rad q : (bend x p q).d z ≤ R := by
    unfold bend bisect; split
    · exact le_trans (d_seg _ _ _ (by cash) (by cash))
        (by cash [span (west p),span (east p)])
    · exact span q
  have diam r s : (bend x p r).d (bend x p s) ^ 2 ≤ 4*R^2 := by
    have h := d_triangle (bend x p r) z (bend x p s)
    rw [d_comm z] at h
    cash [rad r,rad s,d_nonneg (bend x p r) (bend x p s)]
  have pos : 0 < cQ 951 := by rtrop
  have b := (gauge_bounds (spot p)).1
  unfold wireBill; dsimp only; split

  · rename_i h
    have neq : ifst u ≠ p := by
      intro e; apply ne
      have e' := h.1.symm.trans e
      standardize with e e'
      exact Prod.ext e e'
    have next := hot_next h.2
    generalize ifst u = q at *
    by_cases step : (spot p).k = (spot q).k+1
    · have : pairBill (bend x p) q ≤ 8*R^2 := by
        unfold pairBill; cash [diam q (west q),diam q (east q)]
      have : 0 ≤ pairBill x q := by unfold pairBill; positivity
      cash [gauge_nonneg (spot q), gauge_step _ _ step]
    · have w : west q ≠ p := fun e => step (e ▸ next.1)
      have r : east q ≠ p := fun e => step (e ▸ next.2)
      rw [show pairBill (bend x p) q = pairBill x q by simp [pairBill,bend,neq,w,r]]
      cash
  · cash [diam (ifst u) (isnd u)]

theorem Fit.residual [Compact I] {ε} (k : Fit f x ε) (he : ε ≤ 1)
    (span : ∀ q, (x q).d z ≤ R) (pr : 1 ≤ R) (hp : hot p) :
    (x p).d (bisect x p) ≤ R / cQ 949 := by
  have gp := (gauge_bounds (spot p)).1
  have pos : 0 < cQ 951 := by rtrop
  have loc := saving x hp
  have d := frame_bend k.toFrame hp
  have err := bill_single k.legal d.legal _ _ (by cash)
    (by cash) (elsewhere span)
  let g := gauge (spot p)
  have e : g * (x p).d (bisect x p) ^ 2 ≤
      1 + cQ 940 * (g * (8*R^2) / cQ 951) :=
    loc.trans (err.trans (by cash [k.bound d]))
  clear loc err
  have ratio : (1+8*cQ 940) / cQ 951 ≤ 1 / cQ 949 ^ 2 := by rtrop
  have low : 1 ≤ g * R^2 / cQ 951 := by
    rw [le_div_iff₀ pos,one_mul]
    exact gp.trans (le_mul_of_one_le_right (by cash) (one_le_pow₀ pr))
  have pos' : 0 < cQ 949 := by rtrop
  apply le_of_sq_le_sq _ (by cash)
  rw [← mul_le_mul_iff_right₀ (show 0 < g by cash)]
  refine e.trans ((add_le_add_left low _).trans ?_)
  calc
    _ = g * R^2 * ((1+8*cQ 940) / cQ 951) := by ring
    _ ≤ g * R^2 * (1 / cQ 949 ^ 2) :=
      mul_le_mul_of_nonneg_left ratio (by cash)
    _ = _ := by ring
