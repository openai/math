module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-! # Asymptotic symbolic matrix estimates

Including difference bounds for the inverse. In particular,
by taking differences relative to a *constant* matrix, we can work with
just drift bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge

set_option autoImplicit false

open Filter
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {G : Gauge} {k : ℕ∞} {x : ℋ E} {c : ℋ (ι → ℝ)} {m : Mask ι}
  {d e f : ℕ} {A : ℋ (E → Mat d e)} {B : ℋ (E → Mat e f)}
  {P Q : ℋ (E → Mat d)} {v : ℋ (E → X d)} {w : ℋ (E → X e)} {a b t : ℋ ℝ}

namespace Sym

lemma tp (ha : G.Sym k A x c a m) :
    G.Sym k (fun y => (A y).tp) x c a m :=
  pi fun j => pi fun i => (ha.apply i).apply j

lemma tr (hp : G.Sym k P x c a m) :
    G.Sym k (fun y => (P y).tr) x c a m :=
  sum _ fun i _ => (hp.apply i).apply i

lemma mm (ha : G.Sym k A x c a m) (hb : G.Sym k B x c b m) :
    G.Sym k (fun y => (A y).mm (B y)) x c (a * b) m :=
  pi fun i => pi fun j => sum _ fun l _ =>
    ((ha.apply i).apply l).mul ((hb.apply l).apply j)

lemma mv (ha : G.Sym k A x c a m) (hw : G.Sym k w x c b m) :
    G.Sym k (fun y => (A y).mv (w y)) x c (a * b) m :=
  pi fun i => sum _ fun j _ => ((ha.apply i).apply j).mul (hw.apply j)

lemma bil (ha : G.Sym k A x c a m) (hv : G.Sym k v x c b m)
    (hw : G.Sym k w x c t m) :
    G.Sym k (fun y => (A y).bil (v y) (w y)) x c (a * b * t) m :=
  sum _ fun i _ => sum _ fun j _ =>
    (((ha.apply i).apply j).mul (hv.apply i)).mul (hw.apply j)

lemma pull (hp : G.Sym k P x c a m) (ha : G.Sym k A x c b m) :
    G.Sym k (fun y => (P y).pull (A y)) x c (b * (a * b)) m :=
  ha.tp.mm (hp.mm ha)

lemma det (hp : G.Sym k P x c a m) :
    G.Sym k (fun y => (P y).det) x c (a ^ d) m := by
  simp only [Mat.det, Matrix.det_apply', Mat.toMatrix_apply]
  refine sum _ fun σ _ => ?_
  simpa only [one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (fixed ((σ.sign : ℤ) : ℝ)).mul (prod Finset.univ fun i _ => (hp.apply (σ i)).apply i)

/-- Difference of inverses. -/
lemma mat_inv_sub (hp : G.Sym k (fun y => (P y).inv) x c a m)
    (hq : G.Sym k (fun y => (Q y).inv) x c b m)
    (p : Ev ((P x).det ≠ 0)) (q : Ev ((Q x).det ≠ 0))
    (h : G.Sym k (fun y => P y - Q y) x c t m) :
    G.Sym k (fun y => (P y).inv - (Q y).inv) x c (a * t * b) m := by
  apply ((hp.mm h).mm hq).neg.congr
  have cp := hp.uc.continuous
  have cq := hq.uc.continuous
  evt [p, q, cp, cq]
  have ev (R : E → Mat d) (h : ContinuousAt (fun y => (R y).inv) x) (r : (R x).det ≠ 0) :
      ∀ᶠ y in 𝓝 x, (R y).det ≠ 0 := by
    have d := Mat.continuous_det.continuousAt.comp h
    simpa [Function.comp_def, Mat.det_inv] using
      d.eventually_ne (show _ ≠ 0 by simpa [Mat.det_inv] using r)
  filter_upwards [ev P cp p, ev Q cq q] with y hy hy'
  rw [Mat.mm_sub, Mat.inv_mm_self hy, Mat.sub_mm, Mat.one_mm,
    Mat.mm_assoc, Mat.mm_inv hy', Mat.mm_one, neg_sub]

end Sym

private lemma of_center {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℋ (E → F)} (h : G.Sym k (fun y => u y - u x) x c a m) :
    G.Drift k u x c a m := by
  simpa only [sub_add_cancel] using h.drift.add (Drift.const (u x))

/-- Symbolic inverse by multiplication by the constant inverse at the basepoint,
normalizing to the identity.
Only a basepoint inverse bound is needed, no bound on the matrix itself. -/
lemma Drift.sym_mat_inv (hp : G.Drift k P x c a m)
    (p : Ev ((P x).det ≠ 0)) (h : G.Dom (P x).inv b) (hb : G.Dom (a * b) 1) :
    G.Sym k (fun y => (P y).inv) x c b m := by
  have h1 : G.Drift k (fun y => (P y).mm (P x).inv) x c 1 m := by
    apply of_center
    simpa only [Mat.sub_mm] using (hp.center.mm (Sym.const h)).mono hb
  have h2 := h1.smooth_at
    ((Mat.smoothAt_inv (A := Mat.one d) (by simp)).lower le_top)
    (p.mono fun h => Mat.mm_inv h)
  have h3 := (Sym.const h).mm h2
  simp only [mul_one, Mat.inv_mm] at h3
  apply h3.congr
  exact p.mono fun h => Eventually.of_forall fun y => by
    dsimp only
    rw [Mat.inv_inv h, ← Mat.mm_assoc, Mat.inv_mm_self h, Mat.one_mm]

lemma Sym.mat_inv (hp : G.Sym k P x c 1 m)
    (p : Ev ((P x).det ≠ 0)) (h : G.Dom (P x).inv 1) :
    G.Sym k (fun y => (P y).inv) x c 1 m :=
  hp.drift.sym_mat_inv p h (by rw [mul_one]; exact Dom.refl)

lemma Drift.mat_inv (hp : G.Drift k P x c a m)
    (p : Ev ((P x).det ≠ 0)) (h : G.Dom (P x).inv b) (hb : G.Dom (a * b) 1) :
    G.Drift k (fun y => (P y).inv) x c (b * a * b) m := by
  apply of_center
  exact (hp.sym_mat_inv p h hb).mat_inv_sub (Sym.const h) p p hp.center

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge
