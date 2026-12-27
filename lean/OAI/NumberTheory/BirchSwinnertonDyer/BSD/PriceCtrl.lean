module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonPrice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spoke.SpokeCtrl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass

/-! Control of masses and prices. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {I : Type} {u : I → ℝ} {v : I → Place ℚ} {b s : I → ℝ}

namespace Place

lemma lin_logSize (h : ExpLin u (fun i => (v i).size)) : Lin u (fun i => (v i).logSize) := by
  apply h.ell.of_le'
  intro i
  rw [abs_of_nonneg ((v i).logSize_nonneg)]
  unfold logSize ell
  exact Real.log_le_log (by exact_mod_cast (v i).size_pos)
    (by rw [abs_of_nonneg (by positivity : 0 ≤ ((v i).size : ℝ))]; linarith)

lemma expLin_spare : ExpLin u (fun i => (v i).spare.size) :=
  (ExpLin.const u 3).of_le' fun i => by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (v i).size_spare

end Place

namespace P2.Controlled

variable {p : I → Seam}

lemma skin (h : Controlled u p) : ExpLin u (fun i => (p i).skin) :=
  ((ExpLin.const u 3).mul ((h.seam_decay_of_le le_rfl).norm 1)).of_le' fun i => by
    rw [abs_of_nonneg ((p i).skin_nonneg)]
    exact (p i).skin_le

lemma price (h : Controlled u p) (hb : Lin u b) (hv : ExpLin u (fun i => (v i).size))
    (hs : ExpLin u s) : ExpLin u (fun i => (p i).price (b i) (v i) (s i)) :=
  hb.exp.mul (hs.add (((ExpLin.const u 2).mul h.skin).mul
    ((ExpLin.const u 1).add (Place.lin_logSize hv).expLin)))

end P2.Controlled

namespace P4.Spoke.Ctrl
variable {w : I → Spoke}

lemma mass (h : Ctrl u w) : ExpLin u (fun i => (w i).mass) := h.seam.seam_mu

lemma nu (h : Ctrl u w) : ExpLin u (fun i => (w i).nu) := h.seam.seam_nu

lemma price (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).size)) (hs : ExpLin u s) :
    ExpLin u (fun i => (w i).price (v i) (s i)) :=
  h.seam.price h.hi hv hs

lemma revPrice (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).size)) (hs : ExpLin u s) :
    ExpLin u (fun i => (w i).revPrice (v i) (s i)) :=
  h.seam.seam_transpose.price h.lo.neg hv hs

lemma toll (h : Ctrl u w) (hv : ExpLin u (fun i => (v i).size)) (hs : ExpLin u s) :
    ExpLin u (fun i => (w i).toll (v i) (s i)) :=
  (ExpLin.const _ 0).ite (fun i => s i = 0) (h.price hv hs.abs)

end P4.Spoke.Ctrl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
