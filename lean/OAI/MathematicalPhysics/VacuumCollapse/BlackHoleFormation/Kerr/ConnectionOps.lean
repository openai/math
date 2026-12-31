module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.CartanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Calculus for a coordinate connection
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Covariant derivative one-form. -/
def connD (K : V n → Fin n → (E →L[ℝ] E))
    (f : V n → E) (z : V n) (i : Fin n) : E :=
  connPd K i f z

def connCurv (K : V n → Fin n → (E →L[ℝ] E))
    (i j : Fin n) (z : V n) : E →L[ℝ] E :=
  pd i (fun y => K y j) z - pd j (fun y => K y i) z +
    ((K z i).comp (K z j) - (K z j).comp (K z i))

variable {K : V n → Fin n → (E →L[ℝ] E)}
  {i j : Fin n} {f g : V n → E} {z : V n} {α β : V n → Fin n → E}

lemma smooth_connPd (hK : ContDiffAt ℝ ∞ K z) (hf : ContDiffAt ℝ ∞ f z) (i : Fin n) :
    ContDiffAt ℝ ∞ (connPd K i f) z :=
  (hf.pd i (by simp)).add ((contDiffAt_pi.mp hK i).clm_apply hf)

lemma smooth_connD (hK : ContDiffAt ℝ ∞ K z) (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (connD K f) z :=
  contDiffAt_pi.mpr (fun i => smooth_connPd hK hf i)

lemma smooth_connCurl (hK : ContDiffAt ℝ ∞ K z) (ha : ContDiffAt ℝ ∞ α z) (i j : Fin n) :
    ContDiffAt ℝ ∞ (connCurl K i j α) z :=
  (smooth_connPd hK (contDiffAt_pi.mp ha j) i).sub
    (smooth_connPd hK (contDiffAt_pi.mp ha i) j)

lemma smooth_connCurv (hK : ContDiffAt ℝ ∞ K z) (i j : Fin n) :
    ContDiffAt ℝ ∞ (connCurv K i j) z := by
  have hi := contDiffAt_pi.mp hK i
  have hj := contDiffAt_pi.mp hK j
  exact ((hj.pd i (by simp)).sub (hi.pd j (by simp))).add
    ((hi.clm_comp hj).sub (hj.clm_comp hi))

section
variable {m q : ℕ∞ω}

lemma contDiff_connPd (hK : ContDiff ℝ m K) (hf : ContDiff ℝ q f)
    (i : Fin n) (hq : m+1 ≤ q) :
    ContDiff ℝ m (connPd K i f) :=
  (hf.pd i hq).add ((contDiff_pi.mp hK i).clm_apply
    (hf.of_le ((le_self_add).trans hq)))

lemma contDiff_connD (hK : ContDiff ℝ m K) (hf : ContDiff ℝ q f)
    (hq : m+1 ≤ q) :
    ContDiff ℝ m (connD K f) :=
  contDiff_pi.mpr fun i => contDiff_connPd hK hf i hq

lemma contDiff_connCurl (hK : ContDiff ℝ m K) (ha : ContDiff ℝ q α)
    (i j : Fin n) (hq : m+1 ≤ q) :
    ContDiff ℝ m (connCurl K i j α) :=
  (contDiff_connPd hK (contDiff_pi.mp ha j) i hq).sub
    (contDiff_connPd hK (contDiff_pi.mp ha i) j hq)

end

lemma connCurl_connD (hK : DifferentiableAt ℝ K z) (hf : ContDiffAt ℝ 2 f z) (i j : Fin n) :
    connCurl K i j (connD K f) z = connCurv K i j z (f z) := by
  have hd := hf.differentiableAt (by decide)
  have hpd (i : Fin n) : DifferentiableAt ℝ (pd i f) z :=
    (hf.pd i (by decide)).differentiableAt one_ne_zero
  have hi := differentiableAt_pi.mp hK i
  have hj := differentiableAt_pi.mp hK j
  unfold connCurl connD connPd connCurv
  rw [pd_fun_add (hpd j) (hj.clm_apply hd), pd_fun_add (hpd i) (hi.clm_apply hd),
    pd_clm_apply hj hd, pd_clm_apply hi hd, pd_comm hf i j, map_add, map_add]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  abel

lemma connPd_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    connPd K i (fun y => f y + g y) z = connPd K i f z + connPd K i g z := by
  unfold connPd
  rw [pd_fun_add hf hg, map_add, add_add_add_comm]

lemma connPd_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    connPd K i (fun y => f y - g y) z = connPd K i f z - connPd K i g z := by
  unfold connPd
  rw [pd_fun_sub hf hg, map_sub, sub_add_sub_comm]

lemma connPd_smul {c : V n → ℝ} (hc : DifferentiableAt ℝ c z)
    (hf : DifferentiableAt ℝ f z) :
    connPd K i (fun y => c y • f y) z = pd i c z • f z + c z • connPd K i f z := by
  unfold connPd
  rw [pd_fun_smul hc hf, map_smul, smul_add, add_assoc]

lemma connPd_congr (h : f =ᶠ[𝓝 z] g) : connPd K i f z = connPd K i g z := by
  unfold connPd
  rw [h.pd_eq, h.eq_of_nhds]

lemma connCurl_sub (ha : DifferentiableAt ℝ α z) (hb : DifferentiableAt ℝ β z) :
    connCurl K i j (fun y => α y - β y) z =
      connCurl K i j α z - connCurl K i j β z := by
  unfold connCurl
  simp only [Pi.sub_apply]
  rw [connPd_sub (differentiableAt_pi.mp ha j) (differentiableAt_pi.mp hb j),
    connPd_sub (differentiableAt_pi.mp ha i) (differentiableAt_pi.mp hb i),
    sub_sub_sub_comm]

lemma connCurl_congr (h : α =ᶠ[𝓝 z] β) : connCurl K i j α z = connCurl K i j β z := by
  have hc (l : Fin n) : (fun y => α y l) =ᶠ[𝓝 z] fun y => β y l :=
    h.mono fun y he => congrFun he l
  unfold connCurl
  rw [connPd_congr (hc i), connPd_congr (hc j)]

lemma connPd_sum {ι : Type*} {s : Finset ι} {a : ι → V n → E}
    (h : ∀ l ∈ s, DifferentiableAt ℝ (a l) z) :
    connPd K i (fun y => ∑ l ∈ s, a l y) z = ∑ l ∈ s, connPd K i (a l) z := by
  unfold connPd
  rw [pd_fun_sum h, map_sum, Finset.sum_add_distrib]

lemma connPd_zero : connPd K i (fun _ => 0) z = 0 := by
  rw [connPd, pd_const, map_zero, add_zero]

variable (K)

lemma sum_smul_connPd (v : V n) :
    ∑ i, v i • connPd K i f z =
      fderiv ℝ f z v + (∑ i, v i • K z i) (f z) := by
  simp only [connPd, smul_add, Finset.sum_add_distrib, fderiv_apply_eq_sum_pd,
    sum_apply, smul_apply]

/-- Covariant Lie derivative of a one-form = contraction of covariant curl +
covariant derivative of contraction. -/
lemma conn_cartan {Y : V n → V n}
    (ha : DifferentiableAt ℝ α z) (hY : DifferentiableAt ℝ Y z) (j : Fin n) :
    (∑ i, Y z i • connPd K i (fun y => α y j) z) + (∑ i, pd j Y z i • α z i) =
      (∑ i, Y z i • connCurl K i j α z) +
      connPd K j (fun y => ∑ i, Y y i • α y i) z := by
  have hx := differentiableAt_pi.mp hY
  have hd := differentiableAt_pi.mp ha
  rw [connPd_sum (a := fun i y => Y y i • α y i) (fun i _ => (hx i).smul (hd i)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [connPd_smul (hx i) (hd i), pd_apply hY i, connCurl, smul_sub]
  abel

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
