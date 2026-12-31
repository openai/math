module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open _root_.MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C} {Ω : Type}
    {j : Arc S T Ω} {w : NNReal} {a b c d : Ω → ℝ} {X : C}

theorem capsule_mono {x y : S.pred X} (h : x ≤ y) :
    j.capsule w a b x ≤ j.capsule w a b y :=
  sup_le_sup (inf_le_inf (S.ten.cyl_mono _ h) le_rfl) le_rfl

namespace Ready

variable [S.Independent] [MeasurableSpace Ω] {μ : Measure Ω}
    (h : j.Ready μ w b) (ha : Earlier a b)
include h ha

theorem rk_capsule (x : S.pred X) :
    rk (j.capsule w a b x) =
      j.mult * ((∫ z,b z ∂μ) - ∫ z,a z ∂μ) * rk x + rk (j.den w b X) := by
  let m := S.ten.cyl (T w) x
  have rr (a) : rk (m ⊓ j.den w a X) = rk x * rk (j.kernel w a) :=
    S.rk_rect ..
  have eq := Ranked.rk_sup_add_rk_inf (m ⊓ j.den w a X) (j.den w b X)
  rw [inf_assoc, inf_eq_right.mpr (h.den_le ha X),rr,rr,h.rk_kernel,
    (h.packet ha).rk_kernel] at eq
  unfold capsule; unfold m at eq
  linarith

omit [S.Independent] h ha in
private theorem dist_rw {Z} (x y : S.pred Z) :
    dist x y = 2 * rk (x ⊔ y) - rk x - rk y := by
  rw [dist_eq_rdist,rdist_eq]
  linarith [Ranked.rk_sup_add_rk_inf x y]

theorem dist_capsule_le (x y : S.pred X) :
    dist (j.capsule w a b x) (j.capsule w a b y) ≤
      j.mult * ((∫ z,b z ∂μ) - ∫ z,a z ∂μ) * dist x y := by
  let m := fun x : S.pred X => j.capsule w a b x
  have le : m x ⊔ m y ≤ m (x ⊔ y) := sup_le (capsule_mono le_sup_left) (capsule_mono le_sup_right)
  have k := rk_mono le
  unfold m at k
  rw [h.rk_capsule ha] at k
  rw [dist_rw, dist_rw, h.rk_capsule ha x,h.rk_capsule ha y]
  linarith

private theorem dist_formula (x y : S.pred X) :
    dist (j.gCut w a b x) (j.capsule w a b y) =
      2 * (rk (j.gCut w a b x ⊔ j.capsule w a b y) - rk (j.den w a X)) +
      j.mult * ((∫ z,b z ∂μ) - ∫ z,a z ∂μ) * (2 * S.mass X - rk x - rk y) := by
  rw [dist_rw,h.rk_gCut ha,h.rk_capsule ha,h.rk_den,(h.packet ha).rk_den,
    integral_sub h.integrable (h.packet ha).integrable]
  ring

theorem dist_split_le (x y : S.pred X)
    (hc : Earlier c b) (hd : Earlier d b) (hac : Earlier a c) (had : Earlier a d)
    (join : j.den w a X ≤ j.den w c X ⊔ j.den w d X)
    (sum : (∫ z,b z ∂μ) = (∫ z,c z ∂μ) + (∫ z,d z ∂μ) - ∫ z,a z ∂μ) :
    dist (j.gCut w a b x) (j.capsule w a b y) ≤
      dist (j.gCut w a c x) (j.capsule w a c y) +
      dist (j.gCut w a d x) (j.capsule w a d y) := by
  let m := fun q => j.gCut w a q x ⊔ j.capsule w a q y
  have le {q} (hq : Earlier q b) (haq : Earlier a q) : m b ≤ m q := by
    refine sup_le_sup (le_sup_left.trans (h.gCut_restrict hq haq x).le) ?_
    exact sup_le_sup le_rfl (h.den_le hq X)
  have l : j.den w a X ≤ m c ⊔ m d := join.trans
    (sup_le_sup (le_sup_right.trans le_sup_right) (le_sup_right.trans le_sup_right))
  have k := add_le_add (rk_mono l) (rk_mono (le_inf (le hc hac) (le hd had)))
  rw [Ranked.rk_sup_add_rk_inf] at k
  rw [h.dist_formula ha, (h.earlier hc).dist_formula hac, (h.earlier hd).dist_formula had, sum]
  unfold m at k
  linarith

end Ready
end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
