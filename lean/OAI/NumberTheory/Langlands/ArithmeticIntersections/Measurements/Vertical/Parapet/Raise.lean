module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Postage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Offers

/-!
Purchases on a ribbon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable [Finite L] {D : Stage p N κ} {M : Model D.rawData}
variable {w v : World D} {a : Apt N} {X Y Z : Raw p Ls} {r : Ribbon}
variable {d b τ : ℝ} {F G : Plane → ℝ}

/-- Clearing the positive part when the jump is nonnegative. -/
def changeBy (r : Ribbon) (F G : Plane → ℝ) : ℝ :=
  ∫ q, G q - F q ∂r.vol

lemma change_cancel {H : Plane → ℝ} (f : Rate F) (g : Rate G) (h : Rate H) :
    changeBy r F G + changeBy r G H = changeBy r F H := by
  simp only [changeBy,integral_sub (g.int r) (f.int r),integral_sub (h.int r) (g.int r),
    integral_sub (h.int r) (f.int r)]
  abel

open Topology

def capped (d τ : ℝ) (F : Plane → ℝ) (q) := min d (F q + τ)
lemma Rate.capped (f : Rate F) (d τ) : Rate (capped d τ F) :=
  (.min (.const d) (f.add (.const τ)))

/-- Earnings after tax τ if the untilted earned price would be F. -/
def gross (r : Ribbon) (d : ℝ) (F : Plane → ℝ) (τ : ℝ) :=
  (-τ * (Λ Plane).real r.cell) - changeBy r (capped d τ F) (fun _ => d)

lemma Rate.tendsto_gross (f : Rate F) (r : Ribbon) (d) :
    Tendsto (gross r d F) atBot (𝓝 (changeBy r (fun _ => d) F)) := by
  let g (τ q) := -τ - (d - Parapet.capped d τ F q)
  have hi (τ) := (r.int_const d).sub ((f.capped d τ).int r)
  have e (τ) : ∫ q, g τ q ∂r.vol = gross r d F τ := by
    refine (integral_sub (r.int_const (-τ)) (hi τ)).trans ?_
    unfold gross
    simp only [Ribbon.vol,setIntegral_const,smul_eq_mul]
    rw [mul_comm]; rfl
  refine Tendsto.congr e ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun q => |F q - d|) (.of_forall fun τ =>
      ((r.int_const (-τ)).sub (hi τ)).aestronglyMeasurable)
    ((eventually_le_atBot 0).mono fun τ h => .of_forall fun q => ?_)
    ((f.int _).sub (r.int_const d)).abs (.of_forall fun q => ?_)
  · simp only [g,Parapet.capped,Real.norm_eq_abs]
    rcases le_total d (F q + τ) with k|k
    · rw [min_eq_left k,sub_self,sub_zero,abs_of_nonneg (neg_nonneg.mpr h)]
      exact le_trans (by linarith) (le_abs_self (F q - d))
    · rw [min_eq_right k,show -τ - (d-(F q+τ)) = F q-d by abel]
  · refine tendsto_const_nhds.congr' ((eventually_le_atBot (d-F q)).mono fun τ h => ?_)
    simp only [g,Parapet.capped,min_eq_right (show F q + τ ≤ d by linarith)]
    abel

variable [Engine] [Nontrivial N] [Good M]

lemma Rides.up (hv : w ≤ v) (hx : Rides w X r d) : Rides v X r d :=
  hx.extend hv

lemma Rides.buy (hx : Rides w X r d) (f : Rate F) (g : Rate G)
    (k : F ≤ G) (h : Posted M a w X F) :
    w.Bid (changeBy r F G) (fun v _ => Posted M a v X G) := by
  have e : (fun q => (G q - F q)⁺) = (fun q => G q - F q) :=
    funext fun q => posPart_eq_self.mpr (sub_nonneg.mpr (k q))
  have t := raise_piecewise r.nc r.band g.pp f.pp
    (by rw [e]; exact (g.int _).sub (f.int _)) _ (h.stock r.cell)
  rw [e] at t
  exact t.map fun _ hv s => (hx.up hv).posted g.cont (by rw [← Good.map_val hv (hx.live _)]; exact s)

lemma Rides.acquire (hx : Rides w X r d) (f : Rate F) :
    w.Bid (fee a (M.val w 0 X) F r.cell) (fun v _ => Posted M a v X F) :=
  (buy_piecewise r.nc r.band f.pp (f.int r) a (M.val w 0 X)).map fun _ hv s =>
    (hx.up hv).posted f.cont (by rw [← Good.map_val hv (hx.live _)]; exact s)

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
