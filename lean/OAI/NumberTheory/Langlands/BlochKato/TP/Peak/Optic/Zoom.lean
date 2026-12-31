module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Optic.Patch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Market.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.ScaleAPI
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-! Two rates of zoom and matching tap markets. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

namespace Optic

open Filter Topology _root_.MeasureTheory Bose NNReal

variable {ι : Type}

def T (n : ℕ) : ℝ := n + 1
def z (n : ℕ) : ℝ := T n ^ 2

theorem T_pos (n) : 0 < T n := by unfold T; positivity
theorem z_pos (n) : 0 < z n := pow_pos (T_pos _) _

theorem T_lim : Tendsto T atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
theorem z_lim : Tendsto z atTop atTop :=
  (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp T_lim

def loc (n : ℕ) : Spot ι → Grove ι
  | .mark c => radial (1 - c / z n)
  | .edge k => edge (T n)⁻¹ k

def scale (n : ℕ) : Spot ι → ℝ
  | .mark _ => (z n)⁻¹ / T n
  | .edge _ => (T n)⁻¹ / T n

def root (a : ℝ) : AffineEnd (Mom ι) := (0,a)

def liftReq (n : ℕ) : Request ι → AffineEnd (Mom ι)
  | .mark c h => (ray (1 - c / z n), h / z n)
  | .edge d h => (ray 1 + (T n)⁻¹ • axis d, h / T n)

def ends (D : Stock ι) (n : ℕ) := liftReq n ∘ D.want

theorem match_pos (p : Page ι) (n) (q : Request ι) :
    patch p (liftReq n q).1 = loc n (q.offer p).1 := by
  cases q with
  | mark => exact patch_ray ..
  | edge => exact patch_edge p (inv_nonneg.mpr (T_pos n).le) _

theorem match_fee (p : Page ι) (n) (q : Request ι) :
    (liftReq n q).2 / T n = scale n (q.offer p).1 * (q.offer p).2 := by
  cases q <;> simp only [liftReq,scale,Request.offer] <;> ring

theorem fee_small {a : ℝ} (ha : 0 < a) (q : Request ι) :
    ∀ᶠ n in atTop, (liftReq n q).2 < a := by
  have h : Tendsto (fun n => (liftReq n q).2) atTop (𝓝 0) := by
    cases q with
    | mark _ h => exact tendsto_const_nhds.div_atTop z_lim
    | edge _ h => exact tendsto_const_nhds.div_atTop T_lim
  exact h.eventually (gt_mem_nhds ha)

theorem scale_small (c : ℝ≥0) :
    Rate z (fun n => scale (ι := ι) n (.mark c)) 0 := by
  have h := tendsto_const_nhds.div_atTop (a := (1:ℝ)) T_lim
  simpa only [Rate,scale,← mul_div_assoc, show ∀ n, z n * (z n)⁻¹ = 1 from fun n => mul_inv_cancel₀ (z_pos n).ne'] using h

variable [Fintype ι]

def cash (a : ℝ) (D : Stock ι) (n : ℕ) (x : Mom ι) :=
  Scalar.peak (root a) (ends D n) x - aff (root a) x

def bill (a : ℝ) (D : Stock ι) (n : ℕ) := ∫ x, cash a D n x ∂(nu _ (T n))

def Ready (ι : Type) [Fintype ι] (a : ℝ) :=
  ∀ D : Stock ι, ∀ᶠ n in atTop, Integrable (cash a D n) (nu _ (T n))

structure Sky (ι A : Type) [Fintype ι] [Ring A] [Algebra ℚ A] where
  p : Price (Grove ι) ℚ
  law : p.MetricLaw .trivial
  r : Rates (radial 0) (radial 1) p A

namespace Sky

variable {A : Type} [Ring A] [Algebra ℚ A] (s : Sky ι A) {a : ℝ} (ha : 0 < a)

def market (n : ℕ) : Market ι A (Grove ι) where
  x := radial 0
  p := s.p
  loc := loc n
  rates := by
    rw [show loc (ι := ι) n (.mark 0) = radial 1 by simp [loc]]
    exact s.r
  scale := scale n
  pos q := by
    have := T_pos n
    have := z_pos n
    cases q <;> unfold scale <;> positivity
  rent := a / T n
  rent_nn := div_nonneg ha.le (T_pos _).le

variable [ScalarAPI]

theorem cash_law (D : Stock ι) :
    ∀ᶠ n in atTop, (s.market ha n).ticket D = bill a D n ∧
      Integrable (cash a D n) (nu _ (T n)) := by
  filter_upwards [eventually_all.mpr (fun j => fee_small ha (D.want j))] with n small
  have gap (x y) :
      s.p.gap .trivial (patch D.page x) (patch D.page y) = dist x y := by
    rw [s.law.gap_eq, patch_dist]
  have law := ScalarAPI.law s.law.toLaw rfl _ gap (T_pos n) (root a) (ends D n) small (root a)
  refine ⟨?_,law.integrable_without⟩
  exact ((s.market ha n).model_sup D.book (patch D.page) (T n) (root a) (ends D n)
    (patch_zero D.page) (fun j => match_pos D.page n (D.want j)) rfl
    (fun j => match_fee D.page n (D.want j))).trans law.without_last

include s ha in
theorem ready : Ready ι a :=
  fun D => (s.cash_law ha D).mono fun _ => And.right

end Sky

end Optic
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
