module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path.HalfPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfAir
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.HalfVenue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Root
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Tay.TaylorSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity

/-!
# More algebra at the future root

After `Venue` (setting, frame):
* a smooth way to solve at that frequency
  (`Venue.rescue_spec`: inverse modulo projection, and `Spot.rescue_sym`)
* the frequency derivatives `pr` (second) and `sl` (first)
  of the principal symbol.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path

set_option autoImplicit false

open scoped TensRing

open Root Tay Function Tay.Component
open scoped Accelerate
set_option synthInstance.maxSize 512 -- products of normed spaces

/-! ### Frequency-polynomial algebra -/

section
open scoped Est PD
variable {e : Mat 4}

def pr (e : Mat 4) (a b i j k l : D) : ℝ :=
  -(Tay.l 0 (base e) (.two a b, i, j) k l + Tay.l 0 (base e) (.two b a, i, j) k l)

def sl (e : Mat 4) (ξ : X 4) (a i j k l : D) : ℝ :=
  ∑ b, ξ b * pr e a b i j k l

def send (e : Mat 4) (ξ : X 4) (a : D) (f : Mat 4) : Mat 4 :=
  fun k l => ∑ i, ∑ j, sl e ξ a i j k l * f i j

lemma pr_swap (e : Mat 4) (a b i j k l : D) :
    pr e a b i j k l = pr e b a i j k l := by
  unfold pr
  rw [add_comm]

lemma lsym_pr (he : (met (base e)).det ≠ 0) (ξ : X 4) (f : Mat 4) :
    lsym e ξ f = fun k l =>
      ∑ a, ∑ b, ∑ i, ∑ j, ξ a * ξ b * pr e a b i j k l * f i j / 2 := by
  rw [← neg_neg (lsym e ξ f), ← lin_base_acc he, lin, sum_slot, sum_dr]
  funext k l
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  unfold pr
  simp only [cx_real, acc]
  tens_ring

lemma pd_lsym (he : (met (base e)).det ≠ 0) (ξ : X 4) (f : Mat 4) (a : D) :
    pd a (fun y => lsym e y f) ξ = send e ξ a f := by
  simp only [lsym_pr he]
  pdiff
  funext k l
  unfold send sl
  simp only [axis_apply]
  tens_ring [pr_swap e]

lemma unit_apply (a b i j : D) :
    unit (a, b) i j = (if a = i then 1 else 0) * (if b = j then 1 else 0) := by
  simp only [unit, Prod.mk.injEq, eq_comm, ite_and, ite_mul, one_mul, zero_mul]

lemma pr_mirror (he : Temporal e) (a b i j k l : D) :
    pr e a b i j k l = pr e a b k l i j := by
  have h (ξ : X 4) :
      ∑ x, ∑ y, ξ x * ξ y * pr e x y i j k l =
      ∑ x, ∑ y, ξ x * ξ y * pr e x y k l i j := by
    have H := dot_lsym he.isMetric ξ (unit (k, l)) (unit (i, j))
    rw [dot_unit, dot_unit] at H
    simp only [lsym_pr (det_base he.isMetric), unit_apply] at H
    tens_ring [H]
  have Hp := h (axis (X 4) a + axis (X 4) b)
  have Hm := h (axis (X 4) a - axis (X 4) b)
  simp only [Pi.add_apply, Pi.sub_apply, axis_apply] at Hp Hm
  tens_ring [Hp, Hm, pr_swap e]

lemma sl_mirror (he : Temporal e) (ξ : X 4) (a i j k l : D) :
    sl e ξ a i j k l = sl e ξ a k l i j := by
  unfold sl
  tens_ring [pr_mirror he]

lemma base_reg (e : Mat 4) : CAt ⊤ base e :=
  (base_linear.mk' (@base ℝ _)).toContinuousLinearMap.contDiff.contDiffAt

lemma pr_reg (he : (met (base e)).det ≠ 0) : CAt ⊤ pr e := by
  have h : CAt ⊤ (fun x => Tay.d (base x)) e :=
    (d_smooth he).chain (base_reg e)
  unfold pr Tay.l
  est

end

/-! ### Static frame algebra -/

namespace Venue

variable {e : Mat 4} {v : X 3} (h : Venue e v)
include h

lemma unframe (i : Polar) :
    pol e (Ray.cov e 0 v) i = Real.sqrt (fluxwt e v) • frame e v i :=
  (smul_inv_smul₀ (Real.sqrt_pos.mpr h.fw).ne' _).symm

lemma kernel (i : Polar) :
    lsym e (Ray.cov e 0 v) (frame e v i) = 0 := by
  rw [frame, Pi.smul_apply, (lsym_linear e _).map_smul, polar_spec.kernel h.null i, smul_zero]

lemma bil_axis (a : D) :
    e.inv.bil (Ray.cov e 0 v) (axis (X 4) a) = Ray.vel e 0 v a := by
  rw [h.temp.isMetric.inv.symm.bil]
  exact Mat.bil_axis_left _ _ _

lemma res_elem (a b : D) :
    res e (Ray.cov e 0 v) (unit (a, b)) =
      (2 * Ray.vel e 0 v 0) • ∑ i, frame e v i a b • frame e v i := by
  rw [h.null.res_eq]
  have hd (m : Mat 4) : dot m (unit (a, b)) = m a b := by rw [dot_comm]; exact dot_unit ..
  simp only [hd]
  funext k l
  simp only [h.unframe, Pi.smul_apply, Finset.sum_apply, fluxwt]
  have hw := h.fw
  unfold fluxwt at hw
  tens_ring [Real.sq_sqrt hw.le, inv_mul_cancel₀ (Mat.dens_pos h.temp.isMetric.det).ne']

/-- `rescue` inverts the symbol modulo a term factoring through kernel testing.
Proof: differentiate the numerator identity transversely. -/
lemma rescue_spec (a b : D) :
    unit (a, b) - lsym e (Ray.cov e 0 v) (rescue e v a b) =
      send e (Ray.cov e 0 v) 0 (∑ i, frame e v i a b • frame e v i) := by
  have pd := pd_res h.temp h.null.ne (unit (a, b))
  rw [pd_lsym (det_base h.temp.isMetric), h.bil_axis, h.res_elem] at pd
  rw [rescue, (lsym_linear e _).map_smul]
  have hv := mul_ne_zero (two_ne_zero (α := ℝ)) h.vp.ne'
  funext k l
  have hi := congrFun (congrFun pd k) l
  simp only [send, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢
  apply mul_left_cancel₀ hv
  tens_ring [hi, mul_inv_cancel₀ hv]

end Venue

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {ι κ : Type} [Axes E ι] [Axes G κ]

lemma pd_side {f : E → G → H} {x : E × G} (hf : CAt 1 (uncurry f) x) (i : κ) :
    pd i (f x.1) x.2 = pd (Sum.inr i) (uncurry f) x :=
  pds_right (g := uncurry f) (y := x.1) (x := x.2) [i] hf

lemma sym_pd_side {f : ℋ (E → G → H)} {x : ℋ (E × G)} {c : ℋ (ι ⊕ κ → ℝ)}
    {s : ℋ ℝ} {N : Gauge} (hf : N.Sym ⊤ (uncurry f) x c s) (i : κ) :
    N.Sym ⊤ (fun z => pd i (f z.1) z.2) x c (s * c (.inr i)) := by
  apply (hf.pd (Sum.inr i) le_top).congr
  evt [hf.uc.ev_one le_top] with h
  exact (h.eventually (by decide)).mono fun _ hz => pd_side hz i

end

attribute [local instance] Run.curr
variable [Run]

namespace Spot
open scoped Dominance

variable {e : ℋ (Mat 4)} {v : ℋ (X 3)} (h : Spot e v)
include h

variable {ι : Type} [Fintype ι] [Axes (Mat 4) ι]

lemma rescue_sym (a b : D) :
    Fresh (e, v) (fun y => rescue y.1 y.2 a b) := by
  have hi : N.g.Drift ⊤ (fun y => y) (e, Ray.cov e 0 v) 1 1 := .id
  have hs := h.sym_res h.cov_mag (u := unit (a, b))
    (Scale.Bd.zero_iff.mpr (.const _))
  have hs' := hs.comp (x := (e, Ray.cov e 0 v)) (f := fun y => (y.1, y.2, unit (a, b)))
    (hi.fst.prodMk (hi.snd.prodMk (.const _))).fits_one
  have hp := sym_pd_side (f := fun e y => res e y (unit (a, b))) hs' (0 : D)
  simp only [Pi.one_apply, one_mul] at hp
  have hc := Fresh.thenDo (h.id_sym.fst.prodMk h.cov_sym) hp
  have v2 := (Fresh.fixed (2 : ℝ)).mul (h.vel_sym.apply 0)
  have lo : N.Lo 0 (2 * Ray.vel e 0 v 0) := by dominance only [h.vlo]
  exact (v2.inv lo).smul hc

end Spot

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.Path
