module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Transport
import OAI.NumberTheory.BSD.C05.Energy.Charge

/-!
# EI under translations

For an EI system which is a pi of matrix degrees (not necessarily
with a split Euler form), shift each degree by an arbitrary swatch.
Use central charges in the directions scalar times PSD.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open HeckeWeil.AR ShaFiniteness

variable {P : Paint} {L : Type*} [RankLat L]

public lemma fullEmbedding_pi_unit (D : MatrixDegree P L) :
    (pi (fun _ : Unit => D)).FullEmbedding D (fun x => x ()) := by
  refine FullEmbedding.mk' ?_ ?_ ?_
  · exact {
      nonneg := zero_le_one
      top := rfl
      mono := fun _ _ h => h ()
      len_eq := fun u => by rw [WProd.len_eq u]; simp
      inf := fun _ _ => rfl
    }
  · exact fun x hx => ⟨hx (), by rw [d_pi _ hx]; simp⟩
  · exact fun y hy => ⟨WProd.mk (fun _ => y), fun _ => hy, rfl⟩

public lemma mean_of_shift (D : MatrixDegree P L) (hne : total L ≠ 0) (m : P.Swatch) :
    (D.shift m).mean = D.mean + m := by
  rw [mean, D.d_shift D.reg_top, mean, smul_add, show len (⊤ : L) = total L from rfl,
    inv_smul_smul₀ hne]

namespace Translate

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable (D : ∀ i, MatrixDegree P (M i))

def fee (s : ι → P.Swatch) : P.Euler :=
  ∑ i, total (M i) • (P.price ((D i).mean + s i) - P.price (D i).mean)

lemma fee_add (s t : ι → P.Swatch) :
    fee D (s+t) = fee D s + fee (fun i => (D i).shift (s i)) t := by
  rw [fee, fee, fee, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, Pi.add_apply]
  by_cases h : total (M i) = 0
  · rw [h, zero_smul, zero_smul]
  rw [mean_of_shift _ h, add_comm (_ - _), sub_add_sub_cancel, add_assoc]

variable (M) in
def Good (s : ι → P.Swatch) : Prop :=
  ∀ (D : ∀ i, MatrixDegree P (M i)) (e), (pi D).EI e →
    (pi (fun i => (D i).shift (s i))).EI (e + fee D s)

lemma Good.add {s t : ι → P.Swatch} (hs : Good M s) (ht : Good M t) : Good M (s+t) := by
  intro D e h
  rw [fee_add, ← add_assoc]
  simpa only [shift_shift, Pi.add_apply] using ht _ _ (hs D e h)

lemma all_of_ray
    (h : ∀ (m : P.Swatch), 0 ≤ m → ∀ (t : ι → ℝ), Good M (fun i => t i • m))
    (s : ι → P.Swatch) : Good M s := by
  classical
  have ray (m : P.Swatch) (t : ι → ℝ) : Good M (fun i => t i • m) := by
    let n := ‖m‖ • (1 : P.Swatch)
    have ha := h n (P.smul_nonneg (norm_nonneg _) P.one_nonneg) t
    have hb := h (n-m) (sub_nonneg.mpr (P.le_norm_smul_one m)) (-t)
    have eq : (fun i => t i • m) = (fun i => t i • n) + (fun i => (-t) i • (n-m)) := by
      funext i
      rw [Pi.add_apply, Pi.neg_apply, neg_smul, smul_sub, ← sub_eq_add_neg, sub_sub_cancel]
    exact eq.symm ▸ ha.add hb
  have hz : Good M (0 : ι → P.Swatch) := by
    simpa [Pi.zero_def] using ray 0 0
  have eq : s = ∑ i : ι, fun j => (if i = j then (1:ℝ) else 0) • s i := by
    funext j
    simp [Finset.sum_apply, ite_smul]
  rw [eq]
  exact Finset.sum_induction _ _ (fun _ _ => Good.add) hz (fun i _ => ray (s i) _)

lemma fee_ray (m : P.Swatch) (t : ι → ℝ) :
    let F : ShaFiniteness.F (LatPi M) := LatPi.central t
    fee D (fun i => t i • m) =
      P.twin m ((pi D).spread F) + P.twin ((pi D).spread F) m + size F ^ 2 • P.price m := by
  dsimp only
  rw [fee, spread_central, LatPi.size_central_sq, map_sum (P.twin m),
    map_sum P.twin, LinearMap.sum_apply, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Paint.price_add, Paint.price_smul, ← total_smul_mean]
  simp only [map_smul, LinearMap.smul_apply]
  module

lemma d_ray (m : P.Swatch) (t : ι → ℝ) {x : LatPi M} (hx : (pi D).reg x) :
    (pi (fun i => (D i).shift (t i • m))).d x =
      (pi D).d x + pair (indic x) (LatPi.central t) • m := by
  rw [d_pi (fun i => (D i).shift (t i • m)) hx, d_pi D hx, LatPi.pair_central,
    Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(D i).d_shift (hx i), WProd.get_indic, ShaFiniteness.indic, len_ind, smul_smul, mul_comm]

lemma good (s : ι → P.Swatch) : Good M s := by
  refine all_of_ray ?_ s
  intro m hm t D e he
  have eq : pi (fun i => (D i).shift (t i • m)) = (pi D).charge (LatPi.central t) hm := by
    refine MatrixDegree.ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
    change (pi D).reg x at hx
    rw [d_ray D m t hx, (pi D).d_charge _ hm hx]
  rw [eq, fee_ray]
  exact he.charge_simple (simple_central D t) hm

end Translate

public theorem ei_shift_pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
    {D : ∀ i, MatrixDegree P (M i)} {e : P.Euler}
    (he : (pi D).EI e) (s : ι → P.Swatch) :
    (pi (fun i => (D i).shift (s i))).EI (e + ∑ i, total (M i) •
      (P.price ((D i).mean + s i) - P.price (D i).mean)) :=
  Translate.good s D e he

public theorem ei_shift {D : MatrixDegree P L} {e : P.Euler} (he : D.EI e) (s : P.Swatch) :
    (D.shift s).EI (e + total L • (P.price (D.mean + s) - P.price D.mean)) := by
  apply (fullEmbedding_pi_unit (D.shift s)).ei_iff.mpr
  simpa only [Fintype.sum_unique] using
    ei_shift_pi ((fullEmbedding_pi_unit D).ei_iff.mp he) (fun _ => s)

end OAI.NumberTheory.BSD.Paints.MatrixDegree
