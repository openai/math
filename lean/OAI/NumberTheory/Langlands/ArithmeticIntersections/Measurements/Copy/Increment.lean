module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Radix
import OAI.NumberTheory.Langlands.Tensor.Support

/-!
# Increment for record sets including a spine point
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open Filter MeasureTheory Tensor Reading Classical
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]

namespace Octave

variable (o : Octave p) {S T : Finset Plane}

omit [Fact p.Prime] in
lemma supp_int (S : Finset Plane) : Integrable (suppFun S) o.μ :=
  integrableOn_supp_slab o.hu o.hr S

lemma supp_mean (S : Finset Plane) :
    (∫ q, suppFun S q ∂o.μ) = Real.log p * meanWidth S := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [μ,band, integral_slab_supp o.hu o.hr (le_mul_of_one_le_left o.hr.le hp),
    mul_div_cancel_right₀ _ o.hr.ne']

lemma charge_width (hs : S.Nonempty) (h : S ⊆ T) (B : ℕ) :
    ENNReal.ofReal ((meanWidth T - meanWidth S) * Real.log B) =
      ENNReal.ofReal (rate p B) *
      ∫⁻ q, ENNReal.ofReal (suppFun T q - suppFun S q) ∂o.μ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable (fun q => suppFun T q - suppFun S q) _ from
        (o.supp_int T).sub (o.supp_int S))
      (.of_forall fun q => sub_nonneg.mpr (suppFun_mono hs h q)),
    integral_sub (o.supp_int T) (o.supp_int S), supp_mean, supp_mean,
    ← ENNReal.ofReal_mul (rate_nonneg p B), ← mul_sub, ← mul_assoc,
    rate, div_mul_cancel₀ _ (log_pos p).ne', mul_comm]

include o in
lemma width_mono (hs : S.Nonempty) (h : S ⊆ T) : meanWidth S ≤ meanWidth T := by
  rw [← mul_le_mul_iff_right₀ (log_pos p), ← o.supp_mean,← o.supp_mean]
  exact integral_mono (o.supp_int _) (o.supp_int _) (suppFun_mono hs h)

end Octave

variable {X : Type} [Finite X]
variable {N L : Type} [Finite L]
variable [Nontrivial N] [VerticalSystem]
variable [TestAPI] [DigitLaws]
variable (c : LocalScene p N) (a : Apt N) (x : L → X)

lemma add_record (o : Octave p) [Nonempty L]
    {S : Finset Plane} {z : Plane} (hz : z ∈ S) (hz' : z.re = 0) (v : Plane) :
    (c.D.records (S.image a.site) x).gap (c.D.record (a.site v) x) ≤
    ENNReal.ofReal ((meanWidth (insert v S) - meanWidth S) * Real.log (Nat.card X)) := by
  let s := c.constState (c.D.records (S.image a.site) x)
  have hs u (hu : u ∈ S) : c.window.Held s (a.site u) x :=
    c.held_iff.mpr (c.D.record_mem (Finset.mem_image_of_mem _ hu) x)
  have hx : c.window.Held s (0,z.im) x := by simpa [Apt.site,hz'] using hs z hz
  have shift (u) : a.site u = a.atTime z.im (u-z) := by simp [Apt.site,Apt.atTime,hz']
  have hS : S.Nonempty := ⟨z,hz⟩
  let : Nonempty X := Nonempty.map x inferInstance
  let e := Finite.equivFin X
  let y i : ℤ := (e i).val
  have hy : Boxed (Nat.card X) y := by
    refine ⟨0,fun i => ?_⟩; simp [y]
  rw [shift v,← c.gap_const,c.const_record,
    o.charge_width hS (Finset.subset_insert ..)]
  refine (radix_zero o hx a _ Nat.card_pos.ne' hy x
    (fun _ _ h => e.injective (Fin.ext (Int.ofNat_inj.mp h)))).trans ?_
  refine mul_le_mul' le_rfl (lintegral_mono (fun q => ?_))
  obtain ⟨u,hu,hu'⟩ := suppFun_attain hS q
  have h := hs u hu
  rw [shift] at h
  have b : target (u-z) q ≤ (c.window.spectrum s).full a z.im x y q :=
    le_iInf fun k => ((c.window.spectrum s).baseline hx h q).le_depth (valid_digit ..)
  refine tsub_le_iff_right.mpr (le_trans ?_ (add_le_add le_rfl b))
  unfold target
  refine le_trans ?_ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [inner_sub_left,inner_sub_left,hu',real_inner_comm q v,real_inner_comm u]
  linarith [le_suppFun (Finset.mem_insert_self v S) q]

lemma records {S T : Finset Plane} (h : S ⊆ T) {z : Plane} (hz : z ∈ S) (hz' : z.re = 0) :
    (c.D.records (S.image a.site) x).gap (c.D.records (T.image a.site) x) ≤
    ENNReal.ofReal ((meanWidth T - meanWidth S) * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty L with _|_
  · rw [State.gap_eq_zero.mpr (Subsingleton.elim ..).le]; exact zero_le
  let : Nonempty X := Nonempty.map x inferInstance
  let o : Octave p := ⟨1,1,one_ne_zero,zero_lt_one⟩
  have hl : 0 ≤ Real.log (Nat.card X) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Nat.card_pos)
  rw [← Finset.union_eq_right.mpr h]; clear h
  induction T using Finset.induction with
  | empty => simp
  | @insert v T _ ih =>
    rw [Finset.union_insert,Finset.image_insert,Scene.records_insert]
    refine (State.gap_triangle _ (c.D.records ((S ∪ T).image a.site) x) _).trans ?_
    rw [State.gap_sup']
    have ht : z ∈ S ∪ T := Finset.mem_union_left _ hz
    refine (add_le_add ih (add_record c a x o ht hz' v)).trans ?_
    rw [← ENNReal.ofReal_add,← add_mul,add_comm,sub_add_sub_cancel]
    · exact mul_nonneg (sub_nonneg.mpr (o.width_mono ⟨_,hz⟩ Finset.subset_union_left)) hl
    · exact mul_nonneg (sub_nonneg.mpr (o.width_mono ⟨_,ht⟩ (Finset.subset_insert ..))) hl

theorem recordIncrement : LocalScene.RecordIncrement where
  records_gap c _ _ a _ _ h hs x := by
    obtain ⟨z,hz,hz'⟩ := hs
    exact records c a x h hz hz'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
