module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Flow
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Glass.Tags
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitCutData.BasicProfile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis
import OAI.ArithmeticGeometry.Langlands.TwoGeneratorIdeals
import OAI.ArithmeticGeometry.Langlands.IntegerMap

/-!
# Frobenius jump

Using the branch cell criterion, we can transport depth from
one band by any Frobenius power, whenever a scalar inclusion
is given. For the jump here (from tags to finite depth), it's
enough that a single test is carried over.

This retains the branch embedding. Used when p splits, so the
branch lies on the same sheet after shifting.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open ArithmeticGeometry.Langlands

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

section Frobenius

section Cup

open Glass

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
  {W : Type*} [CommRing W] [Algebra (AinfC p) W]

private lemma carry_sum
    {I J : Ideal (AinfOrder p K)} (j : ℤ)
    (h : I ≤ J.comap (AinfOrder.phi p K j))
    (f : W →+* W)
    (hf : ∀ r : AinfC p, f (algebraMap _ W r) = algebraMap _ W (boxPhi p j r))
    {X : Type} [Fintype X] (y : X → 𝓞 K) (x : X → W) :
    (∑ i, sap _ (x i) * oil W (y i)) ∈ I.map (blend W) →
      (∑ i, sap _ (f (x i)) * oil W (y i)) ∈ J.map (blend W) := by
  let F := Cup.lift ((sap (𝓞 K)).comp f) (oil W)
  have Fok : F.comp (blend W) =
      (blend W).comp (AinfOrder.phi p K j).toRingHom := by
    apply AinfOrder.hom_ext <;> intro t <;> simp [F,hf]

  have sub : I.map (blend W) ≤ (J.map (blend W)).comap F := by
    rw [Ideal.map_le_iff_le_comap,Ideal.comap_comap,Fok]
    exact fun _ ht => Ideal.mem_map_of_mem _ (h ht)
  intro k
  have : F (∑ i, sap _ (x i) * oil W (y i)) ∈ J.map (blend W) := sub k
  simpa [F] using this

end Cup

variable [VerticalSystem] [SaveAPI] [DigitLaws] {V : Venue}
  {L : Type} [Finite L] [Nonempty L]

namespace View

/-- Slice tested. -/
def cut (w : View V) (P : Palette) (m : ℕ) (d : ℚ) :=
  boxSlice w.p ((AinfOrder.branch w.p (w.emb P) 0)^m) d

variable {w : View V} {s : Raster V L} {P : Palette} {y : L → 𝓞 P.F}
  {m n : ℕ} {c d : ℚ}

open DigitRing Glass

lemma jump (j : ℤ) (B : Cell Plane)
    (h : w.cut P m c ≤ (w.cut P n d).comap (AinfOrder.phi w.p P.F j))
    (hy : w.Home s (info y))
    (hc : ∀ q ∈ B, w.Deep s (w.beam P m) q (c * log w.p.val) y) :
    ∀ r ∈ B.dilate ((w.p.val : ℝ)^j), w.Deep s (w.beam P n) r (d * log w.p.val) y := by
  let S := w.spectrum s
  let x := Set.rangeFactorization y
  let := Fintype.ofFinite (Set.range y)
  let X (i : Set.range y) := (S.digitCuts 0 V.ap).proj B (S.weigh 0 x i)
  have k : (∑ i, sap _ (X i) * oil _ i.val) ∈ (w.cut P m c).map (blend _) := by
    rw [Glass.sum_mem, ← finsum_eq_sum_of_fintype]
    exact (S.branch_cell ..).mpr (fun q hq => (hc q hq).bound)
  have k' := carry_sum j h (phi ^ j).toRingHom (phi_algebraMap j) Subtype.val X k
  let D := B.dilate ((w.p.val : ℝ)^j)
  have eq i : (phi ^ j).toRingHom (X i) = (S.digitCuts 0 V.ap).proj D (S.weigh 0 x i) := by
    have fix : (phi ^ j) (S.weigh 0 x i) = _ :=
      S.phi_digitBit j (hy.range.held _)
    exact ((S.cutData 0 V.ap).digitProj_phi_zpow B j _).symm.trans
      (congrArg _ fix)
  simp_rw [eq] at k'
  rw [Glass.sum_mem, ← finsum_eq_sum_of_fintype] at k'
  exact fun r hr => ⟨hy,(S.branch_cell ..).mp k' r hr⟩


lemma Tag.jump {o : Pole} {a b} (t : w.Tag s P o a b m y) (j : ℤ)
    (h : w.cut P m c ≤ (w.cut P n d).comap (AinfOrder.phi w.p P.F j))
    {q} (hq : (((w.p.val : ℝ)^j)⁻¹ • q) ∈ inside o a b) :
    w.Deep s (w.beam P n) q (d * log w.p.val) y := by
  obtain ⟨B,hB,k⟩ := (Cell.nhds_basis _).mem_iff.mp ((open_inside o a b).mem_nhds hq)
  exact View.jump j B h t.home (fun r hr => t.deep (k hr) _) q hB

end View

end Frobenius

open AinfOrder

private lemma power_pair {T : Type*} [CommRing T] {x y z : T}
    (h : z ∈ boxPair x y) {m n t : ℕ} (hmt : n + t ≤ m + 1) :
    z^m ∈ boxPair (x^n) (y^t) := by
  obtain ⟨a,b,rfl⟩ := mem_boxPair.mp h
  rw [add_pow]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [mul_pow,mul_pow]
  rcases le_or_gt n i with hin|hin
  · refine Ideal.mem_of_dvd _ ?_ (boxPair_left _ _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ hin) _) _) _
  · refine Ideal.mem_of_dvd _ ?_ (boxPair_right _ _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega)) _) _) _


section Scalar
variable {F : GField} {p : Nat.Primes} (σ : F →+* Cp p)

private lemma residue_square (g : Clear F p) (x : 𝓞 F) :
    ‖σ x - (σ x) ^ p.val‖ < 1 := by
  let f := σ.comp (algebraMap (𝓞 F) F)
  let I : Ideal (𝓞 F) :=
    { carrier := {x | ‖f x‖ < 1}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq,map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq,smul_eq_mul,map_mul,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_integer_le_one σ c)).trans_lt hx }
  let q := Ideal.Quotient.mk I
  have kill z : q z = 0 ↔ ‖f z‖ < 1 := Ideal.Quotient.eq_zero_iff_mem
  have : Nontrivial (𝓞 F ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr ((Ideal.ne_top_iff_one I).mpr
      (show ¬ ‖f 1‖ < 1 by simp))
  have : CharP (𝓞 F ⧸ I) p.val := by
    apply (CharP.charP_iff_prime_eq_zero p.prop).mpr
    rw [← map_natCast q,kill,map_natCast]
    rw [← map_natCast (algebraMap (Padic p) _),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  obtain ⟨n,_,h⟩ := g.residue σ x
  have eq : q x = n := by
    rw [← map_intCast q, ← sub_eq_zero, ← map_sub,kill,map_sub,map_intCast]
    exact h
  change ‖f x - (f x)^p.val‖ < 1
  rw [← map_pow, ← map_sub, ← kill,map_sub,map_pow,eq, ← frobenius_def,map_intCast,sub_self]

variable [BoxBranchAPI]

lemma same_sheet (g : Clear F p) (j : ℤ) :
    sheet p σ 0 = sheet p σ j := by
  have step (i : ℤ) : sheet p σ i = sheet p σ (i+1) := by
    rw [(BoxBranchAPI.branch σ i).sheet_iff σ (i+1) (by omega)]
    simpa using residue_square σ g
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => exact ih.trans (step _)
  | pred i ih => exact ih.trans (by simpa using (step (-i-1)).symm)

/-- Single step of any signed size: even if the sheet does
not change index (j=0), we can charge the contact. -/
lemma pay_contact (g : Clear F p) (j : ℤ) :
    phi p F j (branch p σ 0) ∈
      boxSlice p (branch p σ 0) (min 1 ((p.val : ℚ)^j)) := by
  by_cases hj : j = 0
  · subst j
    rw [phi_zero]
    exact boxPair_left _ _
  obtain ⟨π,hπ⟩ := g.uniform σ
  have k := (BoxBranchAPI.sheet hπ 0).match_diff_index
    (same_sheet σ g (0-j)) (by omega)
  have ke := k.eq
  simp only [neg_zero,zpow_zero,neg_sub,sub_zero,Nat.cast_one,div_one] at ke
  rw [← ke]
  exact Ideal.mem_of_dvd _ ((BoxBranchAPI.branch σ 0).phi j).symm.dvd (boxPair_right _ _)

lemma pay_powers (g : Clear F p) (j : ℤ)
    {m n t : ℕ} (h : n + t ≤ m + 1) :
    ∃ c, boxSlice p ((branch p σ 0)^m) c ≤
      (boxSlice p ((branch p σ 0)^n) (t * min 1 ((p.val : ℚ)^j))).comap
        (phi p F j) := by
  let r := min 1 ((p.val : ℚ)^j)
  have hp : 0 < (p.val : ℚ) := by exact_mod_cast p.prop.pos
  have hr : 0 < r := by unfold r; positivity
  refine ⟨t * r / ((p.val : ℚ)^j),(boxPair_le _).mpr ⟨?_,?_⟩⟩
  · change phi _ _ _ (_^m) ∈ boxSlice _ _ (t*r)
    rw [map_pow,boxSlice,boxScale,boxBracket_nat_mul _ _ hr.le,map_pow]
    exact power_pair (pay_contact σ g j) h
  · change phi _ _ _ (boxScale ..) ∈ boxSlice _ _ (t*r)
    rw [boxScale, phi_left, boxPhi_boxBracket, mul_div_cancel₀ _ (by positivity)]
    exact boxPair_right _ _

end Scalar

variable [VerticalSystem] [SaveAPI] [BoxBranchAPI] [DigitLaws]

lemma contact_tag {V : Venue} {L : Type} [Finite L] [Nonempty L]
    {P : Palette} {o : Pole} {s : Raster V L} {w : View V}
    {y : L → 𝓞 P.F} {m n t : ℕ} {a b : ℝ} (hy : w.Tag s P o a b m y)
    (g : Clear P.F w.p) (j : ℤ) (h : n + t ≤ m + 1)
    {q} (hq : q ∈ inside o ((w.p.val : ℝ)^j * a) ((w.p.val : ℝ)^j * b)) :
    w.Deep s (w.beam P n) q (t * min 1 ((w.p.val : ℝ)^j) * log w.p.val) y := by
  obtain ⟨c,k⟩ := pay_powers (w.emb P) g j h
  have hp : 0 < (w.p.val : ℝ)^j := zpow_pos (by exact_mod_cast w.p.prop.pos) _
  have hx : (((w.p.val : ℝ)^j)⁻¹ • q) ∈ inside o a b := by
    simp only [inside,Set.mem_ofPred_eq,← o.inner_axis,real_inner_smul_right]
    simp only [o.inner_axis,lt_inv_mul_iff₀ hp,inv_mul_lt_iff₀ hp,mul_zero]
    exact hq
  simpa using hy.jump j k hx


lemma verticalContact : VerticalContact := by
  intro V L _ _ P o s y w a b m g hy q hq
  simpa [min_eq_left w.p_gt.le] using
    contact_tag hy g 1 (n := 1) (t := m) (by omega) (q := q) (by simpa)


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
