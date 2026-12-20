module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Tint

/-!
# Linear chart by ray squares

Express the orthogonal tint projection as a finite sum of squares of
allowed rows, with continuous linear coefficients rational on allowed widths.
-/

noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

local notation "V" => HMat ℕ
local notation "D" => HMat ℕ →L[ℝ] ℝ

private def RatCoeff (c : D) : Prop :=
  ∀ (x : V), x.Allowed → ∃ r : ℚ, c x = (r : ℝ)

private lemma RatCoeff.scale {c} (hc : RatCoeff c) (t : ℚ) : RatCoeff ((t:ℝ) • c) := by
  intro x hx
  obtain ⟨r, hr⟩ := hc x hx
  exact ⟨t*r,by simp [hr]⟩

private def HasChart (s : Finset ℕ) (f : V → V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (v : J → QRow ℕ) (c : J → D),
    (∀ j, (v j).Cols s ∧ (∃ k, (v j).Ray k) ∧ RatCoeff (c j)) ∧
    ∀ x, f x = ∑ j, c j x • (v j).sq

variable {s : Finset ℕ} {f g : V → V}

private lemma HasChart.congr (hf : HasChart s f) (h : ∀ x, f x = g x) :
    HasChart s g := funext h ▸ hf

private lemma chart_zero (s : Finset ℕ) : HasChart s (fun _ => 0) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by simp⟩

private lemma HasChart.add (hf : HasChart s f) (hg : HasChart s g) :
    HasChart s (fun x => f x + g x) := by
  obtain ⟨J,_,v,c,hc,ef⟩ := hf
  obtain ⟨K,_,w,d,hd,eg⟩ := hg
  refine ⟨J ⊕ K, inferInstance, Sum.elim v w, Sum.elim c d, ?_, ?_⟩
  · rintro (j|k)
    · exact hc j
    · exact hd k
  · simp [ef,eg,Fintype.sum_sum_type]

private lemma chart_sum {t : Finset ℕ} {f : ℕ → V → V}
    (hf : ∀ i ∈ t, HasChart s (f i)) : HasChart s (fun x => ∑ i ∈ t, f i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using chart_zero s
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma chart_sq {k} {v : QRow ℕ} (hs : v.Cols s) (hv : v.Ray k)
    {c} (hc : RatCoeff c) : HasChart s (fun x => c x • v.sq) :=
  ⟨Unit, inferInstance, fun _ => v, fun _ => c, fun _ => ⟨hs,⟨_,hv⟩,hc⟩, by simp⟩

/-- Hermitian part. -/
private def hPart : QMat ℕ ℕ →ₗ[ℝ] V where
  toFun := QMat.herm
  map_add' A B := by
    apply mat_injective
    simp only [mat_herm, QMat.adj_add, mat_add, smul_add]
    abel
  map_smul' r A := by
    apply mat_injective
    simp only [RingHom.id_apply, mat_herm, QMat.adj_smul, mat_smul, ← smul_add]
    exact smul_comm _ _ _

private lemma hPart_mat (x : V) : hPart x.mat = x := by
  apply mat_injective
  change (x.mat.herm).mat = _
  rw [mat_herm,adj_mat]
  module

private lemma polarization (v w : QRow ℕ) :
    hPart (v.adj * w) = (4:ℝ)⁻¹ • ((v+w).sq - (v-w).sq) := by
  apply mat_injective
  change ((v.adj * w).herm).mat = _
  simp only [mat_herm, mat_smul, mat_sub, mat_sq, QMat.adj_mul, QMat.adj_adj, QMat.adj_add,
    QMat.adj_sub, QMat.add_mul, QMat.mul_add, QMat.sub_mul, QMat.mul_sub]
  module

private lemma chart_cross {v w : QRow ℕ} (hsv : v.Cols s) (hsw : w.Cols s)
    {k} (hv : v.Ray k) (hw : w.Ray k) {c} (hc : RatCoeff c) :
    HasChart s (fun x => c x • hPart (v.adj * w)) := by
  refine ((chart_sq (hsv.add hsw) (hv.add hw) (hc.scale 4⁻¹)).add
    (chart_sq (hsv.sub hsw) (hv.sub hw) (hc.scale (-4⁻¹)))).congr fun x => ?_
  rw [polarization, smul_apply, smul_apply]
  push_cast
  module

private def cell (i j : ℕ) : ℍ →ₗ[ℝ] V :=
  hPart.comp ({
    toFun := QMat.single i j
    map_add' := fun x y => QMat.ext fun k l => by
      simp only [QMat.single_apply,QMat.add_apply]; split <;> simp
    map_smul' := fun r x => QMat.ext fun k l => by
      simp only [QMat.single_apply,QMat.smul_apply]; split
      · rfl
      · simp } : ℍ →ₗ[ℝ] QMat ℕ ℕ)

private lemma chart_cell {i j} (hi : i ∈ s) (hj : j ∈ s) (h : color i = color j)
    {u : ℍ} (hu : u ∈ (color i).coeff) {c} (hc : RatCoeff c) :
    HasChart s (fun x => cell i j (c x • u)) := by
  have hw : (QMat.scalar u * QMat.unitRow j).Ray (color i) :=
    (QMat.Graded.scalar hu).mul (by rw [h]; exact QMat.Graded.unitRow _)
  refine (chart_cross (QMat.cols_unitRow hi) ((QMat.cols_unitRow hj).mul _)
    (.unitRow _) hw hc).congr fun x => ?_
  rw [map_smul,QMat.adj_unitRow,← QMat.mul_assoc,← QMat.single_eq]
  rfl

private def cr (i j : ℕ) : D where
  toFun x := (x i j).re
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_re.comp ((QMat.continuous_entry i j).comp continuous_mat)

private def ci (i j : ℕ) : D where
  toFun x := (x i j).imI
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Quaternion.continuous_imI.comp ((QMat.continuous_entry i j).comp continuous_mat)

private lemma chart_entry {i j} (hi : i ∈ s) (hj : j ∈ s) :
    HasChart s (fun x => cell i j (tintProj s x i j)) := by
  by_cases h : color i = color j
  swap
  · refine (chart_zero s).congr fun x => ?_
    simp [tintProj_entry,h]
  have hr : RatCoeff (cr i j) := by
    intro x hx
    have hm := Color.coeff_le_qRatI _ (hx.mem i j)
    obtain ⟨q,hq⟩ := (mem_qRatI_iff.mp hm).1
    exact ⟨q,hq.symm⟩
  have hI : RatCoeff (ci i j) := by
    intro x hx
    have hm := Color.coeff_le_qRatI _ (hx.mem i j)
    obtain ⟨q,hq⟩ := (mem_qRatI_iff.mp hm).2.1
    exact ⟨q,hq.symm⟩
  have Cr := chart_cell hi hj h (one_mem _) hr
  cases he : color i
  · refine Cr.congr fun x => ?_
    rw [tintProj_entry, ite_eq_left ⟨hi,hj,h⟩, he, ← Quaternion.coe_mul_eq_smul, mul_one]
    rfl
  · have hqi : qi ∈ (color i).coeff := by simp [he]
    refine (Cr.add (chart_cell hi hj h hqi hI)).congr fun x => ?_
    rw [tintProj_entry, ite_eq_left ⟨hi,hj,h⟩, he, ← map_add, ← Quaternion.coe_mul_eq_smul, mul_one,
      ← Quaternion.coe_mul_eq_smul]
    rfl

private lemma hasChart (s : Finset ℕ) : HasChart s (tintProj s) := by
  have hc : HasChart s (fun x => ∑ i ∈ s, ∑ j ∈ s, cell i j (tintProj s x i j)) :=
    chart_sum fun i hi => chart_sum fun j hj => chart_entry hi hj
  refine hc.congr fun x => ?_
  change ∑ i ∈ s, ∑ j ∈ s, hPart (QMat.single i j (tintProj s x i j)) = _
  simp only [← map_sum]
  rw [QMat.sum_single (on_tintProj s x).1 (on_tintProj s x).2, hPart_mat]

/-- Fixed finite expansion of the tint projection by allowed squares,
with continuous linear coefficients rational on allowed widths. -/
public lemma exists_chart (s : Finset ℕ) :
    ∃ (J : Type) (_ : Fintype J) (v : J → QRow ℕ) (c : J → HMat ℕ →L[ℝ] ℝ),
      (∀ j, (v j).Cols s) ∧ (∀ j, ∃ k, (v j).Ray k) ∧
      (∀ (x : HMat ℕ), x.Allowed → ∀ j, ∃ r : ℚ, c j x = (r : ℝ)) ∧
      ∀ x, tintProj s x = ∑ j, c j x • (v j).sq := by
  obtain ⟨J,hJ,v,c,hc,he⟩ := hasChart s
  exact ⟨J,hJ,v,c,fun j => (hc j).1, fun j => (hc j).2.1, fun x hx j => (hc j).2.2 x hx, he⟩

end OAI.NumberTheory.BSD.RADCOM.HMat
