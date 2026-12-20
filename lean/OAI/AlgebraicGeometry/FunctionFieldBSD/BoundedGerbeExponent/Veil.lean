module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.MerTensor
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Band
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.SlotDefs

/-!
# Scalar negative input

Before the final push, the horizontal subspaces use a common margin.
Here we develop their tensor and scalar compatibilities.
A scalar negative band is included into any positive twist, with
small dimension loss. This will let us feed the same vectors
in both vacuum and charged cases.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}


open Scheme Jet
open Panel

variable (P : Panel k d) {h w : ℕ} {a : ℤ}
variable {I : Type} [Fintype I] [DecidableEq I] {E : (P.D h).TB I}

/-- Horizontal subspace with common margin. -/
abbrev horiz (a : ℤ) (w : ℕ) (E : (P.D h).TB I) : Submodule k (I → Band k (Mark d) h w) :=
  P.horSide (fun _ ↦ a) w E

lemma mem_horiz {v} : v ∈ horiz P a w E ↔
    ∃ z ∈ P.mer E, (∀ i, (z i).Hor (-a)) ∧ ∀ i, paint w (t a * z i) = v i := by
  simp only [horiz, mem_horSide, mem_inside, funext_iff, tip_apply]

lemma mem_horiz_zero {v} : v ∈ horiz P 0 w E ↔
    ∃ z ∈ P.mer E, (∀ i, (z i).Hor 0) ∧ ∀ i, paint w (z i) = v i := by
  simp [mem_horiz]

/-- Scalar version. -/
def veil (a : ℤ) (w : ℕ) (L : (P.D h).Line) : Submodule k (Band k (Mark d) h w) :=
  (horiz P a w ((1 : (P.D h).TB Unit).twist L)).comap (LinearMap.pi (fun _ ↦ LinearMap.id))

variable [ExpansionLaw] {L : (P.D h).Line}

lemma mem_veil {x} : x ∈ veil P a w L ↔
    ∃ z ∈ P.merLine h L, z.Hor (-a) ∧ paint w (t a * z) = x := by
  rw [veil, Submodule.mem_comap, mem_horiz]
  constructor
  · rintro ⟨z,mz,hz,ez⟩
    exact ⟨_, P.mem_mer_one_twist_iff.mp mz (), hz (), ez ()⟩
  · rintro ⟨z,mz,hz,ez⟩
    exact ⟨fun _ ↦ z, P.mem_merLine.mp mz, fun _ ↦ hz, fun _ ↦ ez⟩

lemma veil_of_horiz {v : I → _} (hv : v ∈ horiz P a w (TB.twist 1 L)) (i : I) :
    v i ∈ veil P a w L := by
  obtain ⟨z,mz,hz,ez⟩ := (mem_horiz P).mp hv
  exact (mem_veil P).mpr ⟨_, P.mem_mer_one_twist_iff.mp mz i, hz i, ez i⟩

lemma veil_smul_horiz {x v} (hx : x ∈ veil P a w L) (hv : v ∈ horiz P 0 w E) :
    x • v ∈ horiz P a w (E.twist L) := by
  obtain ⟨u,mu,hu,rfl⟩ := (mem_veil P).mp hx
  obtain ⟨z,mz,hz,ez⟩ := (mem_horiz_zero P).mp hv
  refine (mem_horiz P).mpr ⟨_, P.mer_smul mu mz, fun i ↦ hu.mul_right (hz i), fun i ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  rw [paint_mul _ (by simpa) (hz i), ez]

omit [ExpansionLaw] [IsAlgClosed k] in
lemma paint_prod {S J : Type} (w : ℕ) {f : J → Jet k S h} (hf : ∀ j, (f j).Hor 0) (s : Finset J) :
    (∏ j ∈ s, f j).Hor 0 ∧ paint w (∏ j ∈ s, f j) = ∏ j ∈ s, paint w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, paint_one]; exact ⟨Bound.one,trivial⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, paint_mul _ (hf _) ih.1, ih.2]
    exact ⟨ih.1.mul_left (hf _), rfl⟩

lemma horiz_prod {J : Type} [Fintype J] [DecidableEq J] {E : J → (P.D h).TB I}
    {v : J → I → Band k (Mark d) h w}
    (hv : ∀ j, v j ∈ horiz P 0 w (E j)) :
    (fun i ↦ ∏ j, v j (i j)) ∈ horiz P 0 w (TB.tprod E) := by
  choose z mz hz ez using fun j ↦ (mem_horiz_zero P).mp (hv j)
  refine (mem_horiz_zero P).mpr ⟨_, P.mer_tprod mz, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (paint_prod w (fun j ↦ hz j (i j)) Finset.univ).1
  · rw [MatrixApprox.piKVec_apply, (paint_prod w (fun j ↦ hz j (i j)) Finset.univ).2]
    simp only [ez]

lemma veil_le_twist (g : ℕ) :
    veil P a w L ≤ veil P a w (L * P.HD h ^ g) := by
  intro x hx
  obtain ⟨z,mz,hz,rfl⟩ := (mem_veil P).mp hx
  have := P.merLine_mul mz (P.merLine_pow P.one_HD_mem_merLine g)
  rw [one_pow,mul_one] at this
  exact (mem_veil P).mpr ⟨_, this,hz,rfl⟩

private lemma high_veil {g : ℕ} (le : g ≤ w) {x}
    (hx : x ∈ veil P a w (L * P.HD h ^ g)) (hi : trim le x = 0) :
    ∃ y ∈ veil P a w L, paint w (Jet.axis .Y ^ g) * y = x := by
  obtain ⟨z,mz,hz,rfl⟩ := (mem_veil P).mp hx
  rw [trim_paint, paint_eq_zero g (by simpa), hor_t_mul] at hi
  obtain ⟨u,rfl⟩ := ((axis_isUnit .Y).pow g).dvd (a := z)
  rw [P.axis_pow_mul_merLine_iff] at mz
  have hu := hi.mul_left ((hor_axis .W).pow_zero g)
  rw [← mul_assoc, ← mul_pow, axis_mul_axis (by decide), ← Hor, hor_prodAxis_pow_mul,
    sub_right_comm, sub_self, zero_sub] at hu
  refine ⟨_, (mem_veil P).mpr ⟨_,mz,hu,rfl⟩, ?_⟩
  rw [← paint_mul w ((hor_axis .Y).pow_zero g) (by simpa), mul_left_comm]

lemma finrank_veil (g : ℕ) :
    Module.finrank k (veil P a w (L * P.HD h ^ g)) ≤
      Module.finrank k (veil P a w L) + h*g*Fintype.card (Mark d) := by
  rcases le_total w g with le|le
  · refine (Submodule.finrank_le _).trans (le_trans ?_ (Nat.le_add_left _ _))
    rw [finrank_band]; gcongr
  let V := veil P a w (L * P.HD h ^ g)
  let f := (trim le).toLinearMap.domRestrict V
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  apply Nat.add_le_add
  · rw [← Submodule.finrank_map_subtype_eq V]
    let m := LinearMap.mulLeft k (paint w (Jet.axis .Y ^ g : Jet k (Mark d) h))
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le m _)
    rintro _ ⟨v,hv,rfl⟩
    exact high_veil P le v.prop hv
  · rw [← finrank_band (k := k)]
    exact f.range.finrank_le

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
