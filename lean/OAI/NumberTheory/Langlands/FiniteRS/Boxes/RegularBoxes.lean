module

public import OAI.NumberTheory.Langlands.FiniteRS.Boxes
public import OAI.NumberTheory.Langlands.MaxK
import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # Choosing regular columns and invariance of growing cutoffs -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS.Boxes
open Filter Topology MGL Matrix

variable {K : Type} [NontriviallyNormedField K] {m n : ℕ}

def pull (B : Boxes K m) (g : MGL m K) : Boxes K m where
  col i := (B.col i).comap
    { toFun := fun x => g.val *ᵥ x
      map_zero' := mulVec_zero _
      map_add' := mulVec_add _ }
  open_col i := (B.open_col i).preimage (continuous_const.matrix_mulVec continuous_id)
  compact i := by
    let e : (Fin m → K) ≃ₜ (Fin m → K) :=
      { toFun := fun x => g.val *ᵥ x
        invFun := fun x => g⁻¹.val *ᵥ x
        left_inv := fun x => by simp [mulVec_mulVec]
        right_inv := fun x => by simp [mulVec_mulVec]
        continuous_toFun := continuous_const.matrix_mulVec continuous_id
        continuous_invFun := continuous_const.matrix_mulVec continuous_id }
    exact e.isCompact_preimage.mpr (B.compact i)
  big {s} h := by
    have c : Continuous (fun x => g.val *ᵥ x) := continuous_const.matrix_mulVec continuous_id
    filter_upwards [B.big (h.image c)] with i hi x hx
    exact hi ⟨x,hx,rfl⟩

lemma pull_col (B : Boxes K m) (g : MGL m K) (i) (x) :
    x ∈ (B.pull g).col i ↔ g.val *ᵥ x ∈ B.col i := Iff.rfl

lemma mul_col (g : MGL m K) (X : Matrix (Fin m) (Fin n) K) (j) :
    (g.val * X).col j = g.val *ᵥ X.col j := rfl

lemma pull_cut (B : Boxes K m) (g : MGL m K) (r : Fin n → ℕ) (X) :
    X ∈ (B.pull g).cut r ↔ g.val * X ∈ B.cut r := Iff.rfl

def Stable (B : Boxes K m) (g : MGL m K) :=
  ∀ i x, g.val *ᵥ x ∈ B.col i ↔ x ∈ B.col i

def Regular (B : Boxes K m) := ∀ᶠ g in 𝓝 1, B.Stable g

lemma Stable.cut {B : Boxes K m} {g : MGL m K} (h : B.Stable g)
    (r : Fin n → ℕ) (X) :
    g.val * X ∈ B.cut r ↔ X ∈ B.cut r :=
  forall_congr' fun _ => h _ _

lemma Stable.pull {B : Boxes K m} {g d : MGL m K} (h : B.Stable (d*g*d⁻¹)) :
    (B.pull d).Stable g := by
  intro i x
  rw [pull_col, pull_col, ← h i (d.val *ᵥ x), mulVec_mulVec, mulVec_mulVec,
    ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

lemma Regular.pull {B : Boxes K m} (h : B.Regular) (d : MGL m K) :
    (B.pull d).Regular := by
  have t : Tendsto (fun g => d*g*d⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (show Continuous (fun g => d*g*d⁻¹) by fun_prop).tendsto 1
  filter_upwards [t.eventually h] with g hg using Stable.pull hg

section
variable [LocalFld K] [IsUltrametricDist K]

def balls (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (m : ℕ) : Boxes K m where
  col i :=
    { carrier := Metric.closedBall 0 (i+1)
      add_mem' := by
        simp only [mem_closedBall_zero_iff]
        exact fun h h' => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
      neg_mem' := by simp
      zero_mem' := by simp only [mem_closedBall_zero_iff, norm_zero]; positivity }
  open_col i := IsUltrametricDist.isOpen_closedBall _ (by positivity)
  compact i := isCompact_closedBall ..
  big {s} h := by
    obtain ⟨M,hM⟩ := h.exists_bound_of_continuousOn continuousOn_id
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop M)]
      with i hi x hx
    exact mem_closedBall_zero_iff.mpr ((hM x hx).trans (hi.trans (le_add_of_nonneg_right zero_le_one)))

lemma balls_stable {g : MGL m K} (hg : g ∈ maxK m K) :
    (balls K m).Stable g := by
  intro i x
  have h (k : MGL m K) (hk : k ∈ maxK m K) (y : Fin m → K) :
      ‖k.val *ᵥ y‖ ≤ ‖y‖ := by
    have entry : ∀ i j, ‖k.val.transpose i j‖ ≤ 1 :=
      fun i j => norm_le_one_of_mem_maxK hk j i
    simpa [vecMul_transpose] using norm_vecMul_le y zero_le_one entry
  have eq : ‖g.val *ᵥ x‖ = ‖x‖ := by
    apply le_antisymm (h _ hg _)
    simpa [mulVec_mulVec] using h g⁻¹ ((maxK m K).inv_mem hg) (g.val *ᵥ x)
  change g.val *ᵥ x ∈ Metric.closedBall _ _ ↔ x ∈ Metric.closedBall _ _
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, eq]


open scoped Matrix.Norms.Elementwise in
lemma exists_regular {s : Set (unip m K)} (hs : IsCompact s) :
    ∃ B : Boxes K m, B.Regular ∧ ∀ u ∈ s, B.Stable u.val := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn
    (Units.continuous_val.comp continuous_subtype_val).continuousOn
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm K (max 1 M)
  have big := (le_max_left ..).trans_lt hx
  have pos := zero_lt_one.trans big
  let a (i : Fin m) := Units.mk0 x (norm_pos_iff.mp pos) ^ i.val
  let d := MGL.diag a
  refine ⟨(balls K m).pull d, Regular.pull ?_ _, fun u hu => Stable.pull (balls_stable ?_)⟩
  · filter_upwards [(isOpen_maxK m K).eventually_mem (Subgroup.one_mem _)]
      with k hk using balls_stable hk
  rw [mem_maxK_iff_det]
  have e : MGL.det (d * u.val * d⁻¹) = 1 := by
    rw [map_mul, map_mul, det_of_mem_unip u.prop, mul_one, map_inv, mul_inv_cancel]
  refine ⟨fun i j => ?_, ?_⟩
  · unfold d
    rw [← map_inv, mul_diag_apply, diag_mul_apply, Pi.inv_apply,
      Units.val_inv_eq_inv_val, norm_mul, norm_mul, norm_inv]
    dsimp only [a]
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, norm_pow, norm_pow,
      Units.val_mk0, ← div_eq_mul_inv, div_le_one (pow_pos pos _)]
    rcases lt_or_ge i j with h|h
    · refine le_trans (b := ‖x‖ ^ i.val * ‖x‖) (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
      · exact u.val.val.norm_entry_le_entrywise_sup_norm.trans
          ((hM u hu).trans ((le_max_right ..).trans hx.le))
      · rw [← pow_succ]
        exact pow_le_pow_right₀ big.le h
    · rw [mem_unip.mp u.prop h, Matrix.one_apply]
      split
      · subst j; rw [norm_one, mul_one]
      · rw [norm_zero, mul_zero]; positivity
  · change ‖(MGL.det _).val‖ = _
    rw [e, Units.val_one, norm_one]

end

lemma right (B : Boxes K m) {s : Set (unip n K)} (hs : IsCompact s) :
    ∀ᶠ r in spread n, ∀ g ∈ s, ∀ X,
      X * g.val.val ∈ B.cut r ↔ X ∈ B.cut r := by
  have one {s : Set (unip n K)} (hs : IsCompact s) :
      ∀ᶠ r in spread n, ∀ g ∈ s, ∀ X ∈ B.cut r, X * g.val.val ∈ B.cut r := by
    have hij (i j : Fin n) :
        ∀ᶠ r in spread n, ∀ g ∈ s, ∀ x ∈ B.col (r i),
          g.val.val i j • x ∈ B.col (r j) := by
      rcases lt_or_ge i j with h|h
      · refine spread_pair (fun a b => ∀ g ∈ s, ∀ x ∈ B.col a,
          g.val.val i j • x ∈ B.col b) (fun a => ?_) h
        have c : Continuous (fun p : unip n K × (Fin m → K) => p.1.val.val i j • p.2) := by
          have ent : Continuous (fun A : Matrix (Fin n) (Fin n) K => A i j) :=
            continuous_apply_apply i j
          have entry : Continuous (fun p : unip n K × (Fin m → K) => p.1.val.val i j) :=
            ent.comp (Units.continuous_val.comp (continuous_subtype_val.comp continuous_fst))
          exact entry.smul continuous_snd
        filter_upwards [B.big ((hs.prod (B.compact a)).image c)] with b hb g hg x hx
        exact hb ⟨(g,x),⟨hg,hx⟩,rfl⟩
      · refine Eventually.of_forall fun r g _ x hx => ?_
        rw [mem_unip.mp g.prop h, Matrix.one_apply]
        split
        · subst j; rw [one_smul]; exact hx
        · rw [zero_smul]; exact (B.col _).zero_mem
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hij i)] with r hr g hg X hX j
    rw [show (X * g.val.val).col j = ∑ i, g.val.val i j • X.col i by
      ext; simp [Matrix.mul_apply, mul_comm]]
    exact (B.col _).sum_mem (fun i _ => hr i j g hg _ (hX i))
  filter_upwards [one hs, one (hs.image continuous_inv)] with r h₁ h₂ g hg X
  refine ⟨fun hx => ?_, h₁ g hg X⟩
  have e : X * g.val.val * g.val⁻¹.val ∈ B.cut r :=
    h₂ g⁻¹ (Set.mem_image_of_mem _ hg) _ hx
  rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at e

lemma cut_add (B : Boxes K m) {r : Fin n → ℕ} {X Y} (hy : Y ∈ B.cut r) :
    X + Y ∈ B.cut r ↔ X ∈ B.cut r :=
  forall_congr' fun j => (B.col (r j)).add_mem_cancel_right (hy j)
end OAI.NumberTheory.Langlands.FiniteRS.Boxes
