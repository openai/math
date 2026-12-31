module

public import OAI.NumberTheory.Langlands.FiniteRS.PivotMatrix
public import OAI.NumberTheory.Langlands.WhBasic
public import OAI.NumberTheory.Langlands.FiniteRS.ConeBounds
public import OAI.NumberTheory.Langlands.BZ.Tilde
public import OAI.NumberTheory.Langlands.MGL.Diagram
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.MaxK

/-! # Pivot support -/

/-!
## Compact A-support in pivot integral

If the first column of the inverse pivot is bounded, and the
Whittaker function is nonzero, then A is bounded.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open MGL BZ Matrix

variable {m d : ℕ}

section

variable {K : Type} [CommRing K]

local notation "L" => catL (rfl (a := m+d))
local notation "R" => catR (rfl (a := m+d))
local notation "L'" => catL (Nat.add_comm d m)
local notation "R'" => catR (Nat.add_comm d m)

/-- Given Z with pivot × Z upper unitriangular, recover A.
Writing first d columns as X atop Y, one has X + AY = 0 and
Y upper unitriangular. -/
private def recover (m d : ℕ) (Z : Matrix (Fin (m+d)) (Fin (m+d)) K) :
    Matrix (Fin m) (Fin d) K :=
  -(Z.submatrix (catL rfl) (catL (Nat.add_comm d m))) *
    (Z.submatrix (catR rfl) (catL (Nat.add_comm d m))).adjugate

private lemma recover_eq (g : MGL m K) (A : Matrix (Fin m) (Fin d) K)
    (Z : MGL (m+d) K) (hu : pivot g A * Z ∈ unip _ K) :
    recover m d Z.val = A := by
  let X := Z.val.submatrix L L'
  let Y := Z.val.submatrix R L'
  let u := pivot g A * Z
  have col (j : Fin d) :
      cat (Nat.add_comm d m) (Y.col j) (g.val *ᵥ (X + A*Y).col j) =
        u.val.col (L' j) := by
    have e : cat rfl (X.col j) (Y.col j) = Z.val.col (L' j) :=
      cat_restrict (rfl (a := m+d)) (Z.val.col (L' j))
    exact (pivot_mv g A (X.col j) (Y.col j)).symm.trans
      (show (pivot g A).val *ᵥ _ = u.val.col (L' j) by rw [e]; rfl)
  have y (i j) : Y i j = u.val (L' i) (L' j) := by
    have h := congrFun (col j) (L' i)
    rwa [cat_left, col_apply, col_apply] at h
  have uz (i j) (h : j < i) : u.val i j = 0 := by
    rw [mem_unip.mp (show u ∈ _ from hu) h.le, Matrix.one_apply, ite_eq_right h.ne']
  have hd : Y.det = 1 := by
    rw [det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => (y i i).trans (diag_of_mem_unip hu _)
    · exact fun i j h => (y i j).trans (uz _ _ (Fin.mk_lt_mk.mpr h))

  have hx : X + A*Y = 0 := by
    have hz (j) : (X + A*Y).col j = 0 := by
      apply mulVec_injective_of_isUnit g.isUnit
      rw [mulVec_zero]
      funext i
      have h := congrFun (col j) (R' i)
      rwa [cat_right, col_apply, uz] at h
      rw [Fin.lt_def, val_catL, val_catR]; omega
    exact Matrix.ext fun i j => congrFun (hz j) i
  change -X * Y.adjugate = _
  rw [eq_neg_of_add_eq_zero_left hx, neg_neg, Matrix.mul_assoc,
    mul_adjugate, hd, one_smul, Matrix.mul_one]

private lemma recover_cont [TopologicalSpace K] [IsTopologicalRing K] :
    Continuous (recover (K := K) m d) := by
  unfold recover; fun_prop

end

lemma flip_mul {K : Type} [CommRing K] (x y : MGL m K) :
    flip (x*y) = diagram x * flip y := by
  rw [flip, map_mul, ← mul_assoc, long_mul_contragredient, mul_assoc]; rfl

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma column_matrix_compact {π : SmRep (MGL m K)} {ψ : AddCharacter K}
    (hψ : ψ ≠ 1) {W} (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ S, IsCompact S ∧ ∀ g, W g ≠ 0 → ‖lastRow (flip g)‖ ≤ C →
      ∃ z : MGL m K, z.val ∈ S ∧ g * z ∈ unip _ K := by
  obtain ⟨T,hT,h⟩ := row_matrix_compact (inv_ne_one.mpr hψ) (tilde_mem_pull hw) C
  let w := long m K
  refine ⟨_, hT.image (show Continuous (fun x => xᵀ * (w⁻¹).val) by fun_prop), ?_⟩
  intro g hg hr
  obtain ⟨u,b,hb,e⟩ := h (flip g) (by change W (flip (flip g)) ≠ 0; rwa [flip_flip]) hr
  refine ⟨(flip b)⁻¹, ⟨_,hb,?_⟩, ?_⟩
  · rw [flip, _root_.mul_inv_rev, ← map_inv, contragredient_apply, inv_inv]; rfl
  · rw [← flip_flip g, e, flip_mul, mul_inv_cancel_right, diagram_mem_unip]
    exact u.property

lemma pivot_support {π : SmRep (MGL (m+d) K)} {ψ : AddCharacter K}
    (hψ : ψ ≠ 1) {W} (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ S, IsCompact S ∧ ∀ (g : MGL m K) (A : Matrix (Fin m) (Fin d) K),
      W (pivot g A) ≠ 0 → ‖columnTest g A‖ ≤ C → A ∈ S := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · exact ⟨{0},isCompact_singleton,fun _ _ _ _ => Subsingleton.elim ..⟩
  obtain ⟨T,hT,h⟩ := column_matrix_compact hψ hw (max C ‖fstVec d K‖)
  refine ⟨_, hT.image (recover_cont (m := m) (d := d)), fun g A hn hc => ?_⟩
  have hr : ‖lastRow (flip (pivot g A))‖ ≤ max C ‖fstVec d K‖ := by
    rw [← columnTest_flip _ 0, flip_flip, columnTest, ite_eq_left rfl, pivot_fstVec _ _ hd]
    rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_right ..))]
    refine cat_cases (rfl (a := m+d)) (fun i => ?_) (fun i => ?_)
    · rw [cat_left]
      exact (norm_le_pi_norm _ _).trans (hc.trans (le_max_left ..))
    · rw [cat_right]
      exact (norm_le_pi_norm _ _).trans (le_max_right ..)
  obtain ⟨Z,hZ,hu⟩ := h _ hn hr
  exact ⟨_,hZ,recover_eq g A Z hu⟩

end OAI.NumberTheory.Langlands.FiniteRS

end
end

/-!
## Compactness modulo unipotent at each determinant, in both pivot integrals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open RepresentationTheory.Langlands
open BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m d : ℕ}

omit [LocalFld K] [IsUltrametricDist K] in
lemma wh_ul {ψ : AddCharacter K} {W} (h : ψ.IsWhittaker (n := m+d) W) :
    ψ.IsWhittaker (W ∘ ul d) := by
  intro u g
  simp only [Function.comp_apply, map_mul]
  erw [h.eq ((embedUL_mem_unip _ _).mpr u.property), simpleSum_embedUL]; rfl

lemma dg_flip (g : MGL m K) : dg (flip g) = -dg g := by
  rw [flip, dg_mul, dg_maxK long_mem_maxK, zero_add, ← dg_inv, dg,
    det_contragredient, dg, map_inv]

variable {π : SmRep (MGL (m+d) K)} {ψ : AddCharacter K} {W : MGL (m+d) K → ℂ}

lemma cone_primal (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ a, ∀ (r : Grid m) (k : maxK m K), W (ul d (tor K r * k.val)) ≠ 0 →
      (d = 0 → ‖lastRow (tor K r * k.val)‖ ≤ C) → a ≤ r := by

  rcases Nat.eq_zero_or_pos d with rfl|hd
  · obtain ⟨a,ha⟩ := cone_row hψ hw C
    exact ⟨a,fun r k h b => ha r k (by rwa [ul, embedUL_refl] at h) (b rfl)⟩
  have step (i : Fin m) := cone_simple_uniform (X := maxK m K) hψ hw (i.castAdd d)
    (by change cut i < _; have := cut_le i; omega) (continuous_ul.comp continuous_subtype_val)
  choose a ha using step
  refine ⟨a, fun r k h _ i => ?_⟩
  rw [← pad_apply r d i]
  exact ha i k _ (by rwa [tor_pad, ← ul_eq, Function.comp_apply, ← map_mul])

lemma primal_iwasawa (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) :
    ∃ a, ∀ g : MGL m K, W (ul d g) ≠ 0 → (d = 0 → ‖lastRow g‖ ≤ C) →
      ∃ (u : unip m K) (r : Grid m) (k : maxK m K),
        g = u.val * (tor K r * k.val) ∧ a ≤ r := by
  obtain ⟨a,ha⟩ := cone_primal hψ hw C
  refine ⟨a, fun g hg hr => ?_⟩
  obtain ⟨u,r,k,rfl⟩ := tor_iwasawa g
  change (W ∘ ul d) _ ≠ _ at hg
  rw [wh_ul (Whittaker_isWhittaker hw)] at hg
  rw [lastRow_mul_of_mem_unip u.property] at hr
  exact ⟨u,r,k,rfl,ha r k (right_ne_zero_of_mul hg) hr⟩

lemma ul_row_bound (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (hd : 0 < d) :
    ∃ C, ∀ g : MGL m K, W (ul d g) ≠ 0 → ‖lastRow g‖ ≤ C := by
  cases m with
  | zero =>
    exact ⟨0, fun g _ => by rw [show lastRow g = 0 from Subsingleton.elim .., norm_zero]⟩
  | succ m =>
    obtain ⟨a,ha⟩ := primal_iwasawa hψ hw 0
    refine ⟨‖upow K (a (Fin.last m))‖, fun g hg => ?_⟩
    obtain ⟨u,r,k,rfl,h⟩ := ha g hg (by omega)
    rw [lastRow_mul_of_mem_unip u.property, norm_row_tor _ (Fin.last m) rfl]
    exact (upow_norm_anti K).antitone (h _)

lemma ul_compact (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) (b : ℤ) :
    ∃ S, IsCompact S ∧ ∀ g : MGL m K, W (ul d g) ≠ 0 →
      (d = 0 → ‖lastRow g‖ ≤ C) → dg g ≤ b →
        ∃ u : unip m K, ∃ h ∈ S, g = u.val * h := by
  obtain ⟨a,ha⟩ := primal_iwasawa hψ hw C
  refine ⟨_, (((finite_deg_le a b).image (tor K)).isCompact.prod
    (isCompact_maxK m K)).image (continuous_fst.mul continuous_snd), fun g hg hr hd => ?_⟩
  obtain ⟨u,r,k,rfl,h⟩ := ha g hg hr
  rw [dg_mul, dg_mul, dg_unip u.property, dg_tor, dg_maxK k.property, add_zero, zero_add] at hd

  exact ⟨u,_, ⟨(_,k.val), ⟨⟨r,⟨h,hd⟩,rfl⟩,k.property⟩, rfl⟩,rfl⟩

/-- Transform large-rank W at a fixed rectangle, for dual-to-primal comparison. -/
def flipW (W : MGL (m+d) K → ℂ) (A : Matrix (Fin m) (Fin d) K) :=
  RS.tilde (fun x => W (x * (block₂ m d rfl (1,long d K) * rad₂ m d rfl A)))

omit [LocalFld K] [IsUltrametricDist K] in
lemma flipW_mem (hw : W ∈ Whittaker ψ π) (A) :
    flipW W A ∈ Whittaker ψ⁻¹ (π.pull GK.theta) :=
  tilde_mem_pull (Whittaker_right hw _)

omit [LocalFld K] [IsUltrametricDist K] in
lemma flipW_ul (g : MGL m K) (A) :
    flipW W A (ul d g) = W (pivot (flip g) A) := by rw [pivot_flip]; rfl

omit [LocalFld K] [IsUltrametricDist K] in
lemma flipW_lc (hw : W ∈ Whittaker ψ π) : IsLocallyConstant (flipW W) :=
  ((Whittaker_right_lc hw).comp RS.tilde).comp_continuous
    (continuous_const.mul (continuous_rad₂ _))

lemma pivot_g_compact (hψ : ψ ≠ 1) (hw : W ∈ Whittaker ψ π) (C : ℝ) (b : ℤ) :
    ∃ S, IsCompact S ∧ ∀ (g : MGL m K) A, W (pivot g A) ≠ 0 → ‖columnTest g A‖ ≤ C →
      b ≤ dg g → ∃ u : unip m K, ∃ h ∈ S, g = u.val * h := by
  obtain ⟨T,hT,h⟩ := pivot_support hψ hw C
  have := isCompact_iff_compactSpace.mp hT
  let V := Set.range (fun A : T => flipW W A)
  have : Finite V :=
    ((flipW_lc hw).comp_continuous continuous_subtype_val).range_finite
  have hv (v : V) : v.val ∈ Whittaker ψ⁻¹ (π.pull GK.theta) := by
    obtain ⟨_,A,rfl⟩ := v; exact flipW_mem hw _
  choose S hS hs using fun v => ul_compact (inv_ne_one.mpr hψ) (hv v) C (-b)
  refine ⟨_, (isCompact_iUnion hS).image continuous_flip, fun g A hn hc hb => ?_⟩
  let v : V := ⟨flipW W A,⟨⟨A,h g A hn hc⟩,rfl⟩⟩
  have hn' : v.val (ul d (flip g)) ≠ 0 := by
    change flipW W A _ ≠ _; rwa [flipW_ul, flip_flip]
  have hr (hd : d = 0) : ‖lastRow (flip g)‖ ≤ C := by
    subst d; rwa [← columnTest_flip _ A, flip_flip]
  obtain ⟨u,z,hz,e⟩ := hs v (flip g) hn' hr (by rwa [dg_flip, neg_le_neg_iff])

  exact ⟨⟨diagram u.val,(diagram_mem_unip _).mpr u.property⟩,
    flip z, ⟨z,Set.mem_iUnion.mpr ⟨v,hz⟩,rfl⟩, by rw [← flip_flip g, e, flip_mul]⟩

end OAI.NumberTheory.Langlands.FiniteRS
