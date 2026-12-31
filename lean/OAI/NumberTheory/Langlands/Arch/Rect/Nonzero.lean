module

public import OAI.NumberTheory.Langlands.Arch.Rect.Cutoff
import OAI.NumberTheory.Langlands.Arch.Rect.RectBasic
import OAI.NumberTheory.Langlands.HaarBasic
import OAI.NumberTheory.Langlands.MGL.BinaryTop
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.LieTheory.Langlands.OpenUnits

/-!
# Nonvanishing on frame-supported tests

Near the standard frame the oscillation in the rectangular kernel is
unwound by mirabolic coordinates. A small nonnegative bump suffices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open scoped Matrix.Norms.Elementwise
open _root_.MeasureTheory MGL Set _root_.Topology

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

public lemma mirab_embedding :
    IsEmbedding (fun t : mirab (m+1) K => rows t.val) := by
  let f := fun t : mirab (m+1) K => rows t.val
  let s (X : Mat m K) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
    Matrix.of fun i j => Fin.lastCases ((1 : Matrix (Fin (m+1)) (Fin (m+1)) K) (Fin.last m) j)
      (fun k => X k j) i
  have cs : Continuous s := by
    refine continuous_matrix fun i j => ?_
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [s] using continuous_const
    · simp only [s, Matrix.of_apply, Fin.lastCases_castSucc]
      fun_prop
  have e : s ∘ f = Units.val ∘ Subtype.val := by
    funext t
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [s] using (apply_last_of_mem_mirab t.property j).symm
    · simp [s, f, rows]
  have h : IsEmbedding (s ∘ f) := by
    rw [e]
    exact IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.comp IsEmbedding.subtypeVal
  exact h.of_comp (smooth_rows.continuous.comp continuous_subtype_val) cs

def residue (t : mirab (m+1) K) : unip (m+1) K :=
  ⟨(mirabLift (mirabProj t)⁻¹ * t).val, by
    rw [mirab_mem_unip_iff, map_mul, mirabProj_mirabLift, inv_mul_cancel]
    exact Subgroup.one_mem _⟩

omit [LocalFld K] [IsArch K] in
lemma residue_one : residue (1 : mirab (m+1) K) = 1 := by
  apply Subtype.ext
  simp [residue]

omit [LocalFld K] [IsArch K] in
lemma continuous_residue :
    Continuous (residue (m:=m) (K:=K)) := by
  unfold residue
  exact (continuous_subtype_val.comp
    ((continuous_mirabLift.comp continuous_mirabProj.inv).mul continuous_id)).subtype_mk _

def pair (h : MGL m K) (u : unip (m+1) K) : mirab (m+1) K :=
  mirabLift h⁻¹ * ⟨u.val, unip_le_mirab u.property⟩

omit [LocalFld K] [IsArch K] in
lemma rows_pair (h : MGL m K) (u : unip (m+1) K) :
    rows (pair h u).val = (h⁻¹).val * frame m K * u.1.val := by
  change rows (upper h⁻¹ * u.val) = _
  rw [rows_upper, rows_eq, Matrix.mul_assoc]

variable {ψ : AddCharacter K} {Y : MGL m K → ℂ}

def packet (ψ : AddCharacter K) (Y : MGL m K → ℂ) (t : mirab (m+1) K) :=
  Y (mirabProj t)⁻¹ * ψ⁻¹.whit (residue t)

omit [LocalFld K] [IsArch K] in
lemma packet_pair (hy : ψ.IsWhittaker Y) (h : MGL m K) (u : unip (m+1) K) :
    packet ψ Y (pair h u) = Y h * ψ⁻¹.whit u := by
  let s : mirab (m+1) K := ⟨u.val, unip_le_mirab u.property⟩
  let w : unip m K :=
    (⟨mirabProj s, (mirab_mem_unip_iff s).mp u.property⟩ : unip m K)⁻¹
  let v : unip (m+1) K := ⟨upper w.val, (embedUL_mem_unip ..).mpr w.property⟩
  have e : (mirabProj (pair h u))⁻¹ = w.val * h := by
    rw [pair, map_mul, mirabProj_mirabLift, mul_inv_rev, inv_inv]
    rfl
  have p : residue (pair h u) = v * u := by
    apply Subtype.ext
    change (mirabLift _ * pair h u).val = _
    rw [e, pair, ← mul_assoc, ← map_mul, mul_inv_cancel_right]
    rfl
  have c : ψ⁻¹.whit v = ψ⁻¹.whit w := by
    simp only [v, AddCharacter.whit_apply, upper, simpleSum_embedUL]
  rw [packet, p, e, hy, map_mul, c, ψ.whit_inv]
  field_simp [ψ.whit_ne_zero]

lemma positive_test (hy : ψ.IsWhittaker Y) (c : Continuous Y) (p : 0 < (Y 1).re) :
    ∃ Φ : Test m K, Valid Φ ∧
      (∀ h u, 0 ≤ (Y h * aFn ψ Φ h 1 u).re) ∧ 0 < (Y 1 * aFn ψ Φ 1 1 1).re := by
  have ct : Continuous (packet ψ Y) :=
    (c.comp continuous_mirabProj.inv).mul ((ψ⁻¹).continuous_whit.comp continuous_residue)
  have op : IsOpen {t | 0 < (packet ψ Y t).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp ct)
  obtain ⟨U,o,e⟩ := mirab_embedding.isInducing.isOpen_iff.mp op
  have hf : frame m K ∈ U := by
    suffices 0 < (packet ψ Y 1).re by
      change (1 : mirab (m+1) K) ∈ (fun t => rows t.val) ⁻¹' U
      rw [e]
      exact this
    simpa [packet, residue_one]
  obtain ⟨Φ,v,s,b,n⟩ := plateau isCompact_singleton (o.inter isOpen_locus)
    (singleton_subset_iff.mpr ⟨hf, frame_mem⟩) inter_subset_right
  refine ⟨Φ,v,?_,?_⟩
  · intro h u
    rw [aFn, Units.val_one, Matrix.mul_one, ← rows_pair, mul_left_comm, ← packet_pair hy]
    set X := rows (pair h u).val
    by_cases z : Φ X = 0
    · simp [z]
    have i : pair h u ∈ (fun t => rows t.val) ⁻¹' U :=
      (s (subset_closure (show X ∈ Function.support Φ from z))).1
    rw [e] at i

    obtain ⟨r,hr,he⟩ := n X
    rw [he, Complex.re_ofReal_mul]
    exact mul_nonneg hr (le_of_lt i)
  · simpa [aFn, b _ rfl]

omit [IsArch K] in
public lemma twist_unip (χ : LocalChar K) (s : ℂ) (u : unip m K) :
    twist χ s u.1 = 1 := by
  have d := det_of_mem_unip u.property
  have h : detNorm u.1 = 1 := by
    change uvol (det u.1) = _
    rw [d, map_one]
  simp [twist_apply,nu_apply,d,h]

variable [MeasurableSpace K] [BorelSpace K]

public lemma nonzero_D (he : Estimates m ψ) {b : ℝ} {W : MGL m K → ℂ}
    (hW : Input m ψ b W) (p : 0 < (W 1).re) (χ : LocalChar K) :
    ∃ Φ : Test m K, Valid Φ ∧ D ψ Φ W χ 1 ≠ 0 := by
  let Y h := W h * cost m χ h
  have c : Continuous Y := hW.continuous.mul (continuous_twist _ _)
  have hy : ψ.IsWhittaker Y := by
    intro u h
    simp only [Y,hW.whit u h,cost,map_mul,twist_unip,one_mul,mul_assoc]
  obtain ⟨Φ,v,n,r⟩ := positive_test hy c (by simpa [Y])
  let F := dFn ψ Φ W χ 1
  have e h : F h = Y h * A ψ Φ h 1 := by
    simp [F,Y,dFn_eq]
  have cf : Continuous F := by
    rw [show F = _ from funext e]
    exact c.mul ((he.continuous_A Φ).comp (f := fun h => (h,1)) (continuous_id.prodMk continuous_const))
  have fi h := (he.integrable_aFn Φ h 1).const_mul (Y h)
  have : (unipLocalQ m K).IsOpenPosMeasure :=
    qHaar_openPos (show IsClosedEmbedding (unip m K).subtype from
      isClosed_unip.isClosedEmbedding_subtypeVal) _ _
  have d : 0 < (D ψ Φ W χ 1).re := by
    refine re_integral_pos (f:=F) cf (he.integrable_dFn hW Φ χ 1) ?_ 1 ?_
    · intro h
      rw [e,A, ← integral_const_mul]
      change 0 ≤ RCLike.re (_ : ℂ)
      rw [← integral_re (fi h)]
      exact integral_nonneg (n h)
    · rw [e,A, ← integral_const_mul]
      refine re_integral_pos ?_ (fi 1) (n 1) 1 r
      exact continuous_const.mul ((continuous_aFn ψ Φ).comp (f := fun u => (1,1,u)) (continuous_const.prodMk
        (continuous_const.prodMk continuous_id)))
  exact ⟨Φ,v,fun z => by simp [z] at d⟩

end OAI.NumberTheory.Langlands.Arch.Rect
