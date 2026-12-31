module

public import OAI.NumberTheory.Langlands.Arch.Rect.Section
import OAI.NumberTheory.Langlands.Continuity

/-!
# Separation by frame test sections

No nonzero smooth section can be orthogonal in the Hilbert pairing to all
the frame test sections; coefficient vectors may be restricted to an arbitrary
Hilbert-dense set.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open MeasureTheory.Langlands

open _root_.MeasureTheory MGL Set _root_.Topology
open scoped Matrix.Norms.Elementwise InnerProductSpace

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

abbrev Xpt (z : maxK (m+1) K × MGL m K) := (z.2⁻¹).val * rows z.1.val

lemma continuous_Xpt : Continuous (Xpt (m:=m) (K:=K)) :=
  (Units.continuous_val.comp continuous_snd.inv).matrix_mul
    (smooth_rows.continuous.comp (continuous_subtype_val.comp continuous_fst))

lemma tube {x : Mat m K} (hx : x ∈ locus m K) {E : Type} [TopologicalSpace E] (e : E)
    {U : Set (E × (maxK (m+1) K × MGL m K))} (o : IsOpen U)
    (h : ∀ z, Xpt z = x → (e,z) ∈ U) {V : Set E} (d : Dense V) :
    ∃ v ∈ V, ∃ W, IsOpen W ∧ W ⊆ locus m K ∧ x ∈ W ∧ ∀ z, Xpt z ∈ W → (v,z) ∈ U := by
  obtain ⟨C,c,cx,cs⟩ := exists_compact_subset isOpen_locus hx
  have cmp := isCompact_range (smooth_rows.continuous.comp
    (continuous_subtype_val (p := (· ∈ maxK (m+1) K))))
  obtain ⟨D,t,b⟩ := compact_transport_inv cmp (by rintro _ ⟨k,rfl⟩; exact rows_mem _) c cs
  have op : IsOpen {p : (E × Mat m K) × (maxK (m+1) K × MGL m K) |
      Xpt p.2 ≠ p.1.2 ∨ (p.1.1,p.2) ∈ U} :=
    (isOpen_ne_fun (continuous_Xpt.comp continuous_snd) continuous_fst.snd).union
      (o.preimage (continuous_fst.fst.prodMk continuous_snd))
  obtain ⟨T,S,to',-,m,s,p⟩ := generalized_tube_lemma (isCompact_singleton (x:=(e,x)))
    (isCompact_univ.prod t) op (by
      rintro ⟨a,z⟩ ⟨(rfl : a = _),-⟩
      exact or_iff_not_imp_left.mpr fun hh => h z (not_not.mp hh))

  obtain ⟨v,vx,hv⟩ := d.inter_open_nonempty ((fun v => (v,x)) ⁻¹' T)
    (to'.preimage (continuous_id.prodMk continuous_const)) ⟨e,m rfl⟩
  refine ⟨v,hv,_,
    (to'.preimage (continuous_const.prodMk continuous_id)).inter isOpen_interior,
    inter_subset_right.trans (interior_subset.trans cs),⟨vx,cx⟩,?_⟩
  rintro z ⟨vz,zx⟩
  have zs : z ∈ S := s ⟨trivial, b z.2 _ (mem_range_self z.1) (interior_subset zx)⟩
  rcases p (a:=((v,Xpt z),z)) ⟨vz,zs⟩ with n | a
  · exact (n rfl).elim
  · exact a

variable (σ : HilbRep (MGL m K)) (χ : LocalChar K) [HasArchRecur]

lemma continuous_sec (f : (lift σ χ).Smooth) : Continuous (sec σ χ f) :=
  (((lastBlocks m).lowerSpec K).smooth_sect (extendLast σ χ) f).continuous

omit [HasArchRecur] in
def weightSection (k : maxK (m+1) K) (r : MGL m K) : σ →L[ℂ] σ :=
  zeta m χ k.val • cost m χ r • σ.ρ r

omit [HasArchRecur] [IsArch K] in
lemma continuous_weight :
    Continuous (fun z : σ × (maxK (m+1) K × MGL m K) =>
      weightSection σ χ z.2.1 z.2.2 z.1) :=
  ((continuous_twist ..).comp (continuous_subtype_val.comp continuous_snd.fst)).smul
    (((continuous_twist ..).comp continuous_snd.snd).smul
      (σ.continuous_ρ_apply continuous_snd.snd continuous_fst))

omit [HasArchRecur] [IsArch K] in
lemma weight_ne {v : σ} (hv : v ≠ 0) (k r) : weightSection σ χ k r v ≠ 0 := by
  have e : σ.ρ r v ≠ 0 := by
    intro z
    have h : σ.ρ r⁻¹ (σ.ρ r v) = v := by
      change (σ.ρ r⁻¹ * σ.ρ r) v = v
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact hv (by simpa [z] using h.symm)
  exact smul_ne_zero (Group.isUnit k.val |>.map (zeta m χ)).ne_zero
    (smul_ne_zero (Group.isUnit r |>.map (cost m χ)).ne_zero e)

def coefSection (f : (lift σ χ).Smooth) (z : σ × (maxK (m+1) K × MGL m K)) :=
  ⟪sec σ χ f z.2.1.val, weightSection σ χ z.2.1 z.2.2 z.1⟫_ℂ

lemma continuous_coef (f : (lift σ χ).Smooth) : Continuous (coefSection σ χ f) :=
  ((continuous_sec σ χ f).comp (continuous_subtype_val.comp continuous_snd.fst)).inner
    (continuous_weight σ χ)

lemma coef_positive (f : (lift σ χ).Smooth) {x} (hx : x ∈ locus m K)
    (h : (descent σ χ x f).val ≠ 0) (z) (hz : Xpt z = x) :
    0 < (coefSection σ χ f ((descent σ χ x f).val,z)).re := by
  have a : rows z.1.val = z.2.val * x := by
    rw [← hz,Xpt, ← Matrix.mul_assoc, ← Units.val_mul,mul_inv_cancel,Units.val_one,
      Matrix.one_mul]
  have e : sec σ χ f z.1.val = weightSection σ χ z.1 z.2 (descent σ χ x f).val := by
    rw [sec_eq,a,descent_left _ _ hx]
    rfl
  have p := norm_pos_iff.mpr (weight_ne σ χ h z.1 z.2)
  rw [coefSection,e]
  simpa [inner_self_eq_norm_sq_to_K,pow_two] using pow_pos p 2

variable [MeasurableSpace K] [BorelSpace K]


lemma inner_eq (f g : (lift σ χ).Smooth) :
    ⟪f.val,g.val⟫_ℂ = ∫ k : maxK (m+1) K, ⟪sec σ χ f k.val,sec σ χ g k.val⟫_ℂ
      ∂haarProb _ := by
  let s := (lastBlocks m).lowerSpec K
  let : CompactSpace s.K := s.compact
  exact (s.inner_smooth (extendLast σ χ) f g).trans (s.kMean_eq _)

lemma good_k (f : (lift σ χ).Smooth) (hn : f ≠ 0) :
    ∃ k : maxK (m+1) K, (descent σ χ (rows k.val) f).val ≠ 0 := by
  by_contra! h
  exact hn (HilbRep.Smooth.ext (show f.val = 0 from
    inner_self_eq_zero (𝕜:=ℂ) |>.mp (by rw [inner_eq σ χ]; simp [sec_eq,h])))


lemma integrate_pair (f : (lift σ χ).Smooth) {Φ : Test m K} (h : Valid Φ) (v : σ)
    (k : maxK (m+1) K) :
    Integrable (fun r => Φ (Xpt (k,r)) * coefSection σ χ f (v,k,r)) (localHaar m K) ∧
      ∫ r, Φ (Xpt (k,r)) * coefSection σ χ f (v,k,r) ∂(localHaar m K) =
        ⟪sec σ χ f k.val, sec σ χ (packetSection σ χ h v) k.val⟫_ℂ := by
  let L : σ →L[ℂ] ℂ := zeta m χ k.val • innerSL ℂ (sec σ χ f k.val)
  have e r : Φ (Xpt (k,r)) * coefSection σ χ f (v,k,r) =
      L (Φ ((r⁻¹).val * rows k.val) • cost m χ r • σ.ρ r v) := by
    rw [map_smul]
    simp only [coefSection,L,weightSection,smul_apply,
      innerSL_apply_apply,inner_smul_right,Xpt,smul_eq_mul]
  simp_rw [e]
  have i := send_integrable σ χ h v (rows_mem k.val)
  refine ⟨L.integrable_comp i, ?_⟩
  rw [L.integral_comp_comm i,sec_packet,inner_smul_right]
  rfl

/-- Test sections separate smooth sections in the Hilbert pairing. -/
public lemma separates (f : (lift σ χ).Smooth) (hn : f ≠ 0) {V : Set σ} (d : Dense V) :
    ∃ v ∈ V, ∃ (Φ : Test m K) (h : Valid Φ),
      ⟪f.val,(packetSection σ χ h v).val⟫_ℂ ≠ 0 := by
  obtain ⟨k,hk⟩ := good_k σ χ f hn
  have o := isOpen_lt (continuous_const (y:=(0:ℝ))) (Complex.continuous_re.comp
    (continuous_coef σ χ f))
  obtain ⟨v,hv,W,w,l,x,p⟩ := tube (rows_mem k.val) _ o
    (coef_positive σ χ f (rows_mem k.val) hk) d
  obtain ⟨Φ,h,s,u,b⟩ := plateau isCompact_singleton w (singleton_subset_iff.mpr x) l
  have nn j r : 0 ≤ (Φ (Xpt (j,r)) * coefSection σ χ f (v,j,r)).re := by
    by_cases z : Φ (Xpt (j,r)) = 0
    · simp [z]
    obtain ⟨a,n,e⟩ := b (Xpt (j,r))
    rw [e,Complex.re_ofReal_mul]
    exact mul_nonneg n (le_of_lt (p _ (s (subset_closure z))))
  refine ⟨v,hv,Φ,h,fun z => ?_⟩
  have c := ((continuous_sec σ χ f).inner (𝕜:=ℂ)
    (continuous_sec σ χ (packetSection σ χ h v))).comp
      (continuous_subtype_val (p:=(· ∈ maxK (m+1) K)))
  have i := integrate_pair σ χ f h v
  suffices 0 < (⟪f.val,(packetSection σ χ h v).val⟫_ℂ).re by simp [z] at this

  rw [inner_eq]
  refine re_integral_pos c (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ?_ k ?_
  · intro j
    rw [← (i j).2]
    change 0 ≤ RCLike.re (_ : ℂ)
    rw [← integral_re (i j).1]
    exact integral_nonneg (nn j)
  · rw [← (i k).2]
    refine re_integral_pos ?_ (i k).1 (nn k) 1 ?_
    · refine Continuous.mul (Φ.continuous.comp ?_) ((continuous_coef σ χ f).comp
        (f:=fun r => (v,k,r)) (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      exact continuous_Xpt.comp (continuous_const.prodMk continuous_id)
    · have e : Xpt (k,1) = rows k.val := by simp [Xpt]
      rw [e,u _ rfl,one_mul]
      exact p _ (e.symm ▸ x)

end OAI.NumberTheory.Langlands.Arch.Rect
