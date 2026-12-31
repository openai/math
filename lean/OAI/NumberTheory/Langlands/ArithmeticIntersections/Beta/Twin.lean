module

public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.NumberTheory.Langlands.BLine.LineBasic

/-!
# Uniform classical approximation test

Passing to a converging subnet in line compact domains, pairs of
increasingly close classical parameters have asymptotically
equal readings under every line germ at the limit.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
open BLine Study Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

public structure Twin {ι : Type*} (l : Filter ι) (x : BLine K) (a b : ι → K) : Prop where
  first : Tendsto a l x.cn
  close : Tendsto (fun i => dist (a i) (b i)) l (𝓝 0)

namespace Twin
variable {ι : Type*} {l : Filter ι} {x : BLine K} {a b : ι → K} (h : Twin l x a b)

include h

public lemma second : Tendsto b l x.cn := by
  have h' := h.first
  rw [cn, tendsto_comap_iff, BLine.tendsto_iff] at h' ⊢
  intro z
  exact (h' z).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => abs_dist_sub_le _ _ _) h.close)

variable [IsAlgClosed K]

omit h in
lemma bd {f : K → K} (hf : f ∈ poly K) (ha : Tendsto a l x.cn) :
    l.IsBoundedUnder (· ≤ ·) (fun i => ‖f (a i)‖) := by
  obtain ⟨_,hf⟩ := normLimit_poly x hf
  exact (hf.comp ha).isBoundedUnder_le

open Polynomial in
lemma pol {f : K → K} (hf : f ∈ poly K) :
    Tendsto (fun i => f (a i) - f (b i)) l (𝓝 0) := by
  obtain ⟨p,rfl⟩ := mem_poly.mp hf
  clear hf
  induction p using Polynomial.induction_on with
  | C => simp; exact tendsto_const_nhds
  | add _ _ i j =>
    simp only [eval_add]
    simpa only [zero_add, ← add_sub_add_comm] using i.add j
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    generalize C c * X ^ n = q at *
    simp only [eval_mul, eval_X]
    have ab : Tendsto (fun i => a i - b i) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [dist_eq_norm] using h.close)
    have e := ih.zero_mul_isBoundedUnder_le (bd id_mem_poly h.first)
    have d := ab.zero_mul_isBoundedUnder_le (bd (mem_poly.mpr ⟨q,rfl⟩) h.second)
    simpa using (e.add d).congr (fun i => by unfold id; ring)

public lemma germ {f : K → K} (hf : f ∈ (line K).germ x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, dist (f (a i)) (f (b i)) ≤ ε := by
  obtain ⟨D,hD,hf⟩ := mem_line_germ.mp hf
  obtain ⟨g,⟨n,p,hp,q,hq,c,hc,eq⟩,hg⟩ := hf ε hε
  let d := ringExpChar K ^ n
  have hd : 0 < d := pow_pos (expChar_pos K _) _
  have e := (h.pol hp).zero_mul_isBoundedUnder_le (bd hq h.second)
  have r := (h.pol hq).zero_mul_isBoundedUnder_le (bd hp h.second)
  have ht := (e.sub r).norm
  rw [sub_self, norm_zero] at ht
  filter_upwards [h.first hD, h.second hD, ht (ge_mem_nhds
    (mul_pos (pow_pos hε d) (mul_pos hc hc)))] with i ha hb hi
  apply (IsUltrametricDist.dist_triangle_max _ _ _).trans
    (max_le (hg _ ha) ((IsUltrametricDist.dist_triangle_max _ _ _).trans
      (max_le ?_ ((dist_comm _ _).le.trans (hg _ hb)))))
  apply le_of_pow_le_pow_left₀ hd.ne' hε.le
  apply le_of_mul_le_mul_right _ (mul_pos hc hc)
  refine le_trans ?_ hi
  obtain ⟨e₁,k⟩ := eq _ ha
  obtain ⟨e₂,m⟩ := eq _ hb
  dsimp only
  rw [← e₁, ← e₂, Pi.pow_apply, Pi.pow_apply, dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul k m hc.le (norm_nonneg _)) (by positivity)).trans ?_
  unfold d
  rw [← norm_pow, sub_pow_expChar_pow, ← norm_mul, ← norm_mul]
  apply le_of_eq; congr 1; ring

end Twin

public lemma uniform_pair {s : Set (BLine K)} (hs : IsCompact s)
    {P : K → K → Prop}
    (test : ∀ (a b : ℕ → K), (∀ i, pt (a i) ∈ s) → (∀ i, pt (b i) ∈ s) →
      ∀ (l : Filter ℕ) (x), x ∈ s → Twin l x a b → ∀ᶠ i in l, P (a i) (b i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, pt a ∈ s → pt b ∈ s → dist a b < ε → P a b := by
  by_contra! hn
  obtain ⟨r,_,rp,rt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a b ha hb d bad using fun i => hn (r i) (rp i)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨x,hx,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp hs (u.map (pt ∘ a))
    (le_principal_iff.mpr (show _ ∈ (u : Filter ℕ) from Eventually.of_forall ha))
  obtain ⟨i,hi⟩ := (test a b ha hb u x hx ⟨tendsto_comap_iff.mpr h,
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (d i).le) rt).mono_left
      (Ultrafilter.of_le _)⟩).exists
  exact bad i hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
