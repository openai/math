module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Bearing
import OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope.Glassbox

/-! # §55 off-diagonal first variation -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study

open Filter Skew
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {R : Spectrum ι} {S : Study R}

open Response

omit [Nonempty ι] in
private lemma steer (L : Response R) (v : R.M.Space) :
    ∃ X, ‖X‖ ≤ 1 ∧ 0 ≤ ⟪v,L X⟫ ∧
      ∑ i, ⟪v,L (basis ι i)⟫^2 = ⟪v,L X⟫^2 := by
  let z i := ⟪v,L (basis ι i)⟫
  let Y := ∑ i, z i • basis ι i
  have sq : ‖Y‖^2 = ∑ i, z i ^ 2 := by
    simpa [real_inner_self_eq_norm_sq, Y, pow_two]
      using (basis ι).orthonormal.inner_sum z z Finset.univ
  have g : ⟪v,L Y⟫ = ‖Y‖^2 := by
    rw [sq]
    simp [Y, map_sum, inner_sum, real_inner_smul_right, z, pow_two]
  let X := ‖Y‖⁻¹ • Y
  have e : ⟪v,L X⟫ = ‖Y‖ := by
    unfold X
    rw [ map_smul,real_inner_smul_right,g]
    by_cases h : ‖Y‖ = 0
    · simp [h]
    · field_simp
  refine ⟨X, ?_, e.symm ▸ norm_nonneg Y, ?_⟩
  · unfold X
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_le_one
  · rw [e]
    exact sq.symm

private lemma first_aux (p : Scope S) : hsSq p.differential ≤ 2*p.energy := by
  let L : Response R := p.differential
  let H := LinearMap.range L
  let b := stdOrthonormalBasis ℝ H
  let v i := (b i).val
  have heard (i) : v i ∈ R.audible := by
    obtain ⟨X,h⟩ := (b i).property
    change L X = v i at h
    rw [← h]
    exact p.diff_heard X
  have parseval X : ‖L X‖^2 = ∑ i, ⟪v i,L X⟫^2 :=
    (b.sum_sq_inner_right ⟨L X,⟨X,rfl⟩⟩).symm
  choose X hx nn e using fun i => steer L (v i)
  change L.hsSq ≤ _
  rw [hsSq_sum]
  simp_rw [parseval]
  rw [Finset.sum_comm]
  simp_rw [e]
  exact p.diagonal_bound hx heard
    (b.orthonormal.comp_linearIsometry H.subtypeₗᵢ) nn

end OAI.NumberTheory.Langlands.BlochKato.SR.Study

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter Skew Study
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

-- If certain sequences have two weak limits after projection
-- to a closed subspace, countably many tests suffice to
-- compare the limits.
lemma compare_weak {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Submodule ℝ H) [A.HasOrthogonalProjection]
    {u v : Filter ℕ} [u.NeBot] [v.NeBot] (g : ℕ → H)
    (x y : H) (hx : x ∈ A) (hy : y ∈ A)
    (a : ∀ t ∈ A, Tendsto (fun n => ⟪t,g n⟫) u (𝓝 ⟪t,x⟫))
    (b : ∀ t ∈ A, Tendsto (fun n => ⟪t,g n⟫) v (𝓝 ⟪t,y⟫))
    (keep : ∀ i c, Tendsto (fun n => ⟪A.starProjection (g i),g n⟫) u (𝓝 c) →
      Tendsto (fun n => ⟪A.starProjection (g i),g n⟫) v (𝓝 c)) : x = y := by
  have hh : x-y ∈ A := A.sub_mem hx hy
  have z (i) : ⟪x-y,g i⟫ = 0 := by
    rw [real_inner_comm]
    have eq : ⟪A.starProjection (g i),x-y⟫ = ⟪g i,x-y⟫ := by
      rw [A.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hh]
    rw [← eq,inner_sub_right,sub_eq_zero]
    have m : A.starProjection (g i) ∈ A := (A.orthogonalProjectionOnto (g i)).property
    exact tendsto_nhds_unique (keep _ _ (a _ m)) (b _ m)
  have h₁ := a _ hh
  have h₂ := b _ hh
  simp_rw [z] at h₁ h₂
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,tendsto_nhds_unique h₁ tendsto_const_nhds,
    tendsto_nhds_unique h₂ tendsto_const_nhds,sub_self]

lemma select_subseq {l : Filter ℕ} [l.NeBot] (le : l ≤ atTop)
    {p : ℕ → Prop} (hp : ∀ᶠ n in l, p n)
    {I : Type*} [Countable I] (f : I → ℕ → ℝ) (x : I → ℝ)
    (h : ∀ i, Tendsto (f i) l (𝓝 (x i))) :
    ∃ b : ℕ → ℕ, StrictMono b ∧ (∀ᶠ n in map b atTop, p n) ∧
      ∀ i c, Tendsto (f i) l (𝓝 c) → Tendsto (f i) (map b atTop) (𝓝 c) := by
  classical
  let g (n : ℕ) := (if p n then (0:ℝ) else 1, fun i => f i n)
  have lim : Tendsto g l (𝓝 (0,x)) :=
    (tendsto_const_nhds.congr' <| hp.mono (fun _ hn => (ite_eq_left hn).symm)).prodMk_nhds
      (tendsto_pi_nhds.mpr h)
  have cl : MapClusterPt (0,x) atTop g :=
    (inferInstance : (map g l).NeBot).mono (le_inf lim (map_mono le))
  obtain ⟨b,m,t⟩ := cl.tendsto_subseq
  rw [nhds_prod_eq] at t
  refine ⟨b,m,?_,?_⟩
  · rw [eventually_map]
    filter_upwards [t.fst.eventually (gt_mem_nhds zero_lt_one)] with n hn
    change (if p (b n) then (0:ℝ) else 1) < 1 at hn
    by_contra hh
    rw [ite_eq_right hh] at hn
    exact lt_irrefl _ hn
  · intro i c hc
    rw [tendsto_nhds_unique hc (h i)]
    have snd := t.snd
    have a := tendsto_pi_nhds.mp snd i
    exact tendsto_map'_iff.mpr a

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {R : Spectrum ι} {ρ i K s r E : ℝ} {z : ℕ → Shot R K}

-- Upper bounds on every finer ultrafilter imply upper bound.
lemma upper_of_all {l : Filter ℕ} {v : ℕ → ℝ} {a : ℝ}
    (h : ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ l → Upper (U : Filter ℕ) v a) : Upper l v a := by
  intro b hb
  by_contra bad
  have t : ∃ᶠ n in l, ¬ v n ≤ b := not_eventually.mp bad
  let q := l ⊓ 𝓟 {n | ¬ v n ≤ b}
  have : q.NeBot := frequently_iff_neBot.mp t
  let U := Ultrafilter.of q
  have a₁ : ∀ᶠ n in (U : Filter ℕ), v n ≤ b :=
    h U ((Ultrafilter.of_le q).trans inf_le_left) b hb
  have a₂ : ∀ᶠ n in (U : Filter ℕ), ¬ v n ≤ b :=
    le_principal_iff.mp ((Ultrafilter.of_le q).trans inf_le_right)
  obtain ⟨_,x,y⟩ := (a₁.and a₂).exists
  exact y x

/-- First-order estimate along an actual subsequence. -/
public theorem Admiss.first_subseq (h : Admiss ρ i atTop z) (hk : 0 < K)
    (hs : s < 0) (hr : r < 0) (budget : Upper atTop (fun n => (z n).S s r) E) :
    ∃ (b : ℕ → ℕ) (D : Response R), StrictMono b ∧ D.hsSq ≤ 2*E ∧
      FirstOrder (map b atTop) z s r D := by
  let study (U : Ultrafilter ℕ) (le : (U : Filter ℕ) ≤ atTop) : Study R :=
    ⟨ℕ,U,K,hk,ρ,i,z,h.comp (tendsto_id.mono_left le)⟩
  let S := study _ (Ultrafilter.of_le atTop)
  have le : S.l ≤ (atTop : Filter ℕ) := Ultrafilter.of_le atTop
  obtain ⟨e,B,pe,pB,mild⟩ := S.mild hs hr
  let p : Scope S := ⟨s,r,hs,hr,e,B,pe,pB,mild,E,fun _ ha => le (budget _ ha)⟩
  let basis := (Response.basis ι).toBasis
  let g X n := p.glass n (p.axis n X)
  let probe k m := R.audible.starProjection (g (basis k) m)
  have listen X (v : R.M.Space) (hv : v ∈ R.audible) :
      Tendsto (fun n => ⟪v,g X n⟫) S.l (𝓝 ⟪v,p.differential X⟫) :=
    (p.tracks X).listen hv
  obtain ⟨b,hb,m',keep⟩ := select_subseq le mild
    (fun (j : Response.Index ι × ℕ) n => ⟪probe j.1 j.2,g (basis j.1) n⟫)
    (fun j => ⟪probe j.1 j.2,p.differential (basis j.1)⟫)
    (fun _ => listen _ _ (R.audible.orthogonalProjectionOnto _).property)
  refine ⟨b,p.differential,hb,first_aux p,e,pe,?_⟩
  intro f hf
  obtain ⟨C,F⟩ := hf.flex
  refine ⟨C * (2*B), fun X hX => upper_of_all ?_⟩
  intro U le'
  have le'' := le'.trans hb.tendsto_atTop
  let S' := study U le''
  let q : Scope S' := ⟨s,r,hs,hr,e,B,pe,pB,le' m',E,fun _ ha => le'' (budget _ ha)⟩
  have eq : p.differential = q.differential := by
    apply basis.ext
    intro k
    refine compare_weak R.audible (u := S.l) (v := S'.l) (g (basis k))
      _ _ (p.diff_heard _) (q.diff_heard _) (listen _) (fun _ hv => (q.tracks _).listen hv) ?_
    exact fun m c hc => (keep (k,m) c hc).mono_left le'
  rw [eq]
  exact q.taylor hf F X hX

end OAI.NumberTheory.Langlands.BlochKato.SR
