module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Spectrum.SkyMap
public import OAI.NumberTheory.Langlands.BlochKato.SR.Study.BeamResponse

/-! # Computing the echo by localization -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Set _root_.Matrix Ink Filter Skew
open scoped Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

namespace Spectrum

variable (R : Spectrum ι)

lemma twin_north (c : ℝ) (g) :
    R.twin (c • R.north g) g = (2*c) • 1 := by
  have nf : normFactor ι ≠ 0 := by unfold normFactor; positivity
  simp [twin, north, R.unitary, smul_add, smul_smul]
  rw [mul_left_comm, mul_inv_cancel₀ nf, mul_one, two_mul, add_smul]

lemma lit_near {c d : ℝ} (h : c < d) (g) :
    ∀ᶠ p in 𝓝 (R.north g, g), R.Lit (c • p.1) p.2 d := by
  let A (p : Mat ι × R.G) := (2*d) • 1 - R.twin (c • p.1) p.2
  have pos : (A (R.north g,g)).PosDef := by
    dsimp [A]
    rw [twin_north, ← sub_smul]
    exact PosDef.one.smul (by linarith)
  have cont : Continuous A := by
    have := R.continuous_U
    unfold A twin
    fun_prop
  refine (eventually_posDef cont.continuousAt pos).mono fun p hp => hp ?_
  simp [A, twin, IsHermitian, add_comm]

private lemma patch_cloud (u : R.Time) {N} (h : N ∈ 𝓝 (R.scout u.2))
    {V} (hu : V ∈ 𝓝 u) :
    ∃ C : R.Cloud, (∀ i, C.vertex i ∈ N) ∧ ∃ K ∈ 𝓝 u, IsCompact K ∧ K ⊆ V ∧
      ∀ f, Flame R f → Function.support (⇑f) ⊆ K → C.Safe f := by
  obtain ⟨C,hC,hnear⟩ := R.cloud_local u h
  obtain ⟨K,k,n,s⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (inter_mem hu hnear))
  replace s := s.trans interior_subset
  refine ⟨C,hC,K,mem_interior_iff_mem_nhds.mp n,k,s.trans inter_subset_left,?_⟩
  exact fun f hf sub => ⟨hf, fun i =>
    (C.mask i).flame hf fun z hz => (s (sub hz)).2 i⟩

lemma clouds (u v : R.Time) {c d : ℝ} (h : c < d) :
    ∃ K ∈ 𝓝 u, ∃ L ∈ 𝓝 v, IsCompact K ∧ IsCompact L ∧ ∃ C D : R.Cloud,
      (∀ f, Flame R f → Function.support (⇑f) ⊆ K → C.Safe f) ∧
      (∀ g, Flame R g → Function.support (⇑g) ⊆ L → D.Safe g) ∧
      ∀ p, ∀ x ∈ K, ∀ y ∈ L, R.Lit (c • C.mix D p) (x*y).2 d := by
  obtain ⟨N,hN,W,hW,lit⟩ := mem_nhds_prod_iff.mp (R.lit_near h (u*v).2)
  have cont : ContinuousAt (fun x : Mat ι × Mat ι => (normFactor ι)⁻¹ • (x.1*x.2))
      (R.scout u.2,R.scout v.2) := by fun_prop
  change N ∈ 𝓝 ((normFactor ι)⁻¹ • R.scout (u*v).2) at hN
  rw [Prod.snd_mul, scout_mul] at hN
  obtain ⟨A,hA,B,hB,ab⟩ := mem_nhds_prod_iff.mp (cont hN)
  have mul : ContinuousAt (fun x : R.Time × R.Time => (x.1*x.2).2) (u,v) := by fun_prop
  obtain ⟨U,hU,V,hV,uv⟩ := mem_nhds_prod_iff.mp (mul hW)
  obtain ⟨C,hC,K,nK,cK,sK,okC⟩ := R.patch_cloud u hA hU
  obtain ⟨D,hD,L,nL,cL,sL,okD⟩ := R.patch_cloud v hB hV
  refine ⟨K,nK,L,nL,cK,cL,C,D,okC,okD,fun p x hx y hy => ?_⟩
  exact @lit (C.mix D p, (x*y).2)
    ⟨@ab (_,_) ⟨hC p.1, hD p.2⟩, @uv (x,y) ⟨sK hx,sL hy⟩⟩

end Spectrum

namespace Study

variable {R : Spectrum ι} (S : Study R) {s r : ℝ}

omit [Nonempty ι] in
private lemma cage {a} (x : Flame R a) :
    ∃ K, IsCompact K ∧ Function.support (⇑a) ⊆ K := by
  obtain ⟨r,h⟩ := x.compact
  have c : IsCompact {g : Multiplicative ℝ | g.toAdd ∈ Icc (-r) r} :=
    (show IsCompact (Icc (-r) r) from isCompact_Icc)
  exact ⟨_, c.prod isCompact_univ, fun z hz => ⟨Classical.byContradiction fun n => hz (h z n), trivial⟩⟩

lemma echo_bound (hs : s < 0) (hr : r < 0)
    {W} (hw : FirstOrder S.l S.z s r W)
    {a b} (x : Flame R a) (y : Flame R b) {c d : ℝ} (h : c < d) :
    -(c * R.echo W (a.convolve b)) ≤ S.reachCoeff s r * d * R.ray (a.convolve b) := by
  obtain ⟨_,ck,sa⟩ := cage x
  obtain ⟨_,cl,sb⟩ := cage y
  refine x.conv_local y ck cl sa sb (fun f => -(c * R.echo W f) ≤ S.reachCoeff s r * d * R.ray f)
    (by simp [R.echo_zero]) ?_ ?_
  · intro f g _ _ p q
    rw [R.echo_add, map_add, mul_add, neg_add, mul_add]
    exact add_le_add p q
  intro u _ v _
  obtain ⟨K,nK,L,nL,cK,cL,C,D,okC,okD,lit⟩ := R.clouds u v h
  refine ⟨K,nK,L,nL,?_⟩
  intro f g hf hg sf sg
  have sf' := okC f hf sf
  have sg' := okD g hg sg
  rw [sf'.echo sg', Finset.mul_sum, ← Finset.sum_neg_distrib, ← sf'.sum sg', map_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← real_inner_smul_right, ← map_smul]
  exact S.box_response hs hr hw (sf'.ok p.1) (sg'.ok p.2) cK cL
    (((C.mask p.1).support f).trans sf) (((D.mask p.2).support g).trans sg) (lit p)

theorem echo_formula (hs : s < 0) (hr : r < 0)
    {W} (hw : FirstOrder S.l S.z s r W)
    {a b} (x : Flame R a) (y : Flame R b) :
    R.echo W (a.convolve b) = -(S.reachCoeff s r * R.ray (a.convolve b)) := by
  have h (c : ℝ) : -(c * R.echo W (a.convolve b)) ≤
      S.reachCoeff s r * c * R.ray (a.convolve b) := by
    have lim : Tendsto (fun d => d) (𝓝[>] c) (𝓝 c) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ((lim.const_mul _).mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact S.echo_bound hs hr hw x y hd
  linarith only [h 1, h (-1)]

end Study
end OAI.NumberTheory.Langlands.BlochKato.SR
