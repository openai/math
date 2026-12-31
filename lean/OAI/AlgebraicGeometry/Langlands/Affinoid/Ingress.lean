module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Irrational
import OAI.AlgebraicGeometry.Langlands.Stability.Laurent
import OAI.AlgebraicGeometry.Langlands.Berk.FiniteFiber
import OAI.AlgebraicGeometry.Langlands.Affinoid.Inverse
import OAI.AlgebraicGeometry.Langlands.RegularDisk
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.Affinoid.HeightCompare
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height

/-!
# Chart at an irrational point
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]


open Stability Set Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Polybox K ι}

/-- A sector, a neighborhood of the wild point parametrized by a box. -/
structure Ingress (Y : ι → A) (y : Berk A) where
  Q : Polybox K ι
  bind : A →ₐ[K] Q.A
  U : Set (Berk A)
  near : U ∈ nhds y
  dom : IsDom U bind
  r : ι → ℝ
  inside : Inside Q r
  M : Matrix ι ι ℤ
  c : ι → K
  det : M.det ≠ 0
  size (i) : ‖c i‖ * ∏ j, r j ^ M i j = y (Y i)
  close (u : Q.A →ₐ[K] K) (i) :
    ‖u (bind (Y i)) - c i * ∏ j, u (Q.X j) ^ M i j‖ < ‖u (bind (Y i))‖

variable {f : P.A →ₐ[K] A} {y : Berk A} {x : Berk P.A} {w : ι → A}

private lemma dense_val (hxy : Berk.map f y = x) (hf : f.Finite)
    (hl : ∀ i, P.lower i ≠ 0) (hr : WildRadii K (x ∘ P.X)) :
    DenseRange (y.val K) := by
  have hx : DenseRange (x.val K) := by
    refine (wild_chart hr).2.mono (show _ ≤ (x.val K).range from Algebra.adjoin_le ?_)
    rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨_,rfl⟩
    · obtain ⟨u,hu⟩ := P.isUnit i (hl i)
      exact ⟨↑(u⁻¹), eq_inv_of_mul_eq_one_left (by
        change x.val K ↑(u⁻¹) * x.val K (P.X i) = _
        rw [← hu,← map_mul,Units.inv_mul,map_one])⟩
  let := Berk.normedAlgebraH f hxy
  have : Module.Finite (x.H K) (y.H K) := Berk.finite_mapH f hf hxy
  let S := (y.val K).range.topologicalClosure
  have hs (a) : y.val K a ∈ S := (y.val K).range.le_topologicalClosure ⟨_,rfl⟩
  have hs' z : Berk.mapH f hxy z ∈ S := by
    refine closure_minimal ?_ ((y.val K).range.isClosed_topologicalClosure.preimage
      (Berk.isometry_mapH f hxy).continuous) (hx z)
    rintro _ ⟨b,rfl⟩
    simpa [mem_preimage,Berk.mapH_val] using! hs (f b)
  let R : Subalgebra (x.H K) (y.H K) := { S with algebraMap_mem' := hs' }
  intro z
  refine closure_minimal ?_ isClosed_closure (y.dense_frac K z)
  rintro _ ⟨a,b,-,rfl⟩
  change y.val K a / y.val K b ∈ R
  rw [div_eq_mul_inv]
  exact R.mul_mem (hs _) (Algebra.IsIntegral.inv_mem (hs _))

private def Lead (Y w : ι → A) (y : Berk A) (M : Matrix ι ι ℤ) (c : ι → K) : Prop :=
  ∀ i, ‖y.val K (Y i) - algebraMap K _ (c i) * ∏ j, y.val K (w j) ^ M i j‖ < y (Y i)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

include p in
private lemma choose_chart (stab : ValueThm) (hxy : Berk.map f y = x) (hf : f.Finite)
    (hl : ∀ i, P.lower i ≠ 0) (hr : WildRadii K (x ∘ P.X)) :
    ∃ (w : ι → A) (M : Matrix ι ι ℤ) (c : ι → K), M.det ≠ 0 ∧
      ValueChart K (y.val K ∘ w) ∧ Lead (f ∘ P.X) w y M c := by
  let := Berk.normedAlgebraH f hxy
  have := Berk.towerH f hxy
  have : Module.Finite (x.H K) (y.H K) := Berk.finite_mapH f hf hxy
  obtain ⟨u,M,c,hu,hM,he⟩ := stab p K (x.H K) (y.H K) ι _ (wild_chart hr)

  have hh : ∀ᶠ v in nhds u, ∀ i,
      ‖y.val K (f (P.X i)) - algebraMap K _ (c i) * ∏ j, v j ^ M i j‖ < y (f (P.X i)) ∧
      ‖u i - v i‖ < ‖u i‖ := by
    refine eventually_all.mpr fun i => Eventually.and ?_ ?_
    · have hc : ContinuousAt (fun v => ∏ j, v j ^ M i j) u :=
        tendsto_finsetProd _ (fun j _ => (continuous_apply j).continuousAt.zpow₀ _ (.inl (hu.1.1 j)))
      refine (continuousAt_const.sub (continuousAt_const.mul hc)).norm.eventually_lt
        continuousAt_const ?_
      rw [← Berk.mapH_val f hxy, show y (f (P.X i)) = x (P.X i) by rw [← hxy]; rfl, ← Berk.norm_val K]
      exact he i
    · exact (continuousAt_const.sub (continuous_apply i).continuousAt).norm.eventually_lt
        continuousAt_const (by simpa using hu.1.1 i)
  have hd : DenseRange (fun w : ι → A => y.val K ∘ w) :=
    DenseRange.piMap fun _ => dense_val hxy hf hl hr
  obtain ⟨_,hw,w,rfl⟩ := mem_closure_iff_nhds.mp (hd u) _ hh
  exact ⟨w,M,c,Int.natAbs_pos.mp (hM.symm ▸ Module.finrank_pos),
    chart_congr hu (fun i => nclose (hw i).2), fun i => (hw i).1⟩

private lemma clear {L : Type} [NormedField L] [Algebra K L]
    (v : A →ₐ[K] L) (Y : A) (M : ι → ℤ) (c : K)
    (d : A) (h : d = ∏ j, w j ^ (-M j).toNat) (hd : v d ≠ 0) :
    ‖v Y - algebraMap K _ c * ∏ j, v (w j) ^ M j‖ < ‖v Y‖ ↔
    ‖v (Y*d - algebraMap K _ c * ∏ j, w j ^ (M j).toNat)‖ < ‖v (Y*d)‖ := by
  have he : (∏ j, v (w j) ^ M j) * v d = v (∏ j, w j ^ (M j).toNat) := by
    subst d
    simp only [map_prod,map_pow] at *
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have := Finset.prod_ne_zero_iff.mp hd j hj
    generalize M j = z at *
    cases z <;> simp_all
  rw [← mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hd),←norm_mul,←norm_mul,
    sub_mul,mul_assoc,he,map_sub,map_mul,map_mul,AlgHom.commutes]

private lemma keep {Y : ι → A} {M : Matrix ι ι ℤ} {c} (h : Lead Y w y M c)
    (hw : ValueChart K (y.val K ∘ w)) :
    ∀ᶠ z in nhds y, ∀ i (v : A →ₐ[K] K), Berk.pt v = z →
      ‖v (Y i) - c i * ∏ j, v (w j) ^ M i j‖ < ‖v (Y i)‖ := by
  refine eventually_all.mpr fun i => ?_
  let d := ∏ j, w j ^ (-M i j).toNat
  have hd : y.val K d ≠ 0 := by
    subst d
    simp_rw [map_prod,map_pow]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hw.1.1 j)
  have hd' : y d ≠ 0 := by rwa [Ne,← Berk.val_eq_zero (K := K)]
  have hh := (clear (y.val K) (Y i) (M i) (c i) d rfl hd).mp (by simpa using h i)
  simp only [Berk.norm_val] at hh
  filter_upwards [(Berk.continuous_eval _).continuousAt.eventually_lt
    (Berk.continuous_eval _).continuousAt hh, (Berk.continuous_eval d).continuousAt.eventually_ne hd']
    with z h1 h2 v rfl
  exact (clear v _ _ _ d rfl (norm_ne_zero_iff.mp h2)).mpr h1

private lemma chart_inner (hw : ValueChart K (y.val K ∘ w)) :
    y ∈ Berk.inner K A := by
  intro a ha
  have hy : ‖y.val K a‖ ≤ 1 := by
    rw [Berk.norm_val]
    exact (powerBounded_iff K _).mp ha _
  obtain ⟨c,hc⟩ := hw.sameRes (y.val K a) hy
  use c
  rwa [← Berk.norm_val K,map_sub,AlgHom.commutes]

private lemma pure_box (Q : Polybox K ι) : PureDim Q.A (Nat.card ι) :=
  (pureDim_tate K ι).dom Q.dom

private lemma glass_pure {n} (h : Glass f n) : PureDim A (Nat.card ι) := by
  let := f.toAlgebra
  have : Module.Finite P.A A := h.degree.finite
  have : Module.Flat P.A A := h.degree.flat
  intro m hm
  rw [height_eq_under P.A m hm.isPrime]
  exact pure_box P _ (Ideal.IsMaximal.under ..)

private lemma chart_H (hw : ValueChart K (y.val K ∘ (f ∘ P.X))) :
    Function.Surjective (Berk.mapH f (y := y) rfl) := by
  intro z
  refine closure_minimal ?_ (Berk.isometry_mapH f rfl).isClosedEmbedding.isClosed_range (hw.2 z)
  change _ ≤ (Berk.mapH f rfl).range
  refine Algebra.adjoin_le ?_
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact ⟨_,Berk.mapH_val ..⟩
  · use ((Berk.map f y).val K (P.X i))⁻¹
    rw [map_inv₀]
    exact congrArg Inv.inv (Berk.mapH_val ..)

private lemma big (hw : ValueChart K (y.val K ∘ w)) :
    ∃ (Q : Polybox K ι) (g : Q.A →ₐ[K] A),
      {s | Q.Allows s} ∈ nhds (y ∘ w) ∧ g ∘ Q.X = w := by
  choose u hu using fun i => NormedField.exists_lt_norm K ‖w i‖
  let Q : Polybox K ι := ⟨fun _ => 0,u,
    fun i => norm_pos_iff.mp ((norm_nonneg _).trans_lt (hu i)),by simp⟩
  obtain ⟨g,hg⟩ := Q.exists_hom (x := w) fun z i =>
    ⟨(norm_zero.trans_le (by change 0 ≤ z (w i); rw [← Berk.norm_val K]; exact norm_nonneg _)),
      (z.le_norm _).trans (hu i).le⟩
  refine ⟨Q,g,?_,funext hg⟩
  change ∀ᶠ r in nhds (y ∘ w), ∀ i, ‖(0:K)‖ ≤ r i ∧ r i ≤ ‖u i‖
  refine eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt (Icc_mem_nhds ?_ ((y.le_norm _).trans_lt (hu i)))
  simpa using norm_pos_iff.mpr (hw.1.1 i)

variable {n : ℕ}

include p

lemma Glass.ingress (h : Glass f n) (stab : ValueThm)
    (hl : ∀ i, P.lower i ≠ 0) (hr : WildRadii K (y ∘ f ∘ P.X))
    {U} (hu : U ∈ nhds y) :
    ∃ I : Ingress (K := K) (f ∘ P.X) y, I.U ⊆ U := by
  have := (y.val K).domain_nontrivial
  obtain ⟨w,M,c,hM,hw,he⟩ :=
    choose_chart p stab (y := y) rfl h.degree.finite hl hr
  obtain ⟨Q,g,hQ,rfl⟩ := big hw
  have hs := h.frost.spansAt (chart_ice hw p) (f := g) (fun i => ⟨_,rfl⟩)
  obtain ⟨S,hs,h⟩ := iso_near (pure_box Q) (glass_pure h) (chart_inner hw) hs
    (chart_H hw) (inter_mem hu (keep he hw))
  have hi : WildRadii K (Berk.map g y ∘ Q.X) := by
    change WildRadii K (y ∘ g ∘ Q.X)
    simpa [WildRadii,Independent,←norm_pos_iff] using hw.1
  obtain ⟨R,j,T,hR,hj,ht,hts,hjd⟩ := shrink_wild hi hQ hs
  obtain ⟨l,hl,V,hv,hvu,hld⟩ := h R.alg T j hts ht hjd R.isDomain
  refine ⟨⟨R,l,V,hv,hld,_,hR,M,c,hM,?_,?_⟩,hvu.trans inter_subset_left⟩
  · intro i
    have hi := he i
    rw [← Berk.norm_val K y ((f ∘ P.X) i)] at hi
    have hh := nclose hi
    simpa [norm_prod,Berk.map_apply] using hh
  · intro u i
    have hm : Berk.pt (u.comp l) ∈ V := hld.mem (Berk.pt u)
    have eh := (hvu hm).2 i (u.comp l) rfl
    have eq j' : l (g (Q.X j')) = R.X j' :=
      (DFunLike.congr_fun hl _).trans (hj _)
    simpa [eq] using eh

lemma Glass.compare (h : Glass f n) (stab : ValueThm)
    (hl : ∀ i, P.lower i ≠ 0) (hr : WildRadii K (y ∘ f ∘ P.X))
    (a b : A) :
    ∀ᶠ z in nhds y, z a < z b ↔ y a < y b := by
  rcases lt_trichotomy (y a) (y b) with hlt | he | hgt
  · exact ((Berk.continuous_eval _).continuousAt.eventually_lt (Berk.continuous_eval _).continuousAt
      hlt).mono (fun _ hz => iff_of_true hz hlt)
  case inr.inr =>
    exact ((Berk.continuous_eval _).continuousAt.eventually_lt (Berk.continuous_eval _).continuousAt
      hgt).mono (fun _ hz => iff_of_false hz.not_gt hgt.not_gt)
  have := (y.val K).domain_nontrivial
  obtain ⟨w,_,_,_,hw,_⟩ := choose_chart p stab (y := y) rfl h.degree.finite hl hr
  suffices H : ∀ᶠ z in nhds y, z a = z b by
    filter_upwards [H] with z hz
    simp [hz,he]
  by_cases hb : y b = 0
  · filter_upwards [h.frost.vanishes (chart_ice hw p) (he.trans hb),
      h.frost.vanishes (chart_ice hw p) hb] with z h1 h2
    rw [h1,h2]
  have hn : y.val K b ≠ 0 := (Berk.val_eq_zero ..).not.mpr hb
  have eq : ‖y.val K a / y.val K b‖ = 1 := by simp [he,hb]
  obtain ⟨c,hc⟩ := hw.sameRes _ eq.le
  have h1 : ‖c‖ = 1 := by
    simpa [eq] using nclose (hc.trans_eq eq.symm)
  have hh : y (a - algebraMap K A c * b) < y a := by
    rw [he, ← Berk.norm_val K, ← Berk.norm_val K y b, map_sub,map_mul,AlgHom.commutes]
    simpa only [← norm_mul,sub_mul,div_mul_cancel₀ _ hn,one_mul] using
      mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hn)
  filter_upwards [(Berk.continuous_eval _).continuousAt.eventually_lt
    (Berk.continuous_eval _).continuousAt hh] with z hz
  change z _ < z _ at hz
  rw [← Berk.norm_val K, ← Berk.norm_val K z a, map_sub] at hz
  simpa [h1] using (nclose hz).symm

end OAI.AlgebraicGeometry.Langlands.Affinoid
