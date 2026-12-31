module

public import OAI.AlgebraicGeometry.Langlands.WeierstrassDomain
public import OAI.AlgebraicGeometry.Langlands.DimDefs

import OAI.AlgebraicGeometry.Langlands.PerturbationOfAffinoidGenerators
import OAI.AlgebraicGeometry.Langlands.Affinoid.Pure
import OAI.AlgebraicGeometry.Langlands.Affinoid.Height
import OAI.AlgebraicGeometry.Langlands.Affinoid.IsDom.DomainTopology
import OAI.AlgebraicGeometry.Langlands.FiniteSurj
import OAI.AlgebraicGeometry.Langlands.Affinoid.DomainFlat
import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Overconvergent finite projection

For Paper 4 `pressure`, "A finite projection". Slight variant of the
reduction argument. Approximate a finite projection by one with
coordinates extending across the cut boundary, still finite by the
small-generators criterion. Over unit outputs the desired source is a
finite domain, necessarily clopen by flatness. Thus a small enlargement of
the inputs doesn't add points over unit outputs. Then a still smaller
output enlargement gives finiteness again by the criterion.
-/

public section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Set TateAlg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]
  {C : Type} [NormedCommRing C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [Affinoid K C]

lemma IsDom.isOpen_of_finite {f : A →ₐ[K] B} {U} (h : IsDom U f)
    (hf : f.Finite) : IsOpen U := by
  let := f.toAlgebra
  have := isNoetherianRing K A
  have : Module.Finite A B := hf
  have : Module.Flat A B := h.flat
  have := Module.finitePresentation_of_finite A B
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A B
  obtain ⟨s,hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  rw [← h.range]
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨i,hi⟩ : ∃ i, z (f (s 1 i)) ≠ 0 := by
    by_contra! hn
    have he : (1:B) = ∑ i, f (s 1 i) * p (Pi.single i 1) := calc
      _ = p (s 1) := (DFunLike.congr_fun hs 1).symm
      _ = _ := by
        conv_lhs => rw [← Finset.univ_sum_single (s 1), map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← show s 1 i • p (Pi.single i 1) = f (s 1 i) * _ from Algebra.smul_def _ _,
          ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hh := congrArg (z.val K) he
    have hz i : z.val K (f (s 1 i)) = 0 := by
      simpa [← norm_eq_zero] using hn i
    simp [hz] at hh
  refine ⟨{y | y (s 1 i) ≠ 0}, ?_, isOpen_ne_fun (Berk.continuous_eval _) continuous_const, hi⟩
  intro y hy
  refine (Berk.mem_range_finite f hf y).mpr fun a ha => ?_
  have he : a • (1 : B) = 0 := by rw [Algebra.smul_def, mul_one]; exact ha
  have hv : a * s 1 i = 0 :=
    congrFun (show a • s 1 = 0 by rw [← map_smul, he, map_zero]) i
  exact (mul_eq_zero.mp (by rw [← map_mul, hv, map_zero])).resolve_right hy

variable [IsAlgClosed K]
variable {σ τ : Type} [Finite σ] [Finite τ] {d : ℕ} {x : σ → A}

include K in
omit [IsAlgClosed K] in
private lemma chooseProj (hd : PureDim A d) (hx : (cut x).Nonempty) :
    ∃ y : Fin d → A, cut x ⊆ cut y ∧ IsClosed (cut y \ cut x) := by
  obtain ⟨B,f,hf⟩ := isRegion_cut K x

  have : Nontrivial B := by
    obtain ⟨z,-⟩ := hf.surj hx.choose_spec
    exact ⟨0,1,fun h => by simpa using congrArg z h⟩
  obtain ⟨p,hp,-⟩ := (hd.dom hf).normalization K
  obtain ⟨q,y,hq,he⟩ := exists_finite_lifting f hf.dense_cut p hp
  have h : cut x ⊆ cut y := by
    rw [← hf.range]
    rintro _ ⟨z,rfl⟩ i
    rw [Berk.map_apply, ← he]
    exact (power_map (powerBounded_X i) q).le z
  refine ⟨y,h,?_⟩
  obtain ⟨C,g,hg⟩ := isRegion_cut K y
  obtain ⟨l,hl,hd⟩ := hg.subdomain hf h
  let q' := eval K _ hg.cut_generates.power
  have eq : l.comp q' = q := by
    apply tate_ext
    · intro a; simp
    · intro i
      rw [AlgHom.comp_apply, eval_X, he, ← hl]; rfl
  rw [← eq] at hq
  have ho := hd.isOpen_of_finite
    (RingHom.Finite.of_comp_finite (f := q'.toRingHom) hq)
  have hc := (ho.isClosed_compl.isCompact.image (Berk.continuous_map g)).isClosed
  rwa [← preimage_compl, image_preimage_eq_inter_range, hg.range, inter_comm] at hc

variable (K) in
omit [IsAlgClosed K] in
/-- The test set U is the inverse image of a strictly smaller disk
under a finite projection on a larger domain. -/
@[expose] def HasProjection (U : Set (Berk A)) (d : ℕ) : Prop :=
  ∀ S : Set (Berk A), IsOpen S → U ⊆ S →
    ∃ (V : Set (Berk A)) (B : AffinoidAlg K) (f : A →ₐ[K] B)
      (p : TateAlg (Fin d) K →ₐ[K] B) (r : K),
      U ⊆ interior V ∧ V ⊆ S ∧ IsDom V f ∧ p.Finite ∧ 0 < ‖r‖ ∧ ‖r‖ < 1 ∧
      ∀ z, Berk.map f z ∈ U ↔ ∀ i, z (p (X i)) ≤ ‖r‖

variable {w : τ → A}

set_option backward.isDefEq.respectTransparency.types false in
lemma projection_cut (hd : PureDim A d) (hx : (cut x).Nonempty)
    (hw : Generates (Algebra.ofId K A) w)
    (hw' : ∀ z ∈ cut x, ∀ i, z (w i) < 1) :
    HasProjection K (cut x) d := by
  obtain ⟨y,h,hc⟩ := chooseProj (K := K) hd hx
  intro S ho hs
  obtain ⟨c,hc0,hc1,hcc⟩ := exists_expand_cut K hc.isOpen_compl
    (show cut x ⊆ _ from fun _ hx hy => hy.2 hx)
  let x' i := c • x i
  have he : cut x' ∩ cut y = cut x := by
    refine Subset.antisymm ?_ (subset_inter (cut_subset_smul hc1) h)
    rintro z ⟨hz,hy⟩
    by_contra hn
    exact hcc hz ⟨hy,hn⟩
  let W := S ∩ ({z : Berk A | ∀ i, z (w i) < 1} ∩ {z | ∀ i, z (x' i) < 1})
  have hwO : IsOpen W := ho.inter ((isOpen_all_lt ..).inter (isOpen_all_lt ..))
  have hsub : cut y ⊆ W ∪ (cut x')ᶜ := by
    intro z hy
    by_cases hz : z ∈ cut x'
    · have hz' : z ∈ cut x := he ▸ (show z ∈ cut x' ∩ cut y from ⟨hz,hy⟩)
      exact .inl ⟨hs hz',hw' _ hz',cut_smul_lt hc1 hz'⟩
    · exact .inr hz
  obtain ⟨r,hr0,hr1,hrr⟩ := exists_expand_cut K
    (hwO.union (isClosed_cut _).isOpen_compl) hsub
  let y' i := r • y i
  let V := cut (Sum.elim x' y')
  have hV : V = cut x' ∩ cut y' := by ext; simp [V, cut]
  have hv : V ⊆ W := by
    rw [hV]
    exact fun _ h => (hrr h.2).resolve_right (not_not.mpr h.1)
  obtain ⟨B,f,hf⟩ := isRegion_cut K (Sum.elim x' y')
  have hg := hf.cut_generates
  let p := eval K (fun i => f (y' i)) (fun i => hg.power (.inr i))
  refine ⟨V,B,f,p,r,?_,fun _ hz => (hv hz).1,hf,?_,hr0,hr1,?_⟩
  · intro z hz
    refine interior_cut ?_
    rintro (i|i)
    · exact cut_smul_lt hc1 hz i
    · exact cut_smul_lt hr1 (h hz) i
  · have H := hg.comp hw
    rw [show f.comp (Algebra.ofId K A) = Algebra.ofId K B by ext] at H
    apply (H.over p).finite_of_approx
    rintro (i | (i|i))
    · refine ⟨0, .of_norm_le_one (by simp), fun z => ?_⟩
      simpa using (hv (hf.mem z)).2.1 i
    · refine ⟨0, .of_norm_le_one (by simp), fun z => ?_⟩
      simpa using (hv (hf.mem z)).2.2 i
    · exact ⟨X i, powerBounded_X i, by simp [p]⟩
  · intro z
    have hz : Berk.map f z ∈ cut x' := fun i => hf.mem z (.inl i)
    rw [← he, mem_inter_iff, and_iff_right hz]
    refine forall_congr' fun i => ?_
    rw [eval_X, ← Berk.map_apply, show y' i = _ from rfl, Berk.apply_smul]
    exact (mul_le_iff_le_one_right hr0).symm

omit [IsAlgClosed K] in
lemma HasProjection.descend {U V : Set (Berk A)} {f : A →ₐ[K] B} (hf : IsDom V f)
    (h : U ⊆ interior V)
    (hp : HasProjection K (Berk.map f ⁻¹' U) d) :
    HasProjection K U d := by
  intro S ho hs
  obtain ⟨W,C,g,p,r,hW,hS,hg,hp,hr,hr',he⟩ := hp _
    (ho.preimage (Berk.continuous_map f)) (preimage_mono hs)
  refine ⟨_, C, g.comp f, p, r, ?_, image_subset_iff.mpr hS, hg.comp hf, hp, hr, hr', he⟩
  intro z hz
  obtain ⟨z,rfl⟩ := hf.surj (interior_subset (h hz))
  rw [mem_interior_iff_mem_nhds]
  exact hf.image_mem_nhds (mem_interior_iff_mem_nhds.mp (h hz))
    (mem_interior_iff_mem_nhds.mp (hW (show z ∈ _ from hz)))

lemma projection_rat {a b : σ → A} (hd : PureDim A d) (hne : (rat a b).Nonempty)
    (hb : ∀ z ∈ rat a b, ∀ i, z (b i) ≠ 0)
    (hw : Generates (Algebra.ofId K A) w)
    (hw' : ∀ z ∈ rat a b, ∀ i, z (w i) < 1) :
    HasProjection K (rat a b) d := by

  have hc := (isRegion_rat K a b hb).isClosed.isCompact
  have hex (i) : ∃ c : K, 0 < ‖c‖ ∧ ∀ z ∈ rat a b, ‖c‖ < z (b i) := by
    obtain ⟨r,hr,h⟩ := hc.exists_forall_le' (Berk.continuous_eval (b i)).continuousOn
      (fun z hz => lt_of_le_of_ne' (apply_nonneg z _) (hb z hz i))
    obtain ⟨c,hc,hc'⟩ := exists_between_norm K le_rfl hr
    exact ⟨c,hc,fun z hz => hc'.trans_le (h z hz)⟩
  choose c hc husing using hex
  let t i := algebraMap K A (c i)
  have ht z (hz : z ∈ rat t b) i : z (b i) ≠ 0 :=
    (lt_of_lt_of_le (by simpa [t,Berk.apply_algebraMap] using hc i) (hz i)).ne'
  have h : rat a b ⊆ interior (rat t b) := by
    have ho : IsOpen {z : Berk A | ∀ i, z (t i) < z (b i)} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun _ => isOpen_lt (Berk.continuous_eval _) (Berk.continuous_eval _)
    refine Subset.trans ?_ (interior_maximal ?_ ho)
    · exact fun z hz i => by simpa [t,Berk.apply_algebraMap] using husing i z hz
    · exact fun _ hz i => (hz i).le
  obtain ⟨B,f,hf⟩ := isRegion_rat K t b ht
  apply HasProjection.descend hf h
  obtain ⟨u,hu,he⟩ := hf.rat_generates ht
  have hp (z : Berk B) i : 0 < z (f (b i)) :=
    lt_of_le_of_ne' (apply_nonneg z _) (ht _ (hf.mem z) i)
  choose x hx using fun i =>
    (Berk.isUnit K (fun z => (hp z i).ne')).dvd (a := f (a i))
  have eq : Berk.map f ⁻¹' rat a b = cut x := by
    ext z
    refine forall_congr' fun i => ?_
    rw [Berk.map_apply, hx, map_mul, Berk.map_apply]
    exact mul_le_iff_le_one_right (hp z i)
  rw [eq]
  have hg := hu.comp hw
  rw [show f.comp (Algebra.ofId K A) = Algebra.ofId K B by ext] at hg
  refine projection_cut (hd.dom hf) ?_ hg ?_
  · rw [← eq]
    obtain ⟨z,hz⟩ := hne
    obtain ⟨z,rfl⟩ := hf.surj (interior_subset (h hz))
    exact ⟨z,hz⟩
  · rw [← eq]
    rintro z hz (i|i)
    · exact hw' _ hz i
    · change z (u i) < 1
      rw [← mul_lt_mul_iff_left₀ (hp z i), one_mul, ← map_mul, he]
      simpa [t,← Berk.map_apply,Berk.apply_algebraMap] using husing i _ hz

lemma projection_laurent (s t : Finset A) (hd : PureDim A d) (hne : (laurent s t).Nonempty)
    (hw : Generates (Algebra.ofId K A) w)
    (hw' : ∀ z ∈ laurent s t, ∀ i, z (w i) < 1) :
    HasProjection K (laurent s t) d := by
  let a : s ⊕ t → A := Sum.elim Subtype.val (fun _ => 1)
  let b : s ⊕ t → A := Sum.elim (fun _ => 1) Subtype.val
  have eq : laurent s t = rat a b := by ext; simp [laurent,rat,a,b]
  rw [eq] at hne hw' ⊢
  refine projection_rat hd hne ?_ hw hw'
  rw [← eq]
  rintro z hz (i|i)
  · simp [b]
  · exact (zero_lt_one.trans_le (hz.2 i i.prop)).ne'

end OAI.AlgebraicGeometry.Langlands.Affinoid
