module

public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.Conv.ColScalar
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.VectorRepresentatives


open OAI.Analysis.AsymptoticField SmoothRepresentative
open SpatialIntegral OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.PotentialTheory

noncomputable section

namespace BiotSavart.NearlyInternal.Conv

open Function Set Filter Metric
open scoped ContDiff Topology FastCol FastVector

variable [Scale] {𝕜 : Type} [RCLike 𝕜]

local notation "Vec" => Fin 3 → Col 𝕜

variable {f : AsymptoticVector3 → Col 𝕜} {u : AsymptoticVector3 → Fin 3 → Col 𝕜}

/-! ## Resolvent and Leray projection -/

section
variable [KernelTheory]

omit [Scale] in
lemma newtonianPotential_positive : Positive 2 (newtonKernel 0) :=
  ⟨⟨_, _, newtonKernel_bound, rfl⟩, by norm_num⟩

omit [Scale] in
lemma partialDeriv_positive (j) : Positive 1 (partialDeriv j (newtonKernel 0)) :=
  ⟨by convert kernel_partialDeriv newtonianPotential_positive.kernel j using 1; norm_num, zero_lt_one⟩

lemma newtonianPotential_op : COp 2 (cNewton (𝕜 := 𝕜)) :=
  newtonianPotential_positive.operator

lemma pdN_op (j) : COp 1 (cPDNewton (𝕜 := 𝕜) j) :=
  (partialDeriv_positive j).operator

lemma div_op : COp 1 (cNewtonDiv (𝕜 := 𝕜)) := by
  unfold cNewtonDiv
  simp only [Fin.sum_univ_three]
  exact (((pdN_op 0).proj 0).plus ((pdN_op 1).proj 1)).plus ((pdN_op 2).proj 2)

lemma biotSavart_op : COp 1 (cBs (𝕜 := 𝕜)) := by
  refine COp.pi (fun j => ?_)
  simp only [cBs_apply]
  exact ((pdN_op _).proj _).minus ((pdN_op _).proj _)

lemma niOn_biotSavart {P : Type} {P₀} [Model P P₀] {S : Set P} {f : P × AsymptoticVector3 → Vec}
    (hf : NearlyInternalOn f (S ×ˢ univ)) (hc : UniformSupportOn f S) :
    NearlyInternalOn (cSpatial cBs f) (S ×ˢ univ) := by
  have h i j : NearlyInternalOn (cSpatial (cPDNewton i) (fun p => f p j)) (S ×ˢ univ) :=
    (partialDeriv_positive i).niOn (hf.apply j) (hc.imp fun _ h p hp x hx => congrFun (h p hp x hx) j)
  refine NearlyInternalOn.pi fun i => ?_
  simp only [cSpatial, cBs_apply]
  exact (h ..).sub (h ..)

/-! ### Identities

Lift scalar tests smoothly for the gain formula and Poisson equation.
Do the rest within the sharp-scale calculus. -/

omit [KernelTheory] in
lemma Test.diff (hf : Test f) (j) : Test (dirDerivWithin univ (asymptoticUnitVec j) f) :=
  ⟨hf.reg.cd uniqueDiffOn_univ _, hf.supp.cd _⟩

lemma Smooth.partialDeriv_newtonianPotential_rep
    {g : RepresentativeSequence (R3 → 𝕜)} (hg : Smooth g f) (j) :
    SpatialRep (fun i => partialDeriv j (newtonianPotential 0 (g i))) (cPDNewton j f) := by
  refine spatial fun hx => (((partialDeriv_positive j).rep hg.compact).apply hx).congr ?_
  exact (hg.compact.cont.and hg.support.compact).mono fun _ hi =>
    (partialDeriv_newtonianPotential hi.1 (.inr hi.2) j _).2.symm

lemma Smooth.ev_partialDeriv {g : RepresentativeSequence (R3 → 𝕜)} (hg : Smooth g f) (j) :
    Ev i, newtonianPotential 0 (partialDeriv j (g i)) = partialDeriv j (newtonianPotential 0 (g i)) :=
  (hg.smooth.and hg.support.compact).mono fun _ hi => newtonianPotential_partialDeriv
    (hi.1.of_le (by simp)) (.inr hi.2) j

lemma Test.newtonianPotential_push (hf : Test f) (j) :
    cNewton (dirDerivWithin univ (asymptoticUnitVec j) f) = cPDNewton j f := by
  obtain ⟨_, hg⟩ := smooth_exists hf.reg hf.supp
  funext x
  have h := newtonianPotential_positive.rep (hg.diff j).compact
  have hy := represents_reprSeq (CEu.ofVc x)
  refine ((h.apply hy).congr ?_).eq ((hg.partialDeriv_newtonianPotential_rep j).apply hy)
  exact (hg.ev_partialDeriv j).mono fun _ hi => congrFun hi _

lemma Test.newtonianPotential_dirDerivWithin (hf : Test f) (j) :
    dirDerivWithin univ (asymptoticUnitVec j) (cNewton f) = cPDNewton j f :=
  (newtonianPotential_op.cd hf.reg hf.supp _).trans (hf.newtonianPotential_push j)

lemma newtonianPotential_sum {g : Fin 3 → AsymptoticVector3 → Col 𝕜} (hg : ∀ i, Test (g i)) (x) :
    cNewton (fun y => ∑ i, g i y) x = ∑ i, cNewton (g i) x := by
  simp only [Fin.sum_univ_three]
  change cNewton (g 0 + g 1 + g 2) x = _
  rw [newtonianPotential_op.add' ((hg 0).add (hg 1)) (hg 2), newtonianPotential_op.add' (hg 0) (hg 1)]
  rfl

lemma Test.clap_newtonianPotential (hf : Test f) : clap univ (cNewton f) = -f := by
  funext x
  obtain ⟨g, hg⟩ := smooth_exists hf.reg hf.supp
  obtain ⟨y, hy⟩ := exists_represents (CEu.ofVc x)
  have he j : Represents (fun i => partialDeriv j (partialDeriv j (newtonianPotential 0 (g i))) (y i))
      (dirDerivWithin univ (asymptoticUnitVec j)
        (dirDerivWithin univ (asymptoticUnitVec j) (cNewton f)) x) := by
    rw [newtonianPotential_op.cd hf.reg hf.supp, (hf.diff j).newtonianPotential_dirDerivWithin j]
    refine (((hg.diff j).partialDeriv_newtonianPotential_rep j).apply hy).congr ?_
    exact (hg.ev_partialDeriv j).mono fun _ hi => by rw [hi]
  have hr : Represents (fun i => coordLaplacian (newtonianPotential 0 (g i)) (y i))
    (clap univ (cNewton f) x) := by
    simp only [coordLaplacian, clap, Fin.sum_univ_three]
    exact ((he 0).add (he 1)).add (he 2)
  refine (hr.congr ?_).eq ((hg.compact.rep.apply hy).neg)
  filter_upwards [hg.smooth, hg.support.compact] with i hi hc
  exact congrFun (coordLaplacian_newtonianPotential_zero_radius (hi.of_le (by simp)) hc) _

lemma Test.newtonianPotential_clap (hf : Test f) : cNewton (clap univ f) = -f := by
  rw [← hf.clap_newtonianPotential]
  funext x
  refine (newtonianPotential_sum (fun j => (hf.diff j).diff j) x).trans (Finset.sum_congr rfl ?_)
  intro j _
  exact congrFun (newtonianPotential_op.cds hf.reg hf.supp
    [asymptoticUnitVec j, asymptoticUnitVec j]).symm _

omit [KernelTheory] in
lemma dirDerivWithin_coord (hu : Regular u) (x i j) :
    dirDerivWithin univ (asymptoticUnitVec j) u x i =
      dirDerivWithin univ (asymptoticUnitVec j) (fun y => u y i) x :=
  ((hu.cdr uniqueDiffOn_univ trivial).dirDerivWithin_apply _ _).symm

lemma Test.newtonianPotential_div (hu : Test u) : cNewton (cdiv univ u) = cNewtonDiv u := by
  unfold cdiv cNewtonDiv
  simp only [dirDerivWithin_coord hu.reg]
  funext x
  rw [newtonianPotential_sum (fun j => (hu.proj j).diff j)]
  exact Finset.sum_congr rfl fun j _ => congrFun ((hu.proj j).newtonianPotential_push j) _

def nvec (u : AsymptoticVector3 → Vec) (x : AsymptoticVector3) (i : Fin 3) :=
  cNewton (fun y => u y i) x

lemma Test.newtonianPotential_curl (hu : Test u) : nvec (ccurl univ u) = cBs u := by
  funext x i
  simp only [cBs_apply, nvec, ccurl_apply, dirDerivWithin_coord hu.reg]
  have hh j k := (hu.proj j).diff k
  refine (congrFun (newtonianPotential_op.sub' (hh _ _) (hh _ _)) x).trans ?_
  rw [(hu.proj _).newtonianPotential_push, (hu.proj _).newtonianPotential_push]
  rfl

namespace Test
variable (hu : Test u)
include hu

lemma nv_regular : Regular (nvec u) :=
  RegularOn.pi fun j => newtonianPotential_op.reg (hu.proj j).reg (hu.proj j).supp

lemma nv_dirDerivWithin (x i j) :
    dirDerivWithin univ (asymptoticUnitVec j) (nvec u) x i = cPDNewton j (fun y => u y i) x :=
  (dirDerivWithin_coord hu.nv_regular x i j).trans
    (congrFun ((hu.proj i).newtonianPotential_dirDerivWithin j) x)

lemma nv_curl : ccurl univ (nvec u) = cBs u :=
  funext fun x => funext fun i => by rw [ccurl_apply,
    hu.nv_dirDerivWithin, hu.nv_dirDerivWithin, cBs_apply]

lemma nv_div : cdiv univ (nvec u) = cNewtonDiv u :=
  funext fun x => Finset.sum_congr rfl fun j _ => hu.nv_dirDerivWithin x j j

lemma biotSavart_div : cdiv univ (cBs u) = 0 := by
  rw [← hu.nv_curl]
  exact funext fun _ => RegularAt.cdiv_ccurl (hu.nv_regular.regAt univ_mem)

lemma biotSavart_curl : ccurl univ (cBs u) = cLeray u := by
  funext x
  have hn := hu.nv_regular.regAt (x := x) univ_mem
  have hl : clap univ (nvec u) x = -u x := funext fun i =>
    (hn.clap_apply i).symm.trans (congrFun (hu.proj i).clap_newtonianPotential x)
  rw [← hu.nv_curl, hn.ccurl_ccurl, hu.nv_div, hl, sub_neg_eq_add, add_comm]
  rfl

lemma curl_biotSavart : cBs (ccurl univ u) = cLeray u := by
  have ht : Test (ccurl univ u) :=
    Test.mk (hu.reg.ccurl uniqueDiffOn_univ) (hu.supp.ccurl univ)
  rw [← ht.nv_curl, hu.newtonianPotential_curl, hu.biotSavart_curl]

lemma leray_div : cdiv univ (cLeray u) = 0 := by
  rw [← hu.biotSavart_curl]
  have ht := biotSavart_op.reg hu.reg hu.supp
  exact funext fun _ => (ht.regAt univ_mem).cdiv_ccurl

lemma leray_curl : ccurl univ (cLeray u) = ccurl univ u := by
  funext x
  have ht := (div_op.reg hu.reg hu.supp).regAt (x := x) univ_mem
  refine ((hu.reg.regAt univ_mem).ccurl_add ht.cgrad).trans ?_
  rw [ht.ccurl_cgrad, add_zero]

lemma leray_solenoidal (hd : cdiv univ u = 0) : cLeray u = u := by
  funext x i
  rw [cLeray, ← hu.newtonianPotential_div, hd, newtonianPotential_op.zero]
  simp [dirDerivWithin]

end Test

lemma Test.leray_grad (hf : Test f) : cLeray (cgrad univ f) = 0 := by
  have ht : Test (cgrad univ f) :=
    Test.mk (hf.reg.cgrad uniqueDiffOn_univ) (hf.supp.cgrad univ)
  have hz : ccurl univ (cgrad univ f) = 0 :=
    funext fun _ => (hf.reg.regAt univ_mem).ccurl_cgrad
  rw [← ht.curl_biotSavart, hz, biotSavart_op.zero]

/-! ### Far field -/

omit [KernelTheory] in
lemma coord_support (u : AsymptoticVector3 → Vec) (j) :
    support (fun y => u y j) ⊆ support u :=
  fun _ hy h => hy (congrFun h _)

lemma leray_off (hu : Test u) {x} (hx : x ∉ tsupport u) (i) :
    cLeray u x i = ∑ j, spaceIntegral
      (tail (partialDeriv i (partialDeriv j (newtonKernel 0))) (fun y => u y j) x) := by
  rw [cLeray, image_eq_zero_of_notMem_tsupport hx, Pi.zero_apply, zero_add,
    div_op.cd hu.reg hu.supp, cNewtonDiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr := hu.reg.apply j
  have hc := hu.supp.apply j
  simp only [dirDerivWithin_coord hu.reg]
  rw [← (pdN_op _).cd hr hc]
  exact (partialDeriv_positive j).off_cds hr hc [i]
    (fun he => hx (closure_mono (coord_support _ _) he))

section
variable (hf : Regular f) {D} (hD : 0 < D) {c} (hc : support f ⊆ closedBall c D)
  {A} (hA : ∀ y, ‖f y‖ ≤ A) {x} (hx : D < dist x c)

include hf hD hc hA hx

omit [KernelTheory] in
lemma decay [RieszTheory] {s K} (h : IsCKernel s K) (n : ℕ)
    (he : s - 3 = -(n : ℝ)) :
    ‖spaceIntegral (tail K f x)‖ ≤ D ^ 3 * A / dist x c ^ n := by
  refine (far_bound h hf hD hc hx hA).trans (le_of_eq ?_)
  rw [he, Real.rpow_neg dist_nonneg, Real.rpow_natCast, div_eq_mul_inv]
  ring

lemma partialDeriv_decay (i) : ‖cPDNewton i f x‖ ≤ D ^ 3 * A / dist x c ^ 2 := by
  rw [cPDNewton, (partialDeriv_positive i).off hf.ni
    (test_of_support hf hc).supp (notMem_of_far hc hx)]
  exact decay hf hD hc hA hx (partialDeriv_positive i).kernel 2 (by norm_num)

end

section
variable (hf : Regular u) {D} (hD : 0 < D) {c} (hc : support u ⊆ closedBall c D)
  {A} (hA : ∀ y, ‖u y‖ ≤ A) {x} (hx : D < dist x c)

include hf hD hc hA hx

lemma leray_decay : ‖cLeray u x‖ ≤ D ^ 3 * A / dist x c ^ 3 := by
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [leray_off (test_of_support hf hc) (notMem_of_far hc hx)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun j _ =>
    decay (hf.apply j) hD ((coord_support u j).trans hc)
      (fun y => (norm_le_pi_norm _ j).trans (hA y)) hx
      (kernel_partialDeriv (partialDeriv_positive j).kernel _) 3 (by norm_num)

lemma partialDeriv_decay_vec (i j) : ‖cPDNewton i (fun y => u y j) x‖ ≤ D ^ 3 * A / dist x c ^ 2 :=
  partialDeriv_decay (hf.apply j) hD ((coord_support u j).trans hc)
    (fun y => (norm_le_pi_norm _ j).trans (hA y)) hx i

lemma div_decay : ‖cNewtonDiv u x‖ ≤ D ^ 3 * A / dist x c ^ 2 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty Finset.univ_nonempty fun i _ =>
    partialDeriv_decay_vec hf hD hc hA hx i i

lemma biotSavart_decay : ‖cBs u x‖ ≤ D ^ 3 * A / dist x c ^ 2 := by
  have h := partialDeriv_decay_vec hf hD hc hA hx
  refine (pi_norm_le_iff_of_nonempty _).mpr fun i => ?_
  rw [cBs_apply]
  exact um_sub (h ..) (h ..)

end

end

section

/-!
## Representative-level comparison of Leray operators

Use polynomial, not representative, control of curl.
-/

variable {g : RepresentativeSequence (R3 → V 3 𝕜)}

lemma spatialVec_iff : SpatialRepVec g u ↔
    ∀ {x} {z : CEu 3}, Represents x z → Represents (fun i => (g i (x i)).ofLp) (u z.toVc) :=
  ⟨fun h _ _ hx => h trivial (Rep.ofEuclid hx), fun h _ _ _ hx => h (Rep.toEuclid hx)⟩

lemma SpatialRepVec.bounded (h : SpatialRepVec g u) (hc : PolySupport g) : BoundedSupport u := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨Real.exp a, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := exists_represents (CEu.ofVc x)
  have hl : cpowN a < cmag (CEu.ofVc x) := by
    by_contra! hh
    exact hx.not_ge ((norm_mono_cmag hh).trans (norm_cpowN _).le)
  refine (spatialVec_iff.mp h hy).eq (Represents.zero.congr ?_)
  filter_upwards [ha, (represents_cpowN a).lt hy.cmag hl] with i hi hi'
  have hz : g i (y i) = 0 := by_contra fun he =>
    hi'.not_ge (mem_closedBall_zero_iff.mp (hi he))
  rw [hz]
  rfl

section Biot
variable [KernelTheory]

omit [Scale] in
lemma biotSavart_raw {m : R3 → V 3 𝕜} (hg : Continuous m) (hc : HasCompactSupport m) (x j) :
    biotSavart 0 m x j = raw (partialDeriv (j + 1) (newtonKernel 0)) (fun y => m y (j + 2)) x -
      raw (partialDeriv (j + 2) (newtonKernel 0)) (fun y => m y (j + 1)) x := by
  have h i k : partialDeriv i (newtonianPotential 0 m) x k = raw
    (partialDeriv i (newtonKernel 0)) (fun y => m y k) x := by
    have hi := partialDeriv_newtonianPotential hg (L := 0) (.inr hc) i x
    rw [hi.2]
    exact ((EuclideanSpace.proj k).integral_comp_comm hi.1).symm
  rw [← curl_newtonianPotential hg (.inr hc), curl_apply_fin, h, h]

lemma biotSavart_vec (h : SpatialRepVec g u) (hc : PolySupport g)
    (hg : Ev i, Continuous (g i)) :
    SpatialRepVec (fun i => biotSavart 0 (g i)) (cBs u) := by
  have hj j : CompactRep (fun i y => g i y j) (fun y => u y j) :=
    ⟨(fun _ _ _ hx => h trivial hx j),
      hg.mono (fun _ hi => (EuclideanSpace.proj j).continuous.comp hi),
      hc.of_support (fun _ _ he => by simp [he])⟩
  apply spatialVec_iff.mpr
  intro x z hx j
  rw [cBs_apply]
  refine ((((partialDeriv_positive _).rep (hj _)).apply hx).sub
    (((partialDeriv_positive _).rep (hj _)).apply hx)).congr ?_
  filter_upwards [hg, hc.compact] with i hi hi'
  exact (biotSavart_raw hi hi' _ _).symm

end Biot

/-- Polynomial support, and polynomial curl bound. -/
structure Source (g : RepresentativeSequence (R3 → V 3 𝕜)) : Prop where
  support : PolySupport g
  smooth : Ev i, ContDiff ℝ 1 (g i)
  bound : ∀ x, PolyGrowth x → PolyGrowth (fun i => curl (g i) (x i))

def induced (g : RepresentativeSequence (R3 → V 3 𝕜)) : RepresentativeSequence (R3 → V 3 𝕜) :=
  fun i => biotSavart 0 (curl (g i))

lemma curl_vec {u : AsymptoticVector3 → Vec} (hf : Regular u)
    (hg : Smooth g (fun x => toVc.symm (u x))) :
    SpatialRepVec (fun i => curl (g i)) (ccurl univ u) := by
  apply spatialVec_iff.mpr
  intro x z hx
  have hj j : Represents (fun i => (partialDeriv j (g i) (x i)).ofLp)
    (dirDerivWithin univ (asymptoticUnitVec j) u z.toVc) := by
    have hv : dirDerivWithin univ (asymptoticUnitVec j) (fun w => toVc.symm (u w)) z.toVc =
        toVc.symm (dirDerivWithin univ (asymptoticUnitVec j) u z.toVc) :=
      (hf.cdr uniqueDiffOn_univ trivial).dirDerivWithin_clm
        toVc.symm.toLinearIsometry.toContinuousLinearMap _
    simpa [hv] using ((hg.diff j).rep.repOn trivial hx).vc
  intro j
  simp only [curl_apply_fin, ccurl_apply]
  exact (hj _ _).sub (hj _ _)

omit [Scale] in
lemma curl_cont {m : R3 → V 3 𝕜} (h : ContDiff ℝ 1 m) : Continuous (curl m) :=
  (contDiff_curl h (k := 0) (by simp)).continuous

lemma PolySupport.curl (h : PolySupport g) : PolySupport (fun i => curl (g i)) :=
  h.of_tsupport (fun _ => curl_op.tsupport_subset)

-- A model source with both impulse and induced velocity representing:
-- since `cLeray = cBs ∘ ccurl`, just lift smoothly and take the curl.
lemma Test.source [KernelTheory] (hu : Test u) :
    ∃ g, Source g ∧ SpatialRepVec g u ∧ SpatialRepVec (induced g) (cLeray u) := by
  have hf := hu.reg
  have hc := hu.supp.comp (map_zero toVc.symm)
  obtain ⟨g, hg⟩ := smooth_exists (regular_ofVc.after hf) hc
  have hr := curl_vec hf hg
  have hs := hg.support.curl
  have h1 : Ev i, ContDiff ℝ 1 (g i) := hg.smooth.mono fun _ h => h.of_le (by simp)
  have h2 := h1.mono fun _ h => curl_cont h
  rw [← hu.curl_biotSavart]
  refine ⟨g, ⟨hg.support, h1, ?_⟩, spatialVec_iff.mpr ?_, biotSavart_vec hr hs h2⟩
  · intro x hx
    exact (spatialVec_iff.mp hr (represents_realiz (X := CEu 3) hx)).ofVc.poly
  · intro x z hx
    simpa using (hg.rep.repOn trivial hx).vc

namespace Source

omit [Scale] in
lemma curl_sub {m n : R3 → V 3 𝕜} (hm : ContDiff ℝ 1 m) (hn : ContDiff ℝ 1 n) :
    curl (m - n) = curl m - curl n :=
  funext fun _ => curl_op.sub (hm.differentiable (by simp) _) (hn.differentiable (by simp) _)

lemma sub {g' : RepresentativeSequence (R3 → V 3 𝕜)}
    (h : Source g) (h' : Source g') : Source (g - g') where
  support := h.support.sub h'.support
  smooth := (h.smooth.and h'.smooth).mono fun _ hi => hi.1.sub hi.2
  bound x hx := by
    refine ((h.bound x hx).sub (h'.bound x hx)).congr ?_
    filter_upwards [h.smooth, h'.smooth] with i hi hj
    exact (congrFun (curl_sub hi hj) _).symm

lemma induced_sub [KernelTheory] {g' : RepresentativeSequence (R3 → V 3 𝕜)}
    (h : Source g) (h' : Source g') :
    Ev i, induced (g - g') i = induced g i - induced g' i := by
  filter_upwards [h.smooth, h'.smooth, h.support.curl.compact, h'.support.curl.compact] with
    i hi hj hm hn
  rw [induced, Pi.sub_apply, curl_sub hi hj]
  exact biotSavart_sub (curl_cont hi) (curl_cont hj) (.inr ⟨hm, hn⟩)

-- If the impulse has sharp sup-norm bounded by ζ then so
-- does the induced velocity. Use the log bound on the raw side.
lemma estimate [ImpulseTheory] (h : Source g) {ζ}
    (hb : ∀ {y} {p : CEu 3}, Represents y p → ∃ z : Vec,
      Represents (fun i => (g i (y i)).ofLp) z ∧ ‖z‖ ≤ ζ)
    {x} {q : CEu 3} (hx : Represents x q) :
    ∃ z : Vec, Represents (fun i => (induced g i (x i)).ofLp) z ∧ ‖z‖ ≤ ζ := by
  obtain ⟨d, hd⟩ := h.support.centered hx.poly
  obtain ⟨p, hp⟩ := h.support.curl.large (h.smooth.mono fun _ hi => curl_cont hi) h.bound
  obtain ⟨y, hy, hm⟩ := h.support.max (h.smooth.mono fun _ hi => hi.continuous)
  obtain ⟨z, hr, hn⟩ := hb (represents_realiz hy)
  have rate a (ha : (fun i => g i (y i)) ≼ scalePower a) :
      (fun i => induced g i (x i)) ≼ scalePower a := by
    refine biotSavart_curl_growth (holds_of_all (scalePower_pos _))
      (by rw [← scalePower_neg]; exact polyGrowth_scalePower _)
      ha.mag (polyGrowth_scalePower d) (polyGrowth_scalePower p) ?_
    filter_upwards [h.smooth, hd, hp, hm] with i hi hd hp hm
    exact ⟨scalePower_pos .., hi, .inr hd, hm, hp⟩
  obtain ⟨a, ha⟩ := hr.ofVc.poly
  obtain ⟨w, hw⟩ := (poly_iff_represents (X := Col (V 3 𝕜))).mp (rate a ha).polyGrowth
  refine ⟨_, hw.vc, le_trans ?_ hn⟩
  rw [LinearIsometryEquiv.norm_map, ← LinearIsometryEquiv.norm_map toVc.symm z]
  exact dc_le_by_exp (norm_nonneg _) fun b hb =>
    hw.norm_le_exp_iff.mpr (rate b (hr.ofVc.norm_le_exp_iff.mp hb))

end Source

variable [ImpulseTheory]

/-- On moderate input, evaluation matches the sharp function with error at most ζ. -/
@[expose]
public def Approx (g : RepresentativeSequence (R3 → V 3 𝕜)) (u : AsymptoticVector3 → Vec) (ζ : ℝ) :=
  ∀ {y : RepresentativeSequence R3} {x : AsymptoticVector3}, Represents (fun i => (y i).ofLp) x →
    ∃ z : Vec, Represents (fun i => (g i (y i)).ofLp) z ∧ ‖z - u x‖ ≤ ζ

/-- Compatibility of the Leray projector with impulse approximants under
a polynomial bound on curl (no sharp derivative approximation needed). -/
public theorem cLeray_match (hf : Regular u) (hc : BoundedSupport u)
    {ζ} (hr : Approx g u ζ) (hs : PolySupport g) (hg : Ev i, ContDiff ℝ 1 (g i))
    (hb : ∃ a, Ev i, ∀ y, ‖curl (g i) y‖ ≤ scalePower a i) :
    Approx (fun i => biotSavart 0 (curl (g i))) (cLeray u) ζ := by
  have h : Source g := ⟨hs, hg, fun _ _ =>
    polyGrowth_iff_le_scalePower.mpr (hb.imp fun _ h => h.mono fun _ hi => hi _)⟩
  -- Compare to the model source; the difference has sup-norm ≤ ζ.
  obtain ⟨n, hn, hn₁, hn₂⟩ := (Test.mk hf hc).source
  have hd {y} {p : CEu 3} (he : Represents y p) :
      ∃ z : Vec, Represents (fun i => ((g - n) i (y i)).ofLp) z ∧ ‖z‖ ≤ ζ := by
    obtain ⟨_, he', hz⟩ := hr (Rep.ofEuclid he)
    exact ⟨_, he'.sub (spatialVec_iff.mp hn₁ he), hz⟩
  intro y x hy
  have he : Represents y (CEu.ofVc x) := hy
  obtain ⟨z, hz, hb⟩ := (h.sub hn).estimate hd he
  refine ⟨z + cLeray u x, (hz.add (spatialVec_iff.mp hn₂ he)).congr ?_, by simpa⟩
  filter_upwards [h.induced_sub hn] with i hi
  change (induced (g - n) i _).ofLp + _ = (induced g i (y i)).ofLp
  rw [hi, Pi.sub_apply]
  exact sub_add_cancel ..

omit [ImpulseTheory] in
lemma approx_zero : Approx g u 0 ↔ SpatialRepVec g u := by
  rw [spatialVec_iff]
  constructor
  · intro h y z hy
    obtain ⟨w, hw, hw'⟩ := h (Rep.ofEuclid hy)
    rw [← show w = _ from sub_eq_zero.mp (norm_le_zero_iff.mp hw')]
    exact hw
  · intro h y x hy
    exact ⟨u x, h (z := CEu.ofVc x) hy, by simp⟩

lemma Test.leray_bound (hu : Test u) {A} (hA : ∀ x, ‖u x‖ ≤ A) (x) :
    ‖cLeray u x‖ ≤ A := by
  obtain ⟨_, h, h₁, h₂⟩ := hu.source
  obtain ⟨_, hy⟩ := exists_represents (CEu.ofVc x)
  obtain ⟨_, hr, hb⟩ := h.estimate (fun hz => ⟨_, spatialVec_iff.mp h₁ hz, hA _⟩) hy
  exact hr.eq (spatialVec_iff.mp h₂ hy) ▸ hb

end

/-! ## Order-zero operator bounds

The sup estimate for Leray on regular tests, from the
impulse comparison above, contains bounds for all
second derivatives of the Newton potential.
-/

variable [ImpulseTheory]

lemma grad_op : COp 0 (fun u : AsymptoticVector3 → Vec => cgrad univ (cNewtonDiv u)) := by
  refine COp.pi fun j => div_op.derivative _ ?_
  intro u hf hc A hA x
  have : IsUltrametricDist (Vec) := ModelVectorSpace.ultraDist
  have h := um_sub ((Test.mk hf hc).leray_bound hA x) (hA x)
  have hj := (pi_norm_le_iff_of_nonempty _).mp h j
  rwa [Pi.sub_apply, cLeray, add_sub_cancel_left] at hj

lemma partialDeriv_derivative (i j) :
    COp 0 (fun f => dirDerivWithin univ (asymptoticUnitVec i) (cPDNewton (𝕜 := 𝕜) j f)) := by
  refine (pdN_op j).derivative _ ?_
  intro f hf hc A hA x
  let u (y) : Vec := Pi.single j (f y)
  have r : Regular u := by
    refine RegularOn.pi fun k => ?_
    simp only [Pi.single_apply]
    split
    · exact hf
    · exact .const _
  have b : BoundedSupport u := hc.of_support fun _ e => by simp [u, e]
  have eq : cNewtonDiv u = cPDNewton j f := by
    funext y
    rw [cNewtonDiv, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp only [u, Pi.single_eq_same]
    · intro k _ hk
      simp only [u, Pi.single_eq_of_ne hk]
      exact congrFun (pdN_op k).zero y
  rw [← eq]
  exact (pi_norm_le_iff_of_nonempty _).mp
    (grad_op.contraction r b (fun y => (Pi.norm_single _).le.trans (hA y)) x) i

lemma biotSavart_derivative (i) : COp 0 (fun u : AsymptoticVector3 →
    Vec => dirDerivWithin univ (asymptoticUnitVec i) (cBs u)) := by
  apply biotSavart_op.derivative
  intro u hf hc A hA x
  rw [biotSavart_op.cd hf hc]
  refine (pi_norm_le_iff_of_nonempty _).mpr fun k => ?_
  have h j l : ‖cPDNewton j (dirDerivWithin univ (asymptoticUnitVec i) (fun y => u y l)) x‖ ≤ A := by
    rw [← (pdN_op j).cd (hf.apply l) (hc.apply l)]
    exact (partialDeriv_derivative i j).contraction (hf.apply l) (hc.apply l)
      (fun y => (norm_le_pi_norm _ l).trans (hA y)) x
  simp only [cBs_apply, dirDerivWithin_coord hf]
  exact um_sub (h ..) (h ..)

theorem newtonianPotential_class : KernelAPI.Newton 𝕜 where
  cNewton_rep hf hc hg := newtonianPotential_positive.rep ⟨hf, hg, hc⟩
  cBs_rep := biotSavart_vec
  cLeray_rep hf hr hc hg hb := approx_zero.mp
    (cLeray_match hf (hr.bounded hc) (approx_zero.mpr hr) hc hg hb)
  cNewton_op := newtonianPotential_op
  cPDNewton_op := pdN_op
  cNewtonDiv_op := div_op
  cBs_op := biotSavart_op
  cLeray_op := COp.identity.plus grad_op
  cgrad_cNewtonDiv_op := grad_op
  dirDerivWithin_cBs_op := biotSavart_derivative
  dirDerivWithin_cPDNewton_op := partialDeriv_derivative
  ccurl_cNewton hf hc := (Test.mk hf hc).nv_curl
  clap_cNewton hf hc := (Test.mk hf hc).clap_newtonianPotential
  cNewton_clap hf hc := (Test.mk hf hc).newtonianPotential_clap
  dirDerivWithin_cNewton hf hc := (Test.mk hf hc).newtonianPotential_dirDerivWithin
  cNewton_cdiv hf hc := (Test.mk hf hc).newtonianPotential_div
  cNewton_ccurl hf hc i := funext fun x => congrFun
    (congrFun (Test.mk hf hc).newtonianPotential_curl x) i
  cdiv_cBs hf hc := (Test.mk hf hc).biotSavart_div
  ccurl_cBs hf hc := (Test.mk hf hc).biotSavart_curl
  cBs_ccurl hf hc := (Test.mk hf hc).curl_biotSavart
  cdiv_cLeray hf hc := (Test.mk hf hc).leray_div
  ccurl_cLeray hf hc := (Test.mk hf hc).leray_curl
  cLeray_of_cdiv_zero hf hc := (Test.mk hf hc).leray_solenoidal
  cLeray_cgrad hf hc := (Test.mk hf hc).leray_grad
  niOn_cBs := niOn_biotSavart
  cLeray_off hf hc := leray_off (Test.mk hf hc)
  cLeray_decay := leray_decay
  cPDNewton_decay := partialDeriv_decay
  cNewtonDiv_decay := div_decay
  cBs_decay := biotSavart_decay

end BiotSavart.NearlyInternal.Conv

namespace BiotSavart

open NearlyInternal.Conv

public theorem colKernelTheory [ImpulseTheory] :
    NearlyInternal.ColKernelTheory where
  scalar _ _ := scalar
  newtonianPotential _ := newtonianPotential_class
  newtonianPotential_isCKernel := newtonianPotential_positive.kernel
  iteratedPartialDeriv := kernel_iteratedPartialDeriv

end BiotSavart

end

end OAI.Analysis.PotentialTheory
