module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Patch.Micro
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.DiskLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiskSeries.Bound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Torsion

/-!
# Displacement on disks with small variation
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

namespace Patch

open PowerSeries
open Topology Metric
open scoped BSD.Common.Analytic

variable {R : Type} [CommRing R] {G : GS R}

section Variation

variable {K L : Type} [Field K] [Field L]
variable {σ : R →+* K} {τ : R →+* L}

def variation : G.pt (formal σ) →+ Arcs G σ :=
  let z := G.map _ (constant_formal σ)
  let c : G.pt σ →+ _ := G.map C rfl
  (AddMonoidHom.id _ - c.comp z).codRestrict _ fun x => by
    change z (x - c _) = _
    rw [map_sub]
    refine sub_eq_zero.mpr ?_
    unfold z c
    rw [G.map_map]
    exact ((G.space.map_congr
      (show constantCoeff.comp C = RingHom.id K from RingHom.ext (constantCoeff_C))
      (hj := rfl) _).trans (G.map_id _)).symm

lemma variation_val (x : G.pt (formal σ)) :
    (variation x).val = x - G.map C rfl (G.map _ (constant_formal σ) x) := rfl


lemma variation_const (x : G.pt σ) :
    variation (G.map C rfl x) = (0 : Arcs G σ) := by
  apply Subtype.ext
  rw [variation_val]
  apply sub_eq_zero.mpr
  congr 1
  rw [G.map_map]
  exact ((G.space.map_congr
    (show constantCoeff.comp C = RingHom.id K from RingHom.ext (constantCoeff_C))
    (hj := rfl) x).trans (G.map_id _)).symm

lemma variation_map (i : K →+* L)
    (w : (PowerSeries.map i).comp (formal σ) = formal τ) (x : G.pt (formal σ)) :
    G.map _ w (variation x).val = (variation (G.map _ w x)).val := by
  rw [variation_val,variation_val,map_sub]
  congr 1
  simp only [G.map_map]
  apply G.space.map_congr
  exact RingHom.ext fun f => by simp; simp only [← coeff_zero_eq_constantCoeff_apply, coeff_map]

end Variation


variable {K : Type} [NontriviallyNormedField K]
variable {σ : R →+* K} (P : Patch G)
variable {r s : ℝ}

def Bound (x : Arcs G σ) (s C : ℝ) : Prop :=
  ∀ j, DiskSeries.Bound (P.t x j) s C

lemma shrink {C ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ x : Arcs G σ, P.Bound x r C → P.Bound x s ε := by
  have : ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ C * u ≤ ε := by
    have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), C * u ≤ ε :=
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.mul tendsto_id)).eventually
        (ge_mem_nhds (by simpa))
    obtain ⟨u,hu,h0,h1⟩ := (h.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact ⟨u,h0,h1,hu⟩
  obtain ⟨u,h0,h1,h⟩ := this
  refine ⟨r*u, mul_pos hr h0, mul_le_of_le_one_right hr.le h1, fun x hx j => ?_⟩
  rw [mul_comm]
  exact ((hx j).smul_radius_pow hr.le h0.le h1 (m := 1)
    (by simp [t_const])).of_le (by rwa [pow_one,mul_comm])

def series : G.pt (DiskSeries.base σ r) →+ Arcs G σ :=
  variation.comp (G.map (g := formal σ) DiskSeries.val.toRingHom rfl)

variable [CompleteSpace K]

def delta (z : K) : G.pt (DiskSeries.base σ r) →+ G.pt σ :=
  G.map _ (DiskSeries.evaluate_base σ z) - G.map _ (DiskSeries.evaluate_base σ 0)

lemma delta_cont [G.LocallyFiniteType] (d : G.pt (DiskSeries.base σ r)) :
    ContinuousOn (fun z => delta z d) (ball 0 r) :=
  ContinuousOn.sub (G := G.pt σ)
    (DiskSeries.continuousOn_family (X := G.space) d) continuousOn_const

omit [CompleteSpace K] in
lemma exists_ε {U : Set (G.pt σ)} (hU : U ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : P.obj.pt σ, (∀ j, ‖P.q z j‖ ≤ ε) → P.val z ∈ U := by
  have h : {z : P.obj.pt σ | P.val z ∈ U} ∈ 𝓝 (P.origin σ) :=
    (P.c.hom.continuous_app σ).continuousAt.preimage_mem_nhds
      (by change U ∈ 𝓝 (P.val _); rw [val_origin]; exact hU)
  rw [(P.gens.isEmbedding σ).isInducing.nhds_eq_comap] at h
  obtain ⟨V,hV,h⟩ := h
  obtain ⟨ε,hε,k⟩ := nhds_basis_closedBall.mem_iff.mp hV
  exact ⟨ε,hε,fun z hz => h (k
    (mem_closedBall.mpr ((dist_pi_le_iff hε.le).mpr fun j => by rw [dist_eq_norm]; exact hz j)))⟩


variable [G.Separated]

lemma delta_mem {d : G.pt (DiskSeries.base σ r)} (hs : s ≤ r)
    {ε : ℝ} (h : P.Bound (series d) s ε) {z : K} (hz : ‖z‖ < s) :
    ∃ x : P.obj.pt σ, (∀ j, ‖P.q x j‖ ≤ ε) ∧ P.val x = delta z d := by
  let u : DiskSeries K s →+* K⟦X⟧ := DiskSeries.val.toRingHom
  have wu : u.comp (DiskSeries.base σ s) = formal σ := rfl
  obtain ⟨x,hx⟩ := P.lift u wu DiskSeries.val_injective (P.toPatch (series d))
    fun j => ⟨⟨_,(h j).converges⟩,rfl⟩
  let res := (DiskSeries.res (K := K) hs).toRingHom
  have wr : res.comp (DiskSeries.base σ r) = DiskSeries.base σ s :=
    RingHom.ext fun t => (DiskSeries.res hs).commutes (σ t)
  let y := G.map _ (constant_formal σ) (G.map (g := formal σ) DiskSeries.val.toRingHom rfl d)
  have e : P.val x = G.map _ wr d - G.map (algebraMap K _) rfl y := by
    apply G.maps_ext (fun _ : Unit => u) (b := fun _ => formal σ)
      (fun _ => wu) (fun _ _ k => DiskSeries.val_injective (k ()))
    intro _
    rw [← natural,hx,val_toPatch,map_sub,G.map_map,G.map_map]
    rfl

  have we : (DiskSeries.eval z hz).toRingHom.comp (DiskSeries.base σ s) = σ :=
    RingHom.ext fun t => (DiskSeries.eval z hz).commutes (σ t)
  refine ⟨P.obj.map _ we x, fun j => ?_, ?_⟩
  · have b : DiskSeries.Bound (u (P.q x j)) s ε := by
      rw [← P.q_map _ wu,hx]
      exact h j
    rw [q_map]; exact b.norm_eval_le hz hz.le
  · rw [natural,e,map_sub,delta,AddMonoidHom.sub_apply]
    congr 1
    · rw [G.map_map]
      apply G.space.map_congr
      rw [DiskSeries.evaluate_of_lt z (hz.trans_le hs)]
      rfl
    · unfold y
      rw [G.map_map,G.map_map,G.map_map]
      apply G.space.map_congr
      rw [DiskSeries.evaluate_of_lt (0 : K) (r := r)
        (by simpa using (norm_nonneg _).trans_lt (hz.trans_le hs))]
      exact RingHom.ext fun _ =>
        ((DiskSeries.eval z hz).commutes _).trans (DiskSeries.eval_at_zero ..).symm

/-- A relation valid for tiny displacement at level n with divided disk radius r.
Uniform smallness threshold: Bound at radius s ≤ r. -/
def Law (σ : R →+* K) (Q : ℕ+ → G.pt σ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ+), 1 ≤ ‖((n : ℕ) : K)‖ →
    ∀ {r s : ℝ}, s ≤ r → ∀ (d : G.pt (DiskSeries.base σ r)),
      P.Bound ((n : ℕ) • series d) s ε →
      ∀ z : K, ‖z‖ < s → Q n (delta z d)


lemma law_finite [IsUltrametricDist K] {U : Set (G.pt σ)} (hU : U ∈ 𝓝 0) :
    P.Law σ (fun _ x => x ∈ U) := by
  obtain ⟨ε,hε,he⟩ := P.exists_ε hU
  obtain ⟨b,hb,hb0,hbe⟩ := ((P.tiny_division σ).and (Ioc_mem_nhdsGT hε)).exists
  refine ⟨b,hb0,?_⟩
  intro n hn r s hrs d hd z hz
  have hs : 0 < s := (norm_nonneg _).trans_lt hz
  have h : P.Bound (series d) s b := by
    have t := hb hs (series d) n
      ((IsUltrametricDist.norm_natCast_le_one _ _).antisymm hn)
      (fun m j => ⟨hb0.le,fun i _ => (hd j).norm_coeff_le_mul hs.le i⟩)
    intro j m
    apply (DiskSeries.size_le_nonarch_iff _).mpr
    rw [max_eq_right hs.le]
    exact fun i hi => (t (m+1) j).coeff i (Nat.lt_succ_of_le hi)
  obtain ⟨x,hx,eq⟩ := P.delta_mem hrs h hz
  exact eq ▸ he x fun j => (hx j).trans hbe

end Patch

namespace Arch

open Topology Metric
open scoped BSD.Common.Analytic

variable {G : GS ℚ} [G.IsSmooth] (P : Patch G)

structure Branch (G : GS ℚ) where
  f : OpenPartialHomeomorph (G.LieOver ℂ) (G.pts ℂ)
  exp : G.expOver ℂ = ⇑f
  zero : 0 ∈ f.source


lemma branch (G : GS ℚ) [G.IsSmooth] : Nonempty (Branch G) := by
  obtain ⟨f,hf,e⟩ := G.isLocalHomeomorph_expOver (0 : G.LieOver ℂ)
  exact ⟨f,e,hf⟩

variable (B : Branch G)

omit [G.IsSmooth] in
lemma zero_image : B.f 0 = 0 := by rw [← B.exp,map_zero]

omit [G.IsSmooth] in
lemma log_zero : B.f.symm 0 = 0 :=
  (zero_image B) ▸ B.f.left_inv B.zero

omit [G.IsSmooth] in
lemma zero_mem : 0 ∈ B.f.target := by rw [← zero_image B]; exact B.f.map_source B.zero

def rule (n : ℕ+) (x : G.pts ℂ) : Prop :=
  x = G.expOver ℂ (((n : ℕ) : ℂ)⁻¹ • B.f.symm ((n : ℕ) • x))

variable [G.FiniteType] [G.Separated]

lemma path (n : ℕ+) (f : ℂ → G.pts ℂ) {r : ℝ} (hc : ContinuousOn f (ball 0 r))
    (hf : f 0 = 0) (ht : ∀ w ∈ ball (0 : ℂ) r, (n : ℕ) • f w ∈ B.f.target)
    (z : ℂ) (hz : ‖z‖ < r) :
    rule B n (f z) := by
  let err := fun w => f w - G.expOver ℂ (((n : ℕ) : ℂ)⁻¹ • B.f.symm ((n : ℕ) • f w))
  have ec : ContinuousOn err (ball 0 r) := hc.sub
    (G.isLocalHomeomorph_expOver.continuous.comp_continuousOn
      ((continuousOn_const (c := ((n : ℕ) : ℂ)⁻¹)).smul (B.f.continuousOn_symm.comp (hc.const_smul (n : ℕ)) (fun _ => ht _))))

  have sub : err '' (ball 0 r) ⊆ (ntors (G.pts ℂ) n : Set _) := by
    rintro _ ⟨w,hw,rfl⟩
    change (n : ℕ) • (_ - _) = (0 : G.pts ℂ)
    rw [smul_sub, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ (n : ℕ) (M := G.LieOver ℂ),
      smul_inv_smul₀ (by exact_mod_cast n.pos.ne'), B.exp,B.f.right_inv (ht w hw),sub_self]
  have finite : (err '' (ball 0 r)).Finite :=
    Set.Finite.subset (G.finite_ntors _ _) sub
  have pre := (convex_ball _ _).isPreconnected.image err ec

  have : IsSeparated G.space.scheme.hom := inferInstanceAs (IsSeparated G.scheme.hom)
  have : T2Space (G.pts ℂ) := G.space.t2Space_pt _
  have k := pre.isDiscrete_iff_subsingleton.mp finite.isDiscrete
  have h0 : err 0 = 0 := by simp [err,hf,log_zero]
  exact sub_eq_zero.mp (show err z = 0 from k
    ⟨z,mem_ball_zero_iff.mpr hz,rfl⟩
    ⟨0,mem_ball_self ((norm_nonneg _).trans_lt hz),h0⟩)

lemma law : P.Law (algebraMap ℚ ℂ) (rule B) := by
  obtain ⟨ε,hε,he⟩ := P.exists_ε (B.f.open_target.mem_nhds (zero_mem B))
  refine ⟨ε,hε,?_⟩
  intro n _ r s hrs d hd z hz
  apply path B n (fun z => Patch.delta z d)
    ((Patch.delta_cont d).mono (ball_subset_ball hrs)) (sub_self _) _ z hz
  intro w hw
  rw [← map_nsmul]
  rw [← map_nsmul] at hd
  obtain ⟨x,hx,e⟩ := P.delta_mem hrs hd (mem_ball_zero_iff.mp hw)
  rw [← e]
  exact he x hx

end Arch
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
