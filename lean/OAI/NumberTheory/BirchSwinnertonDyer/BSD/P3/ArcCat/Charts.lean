module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Recurrence


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory


namespace BSD.P3.ArcCat
open TopologicalSpace Vol Germ Germ.Impl Filter Topology

variable {S : Probe} [S.Saturated] {U : Opens ℂ} {X Y : Ban ℂ S}

lemma Thin.ext {a b : Series X Y} (ha : Thin a) (hb : Thin b)
    (he : ∀ z : ℂ, ‖z‖ < 1 → ∃ f,
      HasSum (fun k => z^k • a k) f ∧ HasSum (fun k => z^k • b k) f) :
    a = b := by
  obtain ⟨c,_,rfl⟩ := ha.exists_col
  obtain ⟨d,_,rfl⟩ := hb.exists_col
  congr 1
  refine boxEval_ext fun z hz => ?_
  obtain ⟨f,h,h'⟩ := he z hz
  rw [(hasSum_pre_boxEval c hz).unique h,(hasSum_pre_boxEval d hz).unique h']

theorem exists_compatible_thin (f : ℂ → (X ⟶ Y)) (a : Disk → Series X Y)
    (hb : ∀ D : Disk, D.set ⊆ U → 0 < D.r → Thin (a D))
    (he : ∀ D : Disk, D.set ⊆ U → 0 < D.r → ∀ z : ℂ, ‖z‖ < 1 →
      Tendsto (fun n => ∑ k ∈ Finset.range n, z^k • a D k) atTop (𝓝 (f (D.c+D.r*z)))) :
    ∃ t : Raw U X Y, Compatible t ∧
      (∀ D h, 0 < D.r → scale t D h = a D) ∧
      ∀ z, t z 0 = f z.val := by
  have hs (D : Disk) (h : D.set ⊆ U) (hp : 0 < D.r) {z : ℂ} (hz : ‖z‖ < 1) :
      HasSum (fun k => z^k • a D k) (f (D.c+D.r*z)) := by
    have s := ((hb D h hp).scale hz.le).summable.hasSum
    rwa [← tendsto_nhds_unique s.tendsto_sum_nat (he D h hp z hz)]
  let un (D : Disk) : Series X Y := fun k => ((D.r:ℂ)⁻¹)^k • a D k
  have eqn {D E : Disk} (h : D.set ⊆ U) (h' : E.set ⊆ U)
      (hp : 0 < D.r) (hle : D.r ≤ E.r) (hc : D.c = E.c) : un D = un E := by
    have hp' := hp.trans_le hle
    have hn : ‖(D.r:ℂ)/E.r‖ ≤ 1 := by
      simpa [abs_of_pos hp,abs_of_pos hp',div_le_one hp']
    have e : a D = fun k => ((D.r:ℂ)/E.r)^k • a E k := by
      refine (hb D h hp).ext ((hb E h' hp').scale hn) (fun z hz => ?_)
      refine ⟨_,hs D h hp hz,?_⟩
      simp_rw [smul_smul,← mul_pow]
      have hy : ‖z*((D.r:ℂ)/E.r)‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hn).trans_lt hz
      convert hs E h' hp' hy using 2
      rw [hc]
      have : (E.r:ℂ) ≠ 0 := by exact_mod_cast hp'.ne'
      field_simp
    unfold un
    refine Formal.ext fun k => ?_
    have : (D.r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [e]
    rw [smul_smul,← mul_pow]
    congr 2
    field_simp
  have ex (z : U) : ∃ D : Disk, D.set ⊆ U ∧ 0 < D.r ∧ D.c = z.val := by
    obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds z.property)
    exact ⟨⟨_,_,hr.le⟩,h,hr,rfl⟩
  choose E hE hpE hcE using ex
  let t (z : U) := un (E z)
  have ht (z : U) : t z 0 = f z.val := by
    have ha := (hs (E z) (hE _) (hpE _) (by simp : ‖(0:ℂ)‖ < 1)).tsum_eq
    simpa [t,un,hcE,zero_pow_eq,ite_smul] using ha
  have hscale (D : Disk) (h : D.set ⊆ U) (hp : 0 < D.r) :
      scale t D h = a D := by
    let z : U := ⟨_,h D.center_mem⟩
    have e : t z = un D := by
      rcases le_total (E z).r D.r with hr|hr
      · exact eqn (hE z) h (hpE z) hr (hcE z)
      · exact (eqn h (hE z) hp hr (hcE z).symm).symm
    refine Formal.ext fun k => ?_
    rw [scale,e]
    dsimp [un]
    rw [smul_smul,← mul_pow,mul_inv_cancel₀ (by exact_mod_cast hp.ne'),one_pow,one_smul]
  refine ⟨t, ⟨?_,?_⟩, hscale, ht⟩
  · intro D h hp
    rw [hscale D h hp]
    exact hb D h hp
  · intro D h hp z hz
    rw [hscale D h hp,ht]
    exact hs D h hp hz

theorem exists_compatible (f : ℂ → (X ⟶ Y)) (a : Disk → Series X Y)
    (hb : ∀ D : Disk, D.set ⊆ U → 0 < D.r → Recurrence (a D))
    (he : ∀ D : Disk, D.set ⊆ U → 0 < D.r → ∀ z : ℂ, ‖z‖ < 1 →
      Tendsto (fun n => ∑ k ∈ Finset.range n, z^k • a D k) atTop (𝓝 (f (D.c+D.r*z)))) :
    ∃ t : Raw U X Y, Compatible t ∧
      (∀ D h, 0 < D.r → scale t D h = a D) ∧
      ∀ z, t z 0 = f z.val := by
  exact exists_compatible_thin f a (fun D h hp => (hb D h hp).thin) he

lemma expands_ext {A B : ArcCat U S} {f g : A ⟶ B}
    (he : ∀ D h, 0 < D.r → (expands D h).map f = (expands D h).map g) :
    f = g := by
  refine ext (funext fun z => Formal.ext fun k => ?_)
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds z.property)
  have e := congrArg (fun a : Series A.base B.base => a k) (he ⟨_,_,hr.le⟩ h hr)
  dsimp only at e
  rw [expands_apply,expands_apply] at e
  exact smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast hr.ne')) e

end BSD.P3.ArcCat

end OAI.NumberTheory.BirchSwinnertonDyer
