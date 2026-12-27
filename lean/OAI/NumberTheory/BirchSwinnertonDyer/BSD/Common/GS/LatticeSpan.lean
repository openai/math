module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeTorus

/-!
# Complex periods span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [RCLike K] (G : GS K) [G.IsSmooth]

instance (priority := high) : Module.Finite ℤ G.lattice := by infer_instance

instance (priority := high) : Module.Free ℤ G.lattice := by infer_instance

end BSD.Common.GS

namespace BSD.Common.GS

variable {G H : GS ℂ} [G.IsSmooth] [H.IsSmooth]

def periodSpan (G : GS ℂ) : Submodule ℂ G.Lie :=
  Submodule.span ℂ (G.lattice : Set G.Lie)

lemma map_periodSpan_le (u : G ⟶ H) :
    G.periodSpan.map u.lie ≤ H.periodSpan := by
  rw [Submodule.map_le_iff_le_comap]
  exact Submodule.span_le.mpr fun x hx =>
    Submodule.subset_span (u.onLattice ⟨x,hx⟩).property

lemma map_periodSpan (u : G ⟶ H) (h : Function.Surjective u.onLattice) :
    G.periodSpan.map u.lie = H.periodSpan := by
  refine (map_periodSpan_le u).antisymm (Submodule.span_le.mpr ?_)
  intro y hy
  obtain ⟨x,hx⟩ := h ⟨y,hy⟩
  exact ⟨x, Submodule.subset_span x.property, congrArg Subtype.val hx⟩

lemma periodSpan_iso (e : G ≅ H) (h : H.periodSpan = ⊤) :
    G.periodSpan = ⊤ := by
  have hs : Function.Surjective e.inv.lie := (lieEquiv e).symm.surjective
  have q := map_periodSpan_le e.inv
  rw [h, Submodule.map_top, LinearMap.range_eq_top.mpr hs] at q
  exact top_unique q

lemma periodSpan_pi {ι : Type} [Finite ι] (J : ι → GS ℂ) [∀ i, (J i).IsSmooth]
    (h : ∀ i, (J i).periodSpan = ⊤) :
    (pi J).periodSpan = ⊤ := by
  let := Fintype.ofFinite ι
  apply top_unique
  intro x _
  have e := congrArg (fun u => u.lie x) (pi_total J)
  simp only [sum_lie, LinearMap.sum_apply, comp_lie, LinearMap.comp_apply,
    id_lie, LinearMap.id_apply] at e
  rw [← e]
  exact Submodule.sum_mem _ fun i _ =>
    map_periodSpan_le (piι J i) ⟨_, by rw [h]; trivial, rfl⟩

lemma Gm.periodSpan_complex : (Gm ℂ).periodSpan = ⊤ := by
  apply top_unique
  intro x _
  have e : (Gm.dlog ℂ x / (2 * Real.pi * Complex.I)) •
      (Gm.period : (Gm ℂ).Lie) = x := by
    apply (Gm.dlog ℂ).injective
    rw [map_smul, Gm.dlog_period, smul_eq_mul, div_mul_cancel₀ _ Gm.period_ne_zero]
  rw [← e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span Gm.period.property)

lemma periodSpan_torus (G : GS ℂ) [h : G.IsTorus] : G.periodSpan = ⊤ := by
  have : G.Split := h.geometric_split (.id ℂ)
  obtain ⟨n,⟨e⟩⟩ := this
  apply periodSpan_iso e
  exact periodSpan_pi _ (fun _ => Gm.periodSpan_complex)

lemma periodSpan_av (G : GS ℂ) [G.IsAV] : G.periodSpan = ⊤ := by
  have h := Submodule.span_le_restrictScalars ℝ ℂ (G.lattice : Set G.Lie)
  rw [IsZLattice.span_top] at h
  exact top_unique h

lemma SmoothExact.periodSpan {I : GS ℂ} [I.IsSmooth]
    {u : G ⟶ H} {v : H ⟶ I} (h : SmoothExact u v)
    (hv : Function.Surjective v.onLattice)
    (hG : G.periodSpan = ⊤) (hI : I.periodSpan = ⊤) :
    H.periodSpan = ⊤ := by
  have hk := map_periodSpan_le u
  rw [hG, Submodule.map_top, ← h.exact_lie.linearMap_ker_eq] at hk
  have e := congrArg (Submodule.comap v.lie) ((map_periodSpan v hv).trans hI)
  rwa [Submodule.comap_top, Submodule.comap_map_eq, sup_eq_left.mpr hk] at e

lemma span_lattice_complex (G : GS ℂ) [hG : G.IsSemiAV] :
    Submodule.span ℂ (G.lattice : Set G.Lie) = ⊤ := by
  obtain ⟨T,A,u,v,hT,h⟩ := hG.exists_extension
  exact h.periodSpan (h.surjective_onLattice (surjective_exp_complex_torus T))
    (periodSpan_torus T) (periodSpan_av A.toGS)

lemma span_betti {K : Type} [Field K] [Algebra K ℂ]
    (G : GS K) [G.IsSemiAV] :
    Submodule.span ℂ (G.betti : Set (G.LieOver ℂ)) = ⊤ :=
  span_lattice_complex (G.bc (algebraMap K ℂ))

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
