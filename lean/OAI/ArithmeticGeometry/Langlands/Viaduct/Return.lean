module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Head
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Returns

For P5 bridge:return. Here we assume strike optimality, to be supplied by comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open _root_.MeasureTheory Set Filter

variable {W : Ac.{0}} [Tensor W] {C M H L : WireSys W} {X : W}
variable {K : Type} {Ω : Type} [TopologicalSpace Ω]

namespace Joint

variable (J : Joint H L Ω)

theorem delta_eq (x : H.pred X) (y : L.pred X) (ω : Ω) :
    J.delta x y ω = rk x + rk y - 2 * rk (J.left ω x ⊓ J.right ω y) := by
  rw [delta, dist_eq_rdist, rdist, gap, gap, WireSys.Emb.rk_app, WireSys.Emb.rk_app,
    inf_comm (J.right ω y)]
  ring

theorem continuous_delta (x : H.pred X) (y : L.pred X) : Continuous (J.delta x y) := by
  rw [funext (J.delta_eq x y)]
  exact continuous_const.sub (continuous_const.mul (J.overlap x y))

/-- Strike optimality. Right side computed high. -/
def Strike (i : M.Emb H) : Prop :=
  ∀ ⦃X : W⦄ (x : H.pred X) (t : ℝ),
    ∃ z : M.pred X, ∀ ω (y : L.pred X),
      rk (J.left ω x ⊓ J.right ω y) - t * rk y ≤ rk (x ⊓ i z) - t * rk z

end Joint

namespace Pose

open MeasureTheory.Langlands

variable [Group K] [TopologicalSpace K] [MeasurableSpace K]
  {J : Joint H L Ω} {i : M.Emb H} {j : M.Emb L} {a : M.RightAct K} {g : Ω → K}
  {c : C.Emb M} (p : Pose J c i j a g)
include p

theorem delta_shift (ω : Ω) (x : H.pred X) (z : M.pred X) :
    J.delta x (j (a.act (g ω)⁻¹ z)) ω = dist x (i z) := by
  rw [Joint.delta, ← p.shift_inv, WireSys.Emb.dist_app]

private theorem nearest [Nonempty Ω] (strike : J.Strike i) (x : H.pred X) :
    ∃ z : M.pred X, IsLeast (range fun z => dist x (i z)) (dist x (i z)) ∧
      ∀ ω, IsLeast (range fun y => J.delta x y ω) (dist x (i z)) := by
  obtain ⟨z, hz⟩ := strike x (1/2)
  have best ω y : dist x (i z) ≤ J.delta x y ω := by
    rw [J.delta_eq, dist_eq_rdist, rdist, gap, gap, i.rk_app, inf_comm (i z)]
    linarith [hz ω y]
  refine ⟨z, ⟨⟨_, rfl⟩, ?_⟩, fun ω => ⟨⟨_, p.delta_shift ω x z⟩, ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    dsimp only
    rw [← p.delta_shift (Classical.ofNonempty : Ω) x w]
    exact best ..
  · rintro _ ⟨y, rfl⟩
    exact best ..

variable [M.Complete]

private theorem factor (strike : J.Strike i) (ω : Ω) (x : H.pred X) (y : L.pred X)
    (h : J.left ω x ≤ J.right ω y) :
    ∃ z : M.pred X, x ≤ i z ∧ j (a.act (g ω)⁻¹ z) ≤ y := by
  choose z hz using strike x
  let u := ⨆ t, ⨆ (_ : 0 < t), z t
  refine ⟨u, ?_, ?_⟩
  · have bound t (ht : 0 < t) : rk x - t * rk y ≤ rk (x ⊓ i u) := by
      specialize hz t ω y
      rw [inf_eq_left.mpr h, WireSys.Emb.rk_app] at hz
      refine hz.trans ((sub_le_self _ (mul_nonneg ht.le (rk_nonneg _))).trans ?_)
      exact rk_mono (inf_le_inf_left _ (i.app_le_app.mpr (le_iSup₂_of_le t ht le_rfl)))
    rw [← inf_eq_left]
    apply eq_of_le_of_rk_ge inf_le_left
    open scoped _root_.Topology in
    have lim : Tendsto (fun t => rk x - t * rk y) (𝓝[>] (0:ℝ)) (𝓝 (rk x)) := by
      simpa using (tendsto_const_nhds (x := rk x)).sub
        ((show Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const (rk y))
    exact le_of_tendsto lim (mem_of_superset self_mem_nhdsWithin fun t ht => bound t ht)
  · rw [← (J.right ω).app_le_app, ← p.shift_inv]
    let f := ((J.left ω).comp i).rankHom X
    change f (⨆ t, ⨆ (_ : 0 < t), z t) ≤ _
    simp only [f.map_iSup]
    refine iSup_le fun t => iSup_le fun ht => ?_
    change J.left ω (i (z t)) ≤ _
    let w := j (a.act (g ω)⁻¹ (z t))
    have ew : J.left ω (i (z t)) = J.right ω w := p.shift_inv ..
    specialize hz t ω (y ⊓ w)
    rw [RawPP.Hom.app_inf, ← inf_assoc, inf_eq_left.mpr h, ← ew, ← RawPP.Hom.app_inf,
      WireSys.Emb.rk_app] at hz
    rw [ew, WireSys.Emb.app_le_app, ← inf_eq_right]
    apply eq_of_le_of_rk_ge inf_le_right
    have : rk w = rk (z t) := by simp [w]
    rw [this, ← mul_le_mul_iff_right₀ ht]
    linarith

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {m : Measure Ω}

omit p [M.Complete] in
private theorem support {D : Type} [TopologicalSpace D] [T2Space D] [MeasurableSpace D]
    [BorelSpace D] {f : Ω → D} (hf : Continuous f) (full : m.support = univ) :
    (m.map f).support = range f := by
  apply Subset.antisymm
  · refine Measure.support_subset_of_isClosed (isCompact_range hf).isClosed ?_
    rw [mem_ae_iff, Measure.map_apply hf.measurable (isCompact_range hf).measurableSet.compl,
      preimage_compl, preimage_range, compl_univ, measure_empty]
  · rintro _ ⟨ω, rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro u hu ho
    rw [Measure.map_apply hf.measurable ho.measurableSet]
    exact (Measure.mem_support_iff_forall ω).mp (by rw [full]; trivial) _
      ((ho.preimage hf).mem_nhds hu)

omit p [M.Complete] in
theorem onto {D : Type} [TopologicalSpace D] [T2Space D] [MeasurableSpace D]
    [BorelSpace D] {f : Ω → D} (hf : Continuous f) (full : m.support = univ)
    (hd : (m.map f).support = univ) : Function.Surjective f :=
  range_eq_univ.mp ((support hf full).symm.trans hd)

theorem returns (full : m.support = univ) (onto : Function.Surjective g)
    (strike : J.Strike i) : J.Returns i j a g m := by
  have : Nonempty Ω := (onto 1).nonempty
  refine ⟨p.factor strike, p.nearest strike, ?_⟩
  intro X x y
  rw [mapOrZero_eq_map (J.continuous_delta x y).aemeasurable, support (J.continuous_delta x y) full]
  constructor
  · rintro ⟨ω, e⟩
    have eq := dist_eq_zero.mp e
    obtain ⟨z, zx, zy⟩ := p.factor strike ω x y eq.le
    have l := (J.left ω).app_le_app.mpr zx
    have r := (J.right ω).app_le_app.mpr zy
    rw [← p.shift_inv] at r
    have ex := le_antisymm l (eq.symm ▸ r)
    exact ⟨z, (J.left ω).injective ex, (g ω)⁻¹, (J.right ω).injective
      (eq.symm.trans (ex.trans (p.shift_inv ..)))⟩
  · rintro ⟨z, rfl, k, rfl⟩
    obtain ⟨ω, e⟩ := onto k⁻¹
    exact ⟨ω, by rw [Joint.delta, p.shift, e, a.act_inv_act, dist_self]⟩

end Pose
end OAI.ArithmeticGeometry.Langlands.Viaduct
