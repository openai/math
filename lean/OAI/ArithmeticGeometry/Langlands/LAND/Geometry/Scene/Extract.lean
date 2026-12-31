module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Scene
import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Compare
import OAI.NumberTheory.Langlands.UltraCAT0
import OAI.NumberTheory.Langlands.UltraLimit.UltraComplete

/-!
# Extracting a lens from cofinal rooms
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

namespace Scene

open NumberTheory.Langlands

open Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Bar E} (S : Scene b)

def curve (σ τ : S.Track) (k : S.κ) : ℝ := (S.r k).d (σ k) (τ k)

private theorem lim_exists {m : Profile E} {σ τ : S.Track} (h : S.Runs m σ τ) :
    ∃ d ∈ Set.Icc 0 (b.C * √(energy m)), Tendsto (S.curve σ τ) S.u (𝓝 d) := by
  obtain ⟨δ,hδ,h⟩ := h
  have hl := (((hδ.const_add (energy m)).sqrt).const_mul b.C).add S.err
  rw [add_zero,add_zero] at hl
  obtain ⟨M,hM⟩ := exists_gt (b.C * √(energy m))
  have hb : ∀ᶠ k in S.u, S.curve σ τ k ∈ Set.Icc 0 M := by
    filter_upwards [h, hl.eventually (ge_mem_nhds hM)] with k hk hl'
    exact ⟨dist_nonneg, hk.bound.trans hl'⟩
  obtain ⟨d,hd,hlim⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds
    (S.u.map (S.curve σ τ)) (le_principal_iff.mpr hb)
  change Tendsto (S.curve σ τ) S.u (𝓝 d) at hlim
  exact ⟨d, ⟨hd.1, le_of_tendsto_of_tendsto hlim hl (h.mono fun _ hk => hk.bound)⟩, hlim⟩

private theorem lim_unif (m : Profile E) :
    ∃ d ∈ Set.Icc 0 (b.C * √(energy m)), ∀ σ τ, S.Runs m σ τ →
      Tendsto (S.curve σ τ) S.u (𝓝 d) := by
  obtain ⟨σ,τ,h⟩ := S.canRun m
  obtain ⟨d,hd,hl⟩ := S.lim_exists h
  refine ⟨d,hd, fun σ' τ' h' => ?_⟩
  obtain ⟨d',_,hl'⟩ := S.lim_exists h'
  suffices dist d d' ≤ 0 by rwa [dist_le_zero.mp this]
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨δ',hδ',h'⟩ := h'
  have hr := S.err.add ((((hδ.add hδ').const_mul 2).sqrt.const_mul b.C).add S.err)
  simp only [add_zero,mul_zero,Real.sqrt_zero] at hr
  refine le_of_tendsto_of_tendsto (hl.dist hl') hr ?_
  filter_upwards [h,h'] with k hk hk'
  exact hk.compare hk'

variable (d : Profile E → ℝ)
variable (hd : ∀ {m : Profile E} {σ τ}, S.Runs m σ τ → Tendsto (S.curve σ τ) S.u (𝓝 (d m)))

include hd in
private theorem idle (m t : Profile E) (ht : energy t = 0) : d (m+t) = d m := by
  obtain ⟨σ,τ,h⟩ := S.canRun (m+t)
  refine tendsto_nhds_unique (hd h) (hd ?_)
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨u,hu,hp⟩ := hk
  exact ⟨t+u, by rwa [energy_add,ht,zero_add], by rwa [← add_assoc]⟩

include hd in
private theorem swap (a c : E) (n : ℕ) :
    d ((4^n:ℕ) • exchange a c) ^ 2 = 4^n * (2 * b.f (c-a)) := by
  let m := (4^n:ℕ) • exchange a c
  let s := 4^n * (2 * b.f (c-a))
  have hs : 0 ≤ s := by have := b.nn (c-a); unfold s; positivity
  have hev : ∀ᶠ k in S.u, ∃ σ τ, (S.r k).Shows m σ τ 0 ∧
      dist ((S.r k).d σ τ) √s ≤ (S.r k).e := by
    filter_upwards [S.pal.eventually (eventually_ge_atTop
      ((4^n:ℕ) • (({a}:Multiset E)+{c})))] with k hk
    obtain ⟨σ,τ,t,ht,hp,hq⟩ := (S.r k).swaps a c n hk
    exact ⟨σ,τ,⟨t,ht.le,hp⟩,hq⟩
  obtain ⟨σ,h⟩ := eventually_choose hev
  obtain ⟨τ,h⟩ := eventually_choose h
  have hl := hd (show S.Runs m σ τ from ⟨_, tendsto_const_nhds,h.mono fun _ hk => hk.1⟩)
  have he : dist (d m) √s ≤ 0 :=
    le_of_tendsto_of_tendsto (hl.dist tendsto_const_nhds) S.err (h.mono fun _ hk => hk.2)
  change d m ^ 2 = s
  rw [dist_le_zero.mp he, Real.sq_sqrt hs]

include hd in
private theorem cloud {ι : Type} [Finite ι] (m : Multiset (ι → E)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CAT0 X) (_ : CompleteSpace X) (p : ι → X),
      ∀ i j, dist (p i) (p j) = d (readPair m i j) := by
  obtain ⟨σ,hσ⟩ := S.onCloud m
  let x (i : ι) (k : S.κ) := (S.r k).pt (σ i k)
  have ho : ∃ o, ∀ i, UltraBound S.u (fun _ => 1) o (x i) := by
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨fun k => (S.r k).pt 1, fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨j⟩ := h
      refine ⟨x j, fun i => UltraBound.of_tendsto (C := d (readPair m i j)) ?_⟩
      simp only [NNReal.coe_one, one_mul]
      exact hd (hσ i j)
  obtain ⟨o,ho⟩ := ho
  refine ⟨UltraLimit S.u (fun _ => 1) o, inferInstance, inferInstance,
    UltraLimit.completeSpace_of_ci S.ci, fun i => UltraLimit.mk _ (ho i), fun i j => ?_⟩
  have hl := (UltraLimit.represents_mk _ (ho i)).tendsto_dist
    (UltraLimit.represents_mk _ (ho j))
  simp only [NNReal.coe_one, one_mul] at hl
  exact tendsto_nhds_unique hl (hd (hσ i j))

theorem extract :
    ∃ l : Lens b.f, ∀ {m σ τ}, S.Runs m σ τ → Tendsto (S.curve σ τ) S.u (𝓝 (l.d m)) := by
  choose c hc H using S.lim_unif
  exact ⟨{
    d := c
    C := b.C
    enn := b.cnn
    lip := fun m => (hc m).2
    nn := fun m => (hc m).1
    idle := S.idle c (fun h => H _ _ _ h)
    cloud := S.cloud c (fun h => H _ _ _ h)
    swap := S.swap c (fun h => H _ _ _ h)
    scale := b.scale
  }, fun h => H _ _ _ h⟩

end Scene
end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
