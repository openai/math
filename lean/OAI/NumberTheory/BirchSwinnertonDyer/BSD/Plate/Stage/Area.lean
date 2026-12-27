module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Integral

/-! # Area formula for differential forms

Integral computed in charts that are only locally diffeomorphic with one orientation sign, with cutoff weights
partitioning *along fibers*. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace Module MeasureTheory
open scoped Topology ContDiff ComplexOrder ComplexConjugate

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

/-- Induction for an additive goal on a compactly supported real smooth function. -/
theorem localize_real {u : X → ℝ} (hu : M.Smooth (Room ℝ) u) (hc : HasCompactSupport u)
    (goal : (X → ℝ) → Prop) (zero : goal 0)
    (add : ∀ v w, goal v → goal w → goal (v+w))
    (step : ∀ x ∈ tsupport u, ∃ S ∈ 𝓝 x, ∀ v : X → ℝ, M.Smooth (Room ℝ) v →
      HasCompactSupport v → tsupport v ⊆ S → goal v) :
    goal u := by
  let d (a : M.Form) (x : X) := (Blade.scalar (a x)).re
  have e (v : X → ℝ) : d (v • 1) = v := by
    funext x
    rw [← weight_ofReal]
    unfold d
    rw [Pi.smul_apply',map_smul]; simp
  have sub : M.supp (u • 1) ⊆ tsupport u := (M.supp_weight ..).trans inter_subset_left
  rw [← e u]
  refine localize_weight (hc.of_isClosed_subset (M.isClosed_supp _) sub) (fun a => goal (d a))
    (by simpa [d] using! zero) ?_ ?_
  · intro a b ha hb
    simpa [d] using! add _ _ ha hb
  intro x hx
  obtain ⟨S,hS,h⟩ := step x (sub hx)
  refine ⟨S,hS,fun v hv _ hs => ?_⟩
  rw [smul_smul,e]
  exact h _ (hv.mul hu) (hc.mul_left) ((tsupport_mul_subset_left ..).trans hs)

namespace Orientation

variable {s : ℝ} {o : M.Orientation} {p : N.Orientation}
variable {U : Set X} {f : X → Y} {u : X → ℝ} {a : N.Form}

private def WeightOK (o : M.Orientation) (p : N.Orientation) (U : Set X)
    (s : ℝ) (f : X → Y) (u : X → ℝ) : Prop :=
  ∃ v : Y → ℝ, N.Smooth (Room ℝ) v ∧ HasCompactSupport v ∧
    (∀ y, HasSum (fun x : {x // x ∈ U ∧ f x = y} => u x) (v y)) ∧
    ∀ a : N.Form, (∀ y, N.Good a y) →
      p.integral (v • a) = s • o.integral (u • M.pull N f a)

theorem test_weight_pull (hf : ∀ x ∈ U, o.SignedAt p f x s)
    (hu : M.Smooth (Room ℝ) u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) (ha : ∀ y, N.Good a y) :
    M.Test (u • M.pull N f a) :=
  hu.test_weight hc (fun x hx => (ha _).pull (hf x (hs hx)).smooth)

private theorem weightOK_inj (V : Opens X) (hv : (V : Set X) ⊆ U) (hi : InjOn f V)
    (hf : ∀ x ∈ V, o.SignedAt p f x s)
    (hu : M.Smooth (Room ℝ) u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ V) : WeightOK o p U s f u := by
  let g (x : V) := f x
  have hg : ∀ x, (o.cut V).SignedAt p g x s := fun x => by
    simpa using SignedAt.trans (o.preserves_cut V x) (hf _ x.prop)
  have w : (M.cut V).Window N g :=
    ⟨fun x y h => Subtype.ext (hi x.prop y.prop h), fun x => (hg x).localIso⟩
  let v : Y → ℝ := extend g (fun x => u x) 0
  have he (x : X) (hx : x ∈ V) : v (f x) = u x :=
    w.inj.extend_apply _ _ (⟨x,hx⟩ : V)
  have hc' := (M.window_cut V).compact_comp hc fun x hx => ⟨⟨x,hs hx⟩,rfl⟩
  have h₁ := w.smooth_extend ((M.smooth_cut V).trans hu) hc'
  have h₂ := w.compact_extend hc'
  have sub : tsupport v ⊆ f '' V := by
    rw [w.tsupport_extend hc']
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,x.prop,rfl⟩
  refine ⟨v,h₁,h₂,?_,?_⟩
  · intro y
    by_cases k : y ∈ f '' V
    · obtain ⟨x,hx,rfl⟩ := k
      rw [he x hx]
      refine hasSum_single (f := fun z : {z // z ∈ U ∧ f z = f x} => u z)
        ⟨x,hv hx,rfl⟩ (fun z hne => ?_)
      exact image_eq_zero_of_notMem_tsupport fun hz =>
        hne (Subtype.ext (hi (hs hz) hx z.prop.2))
    · rw [image_eq_zero_of_notMem_tsupport (mt (@sub y) k)]
      refine hasSum_zero.congr_fun fun z => image_eq_zero_of_notMem_tsupport ?_
      exact fun h => k ⟨_,hs h,z.prop.2⟩
  · intro a ha
    refine o.integral_change_signed p V.isOpen hi hf
      (test_weight_pull hf hu hc hs ha) (test_weight h₂ h₁ (fun y _ => ha y))
      (fun _ h => hs (M.supp_weight _ _ h).1)
      (fun _ h => sub (N.supp_weight _ _ h).1) ?_
    intro x hx
    rw [pull_weight,weight_apply,weight_apply,he x hx]

theorem integral_weight_pull (o : M.Orientation) (p : N.Orientation) (ho : IsOpen U)
    (hf : ∀ x ∈ U, o.SignedAt p f x s)
    (hu : M.Smooth (Room ℝ) u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ U) :
    ∃ v : Y → ℝ, N.Smooth (Room ℝ) v ∧ HasCompactSupport v ∧
    (∀ y, HasSum (fun x : {x // x ∈ U ∧ f x = y} => u x) (v y)) ∧
    ∀ a : N.Form, (∀ y, N.Good a y) →
      p.integral (v • a) = s • o.integral (u • M.pull N f a) := by
  refine localize_real hu hc (WeightOK o p U s f) ?_ ?_ ?_
  · exact ⟨0,N.smooth_const _,HasCompactSupport.zero,fun _ => hasSum_zero, by simp⟩
  · rintro _ _ ⟨v,h₁,h₂,h₃,h₄⟩ ⟨w,k₁,k₂,k₃,k₄⟩
    exact ⟨v+w,h₁.add k₁,h₂.add k₂,fun y => (h₃ y).add (k₃ y),fun a ha =>
      by rw [add_smul,add_smul,map_add,map_add,h₄ a ha,k₄ a ha,smul_add]⟩
  · intro x hx
    obtain ⟨g,hg⟩ := (hf x (hs hx)).localIso
    obtain ⟨e,hx,_,rfl,_,sub,_⟩ := hg.exists_map_sub (ho.mem_nhds (hs hx)) univ_mem
    exact ⟨_,e.open_source.mem_nhds hx,fun _ =>
      weightOK_inj ⟨_,e.open_source⟩ sub e.injOn (fun z hz => hf z (sub hz))⟩

variable {ι : Type*} [Fintype ι]

/-- Compute an integral using finitely many plots, only requiring
them to be locally diffeomorphic on the open U containing the weight supports,
with common orientation sign.
The weights should form a partition along fibers. -/
theorem integral_area (o : M.Orientation) (p : N.Orientation) (ho : IsOpen U)
    (f : ι → X → Y) (u : ι → X → ℝ)
    (hf : ∀ i x, x ∈ U → o.SignedAt p (f i) x s)
    (hu : ∀ i, M.Smooth (Room ℝ) (u i))
    (hc : ∀ i, HasCompactSupport (u i)) (hs : ∀ i, tsupport (u i) ⊆ U)
    (ha : ∀ y, N.Good a y)
    (part : ∀ y, a y ≠ 0 → HasSum
      (fun z : {z : ι × X // z.2 ∈ U ∧ f z.1 z.2 = y} => u z.val.1 z.val.2) 1) :
    p.integral a = s • ∑ i, o.integral (u i • M.pull N (f i) a) := by
  choose v _ _ hv h using fun i =>
    o.integral_weight_pull p ho (hf i) (hu i) (hc i) (hs i)
  have one y (hy : a y ≠ 0) : ∑ i, v i y = 1 := by
    let e : (Σ i, {x // x ∈ U ∧ f i x = y}) ≃ {z : ι × X // z.2 ∈ U ∧ f z.1 z.2 = y} :=
      ⟨fun z => ⟨(z.1,z.2),z.2.prop⟩, fun z => ⟨z.val.1,⟨z.val.2,z.prop⟩⟩,
        fun _ => rfl, fun _ => rfl⟩
    exact (hasSum_fintype (fun i => v i y)).unique
      ((e.hasSum_iff.mpr (part y hy)).sigma (fun i => hv i y))
  have he : a = ∑ i, v i • a := by
    funext y
    simp only [Finset.sum_apply,weight_apply, ← Finset.sum_smul]
    by_cases hy : a y = 0
    · rw [hy,smul_zero]
    · rw [one y hy,one_smul]
  nth_rw 1 [he]
  rw [map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h i a ha

variable [MeasurableSpace E] [BorelSpace E] {n : ℕ}

theorem integral_area_room (p : N.Orientation) (b : Basis (Fin n) ℝ E)
    {V : Set E} (ho : IsOpen V)
    (f : ι → E → Y) (u : ι → E → ℝ)
    (hf : ∀ i x, x ∈ V → (Axis.ofBasis b).room.SignedAt p (f i) x s)
    (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hc : ∀ i, HasCompactSupport (u i)) (hs : ∀ i, tsupport (u i) ⊆ V)
    (ha : ∀ y, N.Good a y)
    (part : ∀ y, a y ≠ 0 → HasSum
      (fun z : {z : ι × E // z.2 ∈ V ∧ f z.1 z.2 = y} => u z.val.1 z.val.2) 1) :
    p.integral a = s • ∑ i, ∫ x,
      (u i x : ℂ) * Blade.eval (List.ofFn b) ((Room E).pull N (f i) a x) ∂b.addHaar := by
  replace hu := fun i => smooth_room_iff.mpr (hu i)
  rw [integral_area _ p ho f u hf hu hc hs ha part]
  refine congrArg (s • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_room b (test_weight_pull (hf i) (hu i) (hc i) (hs i) ha),roomInt]
  simp [LinearMap.map_smul_of_tower, Complex.real_smul]

end Orientation
end Stage
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
