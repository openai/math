module

public import OAI.Analysis.AsymptoticField.Glue
public import OAI.Analysis.AsymptoticField.Integer
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Patching principle

For regular gluing, consider a family of patches indexed by i and b, with
regular joint dependence on b (living in another model space). Let a
nearly-internal parameter p control which patches are eligible, i.e., at x
we can use patch (i,b) if (p x, b) lies in the relation K i.

Suppose this patching preserves nearly-internality if eligible patches
always give the same value. Then **patching preserves regularity** provided
the agreement is of germs. We can differentiate at x with any eligible
patch, with *fixed* b; we still have joint regularity and agreement of germs,
so we can iterate on the tangent.

Two patching rules:

* Finite i, compact relations: `regularOn_of_patches`.
* Branching by floors (both choices eligible right at a seam):
  `NearlyInternalOn.floor_comp`, `RegularOn.floor_comp`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Set Filter Topology

/-! ## Abstract patching -/

section

variable {ι X Y A B : Type} {X₀ Y₀ A₀ B₀ : ℕ → Type}
  [Model X X₀] [Model Y Y₀] [Model A A₀] [Model B B₀]

private def Patchable (K : ι → Set (A × B)) (Y : Type) {Y₀ : ℕ → Type} [Model Y Y₀] :=
  ∀ ⦃X X₀⦄ [Model X X₀] ⦃p : X → A⦄ ⦃s : Set X⦄ ⦃g : ι → B × X → Y⦄
    ⦃U : ι → Set (B × X)⦄ ⦃f : X → Y⦄,
    NearlyInternalOn p s →
    (∀ x ∈ s, ∃ i b, (p x, b) ∈ K i) →
    (∀ i, NearlyInternalOn (g i) (U i)) →
    (∀ x ∈ s, ∀ i b, (p x, b) ∈ K i → (b, x) ∈ U i ∧ f x = g i (b, x)) →
    NearlyInternalOn f s

variable [Scale]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [NormedAddCommGroup B] [NormedSpace 𝓡 B]
  {f : X → Y} {p : X → A} {K : ι → Set (A × B)}
  {g : ι → B × X → Y}
  {s : Set X} {U : ι → Set (B × X)}

omit [Model X X₀] [Model Y Y₀] [Model B B₀] in
private theorem patch_fderiv {b : B} {g : B × X → Y} {x : X}
    (hd : DifferentiableAt 𝓡 g (b, x))
    (he : f =ᶠ[𝓝 x] fun z => g (b, z)) :
    DifferentiableAt 𝓡 f x ∧
    ∀ v, fderiv 𝓡 f x v = fderiv 𝓡 g (b, x) (0, v) := by
  have h := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right b x)).congr_of_eventuallyEq he
  exact ⟨h.differentiableAt, by rw [h.fderiv]; intro; rfl⟩

private theorem Patchable.reg (hk : Patchable K Y)
    (hp : NearlyInternalOn p s) (hc : ∀ x ∈ s, ∃ i b, (p x, b) ∈ K i)
    (ho : ∀ i, IsOpen (U i)) (hg : ∀ i, RegularOn (g i) (U i))
    (ha : ∀ x ∈ s, ∀ i b, (p x, b) ∈ K i → (b, x) ∈ U i ∧
          f =ᶠ[𝓝 x] fun z => g i (b, z)) :
    RegularOn f s := by
  intro n
  induction n generalizing X X₀ with
  | zero =>
    rw [RegularUpToOn]
    exact hk hp hc (fun i => (hg i).ni) fun x hx i b hb =>
      (ha x hx i b hb).imp_right (·.eq_of_nhds)
  | succ n ih =>
    rw [RegularUpToOn]
    refine ⟨hk hp hc (fun i => (hg i).ni) (fun x hx i b hb =>
      (ha x hx i b hb).imp_right (·.eq_of_nhds)), fderiv 𝓡 f, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, b, hb⟩ := hc x hx
      obtain ⟨hU, he⟩ := ha x hx i b hb
      have hd := (hg i).diff.differentiableAt ((ho i).mem_nhds hU)
      exact (patch_fderiv hd he).1.hasFDerivAt.hasFDerivWithinAt
    refine ih (p := fun z => p z.1)
      (g := fun i z => fderiv 𝓡 (g i) (z.1, z.2.1) (0, z.2.2))
      (U := fun i => (fun z => (z.1, z.2.1)) ⁻¹' U i)
      (hp.comp (f := Prod.fst) NearlyInternalOn.id.fst (fun _ h => h.1))
      (fun z hz => hc z.1 hz.1) (fun i => (ho i).preimage (by fun_prop)) ?_ ?_
    · intro i
      exact ((hg i).tangent_open (ho i)).comp
        (f := fun z : B × X × X => ((z.1, z.2.1), (0, z.2.2)))
        (by fun_prop) (fun _ h => ⟨h, trivial⟩)
    · intro z hz i b hb
      obtain ⟨hU, he⟩ := ha z.1 hz.1 i b hb
      refine ⟨hU, ?_⟩
      have h : ∀ᶠ x in 𝓝 z.1, (b, x) ∈ U i :=
        (continuous_const.prodMk continuous_id).continuousAt ((ho i).mem_nhds hU)
      filter_upwards [continuous_fst.continuousAt.eventually (h.and he.eventuallyEq_nhds)]
        with w hw
      exact (patch_fderiv ((hg i).diff.differentiableAt ((ho i).mem_nhds hw.1)) hw.2).2 _

/-! ## Compact relations -/

variable [Finite ι]

omit [Scale] in
private theorem closed_some {Z : ℕ → Type} {P : ι → (∀ i, Z i) → Prop}
    (h : ∀ j, NClosed (P j)) : NClosed (fun z => ∃ j, P j z) := by
  classical
  let := Fintype.ofFinite ι
  have aux (s : Finset ι) : NClosed (fun z => ∃ j ∈ s, P j z) := by
    induction s using Finset.induction_on with
    | empty => simpa using (NClosed.const False : NClosed (fun _ : ∀ i, Z i => False))
    | insert j s _ ih => simpa using (h j).or ih
  simpa using aux Finset.univ

variable [ModelVectorSpace Y Y₀] [ModelVectorSpace B B₀]
  [NormedAddCommGroup A] [NormedSpace 𝓡 A] [ModelVectorSpace A A₀]

-- The closed-graph characterization lets us compose compact relations
-- with NI maps and forget the patch parameter (projection).
private theorem patchable_compact (hk : ∀ i, KSet (K i)) : Patchable K Y := by
  intro X X₀ _ p s g U f hp hc hg ha
  obtain ⟨p₀, hp₀⟩ := hp
  choose R hR hR' using fun i => niOn_iff_closed_graph.mp (hg i)
  refine niOn_iff_closed_graph.mpr
    ⟨fun u v => ∃ i, ∃ w : ∀ j, B₀ j, Reps (K i) (fun j => (p₀ j (u j), w j)) ∧
      R i (fun j => (w j, u j)) v, ?_, ?_⟩
  · refine closed_some fun i => NClosed.exists_seq ?_
    apply NClosed.and
    · exact (hk i).closed_reps.comp
        (fun j (z : (X₀ j × Y₀ j) × B₀ j) => (p₀ j z.1.1, z.2))
    · exact (hR i).comp
        (fun j (z : (X₀ j × Y₀ j) × B₀ j) => ((z.2, z.1.1), z.1.2))
  · intro x hx u hu v
    constructor
    · rintro ⟨i, w, ⟨⟨a, b⟩, hb, hr⟩, hv⟩
      have ea : p x = a := (hp₀ hx hu).eq hr.fst
      subst a
      obtain ⟨hU, he⟩ := ha x hx i b hb
      rw [he]
      exact (hR' i hU (hr.snd.prod hu) _).mp hv
    · intro hv
      obtain ⟨i, b, hb⟩ := hc x hx
      obtain ⟨w, hw⟩ := exists_represents b
      obtain ⟨hU, he⟩ := ha x hx i b hb
      rw [he] at hv
      exact ⟨i, w, ⟨_, hb, (hp₀ hx hu).prod hw⟩,
        (hR' i hU (hw.prod hu) _).mpr hv⟩

/-- Glue joint families of patches indexed over finitely many compact
relations. `ha` asks for agreement of germs at every eligible patch. -/
theorem regularOn_of_patches
    (hp : NearlyInternalOn p s) (hk : ∀ i, KSet (K i)) (hc : ∀ x ∈ s, ∃ i b, (p x, b) ∈ K i)
    (ho : ∀ i, IsOpen (U i)) (hg : ∀ i, RegularOn (g i) (U i))
    (ha : ∀ x ∈ s, ∀ i b, (p x, b) ∈ K i → (b, x) ∈ U i ∧
          f =ᶠ[𝓝 x] fun z => g i (b, z)) :
    RegularOn f s :=
  (patchable_compact hk).reg hp hc ho hg ha

end

variable [Scale]

/-! ## Branching by floors

Though the floor cannot be nearly internal across its discontinuities,
the relation allowing either floor at integers permits patching.
-/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
variable [Model X X₀] [Model Y Y₀] {s : Set X} {f : X → 𝓡} {g : X × 𝓡 → Y}

private def floorRel (_ : Unit) : Set (𝓡 × 𝓡) :=
  {p | p.2 ∈ cInt ∧ p.1 ∈ Icc p.2 (p.2 + 1)}

private theorem floor_cover (x : 𝓡) : ∃ i k, (x, k) ∈ floorRel i :=
  ⟨(), _, cfloor_mem _, cfloor_le _, (lt_cfloor_add_one _).le⟩

private theorem patchable_floor : Patchable floorRel Y := by
  rintro X _ _ p s g U f ⟨F, hF⟩ - hg ha
  obtain ⟨G, hG⟩ := hg ()
  refine ⟨fun i x => G i (⌊F i x⌋, x), ?_⟩
  intro u x hx r
  obtain ⟨k, hk, h⟩ := (hF hx r).floor
  obtain ⟨hU, he⟩ := ha x hx () k ⟨hk.mem, h⟩
  rw [he]
  exact hG hU (hk.prod r)

private theorem floor_cases {x k} {i} (h : (x, k) ∈ floorRel i) :
    cfloor x = k ∨ (cfloor x = x ∧ x ∈ cInt ∧ x - 1 = k) := by
  change k ∈ cInt ∧ x ∈ Icc k (k + 1) at h
  rcases h.2.2.lt_or_eq with lt | e
  · exact .inl (cfloor_eq_of_Ico h.1 ⟨h.2.1, lt⟩)
  · have hx : x ∈ cInt := e ▸ add_mem h.1 (one_mem _)
    exact .inr ⟨cfloor_eq_self hx, hx, sub_eq_iff_eq_add.mpr e⟩

theorem NearlyInternalOn.floor_comp (hf : NearlyInternalOn f s)
    (hg : NearlyInternalOn g {p | p.1 ∈ s ∧ p.2 ∈ cInt ∧ f p.1 ∈ Icc p.2 (p.2 + 1)})
    (seam : ∀ x ∈ s, f x ∈ cInt → g (x, f x - 1) = g (x, f x)) :
    NearlyInternalOn (fun x => g (x, cfloor (f x))) s := by
  refine patchable_floor hf (fun _ _ => floor_cover _)
    (fun _ => hg.comp (NearlyInternalOn.id.snd.prod NearlyInternalOn.id.fst) (mapsTo_preimage _ _)) ?_
  intro x hx i k hk
  refine ⟨⟨hx, hk⟩, ?_⟩
  change g (x, cfloor (f x)) = g (x, k)
  rcases floor_cases hk with rfl | ⟨he, him, rfl⟩
  · rfl
  · rw [he, seam x hx him]

section

omit [Model X X₀] [Model Y Y₀]
variable [TopologicalSpace X]

/-- Understood as a function of x', the composite near x can use one branch. -/
theorem eventually_floor_comp {x : X} (hc : ContinuousAt f x)
    (seam : f x ∈ cInt → ∀ᶠ z in 𝓝 x, g (z, f x - 1) = g (z, f x)) :
    ∀ᶠ z in 𝓝 x, g (z, cfloor (f z)) = g (z, cfloor (f x)) := by
  rcases (cfloor_le (f x)).lt_or_eq with hl | he
  · filter_upwards [hc (Ioo_mem_nhds hl (lt_cfloor_add_one _))] with z hz
    rw [cfloor_eq_of_Ico (cfloor_mem _) ⟨hz.1.le, hz.2⟩]
  · have hk : f x ∈ cInt := he ▸ cfloor_mem _
    filter_upwards [seam hk, hc (Ioo_mem_nhds (sub_one_lt _) (lt_add_one _))]
      with z eq hz
    rw [he]
    rcases lt_or_ge (f z) (f x) with h | h
    · rw [cfloor_eq_of_Ico (sub_mem hk (one_mem _)) ⟨hz.1.le, by rwa [sub_add_cancel]⟩, eq]
    · rw [cfloor_eq_of_Ico hk ⟨h, hz.2⟩]

end

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Branchwise regularity on an open set T containing all used branches
suffices if in addition neighboring branches agree in the germ at each seam. -/
theorem RegularOn.floor_comp {T : Set (X × 𝓡)} (hf : RegularOn f s) (hg : RegularOn g T)
    (hs : IsOpen s) (ht : IsOpen T)
    (cover : {p | p.1 ∈ s ∧ p.2 ∈ cInt ∧ f p.1 ∈ Icc p.2 (p.2 + 1)} ⊆ T)
    (seam : ∀ x ∈ s, f x ∈ cInt → ∀ᶠ z in 𝓝 x, g (z, f x - 1) = g (z, f x)) :
    RegularOn (fun x => g (x, cfloor (f x))) s := by
  refine patchable_floor.reg hf.ni (fun _ _ => floor_cover _)
    (fun _ => ht.preimage continuous_swap)
    (fun _ => hg.comp (RegularOn.id.snd.prod RegularOn.id.fst) (mapsTo_preimage _ _)) ?_
  intro x hx i k hk
  refine ⟨cover ⟨hx, hk⟩, ?_⟩
  have h : (fun z => g (z, cfloor (f z))) =ᶠ[𝓝 x] fun z => g (z, cfloor (f x)) :=
    eventually_floor_comp (hf.continuousOn.continuousAt (hs.mem_nhds hx)) (seam x hx)
  rcases floor_cases hk with rfl | ⟨he, him, rfl⟩
  · exact h
  · rw [he] at h
    exact h.trans (EventuallyEq.symm (seam x hx him))

end AsymptoticField

end

end OAI.Analysis
