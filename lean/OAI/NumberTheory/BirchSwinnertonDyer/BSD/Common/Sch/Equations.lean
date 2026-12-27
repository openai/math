module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Good

/-!
# Restriction of regular functions and monomial lemma

Given affine equations for a closed subscheme, both smooth over a good base,
compute the kernel of restriction on function germs.
Also if each of finitely many functions defines a smooth hypersurface,
a germ vanishing only on these has local factorization as a monomial times a unit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology

namespace BSD.Common.Sch

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : Sch R}
variable {u : X ⟶ Y} {d : Y.AffChart}

open BSD.Plate AffChart

namespace AffChart.CutEquations

variable {ι : Type*} {z : ι → d.S} (h : d.CutEquations u z)
include h

lemma iff {y : Y.All} (hy : y ∈ d.region) :
    y ∈ Set.range u.allApp ↔ ∀ j, d.value (z j) y = 0 := by
  rw [u.mem_range_allApp]
  simp only [d.value_eq hy]
  simpa only [map_lift] using h _ (d.lift_a hy)

end AffChart.CutEquations

namespace AlgAt

variable [GoodBase R]

lemma lift_region (u : X ⟶ Y) [IsClosedImmersion u.scheme.left]
    [Smooth X.scheme.hom] (d : Y.AffChart)
    (f : X.All → ℂ) (hf : ∀ x, u.allApp x ∈ d.region → AlgAt f x) :
    ∃ a, ∀ x, u.allApp x ∈ d.region → f x = d.value a (u.allApp x) := by
  obtain ⟨c, k⟩ := exists_above u d
  obtain ⟨b, hb⟩ := c.exists_value f fun x hx => hf x (k.mapsTo.region_mapsTo hx)
  obtain ⟨a, rfl⟩ := k.surjective_map b
  refine ⟨a, fun x hx => ?_⟩
  have hc : x ∈ c.region := by rw [k.region]; exact hx
  exact (hb hc).trans (k.mapsTo.value a hc).symm

lemma lift_closed (u : X ⟶ Y) [IsClosedImmersion u.scheme.left] [Smooth X.scheme.hom]
    {f : X.All → ℂ} {x} (h : AlgAt f x) :
    ∃ g, AlgAt g (u.allApp x) ∧ f =ᶠ[𝓝 x] g ∘ u.allApp := by
  have he := h.eventually
  rw [u.isEmbedding_allApp.nhds_eq_comap, eventually_comap] at he
  obtain ⟨d, hx, hd⟩ := exists_region he
  obtain ⟨a, ha⟩ := lift_region u d f fun y hy => hd _ hy y rfl
  exact ⟨_, d.algAt hx a,
    ((u.continuous_allApp.tendsto _).eventually (d.region_mem hx)).mono ha⟩

section kernel
variable [Smooth X.scheme.hom] [Smooth Y.scheme.hom] [IsClosedImmersion u.scheme.left]
  {ι : Type*} [Fintype ι] {z : ι → d.S}

lemma ker_region (k : d.CutEquations u z)
    (f : Y.All → ℂ) (hf : ∀ y ∈ d.region, AlgAt f y)
    (he : ∀ x, u.allApp x ∈ d.region → f (u.allApp x) = 0) :
    ∃ a : ι → d.S, ∀ y ∈ d.region,
      f y = ∑ i, d.value (a i) y * d.value (z i) y := by
  obtain ⟨b, hb⟩ := d.exists_value f hf
  obtain ⟨c, k'⟩ := exists_above u d
  have h : b ∈ Submodule.span d.S (Set.range z) := by
    change b ∈ Ideal.span _
    rw [← k.ker_eq k', RingHom.mem_ker]
    apply c.eq_of_value
    intro x hx
    rw [← k'.mapsTo.value b hx, ← hb (k'.mapsTo.region_mapsTo hx),
      he x (k'.mapsTo.region_mapsTo hx), value_zero]; rfl
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine ⟨a, fun y hy => ?_⟩
  rw [hb hy, ← ha]
  simp only [d.value_eq hy, map_sum, smul_eq_mul, map_mul]

lemma ker_closed (k : d.CutEquations u z) {y : Y.All} (hy : y ∈ d.region)
    {f : Y.All → ℂ} (hf : AlgAt f y)
    (he : ∀ᶠ t in 𝓝 y, t ∈ Set.range u.allApp → f t = 0) :
    ∃ g : ι → Y.All → ℂ, (∀ i, AlgAt (g i) y) ∧
      f =ᶠ[𝓝 y] (fun t => ∑ i, g i t * d.value (z i) t) := by
  obtain ⟨s, hs, h⟩ := d.exists_away_region hy (hf.eventually.and he)
  obtain ⟨a, ha⟩ := ker_region (k.shrink (d.away_le s)) f (fun t ht => (h t ht).1)
    (fun x hx => (h _ hx).2 (Set.mem_range_self x))
  refine ⟨fun i => (d.away s).value (a i), fun i => algAt _ hs _, ?_⟩
  filter_upwards [region_mem _ hs] with t ht
  simpa only [d.value_res _ _ ht] using ha t ht

end kernel

end AlgAt

/-- A function cutting a reduced irreducible hypersurface (or none) at a germ,
in the elementary form we need to recognize monomials. -/
structure Razor (y : Y.All) (z : Y.All → ℂ) : Prop where
  alg : AlgAt z y
  ne : ∃ᶠ t in 𝓝 y, z t ≠ 0
  split : ∀ (f g : Y.All → ℂ), AlgAt f y → AlgAt g y →
    (∀ᶠ t in 𝓝 y, z t = 0 → f t * g t = 0) →
      (∃ f', AlgAt f' y ∧ f =ᶠ[𝓝 y] f' * z) ∨ (∃ g', AlgAt g' y ∧ g =ᶠ[𝓝 y] g' * z)

variable [GoodBase R] [Smooth Y.scheme.hom]

lemma AffChart.CutEquations.razor [IsClosedImmersion u.scheme.left] [Smooth X.scheme.hom]
    {a : d.S} (k : d.CutEquations u (fun _ : Unit => a))
    {y : Y.All} (hy : y ∈ d.region) (hne : ∃ᶠ t in 𝓝 y, d.value a t ≠ 0) :
    Razor y (d.value a) := by
  refine ⟨d.algAt hy a, hne, fun f g hf hg h => ?_⟩
  have aux {f} (hf : AlgAt f y)
      (he : ∀ᶠ t in 𝓝 y, t ∈ Set.range u.allApp → f t = 0) :
      ∃ f', AlgAt f' y ∧ f =ᶠ[𝓝 y] f' * d.value a := by
    obtain ⟨g, hg, e⟩ := AlgAt.ker_closed k hy hf he
    exact ⟨g (), hg (), e.trans (Eventually.of_forall fun t => by simp)⟩
  by_cases hx : y ∈ Set.range u.allApp
  · obtain ⟨x, rfl⟩ := hx
    have push {f : Y.All → ℂ} (he : f ∘ u.allApp =ᶠ[𝓝 x] 0) :
        ∀ᶠ t in 𝓝 (u.allApp x), t ∈ Set.range u.allApp → f t = 0 := by
      have e : ∀ᶠ s in 𝓝 x, f (u.allApp s) = 0 := he
      rw [u.isEmbedding_allApp.nhds_eq_comap, eventually_comap] at e
      filter_upwards [e] with t ht
      rintro ⟨s, rfl⟩; exact ht s rfl
    have e : (f ∘ u.allApp) * (g ∘ u.allApp) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(u.continuous_allApp.tendsto x).eventually (h.and (d.region_mem hy))]
        with s hs
      exact hs.1 ((k.iff hs.2).mp (Set.mem_range_self s) ())
    exact ((hf.comp u).or_of_mul (hg.comp u) e).imp
      (fun he => aux hf (push he)) fun he => aux hg (push he)
  · exact .inl (aux hf (mem_of_superset
      (u.isClosedEmbedding_allApp.isClosed_range.isOpen_compl.mem_nhds hx)
      (fun t ht h => (ht h).elim)))

namespace AlgAt
variable {y : Y.All} {f g : Y.All → ℂ}

lemma cancel (hf : AlgAt f y) (hg : AlgAt g y) (z) (hz : AlgAt z y)
    (hne : ∃ᶠ t in 𝓝 y, z t ≠ 0)
    (h : f * z =ᶠ[𝓝 y] g * z) : f =ᶠ[𝓝 y] g := by
  have e : (f - g) * z =ᶠ[𝓝 y] 0 := by
    rw [sub_mul]
    exact h.mono fun _ ht => sub_eq_zero.mpr ht
  have hfg := ((hf.sub hg).or_of_mul hz e).resolve_right
    (fun h' => hne (h'.mono fun _ ht => not_not.mpr ht))
  exact hfg.mono fun _ ht => sub_eq_zero.mp ht

section
omit [GoodBase R] [Smooth Y.scheme.hom]

lemma pow (h : AlgAt f y) (n : ℕ) : AlgAt (f ^ n) y := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type*} {z : ι → Y.All → ℂ} (s : Finset ι)
    (hz : ∀ i ∈ s, AlgAt (z i) y) : AlgAt (∏ i ∈ s, z i) y :=
  Finset.prod_induction _ (AlgAt · y) (fun _ _ => mul) one hz

end

variable {ι : Type*} [Fintype ι] {z : ι → Y.All → ℂ}

/-- Local monomial lemma. -/
lemma monomial (hz : ∀ i, Razor y (z i))
    (hf : AlgAt f y)
    (hne : ∀ᶠ t in 𝓝 y, (∀ i, z i t ≠ 0) → f t ≠ 0) :
    ∃ (n : ι → ℕ) (a : Y.All → ℂ), AlgAt a y ∧ a y ≠ 0 ∧
      f =ᶠ[𝓝 y] a * (∏ i, z i ^ n i) := by
  classical
  let P (n : ι → ℕ) := ∏ i, z i ^ n i
  have hp (n) : AlgAt (P n) y := prod _ fun i _ => (hz i).alg.pow _
  have plus (n) (i) : P (n + Pi.single i 1) = P n * z i := by
    simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    simp [Pi.single_apply]
  change ∃ n a, AlgAt a y ∧ a y ≠ 0 ∧ f =ᶠ[𝓝 y] a * P n
  obtain ⟨m, g, hg, e⟩ : ∃ m g, AlgAt g y ∧ f * g =ᶠ[𝓝 y] P m := by
    obtain ⟨k, g, hg, e⟩ := hf.dvd_pow (prod Finset.univ fun i _ => (hz i).alg)
      (hne.mono fun t ht => by
        rw [Finset.prod_apply, Finset.prod_ne_zero_iff]
        intro h; exact ht (fun i => h i (Finset.mem_univ i)))
    exact ⟨fun _ => k, g, hg, by simpa only [P, Finset.prod_pow]⟩
  clear hne
  induction m using WellFoundedLT.induction generalizing f g with
  | ind m ih =>
    by_cases h : ∀ i, m i = 0
    · have hfg : f y * g y = 1 := by simpa [P, h] using e.eq_of_nhds
      exact ⟨m, f, hf, left_ne_zero_of_mul_eq_one hfg, by simp [P, h]⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    have him : Pi.single i 1 ≤ m := by
      intro j
      rw [Pi.single_apply]
      split
      · subst j; exact Nat.one_le_iff_ne_zero.mpr hi
      · exact Nat.zero_le _
    obtain ⟨m, rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single i 1 :=
      ⟨m - Pi.single i 1, funext fun j => (Nat.sub_add_cancel (him j)).symm⟩
    have hlt : m < m + Pi.single i 1 :=
      ⟨le_self_add, fun h => by simpa using h i⟩
    rw [plus] at e
    have he : ∀ᶠ t in 𝓝 y, z i t = 0 → f t * g t = 0 :=
      e.mono fun t ht h => ht.trans (by rw [Pi.mul_apply, h, mul_zero])
    rcases (hz i).split f g hf hg he with ⟨f', hf', ef⟩ | ⟨g', hg', eg⟩
    · have e' : f' * g =ᶠ[𝓝 y] P m :=
        (hf'.mul hg).cancel (hp m) _ (hz i).alg (hz i).ne (by
          rw [mul_right_comm]
          exact (ef.symm.mul .rfl).trans e)
      obtain ⟨n, a, ha, ha0, e''⟩ := ih m hlt hf' g hg e'
      exact ⟨n + Pi.single i 1, a, ha, ha0, by
        rw [plus, ← mul_assoc]
        exact ef.trans (e''.mul .rfl)⟩
    · have e' : f * g' =ᶠ[𝓝 y] P m :=
        (hf.mul hg').cancel (hp m) _ (hz i).alg (hz i).ne (by
          rw [mul_assoc]
          exact (Filter.EventuallyEq.rfl.mul eg.symm).trans e)
      exact ih m hlt hf g' hg' e'

omit [GoodBase R] [Smooth Y.scheme.hom] in
lemma exponent_pos (n : ι → ℕ) (ha : AlgAt g y) (ha0 : g y ≠ 0)
    (e : f =ᶠ[𝓝 y] g * (∏ i, z i ^ n i)) (i : ι)
    (hne : ∃ᶠ t in 𝓝 y, f t = 0 ∧ ∀ j ≠ i, z j t ≠ 0) :
    0 < n i := by
  obtain ⟨t, ⟨ht, hz⟩, ht', ht''⟩ := (hne.and_eventually (e.and (ha.eventually_ne ha0))).exists
  rw [ht', Pi.mul_apply, Finset.prod_apply] at ht
  refine Nat.pos_of_ne_zero fun h => (mul_ne_zero ht'' (Finset.prod_ne_zero_iff.mpr ?_)) ht
  intro j _
  rw [Pi.pow_apply]
  by_cases hj : j = i
  · rw [hj, h, pow_zero]; exact one_ne_zero
  exact pow_ne_zero _ (hz j hj)

end AlgAt

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
