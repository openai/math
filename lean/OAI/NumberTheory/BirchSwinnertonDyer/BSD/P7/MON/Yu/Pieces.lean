module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Small

/-!
# Components and independent variables
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}

structure Ambient (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) (R : Finset V) : Prop where
  roots : Roots R
  stable : ∀ g ∈ Γ, act g R = R
  weyl : W R ≤ Γ

lemma Ambient.full (e : Ambient Γ R) (s : Full R S) (hg : g ∈ Γ) :
    Full R (act g S) := e.stable g hg ▸ s.act_full g

abbrev Piece (R : Finset V) := {C // Component R C}

instance (R : Finset V) : Fintype (Piece R) :=
  Set.Finite.fintype (s := {C | Component R C})
    (R.powerset.finite_toSet.subset (fun _ h => Finset.mem_powerset.mpr h.sub))

lemma piece (ha : α ∈ R) : ∃ i : Piece R, α ∈ i.val := by
  let join x := ∀ P : V → Prop, P α →
    (∀ y ∈ R, ∀ z ∈ R, P y → ⟪y, z⟫ ≠ 0 → P z) → P x
  let C := R.filter join
  have sub : C ⊆ R := Finset.filter_subset ..
  have a : α ∈ C := Finset.mem_filter.mpr ⟨ha, fun _ h _ => h⟩
  have cl {y z} (hy : y ∈ C) (hz : z ∈ R) (n : ⟪y, z⟫ ≠ 0) : z ∈ C :=
    Finset.mem_filter.mpr ⟨hz, fun P h step =>
      step y (sub hy) z hz ((Finset.mem_filter.mp hy).2 P h step) n⟩

  have ind (P : V → Prop) (h : P α)
      (step : ∀ y ∈ C, ∀ z ∈ C, P y → ⟪y, z⟫ ≠ 0 → P z) : ∀ x ∈ C, P x := by
    intro x hx
    refine ((Finset.mem_filter.mp hx).2 (fun x => x ∈ C ∧ P x) ⟨a, h⟩ ?_).2
    exact fun y _ z hz p n => ⟨cl p.1 hz n, step y p.1 z (cl p.1 hz n) p.2 n⟩
  refine ⟨⟨C, sub, ⟨⟨α, a⟩, ?_⟩, @cl⟩, a⟩
  rintro P ⟨x, hx, px⟩ step
  refine ind P ?_ step
  by_contra n
  refine ind (fun y => ¬ P y) n ?_ x hx px
  exact fun y hy z hz h ne p => h (step z hz y hy p (by rwa [real_inner_comm]))

lemma span_mono (h : S ⊆ T) : span S ≤ span T := Submodule.span_mono h

lemma act_inter (g : V ≃ₗᵢ[ℝ] V) (S T : Finset V) :
    act g (S ∩ T) = act g S ∩ act g T := Finset.map_inter _ _

namespace Piece

variable {i j : Piece R}

lemma eq (hi : α ∈ i.val) (hj : α ∈ j.val) : i = j := by
  have sub {i j : Piece R} (a : α ∈ i.val) (b : α ∈ j.val) : i.val ⊆ j.val :=
    i.property.irred.induction (· ∈ j.val) ⟨α, a, b⟩
      (fun _ _ _ h p => j.property.closed p (i.property.sub h))
  exact Subtype.ext (Finset.Subset.antisymm (sub hi hj) (sub hj hi))

lemma orth (ne : i ≠ j) (hx : x ∈ span j.val) : x ∈ (span i.val)ᗮ := by
  apply orth_span
  intro α ha
  have : α ∈ (span j.val)ᗮ := orth_span (fun _ hb => by
    rw [real_inner_comm]
    by_contra n
    exact ne (eq (i.property.closed ha (j.property.sub hb) n) hb))
  rw [real_inner_comm, this x hx]

variable (i)

lemma roots (r : Roots R) : Roots i.val where
  ne _ h := r.ne (i.property.sub h)
  integral _ _ a b := r.integral (i.property.sub a) (i.property.sub b)
  reflect α β a b := by
    by_cases z : ⟪α, β⟫ = 0
    · rwa [refl_fixed z]
    refine i.property.closed a (r.reflect (i.property.sub a) (i.property.sub b)) ?_
    rw [← (refl α).inner_map_map]
    simp [z]

lemma weyl (e : Ambient Γ R) : W i.val ≤ Γ := (w_mono i.property.sub).trans e.weyl

lemma travels (hg : act g R = R) : Component R (act g i.val) := by
  have mem (β) : g β ∈ R ↔ β ∈ R := by nth_rw 1 [← hg]; exact apply_mem_act
  refine ⟨(act_mono g i.property.sub).trans (le_of_eq hg), ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨α, ha⟩ := i.property.irred.nonempty
    exact ⟨_, apply_mem_act.mpr ha⟩
  · rintro P ⟨x, hx, p⟩ step y hy
    obtain ⟨x, hx2, rfl⟩ := mem_act.mp hx
    obtain ⟨y, hy2, rfl⟩ := mem_act.mp hy
    exact i.property.irred.induction (fun z => P (g z)) ⟨x, hx2, p⟩
      (fun _ a _ b z n => step _ (apply_mem_act.mpr a) _ (apply_mem_act.mpr b) z (by simpa))
      y hy2
  · intro x y hx hy n
    obtain ⟨x, hx2, rfl⟩ := mem_act.mp hx
    obtain ⟨y, rfl⟩ := g.surjective y
    exact apply_mem_act.mpr (i.property.closed hx2 ((mem y).mp hy) (by simpa using n))

variable [FiniteDimensional ℝ V]

/-- Orthogonal projection onto a component. -/
def proj : V →ₗ[ℝ] V := (span i.val).starProjection.toLinearMap

lemma proj_mem (x : V) : i.proj x ∈ span i.val :=
  Submodule.starProjection_apply_mem _ _

lemma proj_sub (x : V) : x - i.proj x ∈ (span i.val)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

variable {i}

lemma proj_same (hx : x ∈ span i.val) : i.proj x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma proj_zero (hx : x ∈ (span i.val)ᗮ) : i.proj x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr hx

lemma proj_diff (ne : i ≠ j) (hx : x ∈ span j.val) : i.proj x = 0 :=
  proj_zero (orth ne hx)

/-- Densities for nonempty subsystems are supported, in this sense,
on their own component. -/
lemma density_proj (h : S ⊆ j.val) (ne : S.Nonempty) (x : V) (i : Piece R) :
    density S (i.proj x) = if j = i then density S x else 0 := by
  split_ifs with e
  · subst i
    refine Finset.prod_congr rfl (fun α ha => congrArg chord ?_)
    have p := j.proj_sub x α (mem_span (h ha))
    rwa [inner_sub_right, sub_eq_zero, eq_comm] at p
  · obtain ⟨α, ha⟩ := ne
    refine Finset.prod_eq_zero ha ?_
    rw [orth e (i.proj_mem x) _ (mem_span (h ha))]
    simp [chord]

end Piece

lemma Full.nonempty (r : Roots R) (ir : Irreducible R) (f : Full R S) : S.Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · obtain ⟨α, ha⟩ := ir.nonempty
    exact (r.ne ha (by simpa [span] using show α ∈ span ∅ from f.spans.symm ▸ mem_span ha)).elim
  exact h

lemma Ambient.perm (e : Ambient Γ R) (hg : g ∈ Γ) :
    ∃ σ : Equiv.Perm (Piece R), ∀ i, act g i.val = (σ i).val :=
  ⟨{ toFun := fun i => ⟨_, i.travels (e.stable _ hg)⟩
     invFun := fun i => ⟨_, i.travels (e.stable _ (Γ.inv_mem hg))⟩
     left_inv := fun _ => Subtype.ext (inv_act_act ..)
     right_inv := fun _ => Subtype.ext (act_inv_act ..) }, fun _ => rfl⟩

variable [FiniteDimensional ℝ V]

lemma Full.piece_full (r : Roots R) (s : Full R S) (i : Piece R) : Full i.val (S ∩ i.val) := by
  have l := Finset.inter_subset_left (s₁ := S) (s₂ := i.val)
  have u := Finset.inter_subset_right (s₁ := S) (s₂ := i.val)
  refine ⟨u, le_antisymm (span_mono u) ?_,
    ⟨fun _ h => s.roots.ne (l h), fun _ _ a b => Finset.mem_inter.mpr
      ⟨s.roots.reflect (l a) (l b), (i.roots r).reflect (u a) (u b)⟩,
      fun _ _ a b => s.roots.integral (l a) (l b)⟩, fun _ a b => s.red _ (l a) (l b)⟩
  have sub : span R ≤ (span (S ∩ i.val)).comap i.proj := by
    rw [← s.spans]
    refine Submodule.span_le.mpr (fun α ha => ?_)
    change i.proj α ∈ span _
    obtain ⟨j, hj⟩ := piece (s.sub ha)
    rcases eq_or_ne i j with rfl | n
    · rw [i.proj_same (mem_span hj)]
      exact mem_span (Finset.mem_inter.mpr ⟨ha, hj⟩)
    rw [i.proj_diff n (mem_span hj)]
    exact Submodule.zero_mem _
  intro x hx
  rw [← i.proj_same hx]
  exact sub (span_mono i.property.sub hx)

/-- Independent variables. -/
lemma density_prod (s : S ⊆ R) (x : Piece R → V) :
    density S (∑ i : Piece R, i.proj (x i)) = ∏ i : Piece R, density (S ∩ i.val) (x i) := by
  have e : Finset.univ.biUnion (fun i : Piece R => S ∩ i.val) = S := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
    obtain ⟨i, hi⟩ := piece (s h)
    exact ⟨i, h, hi⟩
  rw [density]
  nth_rw 1 [← e]
  rw [Finset.prod_biUnion]
  · refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun α ha => congrArg chord ?_))
    have m := mem_span (Finset.mem_inter.mp ha).2
    rw [inner_sum, Finset.sum_eq_single i]
    · have h := i.proj_sub (x i) _ m
      rwa [inner_sub_right, sub_eq_zero, eq_comm] at h
    · exact fun j _ ne => Piece.orth ne.symm (j.proj_mem _) _ m
    · simp
  · exact fun _ _ _ _ n => Finset.disjoint_left.mpr (fun _ a b =>
      n (Piece.eq (Finset.mem_inter.mp a).2 (Finset.mem_inter.mp b).2))

private lemma tensor_eval {I D : Type*} [Nonempty D]
    (l : I → Module.Dual ℝ (D → ℝ)) (s : Finset I) :
    ∃ L : Module.Dual ℝ ((I → D) → ℝ), ∀ f : I → D → ℝ,
      L (fun x => ∏ i ∈ s, f i (x i)) = ∏ i ∈ s, l i (f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.proj (Classical.ofNonempty), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, h⟩ := ih
    let P : ((I → D) → ℝ) →ₗ[ℝ] ((I → D) → ℝ) := LinearMap.pi (fun x =>
      (l i).comp (LinearMap.pi fun y => LinearMap.proj (Function.update x i y)))
    refine ⟨L.comp P, fun f => ?_⟩
    let rest (x : I → D) := ∏ j ∈ s, f j (x j)
    simp only [Finset.prod_insert hi]
    have e : P (fun x => f i (x i) * rest x) = (l i (f i)) • rest := by
      ext x
      have w (y) : rest (Function.update x i y) = rest x :=
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction)]
      change l i (fun y => f i (Function.update x i y i) * rest (Function.update x i y)) =
        l i (f i) * rest x
      simp only [Function.update_self, w, mul_comm _ (rest x)]
      exact map_smul (l i) (rest x) (f i)
    change L (P (fun x => f i (x i) * rest x)) = _
    rw [e, map_smul]
    exact congrArg ((l i (f i)) * ·) (h f)

lemma tensor (l : Piece R → Module.Dual ℝ (V → ℝ)) :
    ∃ L : Module.Dual ℝ (V → ℝ), ∀ S ⊆ R,
      L (density S) = ∏ i : Piece R, l i (density (S ∩ i.val)) := by
  obtain ⟨L, h⟩ := tensor_eval l Finset.univ
  let P := LinearMap.pi (fun x : Piece R → V =>
    LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (∑ i : Piece R, i.proj (x i)))
  refine ⟨L.comp P, fun S s => ?_⟩
  change L (fun x => density S (∑ i : Piece R, i.proj (x i))) = _
  simp only [density_prod s]
  exact h _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
