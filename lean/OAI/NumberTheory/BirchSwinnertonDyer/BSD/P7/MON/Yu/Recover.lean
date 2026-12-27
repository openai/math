module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Compare

/-!
# Integral patching and root data recovery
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

variable [FiniteDimensional ℝ V]

namespace Patch
variable (p : Patch Γ R) {i : Piece R} {y : V}

/-- Coordinates remaining after projecting on all pieces. -/
def rest (R : Finset V) : V →ₗ[ℝ] V :=
  LinearMap.id - ∑ i : Piece R, i.proj

lemma rest_apply (R : Finset V) (x : V) :
    rest R x = x - ∑ i : Piece R, i.proj x := by simp [rest, LinearMap.sum_apply]

lemma proj_rest (i : Piece R) (x : V) : i.proj (rest R x) = 0 := by
  rw [rest_apply, map_sub, map_sum, Finset.sum_eq_single i]
  · rw [i.proj_same (i.proj_mem x), sub_self]
  · exact fun j _ n => i.proj_diff n.symm (j.proj_mem x)
  · simp

lemma dot (hx : x ∈ span i.val) (y : V) : ⟪x, y⟫ = ⟪x, i.proj y⟫ := by
  have h := i.proj_sub y _ hx
  rwa [inner_sub_right, sub_eq_zero] at h

lemma expand (R : Finset V) (x y : V) :
    ⟪x, y⟫ = ⟪rest R x, rest R y⟫ + ∑ i : Piece R, ⟪i.proj x, i.proj y⟫ := by
  have z (i : Piece R) : ⟪rest R x, i.proj y⟫ = 0 := by
    rw [real_inner_comm, dot (i.proj_mem y), proj_rest, inner_zero_right]
  rw [rest_apply R y, inner_sub_right, inner_sum, Finset.sum_eq_zero (fun i _ => z i), sub_zero]
  rw [rest_apply R x, inner_sub_left, sum_inner,
    Finset.sum_congr rfl (fun i _ => dot (i.proj_mem x) y), sub_add_cancel]

def map : V →ₗ[ℝ] V :=
  rest R + ∑ i : Piece R, (p.g i).toLinearEquiv.toLinearMap.comp i.proj

lemma map_apply (x : V) : p.map x = rest R x + ∑ i : Piece R, p.g i (i.proj x) := by
  simp [map, LinearMap.sum_apply]

lemma proj (x : V) (i : Piece R) : (p.σ i).proj (p.map x) = p.g i (i.proj x) := by
  have m (j : Piece R) : p.g j (j.proj x) ∈ span (p.σ j).val := by
    rw [← p.move, span_act]
    exact ⟨_, j.proj_mem x, rfl⟩
  rw [map_apply, map_add, _root_.map_sum, proj_rest, zero_add, Finset.sum_eq_single i]
  · exact Piece.proj_same (m i)
  · exact fun j _ n => Piece.proj_diff (p.σ.injective.ne n.symm) (m j)
  · simp

lemma same_rest (x : V) : rest R (p.map x) = rest R x := by
  rw [rest_apply, ← Equiv.sum_comp p.σ (fun i => i.proj (p.map x))]
  simp only [p.proj]
  rw [map_apply, add_sub_cancel_right]

lemma inner (x y : V) : ⟪p.map x, p.map y⟫ = ⟪x, y⟫ := by
  symm
  rw [expand R, expand R (p.map x), same_rest, same_rest]
  congr 1
  exact Fintype.sum_equiv p.σ _ _ (fun i => by rw [proj, proj, LinearIsometryEquiv.inner_map_map])

/-- Independent component actions, identity on the common orthogonal. -/
def patch : V ≃ₗᵢ[ℝ] V :=
  let f := p.map.isometryOfInner p.inner
  LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective (f := p.map)).mp f.injective)

lemma patch_apply (x : V) :
    p.patch x = x + ∑ i : Piece R, (p.g i (i.proj x) - i.proj x) := by
  change p.map x = _
  rw [map_apply, rest_apply, Finset.sum_sub_distrib]
  abel

lemma patch_piece (hx : x ∈ span i.val) : p.patch x = p.g i x := by
  rw [patch_apply, Finset.sum_eq_single i]
  · rw [i.proj_same hx, add_sub_cancel]
  · intro j _ n
    rw [j.proj_diff n hx, map_zero, sub_self]
  · simp

lemma patch_orth (hx : x ∈ (span R)ᗮ) : p.patch x = x := by
  rw [patch_apply, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [i.proj_zero (fun _ h => hx _ (span_mono i.property.sub h)), map_zero, sub_self]

lemma carries (s : S ⊆ R) (t : T ⊆ R)
    (m : ∀ i, act (p.g i) (S ∩ i.val) = T ∩ (p.σ i).val) :
    p.patch α ∈ T ↔ α ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := piece (t h)
    obtain ⟨i, rfl⟩ := p.σ.surjective j
    obtain ⟨x, hx, e⟩ := mem_act.mp ((m i).symm ▸ Finset.mem_inter.mpr ⟨h, hj⟩)
    obtain ⟨xs, xi⟩ := Finset.mem_inter.mp hx
    rw [← p.patch_piece (mem_span xi)] at e
    exact p.patch.injective e ▸ xs
  · intro h
    obtain ⟨i, hi⟩ := piece (s h)
    rw [p.patch_piece (mem_span hi)]
    exact (Finset.mem_inter.mp ((m i) ▸ apply_mem_act.mpr (Finset.mem_inter.mpr ⟨h, hi⟩))).1

lemma diff_weyl (x : V) (hg : g ∈ W i.val) : g (i.proj x) - i.proj x = g x - x := by
  have h := weyl_fixed hg (i.proj_sub x)
  rw [map_sub] at h
  exact (sub_eq_sub_iff_sub_eq_sub.mp h).symm

lemma lattice (r : Roots R) (int : Integral X R) (st : ∀ g ∈ Γ, ∀ x ∈ X, g x ∈ X) :
    p.patch x ∈ X ↔ x ∈ X := by
  have step {i : Piece R} {x} (hx : x ∈ X) {g} (hg : g ∈ Γ)
      (w : Reduced i.val → g ∈ W i.val) : g (i.proj x) - i.proj x ∈ X := by
    by_cases red : Reduced i.val
    · rw [diff_weyl x (w red)]
      exact X.sub_mem (st _ hg _ hx) hx
    · obtain ⟨v, b⟩ := bc_wheel (i.roots r) i.property.irred red
      have m : i.proj x ∈ X := v.splits b
        ⟨fun _ h => int.character (i.property.sub h), fun _ _ h => int.integral (i.property.sub h)⟩ hx
      exact X.sub_mem (st _ hg _ m) m
  constructor
  · intro h
    refine (X.add_mem_cancel_right ?_).mp ((p.patch_apply x) ▸ h)
    apply X.sum_mem
    intro i _
    have m (red : Reduced (p.σ i).val) : (p.g i)⁻¹ ∈ W (p.σ i).val := by
      have e := p.σ.injective (p.fix _ red)
      rw [e]
      exact (W i.val).inv_mem (p.fixed i e)
    have ji := step h (Γ.inv_mem (p.mem i)) m
    rw [show p.patch x = p.map x from rfl, proj] at ji
    simpa using X.neg_mem ji
  · intro hx
    rw [patch_apply]
    exact X.add_mem hx (X.sum_mem fun i _ => step hx (p.mem i) fun red => p.fixed i (p.fix i red))

lemma member (fixed : FixedBC Γ R) : p.patch ∈ Γ := by
  have eq (i : Piece R) : p.σ i = i := by
    by_cases red : Reduced i.val
    · exact p.fix i red
    exact Subtype.ext ((p.move i).symm.trans (fixed _ i.property red _ (p.mem i)))
  have w (i) := p.fixed i (eq i)
  let d (i : Piece R) x := p.g i (i.proj x) - i.proj x
  have m (i : Piece R) (x) : d i x ∈ span i.val := by
    refine Submodule.sub_mem _ ?_ (i.proj_mem x)
    suffices p.g i (i.proj x) ∈ span (act (p.g i) i.val) by rwa [p.move, eq] at this
    rw [span_act]
    exact ⟨_, i.proj_mem x, rfl⟩
  have build (s : Finset (Piece R)) : ∃ g ∈ Γ, ∀ x, g x = x + ∑ i ∈ s, d i x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Γ.one_mem, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, a⟩ := ih
      refine ⟨_, Γ.mul_mem (p.mem i) hg, fun x => ?_⟩
      change p.g i (g x) = _
      rw [a, map_add, Finset.sum_insert hi, ← add_assoc, show d i x = _ from diff_weyl x (w i),
        add_sub_cancel]
      rw [weyl_fixed (w i) ((span i.val)ᗮ.sum_mem (fun j hj =>
        Piece.orth (show i ≠ j from by rintro rfl; contradiction) (m j x)))]
  obtain ⟨g, hg, a⟩ := build Finset.univ
  rwa [show p.patch = g by ext x; rw [a]; exact p.patch_apply x]

end Patch

variable [Fintype Γ]

lemma Ambient.recover (e : Ambient Γ R) (int : Integral X R) (st : ∀ g ∈ Γ, ∀ x ∈ X, g x ∈ X)
    (s : Full R S) (t : Full R T) {c : ℝ} (hc : c ≠ 0)
    (h : pool Γ (density S) = c • pool Γ (density T)) :
    ∃ f : V ≃ₗᵢ[ℝ] V,
      (∀ α, f α ∈ T ↔ α ∈ S) ∧ (∀ x, f x ∈ X ↔ x ∈ X) ∧
      (∃ g ∈ Γ, ∀ x ∈ (span S)ᗮ, f x = g x) ∧
      (FixedBC Γ R → f ∈ Γ) := by
  obtain ⟨g, hg, m⟩ := match_reduced e s t h
  have u := e.full t hg
  obtain ⟨p, q⟩ := make_patch e s u hc (by rwa [pool_act hg]) m
  have ig := Γ.inv_mem hg
  refine ⟨g⁻¹ * p.patch, fun α => ?_, fun x => ?_, ⟨_, ig, ?_⟩, fun k => Γ.mul_mem ig (p.member k)⟩
  · rw [← p.carries s.sub u.sub q, ← apply_mem_act (g := g)]
    simp
  · rw [← p.lattice (x := x) e.roots int st]
    exact ⟨fun hx => by simpa using st _ hg _ hx, st _ ig _⟩
  · rw [s.spans]
    intro x hx
    simp [p.patch_orth hx]

section
omit [FiniteDimensional ℝ V]

lemma mem_envelope : α ∈ envelope Γ S T ↔ ∃ g ∈ Γ, ∃ x ∈ S ∪ T, g x = α := by
  simp [envelope, mem_act]

lemma envelope_ambient (st : ∀ g ∈ Γ, ∀ x ∈ X, g x ∈ X)
    (s : Input Γ X S) (t : Input Γ X T) (eq : span S = span T)
    (stable : ∀ g ∈ Γ, ∀ x ∈ span S, g x ∈ span S) :
    Ambient Γ (envelope Γ S T) ∧ Integral X (envelope Γ S T) ∧
      Full (envelope Γ S T) S ∧ Full (envelope Γ S T) T := by
  let R := envelope Γ S T
  have sub : S ∪ T ⊆ R := fun α h => mem_envelope.mpr ⟨1, Γ.one_mem, α, h, rfl⟩
  have u : S ⊆ R := Finset.subset_union_left.trans sub
  have v : T ⊆ R := Finset.subset_union_right.trans sub
  have stableR {g} (hg : g ∈ Γ) {α} (ha : α ∈ R) : g α ∈ R := by
    obtain ⟨f, hf, x, hx, rfl⟩ := mem_envelope.mp ha
    exact mem_envelope.mpr ⟨_, Γ.mul_mem hg hf, x, hx, rfl⟩
  have all {α} (ha : α ∈ R) : α ≠ 0 ∧ refl α ∈ Γ ∧ α ∈ X ∧ α ∈ span S ∧
      ∀ x ∈ X, ∃ z : ℤ, cart α x = z := by
    obtain ⟨g, hg, β, hb, rfl⟩ := mem_envelope.mp ha
    obtain ⟨U, h, he, b⟩ : ∃ U, Input Γ X U ∧ span S = span U ∧ β ∈ U :=
      (Finset.mem_union.mp hb).elim (⟨_, s, rfl, ·⟩) (⟨_, t, eq, ·⟩)
    rw [refl_map_eq]
    have ig := Γ.inv_mem hg
    refine ⟨by simpa using h.ne b, Γ.mul_mem (Γ.mul_mem hg (h.refl_mem b)) ig,
      st _ hg _ (h.character b), stable _ hg _ (by rw [he]; exact mem_span b), fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := g.surjective x
    rw [cart_map]
    exact h.integral b (by simpa using st _ ig _ hx)
  have spanR := le_antisymm (span_mono u) (Submodule.span_le.mpr fun _ h => (all h).2.2.2.1)
  have int : Integral X R := ⟨fun _ h => (all h).2.2.1, fun _ _ h => (all h).2.2.2.2 _⟩
  have r : Roots R := ⟨fun _ h => (all h).1, fun _ _ h => stableR (all h).2.1,
    fun _ _ a b => int.integral a (int.character b)⟩
  refine ⟨⟨r, ?_, ?_⟩, int, ⟨u, spanR, s.roots, s.red⟩,
    ⟨v, eq.symm.trans spanR, t.roots, t.red⟩⟩
  · intro g hg
    apply Finset.eq_of_subset_of_card_le _ (by simp [act])
    intro α ha
    obtain ⟨β, hb, rfl⟩ := mem_act.mp ha
    exact stableR hg hb
  · rw [W, Subgroup.closure_le]
    rintro _ ⟨α, h, rfl⟩
    exact (all h).2.1

lemma envelope_reduced (s : Input Γ X S) (t : Input Γ X T) (eq : lattice S = lattice T)
    (stable : ∀ g ∈ Γ, ∀ x ∈ lattice S, g x ∈ lattice S) :
    Reduced (envelope Γ S T) := by
  intro α ha db
  have ax : α ∈ lattice S := by
    obtain ⟨g, hg, β, hb, rfl⟩ := mem_envelope.mp ha
    apply stable g hg
    rcases Finset.mem_union.mp hb with l | r
    · exact mem_lattice l
    · rw [eq]; exact mem_lattice r
  obtain ⟨g, hg, β, hb, e⟩ := mem_envelope.mp db
  have h : (2 : ℝ)⁻¹ • β ∈ lattice S := by
    have l : α = g ((2 : ℝ)⁻¹ • β) := by rw [map_smul, e, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [l] at ax
    simpa using stable _ (Γ.inv_mem hg) _ ax
  have p : (2 : ℝ)⁻¹ ∈ Z := by
    rcases Finset.mem_union.mp hb with l | r
    · exact s.red.primitive s.roots l h
    · rw [eq] at h; exact t.red.primitive t.roots r h
  obtain ⟨z, hz⟩ := mem_Z.mp p
  have : (1 : ℤ) = 2 * z := by exact_mod_cast show (1 : ℝ) = 2 * z from by rw [← hz]; norm_num
  omega

lemma pool_apply (S : Finset V) (x : V) :
    pool Γ (density S) x = ∑ g : Γ, density S (g.val x) :=
  Equiv.sum_comp (Equiv.inv Γ) (fun g => density S (g.val x))

end

theorem match_envelope (hx : ∀ g ∈ Γ, ∀ x ∈ X, g x ∈ X)
    (hr : Input Γ X R) (hs : Input Γ X S)
    (he : span R = span S) (hst : ∀ g ∈ Γ, ∀ x ∈ span R, g x ∈ span R)
    {c : ℝ} (hc : 0 < c)
    (law : ∀ x, (∑ g : Γ, density R (g.val x)) = c * ∑ g : Γ, density S (g.val x)) :
    ∃ f : V ≃ₗᵢ[ℝ] V,
      (∀ α, f α ∈ S ↔ α ∈ R) ∧ (∀ x, f x ∈ X ↔ x ∈ X) ∧
      (∃ g ∈ Γ, ∀ x ∈ (span R)ᗮ, f x = g x) ∧
      (FixedBC Γ (envelope Γ R S) → f ∈ Γ) ∧
      (lattice R = lattice S → (∀ g ∈ Γ, ∀ x ∈ lattice R, g x ∈ lattice R) → f ∈ Γ) := by
  obtain ⟨e, int, r, s⟩ := envelope_ambient hx hr hs he hst
  have h : pool Γ (density R) = c • pool Γ (density S) := by
    ext x
    rw [Pi.smul_apply, pool_apply, pool_apply]
    exact law x
  obtain ⟨f, a, b, o, fixed⟩ := e.recover int hx r s hc.ne' h
  refine ⟨f, a, b, o, fixed, fun eq stable => fixed ?_⟩
  intro C component bc
  exact (bc (fun _ l r =>
    envelope_reduced hr hs eq stable _ (component.sub l) (component.sub r))).elim

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
