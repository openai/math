module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Basic
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Simple systems via a greedy construction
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

/-- A simple system packaged with the key properties from the construction. -/
structure Base (R : Finset V) where
  roots : Roots R
  simple : Finset V
  sub : simple ⊆ R
  pair : ∀ ⦃α β⦄, α ∈ simple → β ∈ simple → α ≠ β → ⟪α, β⟫ ≤ 0
  h : V
  pos : ∀ α ∈ simple, 0 < ⟪α, h⟫
  induction : ∀ P : V → Prop, (∀ α ∈ simple, P α) →
    (∀ α ∈ simple, ∀ β ∈ R, P β → P (refl α β)) → ∀ β ∈ R, P β

lemma Roots.regular (r : Roots R) : ∃ h, ∀ α ∈ R, ⟪α, h⟫ ≠ 0 := by
  obtain ⟨h, _, hp⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (span R) (fun α : R => innerₛₗ ℝ α.val)
    (fun α => ⟨α.val, mem_span α.property,
      (real_inner_self_pos.mpr (r.ne α.property)).ne'⟩)
  exact ⟨h, fun α ha => hp ⟨α, ha⟩⟩

lemma cart_smul (α x : V) (s : ℝ) : cart α (s • x) = s * cart α x := by
  rw [cart, cart, real_inner_smul_right]
  ring

lemma Reduced.not_small (red : Reduced R) (r : Roots R) (ha : α ∈ R)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) : s • α ∉ R := by
  intro hb
  obtain ⟨z, hz⟩ := r.integral ha hb
  rw [cart_smul, r.double ha] at hz
  have l : (0 : ℝ) < z := by linarith
  have u : (z : ℝ) < 2 := by linarith
  norm_cast at l u
  obtain rfl : z = 1 := by omega
  apply red _ hb
  rw [smul_smul, mul_comm, hz]
  simpa

lemma Reduced.strict (red : Reduced R) (r : Roots R)
    (ha : α ∈ R) (hb : β ∈ R) (ne : α ≠ β) :
    ⟪α, β⟫ / (‖α‖ * ‖β‖) < 1 := by
  refine lt_of_le_of_ne ((le_abs_self _).trans
    (abs_real_inner_div_norm_mul_norm_le_one _ _)) (fun he => ?_)
  obtain ⟨_, s, hs, rfl⟩ := (real_inner_div_norm_mul_norm_eq_one_iff _ _).mp he
  rcases lt_trichotomy s 1 with h | rfl | h
  · exact red.not_small r ha hs h hb
  · exact ne (one_smul _ _).symm
  · apply red.not_small r hb (inv_pos.mpr hs) (inv_lt_one_of_one_lt₀ h)
    simpa [inv_smul_smul₀ hs.ne']

private lemma Reduced.drop (red : Reduced R) (r : Roots R)
    (ha : α ∈ R) (hb : β ∈ R) (ne : α ≠ β)
    (p : 0 < ⟪α, x⟫) (q : 0 < ⟪α, β⟫)
    (le : ⟪α, x⟫ / ‖α‖ ≤ ⟪β, x⟫ / ‖β‖) :
    |⟪refl α β, x⟫| < ⟪β, x⟫ := by
  have a := norm_pos_iff.mpr (r.ne ha)
  have b := norm_pos_iff.mpr (r.ne hb)
  rw [refl_apply, inner_sub_left, real_inner_smul_left, cart,
    real_inner_self_eq_norm_sq, abs_lt]
  have st := red.strict r ha hb ne
  field_simp at st le ⊢
  constructor
  · linarith only [mul_lt_mul_of_pos_right st p, mul_le_mul_of_nonneg_right le a.le]
  · linarith only [mul_pos p q]

private lemma greedy (t : V → ℝ) (S : Finset V) :
    ∃ T ⊆ S, (∀ ⦃α β⦄, α ∈ T → β ∈ T → α ≠ β → ⟪α, β⟫ ≤ 0) ∧
      ∀ β ∈ S, β ∉ T → ∃ α ∈ T, 0 < ⟪α, β⟫ ∧ t α ≤ t β := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨_, subset_rfl, by simp⟩
    obtain ⟨x, hx, m⟩ := S.exists_max_image t h
    obtain ⟨T, hs, pair, ex⟩ := ih _ (Finset.erase_ssubset hx)
    have sub := hs.trans (Finset.erase_subset _ _)
    by_cases q : ∃ α ∈ T, 0 < ⟪α, x⟫
    · refine ⟨T, sub, pair, fun β hb hn => ?_⟩
      by_cases ne : β = x
      · subst β
        obtain ⟨α, ha, p⟩ := q
        exact ⟨α, ha, p, m α (sub ha)⟩
      · exact ex _ (Finset.mem_erase.mpr ⟨ne, hb⟩) hn
    push Not at q
    refine ⟨insert x T, Finset.insert_subset hx sub, ?_, ?_⟩
    · simp only [Finset.mem_insert]
      rintro α β (rfl | ha) (rfl | hb) ne
      · contradiction
      · rw [real_inner_comm]; exact q _ hb
      · exact q _ ha
      · exact pair ha hb ne
    · intro β hb hn
      rw [Finset.mem_insert, not_or] at hn
      obtain ⟨α, ha, hα⟩ := ex β (Finset.mem_erase.mpr ⟨hn.1, hb⟩) hn.2
      exact ⟨α, Finset.mem_insert_of_mem ha, hα⟩

lemma Reduced.base (red : Reduced R) (r : Roots R) : Nonempty (Base R) := by
  obtain ⟨h, reg⟩ := r.regular
  obtain ⟨T, hs, pair, ex⟩ :=
    greedy (fun α => ⟪α, h⟫ / ‖α‖) (R.filter fun α => 0 < ⟪α, h⟫)
  have sub : T ⊆ R := hs.trans (Finset.filter_subset ..)
  have pos : ∀ α ∈ T, 0 < ⟪α, h⟫ := fun _ ha => (Finset.mem_filter.mp (hs ha)).2
  refine ⟨⟨r, T, sub, pair, h, pos, ?_⟩⟩
  intro P init step
  by_contra! hn
  obtain ⟨y, hy, hn⟩ := hn
  obtain ⟨x, hx, low⟩ := (R.filter fun x => ¬P x).exists_min_image
    (fun x => |⟪x, h⟫|) ⟨y, Finset.mem_filter.mpr ⟨hy, hn⟩⟩
  obtain ⟨hx, bad⟩ := Finset.mem_filter.mp hx
  obtain ⟨β, hb, p, e⟩ : ∃ β ∈ R, 0 < ⟪β, h⟫ ∧ (β = x ∨ β = -x) := by
    rcases (reg x hx).lt_or_gt with n | p
    · exact ⟨_, r.neg hx, by rw [inner_neg_left]; exact neg_pos.mpr n, .inr rfl⟩
    · exact ⟨_, hx, p, .inl rfl⟩
  have hnt : β ∉ T := by
    intro ht
    apply bad
    rcases e with rfl | rfl
    · exact init _ ht
    · simpa using step _ ht _ hb (init _ ht)
  obtain ⟨α, ha, q, le⟩ := ex β (Finset.mem_filter.mpr ⟨hb, p⟩) hnt
  have ne : α ≠ β := by rintro rfl; contradiction
  have lt := (red.drop r (sub ha) hb ne (pos α ha) q le).trans_le (le_abs_self _)
  have lt' : |⟪refl α x, h⟫| < |⟪x, h⟫| := by
    rcases e with rfl | rfl
    · exact lt
    · simpa using lt
  have m := r.reflect (sub ha) hx
  apply lt'.not_ge
  refine low _ (Finset.mem_filter.mpr ⟨m, fun hp => bad ?_⟩)
  simpa using step α ha _ m hp

namespace Base
variable (b : Base R)

/-- Form a linear combination of simples. -/
def vector : (b.simple → ℝ) →ₗ[ℝ] V where
  toFun c := ∑ i, c i • i.val
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

lemma vector_mem (c : b.simple → ℝ) : b.vector c ∈ span R :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (mem_span (b.sub i.property)))

lemma inner_vector (x : V) (c : b.simple → ℝ) :
    ⟪x, b.vector c⟫ = ∑ i, c i * ⟪x, i.val⟫ := by
  simp [vector, inner_sum, real_inner_smul_right]

def gram : (b.simple → ℝ) →ₗ[ℝ] (b.simple → ℝ) :=
  LinearMap.pi (fun i => (innerₛₗ ℝ i.val).comp b.vector)

lemma gram_apply (c : b.simple → ℝ) (i : b.simple) :
    b.gram c i = ⟪i.val, b.vector c⟫ := rfl

/-- Inverse positivity, using the nonpositive off-diagonals and strictly
positive height. -/
lemma nonneg {c : b.simple → ℝ} (h : 0 ≤ b.gram c) : 0 ≤ c := by
  intro i
  by_contra! hi
  change c i < 0 at hi
  let d (i : b.simple) := min (c i) 0
  have hs : ⟪b.h, b.vector d⟫ < 0 := by
    have p (j : b.simple) : 0 < ⟪b.h, j.val⟫ := by
      rw [real_inner_comm]; exact b.pos _ j.property
    rw [inner_vector]
    exact Finset.sum_neg'
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (min_le_right ..) (p j).le)
      ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos
        ((min_le_left _ _).trans_lt hi) (p i)⟩
  have hv : b.vector d ≠ 0 := by intro e; simp [e] at hs
  apply (real_inner_self_pos.mpr hv).not_ge
  rw [inner_vector]
  apply Finset.sum_nonpos
  intro j _
  rcases le_total 0 (c j) with ge | le
  · rw [show d j = 0 from min_eq_right ge, zero_mul]
  apply mul_nonpos_of_nonpos_of_nonneg (min_le_right ..)
  rw [real_inner_comm]
  apply le_trans (h j)
  rw [gram_apply, inner_vector, inner_vector]
  apply Finset.sum_le_sum
  intro k _
  by_cases f : j = k
  · subst k; rw [show d j = c j from min_eq_left le]
  exact mul_le_mul_of_nonpos_right (min_le_left ..)
    (b.pair j.property k.property (Subtype.coe_injective.ne f))

lemma gram_order {c d : b.simple → ℝ} (h : b.gram c ≤ b.gram d) : c ≤ d :=
  sub_nonneg.mp (b.nonneg (by rw [map_sub]; exact sub_nonneg.mpr h))

lemma gram_injective : Function.Injective b.gram :=
  fun _ _ e => le_antisymm (b.gram_order e.le) (b.gram_order e.ge)

lemma gram_surjective : Function.Surjective b.gram :=
  LinearMap.injective_iff_surjective.mp b.gram_injective

lemma li : LinearIndependent ℝ (fun i : b.simple => i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have e : b.gram c = b.gram 0 := by
    ext j
    rw [gram_apply, gram_apply, show b.vector c = 0 from h, map_zero]
  exact congrFun (b.gram_injective e) i

/-! ### Root lattice -/

lemma lattice_le (X : AddSubgroup V) (h : ∀ α ∈ b.simple, α ∈ X) : lattice R ≤ X := by
  refine (AddSubgroup.closure_le _).mpr (b.induction (fun α => α ∈ X) h ?_ · ·)
  intro α ha β hb hyp
  obtain ⟨z, hz⟩ := b.roots.integral (b.sub ha) hb
  rw [refl_apply, hz, Int.cast_smul_eq_zsmul]
  exact X.sub_mem hyp (X.zsmul_mem (h _ ha) _)

end Base

lemma lattice_stable (h : ∀ α ∈ R, g α ∈ R) (hx : x ∈ lattice R) :
    g x ∈ lattice R := by
  let X := (lattice R).comap g.toLinearEquiv.toLinearMap.toAddMonoidHom
  exact (AddSubgroup.closure_le X).mpr (fun α ha => mem_lattice (h α ha)) hx

def Z : Subring ℝ := (Int.castRingHom ℝ).range

lemma mem_Z {x : ℝ} : x ∈ Z ↔ ∃ z : ℤ, x = z :=
  ⟨fun ⟨z, e⟩ => ⟨z, e.symm⟩, fun ⟨z, e⟩ => ⟨z, e.symm⟩⟩

lemma Base.integral (b : Base R) (v : V) (s : ℝ)
    (h : ∀ α ∈ b.simple, ⟪α, v⟫ / s ∈ Z) (hx : x ∈ lattice R) :
    ⟪x, v⟫ / s ∈ Z :=
  b.lattice_le
    (Z.toAddSubgroup.comap (show V →+ ℝ from
      { toFun := fun y => ⟪y, v⟫ / s
        map_add' := by simp [inner_add_left, add_div]
        map_zero' := by simp }))
    h hx

lemma Reduced.primitive (red : Reduced R) (r : Roots R)
    (ha : α ∈ R) {t : ℝ} (h : t • α ∈ lattice R) : t ∈ Z := by
  obtain ⟨b⟩ := red.base r
  refine b.induction (fun α => t • α ∈ lattice R → t ∈ Z) ?_ ?_ α ha h
  · intro α' ha' hh
    obtain ⟨c, hc⟩ := b.gram_surjective (fun _ => 1)
    have e (β) (hb : β ∈ b.simple) : ⟪β, b.vector c⟫ = 1 := congrFun hc ⟨β, hb⟩
    have p := b.integral (b.vector c) 1
      (fun β hb => by rw [e β hb, div_one]; exact Z.one_mem) hh
    rwa [real_inner_smul_left, e _ ha', div_one, mul_one] at p
  · intro β hb γ _ ih hh
    apply ih
    simpa using lattice_stable (fun _ => r.reflect (b.sub hb)) hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
