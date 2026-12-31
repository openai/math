module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Buds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine

/-!
# Color grouping and refinement of the word
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

open Mixed

variable {F K : GField} {p : ℕ} [Fact p.Prime]
variable (σ : F →+* Cp p) (τ : K →+* Cp p)

variable {σ τ} in
lemma readColor_res (le : F ≤ K)
    (ext : τ.comp (GField.incl le) = σ) (g : K.G) :
    (readColor τ g).comp (GField.incl le) = readColor σ (GField.res le g) := by
  subst σ
  rw [readColor,readColor,← map_inv]
  ext x
  exact congrArg τ (GField.incl_res le g⁻¹ x).symm

lemma word_group (m : ℤ × F.G →₀ ℕ)
    {s : Finset ℤ} (cover : ∀ i ∉ s, ∀ g, m (i,g) = 0) :
    word σ m = ∏ i ∈ s, ∏ g, seed σ (i,g) ^ m (i,g) := by
  classical

  rw [word,Finsupp.prod]
  have h : m.support ⊆ s ×ˢ Finset.univ := by
    rintro ⟨i,g⟩ hi
    exact Finset.mem_product.mpr ⟨by
      by_contra hn
      exact Finsupp.mem_support_iff.mp hi (cover _ hn _), Finset.mem_univ _⟩
  rw [Finset.prod_subset h, Finset.prod_product]
  intro z _ hz
  simp [Finsupp.notMem_support_iff.mp hz]

variable [BoxBranchAPI]

lemma seed_product (i : ℤ) :
    Associated (∏ g, seed σ (i,g))
      ((p : AinfOrder p F) - boxScale p (AinfOrder p F) ((p:ℚ)^i)) := by
  simpa only [bud, Set.Finite.toFinset_univ] using bud_univ σ i

variable {σ τ}

lemma seed_extension (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    (i : ℤ) (g : F.G) [Fintype {h // GField.res le h = g}] :
    Associated (∏ h : {h // GField.res le h = g}, seed τ (i,h.1))
      (AinfOrder.map p (GField.incl le) (seed σ (i,g))) := by
  let e : {h // GField.res le h = g} ≃
      {ν : K →+* Cp p // ν.comp (GField.incl le) = readColor σ g} :=
    (Equiv.ofBijective _ (readColor_bijective τ)).subtypeEquiv fun h ↦ by
      change _ ↔ (readColor τ h).comp _ = _
      rw [readColor_res le ext,(readColor_bijective σ).injective.eq_iff]
  let := Fintype.ofEquiv _ e
  have a := BoxBranchAPI.extension (GField.incl le) (readColor σ g) (-i)
  rw [← Equiv.prod_comp e] at a
  exact a

lemma word_extension (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    (m : ℤ × F.G →₀ ℕ) (m' : ℤ × K.G →₀ ℕ)
    (eq : ∀ i h, m' (i,h) = m (i,GField.res le h)) :
    Associated (word τ m') (AinfOrder.map p (GField.incl le) (word σ m)) := by
  classical
  let s := m.support.image Prod.fst
  have cov : ∀ i ∉ s, ∀ g, m (i,g) = 0 := by
    intro i hi g
    by_contra hn
    exact hi (Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hn,rfl⟩)

  have cov' : ∀ i ∉ s, ∀ h, m' (i,h) = 0 :=
    fun i hi h ↦ (eq _ _).trans (cov i hi _)
  rw [word_group _ _ cov',word_group _ _ cov, map_prod]
  refine Associated.prod _ _ _ fun i _ ↦ ?_
  rw [← Fintype.prod_fiberwise (GField.res le), map_prod]
  refine Associated.prod _ _ _ fun g _ ↦ ?_
  have eq' (h : {h // GField.res le h = g}) : m' (i,h.1) = m (i,g) := by rw [eq,h.2]
  simp only [eq',Finset.prod_pow,map_pow]
  exact (seed_extension le ext i g).pow_pow

open Digit

lemma slotIdeal_refine (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    (X : Profile F.G) (v : ℕ → ℕ) (H : ℝ) (n : ℕ) (u : ℝ) :
    slotIdeal τ (refineSlot le X) v H n u = boxSlice p
      (AinfOrder.map p (GField.incl le)
        ((p : AinfOrder p F)^v n * word σ (rollN X p u n.factorial)))
      (roundDepth p n.factorial H u) := by
  rw [slotIdeal,map_mul,map_pow,map_natCast]
  have h := (Associated.refl ((p:AinfOrder p K)^v n)).mul_mul
    (word_extension le ext (rollN X p u n.factorial)
      (rollN (refineSlot le X) p u n.factorial) (fun _ _ ↦ rfl))
  simp only [boxSlice,boxPair,Ideal.span_insert]
  exact congrArg (· ⊔ _) (le_antisymm
    (Ideal.span_singleton_le_span_singleton.mpr h.symm.dvd)
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd))

lemma slotIdeal_extension (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    (X : Profile F.G) (v : ℕ → ℕ) (H : ℝ) (n : ℕ) (u : ℝ) :
    slotIdeal τ (refineSlot le X) v H n u =
      Ideal.map (AinfOrder.map p (GField.incl le)) (slotIdeal σ X v H n u) := by
  rw [slotIdeal_refine le ext, slotIdeal]
  simp only [boxSlice,boxPair,boxScale,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,
    AlgHom.commutes]

lemma Precise.refine {o : OrdFrame} {W : OrdFrame.Width o}
    (le : F ≤ K) (ext : τ.comp (GField.incl le) = σ)
    {X : Profile F.G} {v : ℕ → ℕ} {H}
    (hp : Precise W (slotIdeal σ X v H)) :
    Precise W (slotIdeal τ (refineSlot le X) v H) := by
  filter_upwards [hp] with n hn u hu
  rw [slotIdeal_extension le ext, ← map_natCast (AinfOrder.map p (GField.incl le))]
  exact Ideal.mem_map_of_mem _ (hn u hu)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
