module

public import OAI.AlgebraicGeometry.IdealSheaf.Stalk

/-!
# Gluing affine ideals from compatible stalks

On an affine open, take the sections whose germs lie in the prescribed stalk ideals.
Clearing denominators on a finite subcover shows that these ideals localize along
basic opens. This gives a quasi-coherent ideal with the required restrictions.
-/

noncomputable section

universe u

namespace OAI.AlgebraicGeometry.IdealSheaf

open CategoryTheory _root_.AlgebraicGeometry
open scoped Topology

variable {X : Scheme.{u}}

private abbrev germ {U : X.Opens} {x : X} (hx : x ∈ U) : Γ(X, U) →+* X.presheaf.stalk x :=
  (X.presheaf.germ _ _ hx).hom

private abbrev res {V U : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private lemma germ_res {V U : X.Opens} {x : X} (h : V ≤ U) (hx : x ∈ V) (s : Γ(X, U)) :
    germ hx (res h s) = germ (h hx) s :=
  X.presheaf.germ_res_apply (homOfLE h) x hx s

variable (J : ∀ x, Ideal (X.presheaf.stalk x))

private def sections (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ x, ⨅ hx : x ∈ U, (J x).comap (germ hx)

private lemma mem_sections {U : X.Opens} {s : Γ(X, U)} :
    s ∈ sections J U ↔ ∀ (x : X) (hx : x ∈ U), germ hx s ∈ J x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

private def Realizes {U : X.Opens} (I : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), I.map (germ hx) = J x

variable {J}

private lemma Realizes.map {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    {V : X.Opens} (h : V ≤ U) : Realizes J (I.map (res h)) := by
  intro x hx
  have : (germ hx).comp (res h) = germ (h hx) := RingHom.ext (germ_res h hx)
  rw [Ideal.map_map, this, hI]

private lemma Realizes.sections_eq {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) : sections J U = I := by
  ext s
  rw [mem_sections, hU.mem_ideal_iff]
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [← hI x hx]

/-- On an affine open where the family is realized: clear denominators. -/
private lemma Realizes.clear {U : X.Opens} {I : Ideal Γ(X, U)} (hI : Realizes J I)
    (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, ∀ (x : X) (hx : x ∈ U), germ hx (f ^ n * s) ∈ J x := by
  have hs : res (X.basicOpen_le f) s ∈ I.map (res (X.basicOpen_le f)) := by
    rw [← (hI.map (X.basicOpen_le f)).sections_eq (hU.basicOpen f), mem_sections]
    intro x hx
    rw [germ_res]
    exact h x hx
  have := hU.isLocalization_basicOpen f
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers f) Γ(X, X.basicOpen f) I s).mp hs
  exact ⟨n, fun x hx ↦ (hI x hx).le (Ideal.mem_map_of_mem _ hn)⟩

private def Local (J : ∀ x, Ideal (X.presheaf.stalk x)) : Prop :=
  ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧ ∃ I : Ideal Γ(X, U), Realizes J I

/-- Uniform denominator clearing by compactness. -/
private lemma Local.clear (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ X.basicOpen f), germ (X.basicOpen_le f hx) s ∈ J x) :
    ∃ n : ℕ, f ^ n * s ∈ sections J U := by
  suffices ∃ n : ℕ, ∀ x ∈ (U : Set X), ∀ hx : x ∈ U, germ hx (f ^ n * s) ∈ J x by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, (mem_sections J).mpr (fun x hx ↦ hn x hx hx)⟩
  refine hU.isCompact.induction_on ⟨0, fun _ hx ↦ hx.elim⟩ ?_ ?_ ?_
  · rintro _ _ hle ⟨n, hn⟩
    exact ⟨n, fun x hx ↦ hn x (hle hx)⟩
  · rintro _ _ ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rintro x (hx | hx) hx'
    · rw [add_comm, pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hn x hx hx')
    · rw [pow_add, mul_assoc, map_mul]
      exact Ideal.mul_mem_left _ _ (hm x hx hx')
  · intro x hx
    obtain ⟨W, hxW, I, hI⟩ := hJ x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (U ⊓ W : X.Opens) from ⟨hx, hxW⟩) (U ⊓ W).isOpen
    have h₁ : V ≤ U := fun _ h' ↦ (hle h').1
    have h₂ : V ≤ W := fun _ h' ↦ (hle h').2
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hxV), ?_⟩
    obtain ⟨n, hn⟩ := (hI.map h₂).clear hV (res h₁ f) (res h₁ s) fun y hy ↦ by
      rw [germ_res]
      exact h y (X.basicOpen_restrict (homOfLE h₁) f hy)
    refine ⟨n, fun y hy hy' ↦ ?_⟩
    rw [← germ_res h₁ hy, map_mul (res h₁), map_pow]
    exact hn y hy

private lemma Local.map_sections (hJ : Local J)
    {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    (sections J U).map (res (X.basicOpen_le f)) = sections J (X.basicOpen f) := by
  apply le_antisymm
  · refine Ideal.map_le_iff_le_comap.mpr fun s hs ↦ ?_
    rw [Ideal.mem_comap, mem_sections]
    intro x hx
    rw [germ_res]
    exact (mem_sections J).mp hs x _
  · intro t ht
    have := hU.isLocalization_basicOpen f
    obtain ⟨s, d, rfl⟩ := IsLocalization.exists_mk'_eq (.powers f) t
    have hs : res (X.basicOpen_le f) s ∈ sections J (X.basicOpen f) := by
      change algebraMap _ _ s ∈ _
      rw [← IsLocalization.mk'_spec' _ s d]
      exact Ideal.mul_mem_left _ _ ht
    obtain ⟨n, hn⟩ := hJ.clear hU f s fun x hx ↦ by
      rw [← germ_res (X.basicOpen_le f) hx]
      exact (mem_sections J).mp hs x hx
    exact (IsLocalization.mk'_mem_map_algebraMap_iff _ _ _ _ _).mpr ⟨_, ⟨n, rfl⟩, hn⟩

/-- Compatible ideals on an affine cover glue. -/
public theorem exists_of_stalks_agree {ι : Type*} (U : ι → X.affineOpens)
    (cov : ∀ x : X, ∃ i, x ∈ (U i).1)
    (I : ∀ i, Ideal Γ(X, U i))
    (compatible : ∀ i j (x : X) (hi : x ∈ (U i).1) (hj : x ∈ (U j).1),
      (I i).map (X.presheaf.germ _ _ hi).hom = (I j).map (X.presheaf.germ _ _ hj).hom) :
    ∃ J : X.IdealSheafData, ∀ i, J.ideal (U i) = I i := by
  choose idx hidx using cov
  let P (x : X) := (I (idx x)).map (germ (hidx x))
  have hI (i : ι) : Realizes P (I i) := fun x hx ↦ compatible i _ x hx _
  have hP : Local P := fun x ↦ ⟨_, hidx x, _, hI (idx x)⟩
  refine ⟨{
    ideal := fun V ↦ sections P V.1
    map_ideal_basicOpen := fun V ↦ hP.map_sections V.2
  }, fun i ↦ (hI i).sections_eq (U i).2⟩

end OAI.AlgebraicGeometry.IdealSheaf
