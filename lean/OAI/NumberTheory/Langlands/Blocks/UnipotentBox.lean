module

public import OAI.NumberTheory.Langlands.Blocks.Unipotent

/-!
# Fundamental domains in unipotent coordinates

A (strict) fundamental domain for translations of additive scalars gives a
fundamental domain for left translations in the unipotent group.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Blocks

variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R S : Type} [CommRing R] [CommRing S]

/-- Box in unipotent coordinates. -/
def unipotentBox (D : Set S) : Set (s.unipotent S) :=
  {g | ∀ p, s.unipotentEquiv g p ∈ D}

lemma unipotentBox_eq (D : Set S) :
    s.unipotentBox D = s.unipotentEquiv ⁻¹' (Set.univ.pi fun _ => D) := by
  ext; simp [unipotentBox, Set.mem_pi]

lemma isCompact_unipotentBox [TopologicalSpace S] [IsTopologicalRing S]
    {D : Set S} (hD : IsCompact D) : IsCompact (s.unipotentBox D) := by
  rw [unipotentBox_eq]
  exact s.unipotentHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ => hD)

variable (f : R →+* S) {D : Set S}

lemma exists_mul_mem_unipotentBox (hD : ∀ y, ∃ x, f x + y ∈ D)
    (g : s.unipotent S) :
    ∃ h, s.unipotentMap f h * g ∈ s.unipotentBox D := by
  suffices main : ∀ k : ℕ, ∃ h, ∀ p, s.gap p < k →
      s.unipotentEquiv (s.unipotentMap f h * g) p ∈ D by
    obtain ⟨h,hh⟩ := main n
    exact ⟨h, fun p => hh p ((Nat.sub_le _ _).trans_lt p.1.2.isLt)⟩
  choose x hx using hD
  intro k
  induction k with
  | zero => exact ⟨1, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨h,hh⟩ := ih
    let g' := s.unipotentMap f h * g
    let v := fun p => if s.gap p < k then 0 else x (s.unipotentEquiv g' p)
    let u := s.unipotentMap f (s.unipotentEquiv.symm v)
    have hu (q) : s.unipotentEquiv u q = f (v q) := by
      unfold u
      rw [unipotentEquiv_map, Equiv.apply_symm_apply]
    refine ⟨s.unipotentEquiv.symm v * h, fun p hp => ?_⟩
    rw [map_mul (s.unipotentMap f), mul_assoc]
    change s.unipotentEquiv (u * g') p ∈ D
    have ht : s.mulTail u g' p = 0 := by
      rw [← s.one_mulTail g' p]
      refine s.mulTail_congr p (fun q hq => ?_) (fun _ _ => rfl)
      simp [hu, v, show s.gap q < k by omega]
    rw [unipotentEquiv_mul, ht, add_zero, hu]
    by_cases hpk : s.gap p < k
    · rw [show v p = 0 from ite_eq_left hpk, map_zero, zero_add]
      exact hh p hpk
    · rw [show v p = _ from ite_eq_right hpk]
      exact hx _

lemma eq_one_of_mul_mem_unipotentBox (hD : ∀ x y, y ∈ D → f x + y ∈ D → x = 0)
    {g : s.unipotent S} {h : s.unipotent R} (hg : g ∈ s.unipotentBox D)
    (hh : s.unipotentMap f h * g ∈ s.unipotentBox D) :
    h = 1 := by
  apply s.unipotentEquiv.injective
  rw [unipotentEquiv_one]
  funext p
  change s.unipotentEquiv h p = 0
  induction p using (measure s.gap).wf.induction with
  | h p ih =>
    apply hD _ _ (hg p)
    have ht : s.mulTail (s.unipotentMap f h) g p = 0 := by
      rw [← s.one_mulTail g p]
      refine s.mulTail_congr p (fun q hq => ?_) (fun _ _ => rfl)
      simp [unipotentEquiv_map, ih q hq]
    have hp := hh p
    rw [unipotentEquiv_mul, ht, add_zero, unipotentEquiv_map] at hp
    exact hp

end OAI.NumberTheory.Langlands.Blocks
