module

public import OAI.NumberTheory.Langlands.RootsExact
public import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# Spectra of subquotients
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G] {X Y : FRep k G}

theorem IsSubquotient.roots_le (h : X.IsSubquotient Y) (g : G) :
    X.roots g ≤ Y.roots g := by
  obtain ⟨_, _, _, h₁, h₂⟩ := h.exists_ses
  rw [h₁.roots, h₂.roots]
  exact le_add_self.trans le_self_add

theorem Embeds.roots_le (h : X.Embeds Y) (g : G) :
    X.roots g ≤ Y.roots g := h.isSubquotient.roots_le g

theorem IsSubquotient.charpoly_dvd (h : X.IsSubquotient Y) (g : G) :
    X.charpoly g ∣ Y.charpoly g := by
  obtain ⟨_, _, _, h₁, h₂⟩ := h.exists_ses
  rw [h₁.charpoly, h₂.charpoly]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem IsSubquotient.euler_dvd (h : X.IsSubquotient Y) (g : G) :
    X.euler g ∣ Y.euler g := by
  obtain ⟨_, _, _, h₁, h₂⟩ := h.exists_ses
  rw [h₁.euler, h₂.euler]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _


theorem Hom.roots_le_of_injective (f : X.Hom Y) (hf : Function.Injective f) (g : G) :
    X.roots g ≤ Y.roots g := Embeds.roots_le ⟨f, hf⟩ g

theorem Hom.roots_le_of_surjective (f : X.Hom Y) (hf : Function.Surjective f) (g : G) :
    Y.roots g ≤ X.roots g := (f.isSubquotient hf).roots_le g

variable [IsAlgClosed k]

theorem roots_eq_zero_iff (X : FRep k G) (g : G) :
    X.roots g = 0 ↔ X.dim = 0 := by rw [← Multiset.card_eq_zero, card_roots]

theorem exists_mem_roots (hx : X.dim ≠ 0) (g : G) :
    ∃ x, x ∈ X.roots g :=
  Multiset.exists_mem_of_ne_zero (mt (roots_eq_zero_iff ..).mp hx)

theorem Hom.exists_common_root (f : X.Hom Y) (hf : f ≠ 0) (g : G) :
    ∃ x ∈ X.roots g, x ∈ Y.roots g := by
  have hd : (Y.sub f.range).dim ≠ 0 := by
    rwa [Ne, dim_sub_eq_zero, Representation.IntertwiningMap.range_eq_bot]
  obtain ⟨x, hx⟩ := exists_mem_roots hd g
  exact ⟨x, Multiset.mem_of_le (f.ses_ker_range.isSubquotient_right.roots_le g) hx,
    Multiset.mem_of_le ((Y.embeds_sub f.range).roots_le g) hx⟩

theorem subsingleton_hom_of_disjoint {g : G} (h : Disjoint (X.roots g) (Y.roots g)) :
    Subsingleton (X.Hom Y) := by
  constructor
  intro f f'
  by_contra! he
  obtain ⟨_, hx, hy⟩ := Hom.exists_common_root _ (sub_ne_zero.mpr he) g
  exact Multiset.disjoint_left.mp h hx hy

end OAI.NumberTheory.Langlands.FRep
