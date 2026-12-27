module

public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Separation by invariants of a compact group
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

open Polynomial

variable {G A D : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [CommRing A] [CommRing D] [IsDomain D]

variable (t : G → A →+* A) (one : t 1 = .id _)
  (mul : ∀ g h, t (g * h) = (t g).comp (t h))
  (lc : ∀ a, IsLocallyConstant fun g => t g a)
  (u v : A →+* D) (eq : ∀ a, (∀ g, t g a = a) → u a = v a)

include one mul lc eq

omit [Group G] [TopologicalSpace G] [CompactSpace G] one mul lc [IsDomain D] in
private theorem up (p : A[X]) (h : ∀ g, p.map (t g) = p) : p.map u = p.map v := by
  ext n
  rw [coeff_map, coeff_map]
  apply eq
  intro g
  rw [← coeff_map, h]

private theorem sep_one (a : A) : ∃ g, u (t g a) = v a := by
  let s := (lc a).range_finite.toFinset
  have mem x : x ∈ s ↔ ∃ g, t g a = x := Set.Finite.mem_toFinset _
  have act g x (hx : x ∈ s) : t g x ∈ s := by
    obtain ⟨h, rfl⟩ := (mem x).mp hx
    exact (mem _).mpr ⟨g * h, by rw [mul]; rfl⟩
  let p := ∏ x ∈ s, (X - C x)
  have hp g : p.map (t g) = p := by
    rw [Polynomial.map_prod]
    refine Finset.prod_nbij' (t g) (t g⁻¹) (act g) (act g⁻¹) (fun x _ => ?_)
      (fun x _ => ?_) (fun x _ => ?_)
    · rw [← RingHom.comp_apply, ← mul, inv_mul_cancel, one]; rfl
    · rw [← RingHom.comp_apply, ← mul, mul_inv_cancel, one]; rfl
    · simp
  have root (w : A →+* D) : (p.map w).eval (v a) = 0 ↔ ∃ x ∈ s, v a = w x := by
    simp [p, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  have : (p.map v).eval (v a) = 0 := (root v).mpr
    ⟨a, (mem a).mpr ⟨1, by rw [one]; rfl⟩, rfl⟩
  rw [← up t u v eq p hp, root] at this
  obtain ⟨x, hx, e⟩ := this
  obtain ⟨g, rfl⟩ := (mem x).mp hx
  exact ⟨g, e.symm⟩

omit one mul lc eq in
private theorem pack (s : Finset A) : ∃ p : A[X], ∀ a ∈ s, ∃ n, p.coeff n = a := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p * X + C a, fun b h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨0, by simp⟩
    · obtain ⟨n, rfl⟩ := hp b h
      exact ⟨n + 1, by simp⟩

private theorem sep_fin (s : Finset A) : ∃ g, ∀ a ∈ s, u (t g a) = v a := by
  obtain ⟨p, hp⟩ := pack s
  have : ∃ g, (p.map (t g)).map u = p.map v := by
    refine sep_one (fun g => mapRingHom (t g)) ?_ ?_ ?_ (mapRingHom u) (mapRingHom v)
      (up t u v eq) p
    · rw [one]
      exact RingHom.ext fun p => map_id
    · intro g h
      rw [mul]
      exact RingHom.ext fun p => (map_map ..).symm
    · intro q
      change IsLocallyConstant fun g => q.map (t g)
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [Polynomial.map_add]
        exact (hp.prodMk hq).comp (fun x => x.1 + x.2)
      | monomial n a =>
        simp only [map_monomial]
        exact (lc a).comp (monomial n)
  obtain ⟨g, hg⟩ := this
  refine ⟨g, fun a h => ?_⟩
  obtain ⟨n, rfl⟩ := hp a h
  rw [← coeff_map, ← coeff_map, hg, coeff_map]

/-- For a compact group acting continuously on a discrete ring, two
homomorphisms to a domain agreeing on all invariants are translates. -/
theorem translates : ∃ g, u.comp (t g) = v := by
  obtain ⟨g, -, h⟩ := isCompact_univ.inter_iInter_nonempty
    (fun a => {g | u (t g a) = v a})
    (fun a => ⟨lc a {x | u x ≠ v a}⟩)
    (fun s => by simpa [Set.Nonempty] using sep_fin t one mul lc u v eq s)
  exact ⟨g, RingHom.ext (Set.mem_iInter.mp h)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
