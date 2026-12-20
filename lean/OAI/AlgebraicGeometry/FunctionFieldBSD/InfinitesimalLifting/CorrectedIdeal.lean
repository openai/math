module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Correction
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Eps

/-! # Ideal for an embedded lift -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open _root_.AlgebraicGeometry.Scheme Hom Topology Filter IsLocalRing

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Emb

variable {B A k : Type} [CommRing B] [CommRing A] [Field k]
  [IsLocalRing B] {s : Step B A k} (d : Emb s)

namespace Correction

variable {d} (c : d.Correction)

def kernel (z : d.Z.X) : Ideal (d.Y.X.Os (d.j z)) :=
  (LinearMap.ker (c.eval z)).map (Submodule.subtype _)

lemma kernel_le (z : d.Z.X) : c.kernel z ≤ d.i.ker.stalk (d.j z) := by
  rintro _ ⟨a, _, rfl⟩
  exact a.2

lemma kernel_mem (z : d.Z.X) (a : d.i.ker.stalk (d.j z)) :
    (a : d.Y.X.Os (d.j z)) ∈ c.kernel z ↔ c.eval z a = 0 := by
  constructor
  · rintro ⟨b, hb, e⟩
    rwa [← show b = a from Subtype.ext e]
  · exact fun h => ⟨a, h, rfl⟩

lemma kernel_span {z : d.Z.X} {ι : Type} {t : ι → d.Y.X.Os (d.j z)}
    (eq : d.Equation (d.j z) t)
    (h : ∀ n, c.eval z ⟨t n, eq.mem n⟩ = 0) :
    c.kernel z = Ideal.span (Set.range t) := by
  have le : Ideal.span (Set.range t) ≤ c.kernel z :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun n =>
      (c.kernel_mem z ⟨_,eq.mem n⟩).mpr (h n))
  refine le_antisymm ?_ le
  rintro _ ⟨a, ha, rfl⟩
  refine s.mem_of_zero (aloc d.Y.π (d.j z)) _ _ eq.cut (d.eps_mem _)
    (d.j.mapOs z) ?_ (c.eval z) (c.eps z)
    (fun b hb => (c.kernel_mem z b).mp (le hb)) a ha
  rw [← stalk_ker, d.j_stalk, eq.cut]
  exact sup_le le_sup_left (sup_le le_sup_right
    (le_trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem _ s.mem))) le_sup_left))

lemma kernel_family :
    ∃ K : ∀ y : d.Y.X, Ideal (d.Y.X.Os y),
      (∀ z, K (d.j z) = c.kernel z) ∧ (∀ y ∉ Set.range d.j, K y = ⊤) := by
  have aux (y : d.Y.X) : ∃ K : Ideal (d.Y.X.Os y),
      (∀ (z : d.Z.X) (e : d.j z = y), K = e ▸ c.kernel z) ∧
      (y ∉ Set.range d.j → K = ⊤) := by
    by_cases h : y ∈ Set.range d.j
    · obtain ⟨z, rfl⟩ := h
      exact ⟨c.kernel z, fun z' e => by obtain rfl := d.j.isClosedEmbedding.injective e; rfl,
        fun n => (n ⟨_,rfl⟩).elim⟩
    · exact ⟨⊤, fun z e => (h ⟨_,e⟩).elim, fun _ => rfl⟩
  choose K a b using aux
  exact ⟨K, fun z => a _ _ rfl, b⟩

end Correction

variable [IsArtinianRing A] [IsLocalRing A]

lemma off {y : d.Y.X} (hy : y ∉ Set.range d.j) : d.i.ker.stalk y = ⊤ := by
  by_contra h
  have m : y ∈ (d.i.ker.support : Set d.Y.X) := d.i.ker.mem_support_iff_stalk_ne_top.mpr h
  rw [support_ker, d.i.isClosedEmbedding.isClosed_range.closure_eq] at m
  obtain ⟨x, rfl⟩ := m
  obtain ⟨z, rfl⟩ := d.red.hom.surjective x
  exact hy ⟨z, rfl⟩

lemma span_top {y : d.Y.X} {ι : Type} {t : ι → d.Y.X.Os y}
    (eq : d.Equation y t) (hy : y ∉ Set.range d.j) :
    Ideal.span (Set.range t) = ⊤ := by
  by_contra h
  apply (inferInstance : (maximalIdeal (d.Y.X.Os y)).IsPrime).ne_top
  rw [eq_top_iff, ← d.off hy, eq.cut]
  refine sup_le (le_maximalIdeal h) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  have z : d.eps y * d.eps y = 0 := by
    change aloc d.Y.π y s.ε * aloc d.Y.π y s.ε = _
    rw [← map_mul, s.socle _ s.mem, map_zero]
  exact or_self_iff.mp ((Ideal.IsPrime.mem_or_mem inferInstance)
    (show d.eps y * d.eps y ∈ _ from z.symm ▸ zero_mem _))

namespace Correction

variable {d} (c : d.Correction) [IsArtinianRing B]

open IdealSheafData

lemma family_qc (K : ∀ y : d.Y.X, Ideal (d.Y.X.Os y))
    (onZ : ∀ z, K (d.j z) = c.kernel z)
    (offZ : ∀ y ∉ Set.range d.j, K y = ⊤) (y : d.Y.X) : QCAt y K := by
  by_cases h : y ∈ Set.range d.j
  · obtain ⟨z, rfl⟩ := h
    obtain ⟨ι, hι, a, eq, zero⟩ := c.corrected z
    choose t r e using fun n => d.Y.X.exists_regAt (a n)
    have e' := funext e
    subst a
    have ev := eventually_all.mpr fun n => c.eventually_zero (t n) (r n) (eq.mem n) (zero n)
    rw [d.j.isClosedEmbedding.isInducing.nhds_eq_comap] at ev
    obtain ⟨U, hu, sub⟩ := mem_comap.mp ev
    refine ((fgAt_span r).congr ?_).qcAt
    filter_upwards [hu, eq.eventually t r] with y hy eq'
    by_cases m : y ∈ Set.range d.j
    · obtain ⟨w, rfl⟩ := m
      exact ((onZ w).trans (c.kernel_span eq' (fun n => (sub (a := w) hy n).choose_spec))).symm
    · exact (d.span_top eq' m).trans (offZ _ m).symm
  · refine ((fgAt_top _).congr ?_).qcAt
    filter_upwards [d.j.isClosedEmbedding.isClosed_range.isOpen_compl.mem_nhds h] with y hy
    exact (offZ y hy).symm

include c in
lemma ideal :
    ∃ L : d.Y.X.IdealSheafData,
      (∀ z, ∃ (ι : Type) (t : ι → d.Y.X.Os (d.j z)),
        d.Equation (d.j z) t ∧ L.stalk (d.j z) = Ideal.span (Set.range t)) ∧
      ∀ y ∉ Set.range d.j, L.stalk y = ⊤ := by
  obtain ⟨K,onZ,offZ⟩ := c.kernel_family
  refine ⟨ofStalk K (c.family_qc K onZ offZ), ?_⟩
  rw [stalk_ofStalk]
  refine ⟨fun z => ?_, offZ⟩
  obtain ⟨ι, _, t, eq, h⟩ := c.corrected z
  exact ⟨ι, t, eq, (onZ z).trans (c.kernel_span eq h)⟩

end Correction

end Emb

end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
