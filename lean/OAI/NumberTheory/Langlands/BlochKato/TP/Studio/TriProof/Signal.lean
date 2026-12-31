module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Euler
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Compact
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Length of the image of a shift on sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace TriProof

open Function

variable {R : Type} [Ring R]
variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {K L M : Set D} {d e : D}
section
variable {F : Fabric R D}

omit [IsOrderedAddMonoid D] in
lemma to_comp {c : D} (h : F.To K c L d) (g : F.To L d M e) (i : ℤ) (x) :
    g.map.H i (h.map.H i x) = (h.trans g).map.H i x := by
  have e : g.map.comp h.map = (h.trans g).map := by
    ext x
    exact h.map_trans g x
  rw [← LinearMap.comp_apply, ← DC.Hom.comp_H, e]

lemma cut_comp (c) (h : d ≤ e) (x) :
    (F.cut K c e).H 0 ((F.up K h).H 0 x) =
      (F.up _ h).H 0 ((F.cut K c d).H 0 x) :=
  (to_comp (F.to_up K h) (F.to_res (Set.subset_insert c K) e) _ x).trans
    (to_comp (F.to_res (Set.subset_insert c K) d) (F.to_up _ h) _ x).symm

/-- Comparison surjective on sections. -/
def Onto (F : Fabric R D) (e : D) (K L : Set D) : Prop :=
  ∃ p : F.To K e L e, Surjective (p.map.H 0)

omit [IsOrderedAddMonoid D] in
lemma Onto.trans (h : Onto F e K L) (g : Onto F e L M) : Onto F e K M := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  refine ⟨p.trans q, fun x => ?_⟩
  obtain ⟨x,rfl⟩ := hq x
  obtain ⟨x,rfl⟩ := hp x
  exact ⟨x, (to_comp ..).symm⟩

omit [IsOrderedAddMonoid D] in
lemma guard_grow {c} (h : F.Guard K c) (hs : K ⊆ L) : F.Guard L c :=
  ⟨h.nonneg, fun _ => (h.le _).trans (F.den_subset hs _)⟩

lemma onto_step {a b} (h : F.Guard (insert b K) a) (mon : F.Monic K b)
    (van : (F.slot K (e-b)).Van 1) : Onto F e (insert a K) (insert b K) := by
  have p : F.To (insert a K) e (insert b K) e := by
    refine ⟨le_rfl, ?_⟩
    rw [F.den_insert h.nonneg]
    exact sup_le (by simpa using h.le (e-a)) (F.den_subset (Set.subset_insert ..) _)
  refine ⟨p, fun y => ?_⟩
  obtain ⟨x,hx⟩ := ((mon.short e).exact_H_δ 0 1 rfl y).mp (van.elim ..)
  exact ⟨(F.cut K a e).H 0 x,
    (to_comp (F.to_res (Set.subset_insert a K) e) p _ x).trans hx⟩

lemma zero_comp {g} (hg : F.Guard L g)
    (h : d ≤ e) (le : d + g ≤ e) (p : F.To K e L e) (x) :
    p.map.H 0 ((F.up K h).H 0 x) = 0 := by
  have q : ((F.to_up K h).trans p).map = 0 := by
    ext y
    obtain ⟨y,rfl⟩ := F.rf_surj K d y
    rw [Fabric.To.map_rf]
    exact (F.rf_zero ..).mpr (F.den_mono _ le (hg.le d y.2))
  rw [Fabric.up, to_comp, q, DC.Hom.zero_H, LinearMap.zero_apply]

end

open scoped ENNReal
variable {E : Point} {F : Fabric E.R D}

def signal (F : Fabric E.R D) (K : Set D) (h : d ≤ e) : ℝ :=
  (E.length ((F.up K h).H 0).range).toReal

lemma zero_of_signal (fin : (F.slot K e).betti 0 ≠ ∞) (ston : E.Stone ((F.slot K e).H 0))
    {h : d ≤ e} (hs : signal F K h ≤ 0) :
    (F.up K h).H 0 = 0 := by
  have fin' : E.length ((F.up K h).H 0).range ≠ ∞ :=
    ne_top_of_le_ne_top fin (E.length_submodule_le _)
  have hz := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hs ENNReal.toReal_nonneg)
  rw [← LinearMap.range_eq_bot]
  refine (ston.eq_of_length_le ?_ (by simp) bot_le ?_).symm
  · simpa using (E.compact_zero (X := (F.slot K e).H 0))
  · exact (hz.resolve_right fin').le.trans bot_le

lemma signal_le {g} (hg : F.Guard L g) (h : d ≤ e) (le : d + g ≤ e)
    (onto : Onto F e K L) (fin : (F.slot K e).betti 0 ≠ ∞) :
    signal F K h ≤ ((F.slot K e).betti 0).toReal - ((F.slot L e).betti 0).toReal := by
  obtain ⟨p,hp⟩ := onto
  have hk := E.length_surjective _ hp
  have inc : ((F.up K h).H 0).range ≤ (p.map.H 0).ker := by
    rintro _ ⟨x,rfl⟩
    exact zero_comp hg h le p x
  unfold DC.betti at fin ⊢
  rw [← hk, ENNReal.add_ne_top] at fin
  rw [← hk, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_left]
  exact ENNReal.toReal_mono fin.2 (E.length_mono inc)

lemma signal_le_parts (h : d ≤ e) {ι : Type} [Fintype ι] (c : ι → D)
    (joint : ∀ x, (∀ i, (F.cut K (c i) e).H 0 x = 0) → x = 0)
    (fin : ∀ i, (F.slot (insert (c i) K) e).betti 0 ≠ ∞) :
    signal F K h ≤ ∑ i, signal F (insert (c i) K) h := by
  let Y := ((F.up K h).H 0).range
  let Y' i := ((F.up (insert (c i) K) h).H 0).range
  let f (i : ι) : Y →ₗ[E.R] Y' i :=
    ((F.cut K (c i) e).H 0).restrict (by
      rintro _ ⟨x,rfl⟩
      exact ⟨_, (cut_comp ..).symm⟩)
  have inj : Injective (LinearMap.pi f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact Subtype.ext <| joint _ (fun i => congrArg Subtype.val (congrFun hx i))
  have le : E.length Y ≤ ∑ i, E.length (Y' i) :=
    (E.length_le_of_injective _ inj).trans (E.length_pi _).le
  have ht (i : ι) (_ : i ∈ Finset.univ) : E.length (Y' i) ≠ ∞ :=
    ne_top_of_le_ne_top (fin i) (E.length_submodule_le _)
  exact (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr ht) le).trans
    (ENNReal.toReal_sum ht).le

end TriProof

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
