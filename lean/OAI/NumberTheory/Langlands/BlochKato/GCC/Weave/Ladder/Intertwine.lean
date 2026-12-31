module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder

/-!
# Intertwining ladders
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {c : H → H} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Ladder
variable {L : Ladder s c V} {x m : H} {v : V}

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : Ladder s c W}

/-- A ladder intertwiner. -/
structure Respects (L : Ladder s c V) (M : Ladder s c W) (f : V →ₗ[ℂ] W) : Prop where
  ht (x : H) (v : V) : f (L.ht x v) = M.ht x (f v)
  up (a : s) (v : V) : f (L.up a v) = M.up a (f v)
  dn (a : s) (v : V) : f (L.dn a v) = M.dn a (f v)

namespace Respects
variable {f : V →ₗ[ℂ] W} (r : L.Respects M f)
include r

theorem comap {S} (h : M.Stable S) : L.Stable (S.comap f) where
  ht x _ hv := Submodule.mem_comap.mpr (by rw [r.ht]; exact h.ht x hv)
  up a _ hv := Submodule.mem_comap.mpr (by rw [r.up]; exact h.up a hv)
  dn a _ hv := Submodule.mem_comap.mpr (by rw [r.dn]; exact h.dn a hv)

theorem map {S} (h : L.Stable S) : M.Stable (S.map f) where
  ht x := by rintro _ ⟨_,hv,rfl⟩; exact ⟨_,h.ht x hv,r.ht ..⟩
  up a := by rintro _ ⟨_,hv,rfl⟩; exact ⟨_,h.up a hv,r.up ..⟩
  dn a := by rintro _ ⟨_,hv,rfl⟩; exact ⟨_,h.dn a hv,r.dn ..⟩

theorem weight (hv : L.Weight m v) : M.Weight m (f v) := by
  intro x
  rw [←r.ht,hv,map_smul]

theorem high (hv : L.High m v) : M.High m (f v) :=
  ⟨r.weight hv.wt, fun a => by rw [← r.up,hv.up,map_zero]⟩

theorem of_high (inj : Injective f) (hv : M.High m (f v)) : L.High m v :=
  ⟨fun x => inj (by rw [r.ht,hv.wt,map_smul]),
    fun a => inj (by rw [r.up,hv.up,map_zero])⟩

theorem word (l : List s) (v : V) :
    f (L.word l v) = M.word l (f v) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [word_cons,word_cons,Module.End.mul_apply,Module.End.mul_apply,r.dn,ih]

end Respects

/-- A submodule maximal among those avoiding v. -/
structure Bare (L : Ladder s c V) (v : V) (D : Submodule ℂ V) : Prop where
  stable : L.Stable D
  free : v ∉ D
  max {S} : D ≤ S → L.Stable S → v ∉ S → S ≤ D


theorem find_bare {D} (h : L.Stable D) (free : v ∉ D) : ∃ S, D ≤ S ∧ L.Bare v S := by
  refine (zorn_le_nonempty₀ {S | L.Stable S ∧ v ∉ S} ?_ D ⟨h,free⟩).imp ?_
  swap
  · rintro S ⟨le,mx⟩; exact ⟨le,mx.1.1,mx.1.2,fun ge st fr => mx.le_of_ge ⟨st,fr⟩ ge⟩
  intro C mem chain y hy
  have iff (w) := Submodule.mem_sSup_of_directed (z := w) ⟨y,hy⟩ chain.directedOn
  refine ⟨sSup C, ⟨⟨?_,?_,?_⟩,?_⟩, fun _ h => le_sSup h⟩
  · intro x w hw
    obtain ⟨_,hs,h⟩ := (iff w).mp hw
    exact (iff _).mpr ⟨_, hs, (mem hs).1.ht x h⟩
  · intro x w hw
    obtain ⟨_,hs,h⟩ := (iff w).mp hw
    exact (iff _).mpr ⟨_, hs, (mem hs).1.up x h⟩
  · intro x w hw
    obtain ⟨_,hs,h⟩ := (iff w).mp hw
    exact (iff _).mpr ⟨_, hs, (mem hs).1.dn x h⟩
  · intro hv
    obtain ⟨_,hs,h⟩ := (iff v).mp hv
    exact (mem hs).2 h


theorem Bare.quotient {f : V →ₗ[ℂ] W} (b : L.Bare v (LinearMap.ker f))
    (r : L.Respects M f) (surj : Surjective f) : M.Bare (f v) ⊥ where
  stable := ⟨by simp,by simp,by simp⟩
  free := b.free
  max {S} _ st fr := by
    have le : LinearMap.ker f ≤ S.comap f := Submodule.comap_mono bot_le
    rw [← Submodule.map_comap_eq_of_surjective surj S]
    exact Submodule.map_le_iff_le_comap.mpr (b.max le (r.comap st) fr)

theorem Stable.down_le {S} (st : L.Stable S) (hv : v ∈ S) : L.down {v} ≤ S := by
  apply L.down_le
  rintro l _ rfl
  induction l with
  | nil => exact hv
  | cons a l ih => exact st.dn _ ih

theorem Bare.simple {M : Ladder s c (L.down {v})}
    (b : L.Bare v ⊥) (r : M.Respects L (L.down {v}).subtype) : M.Simple := by
  intro S st
  have st' := r.map st
  by_cases e : v ∈ S.map (L.down {v}).subtype
  · right; apply top_unique
    intro x _
    obtain ⟨y,hy,eq⟩ := st'.down_le e x.property
    exact (Subtype.ext eq : y = x) ▸ hy
  left; apply bot_unique
  intro x hx
  exact Subtype.ext (b.max bot_le st' e (S.mem_map_of_mem hx))

end Ladder
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
