module

public import Mathlib.RepresentationTheory.Invariants
public import OAI.NumberTheory.Langlands.FRep.Extension
public import OAI.NumberTheory.Langlands.FRep.Functor
import Mathlib.Algebra.Exact.Sequence

/-!
# Initial cohomology sequence — with and without conditions
-/

@[expose] public section
noncomputable section

/-!
## Initial cohomology sequence
-/

namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [Group G]
    {X Y Z : FRep k G}

def Hom.pushH0 (i : X.Hom Y) :
    X.ρ.invariants →ₗ[k] Y.ρ.invariants :=
  i.toLinearMap.restrict (fun x hx g => (i.isIntertwining _ _ g x).symm.trans (congrArg i (hx g)))

lemma Hom.pushH0_injective (i : X.Hom Y) (hi : Function.Injective i) :
    Function.Injective i.pushH0 :=
  fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))

namespace ShortExact

variable {i : X.Hom Y} {p : Y.Hom Z} (h : ShortExact i p)

include h

lemma exact_pushH0 : Function.Exact i.pushH0 p.pushH0 := by
  rintro ⟨y,hy⟩
  constructor
  · intro he
    obtain ⟨x,rfl⟩ := (h.exact y).mp (congrArg Subtype.val he)
    have hx (g) := h.injective ((i.isIntertwining _ _ g x).trans (hy g))
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,e⟩
    rw [← e]
    exact Subtype.ext (h.exact.apply_apply_eq_zero x)

variable [TopologicalSpace k] [TopologicalSpace G] [IsTopologicalRing k]
    (hY : Y.IsContinuous)

private lemma exists_cocycle (z : Z.ρ.invariants) :
    ∃ y c, p y = z ∧ i.pushZ1 c = coboundary hY y := by
  obtain ⟨y,hy⟩ := h.surjective z.val
  have hz : p.pushZ1 (coboundary hY y) = 0 := by
    ext g
    rw [p.pushZ1_apply, coboundary_apply, map_sub, p.isIntertwining, hy, z.property g, sub_self]
    rfl
  obtain ⟨c,hc⟩ := (h.exact_pushZ1 _).mp hz
  exact ⟨y,c,hy,hc⟩

private lemma well_defined {y y' : Y} {c c'} (hy : p y = p y')
    (hc : i.pushZ1 c = coboundary hY y)
    (hc' : i.pushZ1 c' = coboundary hY y') :
    X.mkH1 c = X.mkH1 c' := by
  obtain ⟨x,hx⟩ := (h.exact (y-y')).mp (by rw [map_sub, hy, sub_self])
  rw [mkH1_eq_mkH1]
  have he : i.pushZ1 (c-c') = coboundary hY (i x) := by rw [map_sub, hc, hc', hx, map_sub]
  refine ⟨x, fun g => h.injective ?_⟩
  rw [map_sub i (X.ρ g x), i.isIntertwining]
  exact congrArg (fun c => c g) he

theorem connecting_exists :
    ∃ f : Z.ρ.invariants →ₗ[k] X.H1, ∀ (z : Z.ρ.invariants) y c, p y = z →
      i.pushZ1 c = coboundary hY y → f z = X.mkH1 c := by
  choose y c hy hc using h.exists_cocycle hY
  refine ⟨⟨⟨fun z => X.mkH1 (c z), ?_⟩, ?_⟩, fun z _ _ he => h.well_defined hY
    ((hy z).trans he.symm) (hc z)⟩
  · intro z w
    rw [← map_add]
    have he : p (y (z+w)) = p (y z + y w) := by rw [map_add, hy, hy, hy]; rfl
    exact h.well_defined hY he (hc _) (by rw [map_add, hc, hc, map_add])
  · intro a z
    change X.mkH1 (c (a • z)) = a • X.mkH1 (c z)
    rw [← map_smul]
    have he : p (y (a • z)) = p (a • y z) := by rw [map_smul, hy, hy]; rfl
    exact h.well_defined hY he (hc _) (by rw [map_smul, hc, map_smul])

def connecting : Z.ρ.invariants →ₗ[k] X.H1 :=
  (h.connecting_exists hY).choose

lemma connecting_eq {z : Z.ρ.invariants} {y c} (hy : p y = z)
    (hc : i.pushZ1 c = coboundary hY y) :
    h.connecting hY z = X.mkH1 c :=
  (h.connecting_exists hY).choose_spec _ _ _ hy hc

lemma exact_connecting_left : Function.Exact p.pushH0 (h.connecting hY) := by
  intro z
  constructor
  · obtain ⟨y,c,hy,hc⟩ := h.exists_cocycle hY z
    rw [h.connecting_eq hY hy hc, mkH1_eq_zero]
    rintro ⟨x,hx⟩
    have hf (g) : Y.ρ g (y - i x) = y - i x := by
      have he : i (c g) = Y.ρ g y - y := congrArg (fun c => c g) hc
      rw [hx, map_sub, i.isIntertwining] at he
      rw [map_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp he.symm
    exact ⟨⟨_,hf⟩, Subtype.ext (show p (y-i x) = z from by
      rw [map_sub, h.exact.apply_apply_eq_zero, sub_zero, hy])⟩
  · rintro ⟨y,rfl⟩
    have hc : i.pushZ1 0 = coboundary hY y := by
      ext g
      rw [map_zero, Z1.zero_apply, coboundary_apply, y.property g, sub_self]
    exact (h.connecting_eq hY rfl hc).trans (map_zero _)

lemma exact_connecting_right : Function.Exact (h.connecting hY) i.pushH1 := by
  intro a
  constructor
  · induction a using H1.inductionOn with
    | mk c =>
      rw [i.pushH1_mkH1, mkH1_eq_zero]
      rintro ⟨y,hy⟩
      have hf (g) : Z.ρ g (p y) = p y := by
        rw [← p.isIntertwining, ← sub_eq_zero, ← map_sub, ← hy]
        exact h.exact.apply_apply_eq_zero (c g)
      exact ⟨⟨_,hf⟩, h.connecting_eq hY rfl (Z1.ext _ _ hy)⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,c,hy,hc⟩ := h.exists_cocycle hY z
    rw [h.connecting_eq hY hy hc, i.pushH1_mkH1, hc, mkH1_coboundary]

include hY in
lemma exact_pushH1 : Function.Exact i.pushH1 p.pushH1 := by
  intro b
  constructor
  · induction b using H1.inductionOn with
    | mk d =>
      rw [p.pushH1_mkH1, mkH1_eq_zero]
      rintro ⟨z,hz⟩
      obtain ⟨y,rfl⟩ := h.surjective z
      have he : p.pushZ1 (d - coboundary hY y) = 0 := by
        ext g
        rw [map_sub, Z1.sub_apply, hz, p.pushZ1_apply, coboundary_apply, map_sub,
            p.isIntertwining, sub_self]
        rfl
      obtain ⟨c,hc⟩ := (h.exact_pushZ1 _).mp he
      exact ⟨X.mkH1 c, by rw [i.pushH1_mkH1, hc, map_sub, mkH1_coboundary, sub_zero]⟩
  · rintro ⟨a,rfl⟩
    induction a using H1.inductionOn
    rw [i.pushH1_mkH1, p.pushH1_mkH1, h.exact_pushZ1.apply_apply_eq_zero, map_zero]

end ShortExact
end OAI.NumberTheory.Langlands.FRep

/-!
## Subobjects reflecting a cohomological condition

Initial exact sequence with conditions and Euler characteristic.
-/

namespace OAI.NumberTheory.Langlands.FRep

variable {k G : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [Group G] [TopologicalSpace G]
    {X Y Z : FRep k G}
    {i : X.Hom Y} {p : Y.Hom Z}

/-- Membership in the condition subspace can be detected after applying `i`. -/
def ReflectsH1 (m : (X : FRep k G) → Submodule k X.H1) (i : X.Hom Y) : Prop :=
  ∀ ⦃c⦄, i.pushH1 c ∈ m Y → c ∈ m X

namespace ReflectsH1

variable {m : (X : FRep k G) → Submodule k X.H1}
    (hr : ReflectsH1 m i) (h : ShortExact i p) (hY : Y.IsContinuous)

include hr h hY

lemma connecting_mem (z : Z.ρ.invariants) : h.connecting hY z ∈ m X := by
  apply hr
  rw [(h.exact_connecting_right hY).apply_apply_eq_zero]
  exact Submodule.zero_mem _

def connecting : Z.ρ.invariants →ₗ[k] m X :=
  (h.connecting hY).codRestrict _ (hr.connecting_mem h hY)

lemma exact_left : Function.Exact p.pushH0 (hr.connecting h hY) := by
  intro z
  rw [← h.exact_connecting_left hY]
  exact ⟨congrArg Subtype.val, fun e => Subtype.ext e⟩

/-- Invariants lift if the condition on the kernel vanishes. -/
lemma pushH0_surjective (hX : m X = ⊥) : Function.Surjective p.pushH0 := by
  intro z
  apply (h.exact_connecting_left hY z).mp
  exact (hX ▸ hr.connecting_mem h hY z : h.connecting hY z ∈ (⊥ : Submodule k X.H1))

variable (hm : H1Functorial m)

lemma exact_right : Function.Exact (hr.connecting h hY) (hm.map i) := by
  intro c
  constructor
  · intro hc
    obtain ⟨z,hz⟩ := (h.exact_connecting_right hY c.val).mp (congrArg Subtype.val hc)
    exact ⟨z, Subtype.ext hz⟩
  · rintro ⟨z,rfl⟩
    exact Subtype.ext ((h.exact_connecting_right hY).apply_apply_eq_zero z)

lemma exact_map : Function.Exact (hm.map i) (hm.map p) := by
  intro d
  constructor
  · intro hd
    obtain ⟨c,hc⟩ := (h.exact_pushH1 hY d.val).mp (congrArg Subtype.val hd)
    have hm' : i.pushH1 c ∈ m Y := hc.symm ▸ d.property
    exact ⟨⟨c,hr hm'⟩,Subtype.ext hc⟩
  · rintro ⟨c,rfl⟩
    exact Subtype.ext ((h.exact_pushH1 hY).apply_apply_eq_zero c)

include hm

lemma eq_bot (hX : m X = ⊥) (hZ : m Z = ⊥) : m Y = ⊥ := by
  have : Subsingleton (m Z) := by rw [hZ]; infer_instance
  have : Subsingleton (m X) := by rw [hX]; infer_instance
  apply le_bot_iff.mp
  intro d hd
  obtain ⟨c,hc⟩ := (hr.exact_map h hY hm ⟨d,hd⟩).mp (Subsingleton.elim _ _)
  rw [Subsingleton.elim c 0, map_zero] at hc
  exact congrArg Subtype.val hc.symm

open Module

lemma euler_add [FiniteDimensional k (m X)] [FiniteDimensional k (m Y)] [FiniteDimensional k (m Z)]
    (hp : Function.Surjective (hm.map p)) :
    (finrank k (m Y) : ℤ) - finrank k Y.ρ.invariants =
      ((finrank k (m X) : ℤ) - finrank k X.ρ.invariants) +
      ((finrank k (m Z) : ℤ) - finrank k Z.ρ.invariants) := by
  have e := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six i.pushH0 p.pushH0
    (hr.connecting h hY) (hm.map i) (hm.map p)
    (i.pushH0_injective h.injective) h.exact_pushH0 (hr.exact_left h hY)
    (hr.exact_right h hY hm) (hr.exact_map h hY hm) hp
  omega

end ReflectsH1
end OAI.NumberTheory.Langlands.FRep
