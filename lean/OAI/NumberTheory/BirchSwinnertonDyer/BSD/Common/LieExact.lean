module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Thickening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SemiAV
public import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Exactness of Lie
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common

variable {R S : Type} [CommRing R] [CommRing S]

namespace DualNum

lemma proj_surjective (R : Type) [CommRing R] :
    Function.Surjective (proj R) :=
  fun x => ⟨algebraMap R (DualNumber R) x,rfl⟩

lemma proj_nilpotent (R : Type) [CommRing R] :
    IsNilpotent (RingHom.ker (proj R)) :=
  ⟨2,TrivSqZeroExt.kerIdeal_sq R R⟩

end DualNum

namespace GS

variable {G H I : GS R}

lemma injective_lie (u : G ⟶ H)
    (hu : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Injective (u.app f)) :
    Function.Injective u.lie :=
  fun _ _ h => Lie.ext (hu _ (congrArg Lie.val h))

/-- Lie as an additive retract of dual-number points. -/
def toLie (G : GS R) : G.pts (DualNumber R) →+ G.Lie where
  toFun x :=
    let y := G.map (DualNum.proj R) (g := .id R) rfl x
    ⟨x - G.map (algebraMap R (DualNumber R)) rfl y, by
      rw [map_sub]
      apply sub_eq_zero.mpr
      exact ((G.map_map _ _ _ _ y).trans (G.map_id y)).symm⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_sub_add_comm]

@[simp] lemma toLie_val (x : G.Lie) : G.toLie x.val = x := by
  ext
  change x.val - G.map (algebraMap R (DualNumber R)) _ (G.map (DualNum.proj R) (g := .id R) rfl x.val) = x.val
  rw [x.reduce_eq_zero, map_zero, sub_zero]

lemma NatHom.lie_toLie (u : G ⟶ H) (x : G.pts (DualNumber R)) :
    u.lie (G.toLie x) = H.toLie (u.app _ x) := by
  ext
  simp [toLie]
  exact (u.naturality _ _ _).trans (congrArg _ (u.naturality _ _ x))

lemma exact_lie (u : G ⟶ H) (v : H ⟶ I)
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S), Function.Exact (u.app f) (v.app f)) :
    Function.Exact u.lie v.lie := by
  intro y
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := (h _ y.val).mp (congrArg Lie.val hy)
    exact ⟨G.toLie x, by rw [u.lie_toLie, hx, toLie_val]⟩
  · rintro ⟨x,rfl⟩
    exact Lie.ext ((h _ _).mpr ⟨x.val,rfl⟩)

lemma injective_lie_unramified (u : G ⟶ H) [hu : FormallyUnramified u.scheme.left] :
    Function.Injective u.lie := by
  intro x y he
  have : FormallyUnramified u.space.scheme.left := hu
  exact Lie.ext (Sch.thickening_ext u.space (DualNum.proj R) (g := .id R) rfl
    (DualNum.proj_surjective R) (DualNum.proj_nilpotent R)
    (x.reduce_eq_zero.trans y.reduce_eq_zero.symm) (congrArg Lie.val he))

lemma mem_range_lie_iff (u : G ⟶ H) (y : H.Lie) :
    y ∈ LinearMap.range u.lie ↔ y.val ∈ Set.range (u.app _) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨G.toLie x, by rw [u.lie_toLie, hx, toLie_val]⟩

lemma bijective_lie_open (u : G ⟶ H) [hu : IsOpenImmersion u.scheme.left] :
    Function.Bijective u.lie := by
  refine ⟨injective_lie_unramified u, fun y => (mem_range_lie_iff u y).mpr ?_⟩
  have : IsOpenImmersion u.space.scheme.left := hu
  apply (Sch.mem_range_open_map_iff u.space (DualNum.proj R) (g := .id R) rfl
    (Arch.spMap_surjective _ (DualNum.proj_surjective R) (DualNum.proj_nilpotent R)) y.val).mp
  exact ⟨(0 : G.pt (.id R)), (map_zero (u.app _)).trans y.reduce_eq_zero.symm⟩

lemma surjective_lie_smooth (u : G ⟶ H) [Smooth u.scheme.left] :
    Function.Surjective u.lie := by
  intro y
  obtain ⟨x,hx,h⟩ := exists_lift u (DualNum.proj R) (g := .id R) rfl
    (DualNum.proj_surjective R) (DualNum.proj_nilpotent R)
    0 y.val ((map_zero _).trans y.reduce_eq_zero.symm)
  exact ⟨⟨x,hx⟩,Lie.ext h⟩

namespace SmoothExact

variable {u : G ⟶ H} {v : H ⟶ I}

lemma injective_lie (h : SmoothExact u v) : Function.Injective u.lie :=
  GS.injective_lie u h.injective

lemma exact_lie (h : SmoothExact u v) : Function.Exact u.lie v.lie :=
  GS.exact_lie u v h.exact

lemma surjective_lie (h : SmoothExact u v) :
    Function.Surjective v.lie :=
  have := h.smooth
  surjective_lie_smooth v

lemma injective_lieOver (h : SmoothExact u v) [Algebra R S] :
    Function.Injective (u.lieOver S) :=
  (h.bc _).injective_lie

lemma exact_lieOver (h : SmoothExact u v) [Algebra R S] :
    Function.Exact (u.lieOver S) (v.lieOver S) :=
  (h.bc _).exact_lie

lemma surjective_lieOver (h : SmoothExact u v) [Algebra R S] :
    Function.Surjective (v.lieOver S) :=
  (h.bc _).surjective_lie

end SmoothExact

end GS
end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
