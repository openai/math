module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.PuncturedFamilies
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts

/-!
# Freeness of the vertical fundamental group
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open Curves unitInterval

namespace SquareLift

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Finite A] {p : C(Y,X)} (D : SquareLift p A)

def SplitMap {G H : Type} [Group G] [Group H] (f : G →* H) :=
  ∃ g : H →* G, ∀ h, f (g h) = h

omit [Finite A] in
private lemma onto {x v} (e : v = D.sit x) :
    SplitMap (FundamentalGroup.map p v) := by
  subst v
  have w : D.sit x = D.sit (p (D.sit x)) := congrArg D.sit (D.psit x).symm
  refine ⟨FundamentalGroup.mapOfEq D.sit w.symm, fun g => ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  obtain ⟨q⟩ := g

  exact congrArg Path.Homotopic.Quotient.mk (show
    ((q.map D.sit.continuous).cast w w).map p.continuous = q from by
      ext; exact D.psit _)

include D

theorem free (x : X) :
    ∃ v, SplitMap (FundamentalGroup.map p v) ∧
      Nonempty ((FundamentalGroup.map p v).ker ≃* FreeGroup A) := by
  let S := (D.bad x)ᶜ
  let u : S := ⟨D.seat x,D.safe x⟩
  obtain ⟨i,base,z⟩ := D.create (.const S x) ⟨_,continuous_subtype_val⟩ (fun b => b.property)
  change ∀ a, p (i a) = x at base
  change ∀ a, D.z (i a) = a.val at z
  have e : i u = D.sit x :=
    D.ext ((base u).trans (D.psit x).symm) ((z u).trans (D.zsit x).symm)
  let φ : FundamentalGroup S u →* (FundamentalGroup.map p (i u)).ker :=
    (FundamentalGroup.map i u).codRestrict _ (by
      rintro ⟨q⟩
      exact congrArg Path.Homotopic.Quotient.mk (show
        ((q.map i.continuous).map p.continuous) = .refl _ from by
          ext; exact (base _).trans (base u).symm))
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one φ]
    rintro ⟨q⟩ hg
    obtain ⟨H,k⟩ := D.confine e (q.map i.continuous) (fun _ => base _)
      ((Path.Homotopic.Quotient.eq ..).mp (congrArg Subtype.val hg))
    change Path.Homotopic.Quotient.mk q = .mk (.refl _)
    exact (Path.Homotopic.Quotient.eq ..).mpr ⟨{
      toFun := fun a => ⟨D.z (H a), by simpa [S,k] using D.avoid (H a)⟩
      continuous_toFun := continuous_induced_rng.mpr (D.z.continuous.comp H.toContinuousMap.continuous)
      map_zero_left := fun t => Subtype.ext ((congrArg D.z (H.map_zero_left t)).trans (z _))
      map_one_left := fun t => Subtype.ext ((congrArg D.z (H.map_one_left t)).trans (z _))
      prop' := fun s t ht => Subtype.ext ((congrArg D.z (H.prop s t ht)).trans (z _))
    }⟩
  have surj : Function.Surjective φ := by
    rintro ⟨⟨q⟩,h⟩
    obtain ⟨r,l,k⟩ := D.loopExact _ q ((Path.Homotopic.Quotient.eq ..).mp h)
    have b (t) := (k t).trans (base u)
    let t : Path u u := {
      toFun := fun a => ⟨D.z (r a), by simpa [S,b] using D.avoid (r a)⟩
      continuous_toFun := continuous_induced_rng.mpr (D.z.continuous.comp r.continuous)
      source' := Subtype.ext ((congrArg D.z r.source).trans (z u))
      target' := Subtype.ext ((congrArg D.z r.target).trans (z u))
    }
    have m : t.map i.continuous = r := by
      ext
      exact D.ext ((base _).trans (b _).symm) (z _)
    rw [← m] at l
    exact ⟨FundamentalGroup.fromPath (.mk t),
      Subtype.ext ((Path.Homotopic.Quotient.eq ..).mpr l.symm)⟩
  let : FreeLine := Bipartite.assemblyStepFreeLine
  obtain ⟨g,h⟩ := D.label (.const Box x)
  obtain ⟨injg,eq⟩ := h (0,0)
  obtain ⟨B,_⟩ := FreeLine.positive S ⟨g (0,0),injg⟩ (congrArg compl eq.symm)
  exact ⟨i u,D.onto e,⟨(MulEquiv.ofBijective φ ⟨inj,surj⟩).symm.trans (B.loops u)⟩⟩
