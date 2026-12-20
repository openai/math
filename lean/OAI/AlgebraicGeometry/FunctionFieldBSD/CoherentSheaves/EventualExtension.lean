module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.IHomLine
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.DualVB
import OAI.NumberTheory.Transcendence.Geo.QC.Scheme

/-! # Extending after positive twists -/

public section

open _root_.AlgebraicGeometry CategoryTheory Function Filter

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X S : Scheme.{0}} [IsLocallyNoetherian S] [IsAffine S]
  {M N : X.Mod} {L : X.Line}

lemma Hom.eventually_surjective_twist (u : M.Hom N) (hu : ∀ x, Surjective (u x))
    (hm : M.FP) (hn : N.QC)
    (f : X ⟶ S) [IsProper f] (hL : L.IsAmple) :
    ∀ᶠ m : ℤ in atTop, Surjective (u.twist (L ^ m)).sections := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  filter_upwards [(hm.ker u hn).eventually_acyclic f hL] with m h
  exact ((u.shortExact_ker hu).tw L m).surjective_sections h

lemma Hom.eventually_extend (u : M.Hom N)
    (hu : ∀ x, ∃ r, r ∘ₗ u x = LinearMap.id)
    (hm : M.VB) (hn : N.VB)
    (f : X ⟶ S) [IsProper f] (hL : L.IsAmple) :
    ∀ᶠ m : ℤ in atTop, ∀ a : M.Hom (L ^ m).toMod,
      ∃ b : N.Hom (L ^ m).toMod, b.comp u = a := by
  let v : hn.fp.fdual.Hom hm.fp.fdual := hm.fp.precomp hn.fp X.𝒪.self u
  have hv x : Surjective (v x) := by
    obtain ⟨r,e⟩ := hu x
    intro a
    refine ⟨a ∘ₗ r, ?_⟩
    change (a ∘ₗ r) ∘ₗ u x = a
    rw [LinearMap.comp_assoc, e, LinearMap.comp_id]
  filter_upwards [v.eventually_surjective_twist hv hn.fdual.fp hm.fdual.fp.qc f hL] with m surj a
  obtain ⟨t,ht⟩ := surj ((hm.fp.fdualTwistSections _).symm a)
  refine ⟨hn.fp.fdualTwistSections _ t, ?_⟩
  exact (hm.fp.fdualTwistSections _).eq_symm_apply.mp ht

end OAI.NumberTheory.Transcendence.ModSh
