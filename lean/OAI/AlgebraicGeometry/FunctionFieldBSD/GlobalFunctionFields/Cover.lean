module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Facts
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Generic
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import OAI.NumberTheory.Transcendence.Geo.Cycle.Family
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Covers of the base curve
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry

namespace OAI.AlgebraicGeometry.FunctionFieldBSD
namespace Base

variable (B : Base)

lemma closed_iff (x : B.X) : IsClosed ({x} : Set B.X) ↔ x ≠ genericPoint B.X := by
  constructor
  · intro h
    exact (V.mk _ h).ne_generic
  · intro h
    obtain ⟨v,rfl⟩ := (B.generic_or_v x).resolve_left h
    exact v.closed

lemma finite_closed {s : Set B.X} (hs : IsClosed s) (hne : genericPoint B.X ∉ s) :
    s.Finite := by
  have : IsNoetherian B.X := {}
  obtain ⟨U, hu, hc, hi, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  apply hu.sUnion
  intro t ht
  have h := (hi t ht).isGenericPoint_genericPoint (hc t ht)
  have hclosed := (B.closed_iff _).mpr (fun e => hne ⟨t,ht,e ▸ h.mem⟩)
  have he := hclosed.closure_eq.symm.trans h
  exact he ▸ Set.finite_singleton _


lemma factor_η {T : Scheme} (a : T ⟶ B.X) (ha : ∀ t, a t = genericPoint B.X) :
    ∃ g, g ≫ B.η.hom = a := by
  -- as in OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.GenericRank
  have : Surjective (pullback.fst a B.η.hom) := by
    refine ⟨fun t => ?_⟩
    obtain ⟨z,hz,-⟩ := Scheme.exists_preimage_of_isPullback
      (IsPullback.of_hasPullback a B.η.hom) t default (by rw [ha, η_apply])
    exact ⟨z,hz⟩
  have := Flat.isIso_of_surjective_of_mono (pullback.fst a B.η.hom)
  exact ⟨inv (pullback.fst a B.η.hom) ≫ pullback.snd a B.η.hom, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

lemma pid (x : B.X) : IsPrincipalIdealRing (B.X.Os x) := by
  have : IsRegularLocalRing (B.X.Os x) := (B.π.smoothAt x).isRegularLocalRing
  apply Scheme.isPrincipalIdealRing_os_of_regular
  have h := B.π.rdim_eq x
  rw [B.rdim,Nat.cast_one] at h
  rw [h]; exact le_add_self


variable {B} {C : Base}

lemma cover_of_surjective (f : B.X ⟶ C.X) [IsProper f] [Surjective f] :
    ∃ g : BaseCover B C, g.hom = f := by
  have hx (x) (e : f x = genericPoint C.X) : x = genericPoint B.X := by
    by_contra h
    have := f.isClosedMap _ ((B.closed_iff _).mpr h)
    rw [Set.image_singleton,C.closed_iff] at this
    exact this e
  obtain ⟨x,hg⟩ := f.surjective (genericPoint C.X)
  rw [hx x hg] at hg
  have : LocallyQuasiFinite f := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro y
    by_cases h : y = genericPoint C.X
    · exact h ▸ (Set.finite_singleton _).subset (fun x h => hx x h)
    · exact B.finite_closed (((C.closed_iff _).mpr h).preimage f.continuous)
        (fun e => h ((show _ = y from e).symm.trans hg))
  obtain ⟨g,e⟩ := C.factor_η (B.η.hom ≫ f) (fun x => by
    rw [Scheme.Hom.comp_apply,η_apply,hg])
  refine ⟨{
    hom := f
    finite := .of_isProper_of_locallyQuasiFinite f
    flat := f.flat_of_pid C.pid
    map := Sp.pre g
    cart := ?_
  }, rfl⟩
  rw [Sp.map_pre]
  refine .mk' e.symm (fun _ _ _ h _ => (cancel_mono _).mp h) ?_
  intro T a b sq
  obtain ⟨z,hz⟩ := B.factor_η a (fun t => hx _ (by
    rw [← Scheme.Hom.comp_apply,sq,Scheme.Hom.comp_apply,η_apply]))
  exact ⟨z,hz,(cancel_mono C.η.hom).mp (by rw [Category.assoc,e,← Category.assoc,hz,sq])⟩


lemma finite_V_compl {s : Set B.X} (hs : IsOpen s) (hn : s.Nonempty) :
    Set.Finite {v : B.V | v.x ∉ s} :=
  (B.finite_closed hs.isClosed_compl (by
    have := ((genericPoint_spec B.X).mem_open_set_iff hs).mpr (by rwa [Set.univ_inter])
    exact fun h => h this)).preimage
    (show Function.Injective V.x from fun _ _ => V.ext).injOn

/-- The window of any nonempty open. -/
def window {U : Scheme} [Nonempty U] (j : U ⟶ B.X) [IsOpenImmersion j] :
    Window B where
  U := U
  j := j
  η := IsOpenImmersion.lift _ _ (show Set.range B.η.hom ⊆ Set.range j from by
    rintro _ ⟨x,rfl⟩; rw [η_apply]
    exact ((genericPoint_spec B.X).mem_open_set_iff j.opensRange.isOpen).mpr
      (Set.univ_inter _ ▸ Set.range_nonempty _))
  triangle := IsOpenImmersion.lift_fac ..
  ends := (finite_V_compl j.opensRange.isOpen (Set.range_nonempty _)).toFinset
  mem_ends _ := Set.Finite.mem_toFinset _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Base
