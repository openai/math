module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Jac
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-! # Isomorphism test by lifting points over the reduction. -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function
open CategoryTheory.Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Lift

namespace Jac

variable {R S : Type} [CommRing R] [CommRing S] {p : R →+* S}
variable {X Y : Scheme.{0}} {f : X ⟶ Y} {π : Y ⟶ Sp R}

/-- Pointwise existence and uniqueness over reduction. -/
def Test (p : R →+* S) (f : X ⟶ Y) (π : Y ⟶ Sp R) : Prop :=
  ∀ {T : Type} [CommRing T] (y : Y.pt T) (s : (Sp S).pt T),
    π.pt y = (Sp.map p).pt s → ∃! x, f.pt x = y

open Scheme Hom Tangent

lemma etale [Smooth π] [Smooth (f ≫ π)] [UniversallyClosed (f ≫ π)]
    (h : Jac p) (t : Test p f π) : Etale f := by
  rw [Hom.etale_iff_forall_etaleAt]
  refine open_test (f ≫ π) (U := {x | f.EtaleAt x})
    (isOpen_iff_mem_nhds.mpr fun x hx => EtaleAt.eventually hx) ?_
  intro z hz
  let x := X.ptRes z
  obtain ⟨s,e⟩ := h.factorPt (π.pt (f.pt x)) (by simpa [x] using hz)
  change f.EtaleAt z
  rw [← show x.support = z from pt.support_ptRes ..,
    etaleAt_iff_bijective_relD (g := π) (x := x) rfl rfl (smoothAt ..) (smoothAt ..)]
  have hv (v : π.Tangent (f.pt x)) : ∃! x', f.pt x' = v.dualPt :=
    t v.dualPt (s.map (algebraMap _ _)) (by rw [pt_dualPt, e, pt.pt_map])
  constructor
  · intro v w he
    exact dualPt_injective ((hv _).unique (relD_dualPt _ _ _ v).symm (by rw [he, relD_dualPt]))
  · intro v
    obtain ⟨x',ex⟩ := (hv v).exists
    obtain ⟨w,hw⟩ := exists_dualPt (f := f ≫ π) (x := x) x'
      ((t _ _ e).unique (by rw [pt.pt_map, ex, map_red_dualPt]) rfl)
      (by rw [pt.pt_comp, ex, pt_dualPt, pt.pt_comp])
    exact ⟨w,dualPt_injective (by rw [relD_dualPt, hw, ex])⟩

lemma surjective_of_test [Etale f] [UniversallyClosed π]
    (h : Jac p) (t : Test p f π) : AlgebraicGeometry.Surjective f := by
  refine ⟨open_test π (U := Set.range f) f.isOpenMap.isOpen_range ?_⟩
  intro z hz
  obtain ⟨s,e⟩ := h.factorPt (π.pt (Y.ptRes z)) (by simpa using hz)
  obtain ⟨x,ex⟩ := (t _ _ e).exists
  exact ⟨x.support, by rw [← pt.support_pt, ex, pt.support_ptRes]⟩

lemma Test.diagonal (t : Test p f π) :
    Test p (pullback.diagonal f) (pullback.fst f f ≫ f ≫ π) := by
  intro T _ y s e
  rw [pt.pt_comp, pt.pt_comp] at e
  use (pullback.fst f f).pt y
  constructor
  · apply (IsPullback.of_hasPullback f f).pt_ext
    · rw [← pt.pt_comp, pullback.diagonal_fst, pt.pt_id]
    · rw [← pt.pt_comp, pullback.diagonal_snd, pt.pt_id]
      exact (t _ _ e).unique rfl (by rw [← pt.pt_comp, ← pt.pt_comp, pullback.condition])
  · intro x ex
    rw [← ex, ← pt.pt_comp, pullback.diagonal_fst, pt.pt_id]

lemma iso [Smooth π] [Smooth (f ≫ π)] [IsProper π] [IsProper (f ≫ π)]
    (h : Jac p) (t : Test p f π) : IsIso f := by
  have := IsProper.of_comp f π
  have := h.etale t
  have := h.surjective_of_test t
  have : Mono f := (pullback.isIso_diagonal_iff f).mp
    ((isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨inferInstance, h.surjective_of_test t.diagonal⟩)
  exact Flat.isIso_of_surjective_of_mono f

variable {V W : SchFT R}

lemma isoPt [Smooth V.π] [Smooth W.π] [IsProper V.π] [IsProper W.π]
    (h : Jac p) (g : V ⟶ W)
    (t : ∀ {T : Type} [CommRing T] (s : (Sp S).pt T),
      Bijective (g.pt (s := (Sp.map p).pt s))) : IsIso g := by
  have : Smooth (g.hom ≫ W.π) := by rw [g.over]; infer_instance
  have : IsProper (g.hom ≫ W.π) := by rw [g.over]; infer_instance
  have : IsIso g.hom := h.iso (π := W.π) (by
    intro T _ y s e
    obtain ⟨x,ex⟩ := (t s).2 ⟨y,e⟩
    refine ⟨x.1, congrArg Subtype.val ex, ?_⟩
    intro x' ex'
    let v : V.pt ((Sp.map p).pt s) :=
      ⟨x', by rw [← g.over, pt.pt_comp, ex', e]⟩
    exact congrArg Subtype.val (show v = x from (t s).1 (by rw [ex]; exact Subtype.ext ex')))
  exact SFT.isIso_of_hom g

lemma isoId [Smooth V.π] [Smooth W.π] [IsProper V.π] [IsProper W.π]
    (h : Jac p) (g : V ⟶ W)
    {U : SchFT S} (a : SFT.Cart (Sp.map p) U V) (b : SFT.Cart (Sp.map p) U W)
    (e : a.hom ≫ g.hom = b.hom) : IsIso g := h.isoPt g fun s => by
  rw [← Bijective.of_comp_iff _ (a.ptEquiv s).bijective]
  convert (b.ptEquiv s).bijective using 1
  exact funext fun x => Subtype.ext ((pt.pt_comp ..).symm.trans
    (congrArg (fun f => Hom.pt f x.1) e))

end Jac
end OAI.AlgebraicGeometry.FunctionFieldBSD.Lift
