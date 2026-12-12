module

public import OAI.AlgebraicGeometry.ZilberPink.Interpretation
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth

/-!
# Reading lemma: ambient germs

For the agreement of analytic structures, pass from the description
using an ambient immersion to the one using the abstract analytic
stalks in `Geo.An`. We use surjectivity on stalks.
-/

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Analytic AG _root_.AlgebraicGeometry CategoryTheory
open Filter Topology

variable {D : Datum} {S : Type} [Var S] (p : D.P.af → D.X → S) (A : SchFT ℂ)
  [Smooth A.π] (j : model S ⟶ A) [IsImmersion j.hom]

public theorem AmbientAgreement.sheaf (h : AmbientAgreement p A j) : SheafAgreement p := by
  -- The ambient germs restrict onto all analytic germs
  have hres (y : (model S).ratPt) : ∃ r : HolOs (j.pt y) →+* (model S).π.AOs y,
      Function.Surjective r ∧
      (∀ g, ((model S).π.anHolOs y (r g)).rep =ᶠ[𝓝 y] g.rep ∘ j.pt) ∧
      (∀ g, g.rep ∘ j.pt =ᶠ[𝓝 y] 0 → r g = 0) := by
    -- Ambient germs as analytic germs (smooth).
    let e := RingEquiv.ofBijective (A.π.anHolOs (j.pt y)).toRingHom (A.π.bijective_anHolOs _)
    let a := j.hom.mapAOs (𝟙 _) (by simp) y (j.pt y) rfl
    let r := a.toRingHom.comp e.symm.toRingHom
    refine ⟨r, (j.hom.mapAOs_surjective (𝟙 _) (by simp) y _ rfl).comp
      e.symm.surjective, ?_, ?_⟩
    · intro g
      obtain ⟨v,rfl⟩ := e.surjective g
      change ((model S).π.anHolOs y (a (e.symm (e v)))).rep =ᶠ[𝓝 y] _
      rw [e.symm_apply_apply]
      have eq := j.hom.anHolOs_naturality (ρ := A.π) (𝟙 _) (by simp)
        (Scheme.pt.pt_id _) y
      rw [show ((model S).π.anHolOs y) (a v) = _ from DFunLike.congr_fun eq v]
      exact HolOs.rep_pull _ _ _
    · intro g van
      change g ∈ RingHom.ker r
      refine Ideal.span_le.mpr ?_ (h.vanishes y g van)
      rintro g ⟨v,hv,h0,eq⟩
      have ev : e (A.π.anRaw _ v (j.pt y)) = g := by
        apply HolOs.ext_rep
        change (A.π.anHolOs (j.pt y) _).rep =ᶠ[𝓝 (j.pt y)] _
        rw [A.π.anHolOs_anRaw hv]
        exact (rep_holGerm (A.π.regAt_eval hv)).trans eq.symm
      change a (e.symm g) = 0
      rw [← ev, e.symm_apply_apply]
      unfold a
      erw [Scheme.Hom.anRaw_apply, Scheme.Hom.mapAOs_anOs]
      change (model S).π.anOs y (j.hom.mapOs y.val.support _) = 0
      rw [h0,map_zero]
  constructor
  · intro y
    obtain ⟨r,surj,rep,van⟩ := hres y
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    obtain ⟨g,rfl⟩ := surj v
    apply van
    refine (rep g).symm.trans ?_
    rw [hv]
    simpa only [holGerm_const,map_zero] using! rep_holGerm (x := y) (f := fun _ => 0) regAt_const
  · intro y f
    obtain ⟨r,surj,rep,-⟩ := hres y
    rw [← h.restrictions]
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨g,rfl⟩ := surj v
      exact ⟨g,(rep g).symm.trans hv⟩
    · rintro ⟨g,hg⟩
      exact ⟨r g, (rep g).trans hg⟩
