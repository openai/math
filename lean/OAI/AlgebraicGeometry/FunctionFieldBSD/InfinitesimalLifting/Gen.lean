module

public import OAI.NumberTheory.Transcendence.Geo.Log.Pole
public import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Function

import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-! # Specialization criterion for regular functions -/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open Topology Filter

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}
  {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

lemma pt.evalOs_comp_gen {x : X.pt R} {y : X.pt S} (φ : R →+* S)
    (e : x.map φ = y) (h : y.support ⤳ x.support) :
    y.evalOs.comp (X.generizationOs h) = φ.comp x.evalOs := by
  apply ptOs_map_injective
  rw [← pt.map_map, ← pt.map_map, ptOs_map_generizationOs,
    pt.ptOs_map_evalOs, pt.ptOs_map_evalOs, e]

lemma Hom.mapOs_comp_gen (f : X ⟶ Y) {x y : X} (h : y ⤳ x) :
    (f.mapOs y).comp (Y.generizationOs (h.map f.continuous)) =
      (X.generizationOs h).comp (f.mapOs x) := by
  apply ptOs_map_injective
  rw [← pt.map_map, ← pt.map_map, ptOs_map_generizationOs,
    ← pt_ptOs, ← pt_ptOs, ← pt.pt_map, ptOs_map_generizationOs]

private lemma reg_gen [IsLocallyNoetherian X] (a : X.Raw)
    (h : ∀ (z y : X) (g : y ⤳ z), X.generizationOs g (a z) = a y) (x : X) :
    X.RegAt x a := by
  obtain ⟨s, hs⟩ := exists_section_of_local (fun z => z.eval a) (by
    intros A B _ _ _ _ z φ
    let g := z.specializes_support_map φ
    change (z.map φ).evalOs (a _) = φ (z.evalOs _)
    rw [← h _ _ g]
    exact DFunLike.congr_fun (pt.evalOs_comp_gen φ rfl g) _)
  have : a = fun y => s y () := by
    funext y
    simpa only [pt.eval_ptOs, readO_ptOs] using hs (X.ptOs y)
  rw [this, ← regAt_𝒪]
  exact s.isGlobal.regAt _

lemma regAt_of_gen [IsLocallyNoetherian X] (a : X.Raw) (x : X)
    (h : ∀ᶠ z in 𝓝 x, ∀ (y : X) (g : y ⤳ z), X.generizationOs g (a z) = a y) :
    X.RegAt x a := by
  obtain ⟨U, hu, op, hx⟩ := mem_nhds_iff.mp h
  let V : X.Opens := ⟨U, op⟩
  apply (V.ι.regAt_rawMap_iff ⟨x,hx⟩ a).mp
  refine reg_gen _ (fun z y g => ?_) _
  rw [Hom.rawMap_apply, Hom.rawMap_apply, ← @hu (V.ι z) z.2 (V.ι y) (g.map V.ι.continuous)]
  exact (DFunLike.congr_fun (V.ι.mapOs_comp_gen g) _).symm

end AlgebraicGeometry.Scheme
