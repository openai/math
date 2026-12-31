module

public import OAI.NumberTheory.Langlands.AG.Well
public import OAI.NumberTheory.Langlands.AG.BlowupAPI
import OAI.NumberTheory.Langlands.AG.Specializes
import OAI.NumberTheory.Langlands.AG.ClosedReduced

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Well
open _root_.CategoryTheory Space QIdeal

variable {k : Type} [Field k] {X Y : Space k}

section
variable [ChartedAPI k]

lemma restrictDense (hx : PerfectQP X) {U : Set X.Pt} (hu : IsOpen U) :
    ∃ (Y : Space k) (f : Y ⟶ X), PerfectQP Y ∧ PQPProper f ∧ IsoAbove f U ∧ Dense (ptMap f ⁻¹' U) := by
  have hc : IsClosed (closure U) := isClosed_closure
  refine ⟨_, _, hx.red hc.isLocallyClosed, hx.charted.red_proper hc, ?_, ?_⟩
  · intro A x h
    have h' : (X.red (closure U)).mem x :=
      map_mem_red (X.onSet U).ι (fun u _ => subset_closure <| by
        exact (range_ptMap_onSet U).le ⟨u, rfl⟩)
        ((hx.openImm (openImm_onSet hu)).charted.reduced ⟨x, h⟩)
    exact ⟨⟨x, h'⟩, rfl, fun _ e => Subtype.ext e⟩
  · intro y
    have hi := (hx.charted.red_closed hc).pt.isInducing
    rw [hi.closure_eq_preimage_closure_image, Set.image_preimage_eq_inter_range, range_red,
      Set.inter_eq_left.mpr subset_closure]
    rw [Set.mem_preimage]
    exact (range_red _).le ⟨y, rfl⟩
end

open TopologicalSpace

lemma denseSpec [ChartDimAPI k] (hx : Charted X) {V : Set X.Pt}
    (hv : IsOpen V) (hd : Dense V) (p : X.Pt) : ∃ q ∈ V, q ⤳ p := by
  have := hx.noetherian
  have := hx.quasiSober
  have c := irreducibleComponent_mem_irreducibleComponents p
  obtain ⟨U, u, n, s⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ c
  obtain ⟨y, y1, y2⟩ := hd.inter_open_nonempty U u n
  obtain ⟨q, h⟩ := QuasiSober.sober c.1 (isClosed_of_mem_irreducibleComponents _ c)
  exact ⟨q, (h.specializes (s y1)).mem_open hv y2, h.specializes mem_irreducibleComponent⟩

theorem inputs [ChartDimAPI k] [BlowupAPI] : Inputs k where
  curve hy V hv hd p := by
    obtain ⟨q, hq, e⟩ := denseSpec hy.charted hv hd p
    obtain ⟨A, y, rfl, rfl⟩ := hy.specializes e
    exact ⟨A, y, _, hq, rfl⟩
  changeSpace {X} hx I hi U hu hg := by
    obtain ⟨Y, f, b⟩ := hx.charted.exists_blowup hi
    have hy := b.proper.rep.domain hx
    have iso : IsoAbove f U := by
      have sq := (X.onSet U).isPullback_preimage f
      have hx' := hx.openImm (openImm_onSet hu)
      exact IsoAbove.iff_isIso.mpr (b.base_good sq hx'.charted
        ((b.proper.base sq).rep.domain hx').charted ((range_ptMap_onSet U).le.trans hg))
    obtain ⟨Z, g, hz, hp, hiso, hd⟩ := restrictDense hy (hu.preimage (continuous_ptMap f))
    have hd' : Dense (ptMap (g ≫ f) ⁻¹' U) :=
      hd.mono (by intro z h; rw [Set.mem_preimage, ptMap_comp]; exact h)
    refine ⟨Z, g ≫ f, hz, hp.comp b.proper, hiso.comp iso, hd', ?_⟩
    obtain ⟨s, e, hs⟩ := StampAPI.exists_stamp hz.charted.blowTest
      (hi.pull (g ≫ f)) (b.principal.pull g)
      (by rw [good_pull]; exact hd'.mono (Set.preimage_mono hg))
    exact ⟨s, hs, e⟩

end OAI.NumberTheory.Langlands.AG.Well
