module

public import OAI.NumberTheory.Langlands.AG.RoseProjective

import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.ClosedMap
import OAI.NumberTheory.Langlands.AG.Projective

import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-!
# Existence and properties of perfected blowups

These are given by the closure in the corresponding perfect rose of
the inverse image of the open. The closure suffices here because the
perfect test spaces are reduced.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space QC

section
variable {k : Type} [Field k] [ChartedAPI k] [StampAPI] {X Y : Space k}
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {M : QC X} {c : M ⟶ unit X}

open perfection (proj)

namespace Rose

lemma blowup_criterion (fg : (imageIdeal c).FG)
    (hx : Charted X) (hy : Charted Y)
    (i : Y ⟶ (Rose c).perfection p) (hi : ClosedImm i)
    (hs : ((imageIdeal c).pull (proj p _ ≫ π c)).good ⊆ Set.range (ptMap i))
    (hd : Dense ((imageIdeal c).pull (i ≫ proj p _ ≫ π c)).good) :
    IsBlowup (imageIdeal c) (i ≫ proj p _ ≫ π c) where
  target := hx
  domain := hy
  fg := fg
  principal := ((route c).pull (i ≫ proj p _)).ideal ▸
    ((route c).pull (i ≫ proj p _)).s.principal
  dense := hd
  universal := by
    intro Z g hz hp dh
    obtain ⟨s, e, hr⟩ := StampAPI.exists_stamp hz (fg.pull g) hp dh
    have := hz.isPerfect p
    let r := Blowup.Route.ofRegular s hr e.symm
    let l := perfection.homLift p (lift r)
    have hl : Dense (ptMap l ⁻¹' Set.range (ptMap i)) := by
      refine dh.mono (Set.Subset.trans ?_ (Set.preimage_mono hs))
      rw [← QIdeal.good_pull]
      exact Set.Subset.rfl
    obtain ⟨a, ha⟩ := hi.exists_lift_of_dense hz.reduced l hl
    refine ⟨a, by dsimp only; rw [← Category.assoc, ha]; rfl, ?_⟩
    intro b hb
    have := hi.defines.mono
    apply (cancel_mono i).mp
    rw [ha]
    apply perfection.hom_ext p
    exact eq_lift r _ hb hr

lemma blowup_dense (fg : (imageIdeal c).FG)
    (hx : Charted X) (hy : Charted ((Rose c).perfection p))
    (hd : Dense ((imageIdeal c).pull (proj p _ ≫ π c)).good) :
    IsBlowup (imageIdeal c) (proj p _ ≫ π c) :=
  blowup_criterion p fg hx hy (𝟙 _) (.of_isIso _) (fun x _ => ⟨x, by simp⟩) hd

variable [AmpleAPI] [Grass.API]

lemma exists_blowup (c : M ⟶ unit X) (hx : Charted X) (hm : M.IsFinite) :
    ∃ (Y : Space k) (i : Y ⟶ (Rose c).perfection p), ClosedImm i ∧
      IsBlowup (imageIdeal c) (i ≫ proj p _ ≫ π c) := by
  have H := (perfected_projMap p (projMap c hm) hx).1
  let S := ((imageIdeal c).pull (proj p _ ≫ π c)).good
  let i := (((Rose c).perfection p).red (closure S)).ι
  have hi : ClosedImm i := H.red_closed isClosed_closure
  have e : Set.range (ptMap i) = closure S := range_red _
  have s : S ⊆ Set.range (ptMap i) := by rw [e]; apply subset_closure
  refine ⟨_, i, hi, blowup_criterion p (imageIdeal_fg _ hm) hx
    (H.red isClosed_closure.isLocallyClosed) i hi s ?_⟩
  rw [QIdeal.pull_comp, QIdeal.good_pull]
  intro x
  rw [hi.pt.isInducing.closure_eq_preimage_closure_image, Set.image_preimage_eq_of_subset s]
  exact e.subset ⟨x, rfl⟩

lemma embeds (hm : M.IsFinite)
    {f : Y ⟶ X} (h : IsBlowup (imageIdeal c) f) :
    ∃ i : Y ⟶ (Rose c).perfection p, ClosedImm i ∧ i ≫ proj p _ ≫ π c = f := by
  obtain ⟨Z, i, hi, hb⟩ := exists_blowup p c h.target hm
  exact ⟨(h.iso hb).hom ≫ i, (ClosedImm.of_isIso _).comp hi, h.iso_hom_comp hb⟩

lemma embeds_proj [IsPerfect p Y] (hm : M.IsFinite)
    {f : Y ⟶ X} (h : IsBlowup (imageIdeal c) f) (r : Blowup.Route c f) :
    ClosedImm (perfection.homLift p r.map) := by
  obtain ⟨i, hi, e⟩ := embeds p hm h
  have w : i ≫ proj p _ = lift r :=
    eq_lift r _ e (r.s.regular h.domain.blowTest (r.ideal.symm ▸ h.dense))
  have e' : perfection.homLift p r.map = i ≫ (ι c).perfection p := by
    apply perfection.hom_ext p
    rw [Category.assoc, Space.Hom.perfection_proj, ← Category.assoc, w]
    rfl
  rw [e']
  exact hi.comp ((closedImm_ι c).perfection p)

end Rose

open Rose

lemma proper_ample_blowup [AmpleAPI] [AmpleDescent] [Grass.API] {I : QIdeal X}
    {f : Y ⟶ X} (h : IsBlowup I f) :
    PQPProper f ∧ ∀ t : QIdeal.Stamp Y, t.ideal = I.pull f → RelAmple f t.L := by
  obtain ⟨M, c, hm, rfl⟩ := h.target.exists_cutter h.fg
  obtain ⟨_, _, hv, _⟩ := h.target.atlas
  obtain ⟨p, _, _, _, _⟩ := hv.domain
  obtain ⟨i, hi, rfl⟩ := embeds p hm h
  have pr := projMap c hm
  obtain ⟨ch, hp⟩ := perfected_projMap p pr h.target
  refine ⟨(PQPProper.of_closedImm h.domain ch hi).comp hp, ?_⟩
  intro t e
  let r := (route c).pull (i ≫ proj p _)
  have ht := t.regular h.domain.blowTest (e.symm ▸ h.dense)
  exact ((perfected_relAmple p pr h.target (ample_stamp c hm)).pull hi.affine.quasiAffine).of_iso
    (ht.iso (r.ideal.trans e.symm))
end

theorem blowupAPI [StampAPI] [∀ (k : Type) [Field k], ChartedAPI k]
    [AmpleAPI] [AmpleDescent] [Grass.API] : BlowupAPI where
  exists_blowup hx _ hf := by
    obtain ⟨M, c, hm, rfl⟩ := hx.exists_cutter hf
    obtain ⟨_, _, hv, _⟩ := hx.atlas
    obtain ⟨p, _, _, _, _⟩ := hv.domain
    obtain ⟨_, _, _, h⟩ := Rose.exists_blowup p c hx hm
    exact ⟨_, _, h⟩
  proper h := (proper_ample_blowup h).1
  ample h := (proper_ample_blowup h).2
  closedImm := by
    intro _ _ p _ _ _ _ _ _ _ hm _ _ h
    exact Rose.embeds_proj p hm h

end OAI.NumberTheory.Langlands.AG
