module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Nat
public import OAI.NumberTheory.Langlands.SegmentSat
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftBundle
import OAI.NumberTheory.Langlands.AF.Resolves.Naturals
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.AFExact

/-!
# Proof of the natural transformation lifting theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R S : Arith}

namespace AddMap

variable (m : AddMap R S) {X Y : R.G} {L : Form X} {M : Form Y}

theorem segment_mono {i : Mor Y X} {hi : i.Monic}
    (h : L.Segment M (.mono i hi)) :
    (m.form L).Segment (m.form M) (.mono (m.g.map i) (m.exactG.map_monic hi)) := by
  rw [← L.form_rep, ← M.form_rep] at h
  obtain ⟨f,hf,hf'⟩ := (Bundle.segment_mono_iff ..).mp h
  apply (Bundle.segment_mono_iff ..).mpr
  have := hf'.bundle
  refine ⟨m.c.map f, by rw [m.bundle_map, hf], ?_⟩
  exact (m.exactC ⟨hf'.monic,f.exact_range,f.range.proj_epic⟩).satMono

theorem segment_epi {p : Mor X Y} {hp : p.Epic}
    (h : L.Segment M (.epi p hp)) :
    (m.form L).Segment (m.form M) (.epi (m.g.map p) (m.exactG.map_epic hp)) := by
  rw [← L.form_rep, ← M.form_rep] at h
  obtain ⟨f,hf,hf'⟩ := (Bundle.segment_epi_iff ..).mp h
  exact (Bundle.segment_epi_iff ..).mpr ⟨m.c.map f, by rw [m.bundle_map, hf], m.exactC.map_epic hf'⟩


theorem segment {q : Sq X Y} (h : L.Segment M q) :
    (m.form L).Segment (m.form M) (m.exactG.sq q) := by
  have hi := (L.rep.d_ne_bot.mp h.hi).segment_incl
  rw [L.form_rep] at hi
  rw [← q.span_proj, ← Sq.mono_seq_epi] at h ⊢
  rw [m.exactG.sq_seq, m.exactG.sq_mono, m.exactG.sq_epi]
  exact (m.segment_mono hi).seq (m.segment_epi (hi.seq_iff.mp h))

theorem interval (h : L.Interval M) : (m.form L).Interval (m.form M) := by
  obtain ⟨_,h⟩ := h
  exact (m.segment h).interval

theorem lift_square (n : AddMap R S) (g : AT m.g n.g)
    (h : ∀ X L, m.IntOn n g X L) :
    ∃ c, m.Square n c g := by
  have hB (A : R.Bundle) : (m.bundle A).Integral (n.bundle A) (g.app A.gen) := by
    rw [← Bundle.integral_form, ← m.form_bundle, ← n.form_bundle]
    exact h _ _
  choose t ht using hB
  let q : AT (R.obj.seq m.c) (R.obj.seq n.c) := {
    app := fun A => t A
    natural := by
      intro A B f
      apply Bundle.map_injective (m.bundle A) (n.bundle B)
      change (m.bundle A).map _ (m.c.map _ ≫ₐ t B) = (m.bundle A).map _ (t A ≫ₐ n.c.map _)
      erw [Bundle.map_seq _ (m.bundle B), Bundle.map_seq _ (n.bundle A),
        ht, ht, m.bundle_map, n.bundle_map]
      exact g.natural _
  }

  obtain ⟨c,hc⟩ := R.resolves_obj.lift_AT m.exactC.rightExact q
  let l := (c.post S.η).seq n.fiber.hom
  let r := m.fiber.hom.seq (g.pre R.η)
  have h₁ : l = r := by
    apply R.resolves_obj.ext_AT (m.exactC.seq S.exact).rightExact
    intro A
    have : IsBundle (R.obj A) := Bundle.isBundle A
    have h := ht (Bundle.of (R.obj A))
    change S.η.map (c.app (R.obj A)) ≫ₐ _ = (m.fiber.app (R.obj A)).hom ≫ₐ _
    erw [hc (Bundle.of (R.obj A))]
    apply (m.fiber.app (R.obj A)).symm.hom_seq_eq_iff.mp
    simp only [Bundle.map, bundle, Bundle.of, IsoA.trans_inv, IsoA.trans_hom, AF.iso_inv,
      AF.iso_hom, IsoA.refl_hom, IsoA.refl_inv, AF.map_aid, Mor.aid_seq] at h
    erw [Mor.seq_aid] at h
    exact h
  exact ⟨c,fun X => congrArg (fun a => a.app X) h₁⟩

end AddMap

theorem SquareAPI.proved : SquareAPI where
  interval := by
    intro R S m n g X Y L M hi hs
    obtain ⟨_,hs⟩ := hs
    exact (m.segment hs).descend (n.segment hs) (m.exactG.square_app n.exactG g _) hi
  lift := AddMap.lift_square
  unique := by
    intro R S m n g c d hc hd
    apply R.resolves_obj.ext_AT m.exactC.rightExact
    intro A
    exact Bundle.map_injective (m.bundle A) (n.bundle A)
      ((hc.bundle_map A).trans (hd.bundle_map A).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
