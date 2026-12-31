module

public import OAI.NumberTheory.Langlands.ResolutionArrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AF.AFGraph

/-! # Effect of based maps on wire arrows -/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open ArithmeticIntersections.Arith

variable {C : Ac} {R S : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} {X Y Z : C}

namespace AF

variable (F : AF C R.B) (f : Mor (F.bundle X).gen (F.bundle Y).gen)

theorem genGraph_ker :
    F.genGraph f = ((F.seq R.gen).map bip.fst ≫ₐ f - (F.seq R.gen).map bip.snd).ker := by
  ext x
  change f ((F.seq R.gen).map bip.fst |>.act x) = _ ↔ _
  rw [Mor.mem_ker, Mor.sub_apply, Mor.seq_apply, sub_eq_zero]

theorem genGraph_pull :
    F.genGraph f = (((F.bundle (bip X Y)).map
      ((F.bundle X).bip (F.bundle Y))) (R.obj.map (F.bipIso X Y).hom)).pull f.graph := by
  let j := ((F.bundle (bip X Y)).map
      ((F.bundle X).bip (F.bundle Y))) (R.obj.map (F.bipIso X Y).hom)
  have a : j ≫ₐ bip.fst = (F.seq R.gen).map bip.fst := by
    unfold j
    rw [← Bundle.map_fst (F.bundle X) (F.bundle Y), Bundle.map_seq_map]
    exact congrArg R.gen.map (F.bipIso_hom_fst X Y)
  have b : j ≫ₐ bip.snd = (F.seq R.gen).map bip.snd := by
    unfold j
    rw [← Bundle.map_snd (F.bundle X) (F.bundle Y), Bundle.map_seq_map]
    exact congrArg R.gen.map (F.bipIso_hom_snd X Y)
  ext x
  rw [Mor.mem_pull, Mor.mem_graph]
  change f ((F.seq R.gen).map bip.fst |>.act x) =
    ((F.seq R.gen).map bip.snd).act x ↔ _
  rw [← a, ← b, Mor.seq_apply, Mor.seq_apply]

theorem rational_genGraph :
    (F.bundle (bip X Y)).Rational (F.genGraph f) ↔ (F.bundle X).Rat (F.bundle Y) f := by
  rw [genGraph_pull, Bundle.Rat]
  refine ⟨fun h => ?_, fun h => h.pull ..⟩
  have h' := h.pull ((F.bundle X).bip (F.bundle Y)) (R.obj.map (F.bipIso X Y).inv)
  erw [← Mor.seq_pull, Bundle.map_seq_map, ← R.obj.map_seq,
    IsoA.inv_hom, R.obj.map_aid, Bundle.map_aid, Mor.aid_pull] at h'
  exact h'

end AF


namespace ArithmeticIntersections.Arith.BasedAddMap

variable {F : AF C R.B} {G : AF C S.B} (m : BasedAddMap F G)
variable (f : Mor (F.bundle X).gen (F.bundle Y).gen)

theorem giso_arrow : (m.giso X).hom ≫ₐ m.arrow f = m.g.map f ≫ₐ (m.giso Y).hom := by
  rw [arrow, IsoA.hom_inv_seq]

theorem arrow_seq (g : Mor (F.bundle Y).gen (F.bundle Z).gen) :
    m.arrow (f ≫ₐ g) = m.arrow f ≫ₐ m.arrow g := by simp [arrow]

theorem arrow_sub (g : Mor (F.bundle X).gen (F.bundle Y).gen) :
    m.arrow (f - g) = m.arrow f - m.arrow g := by
  rw [arrow, m.g.map_sub, Mor.sub_seq, Mor.seq_sub]; rfl

theorem arrow_injective (hm : m.g.Faithful) :
    Function.Injective (m.arrow (X := X) (Y := Y)) := by
  intro f g h
  unfold arrow at h
  exact hm ((m.giso _).hom_monic.cancel.mp ((m.giso _).inv_epic.cancel.mp h))

theorem arrow_map (i : Mor X Y) :
    m.arrow ((F.seq R.gen).map i) = (G.seq S.gen).map i := by
  apply (m.giso X).hom_epic.cancel.mp
  rw [giso_arrow]
  have h := congrArg S.gen.map (m.iso.natural i)
  rw [AF.map_seq, AF.map_seq] at h
  change ((m.bundle (F.bundle X)).map (m.bundle (F.bundle Y)) (m.c.map (R.obj.map (F.map i)))) ≫ₐ _ = _
    at h
  rw [m.bundle_map] at h
  exact h


theorem cut_ker : m.cut f.ker = (m.arrow f).ker := by
  rw [cut, m.exactG.sub_ker, arrow, IsoA.push_eq_pull, Mor.ker_seq, (IsoA.hom_monic _).ker_seq]

theorem cut_range : m.cut f.range = (m.arrow f).range := by
  rw [cut, m.exactG.sub_range, arrow, (IsoA.inv_epic _).range_seq, Mor.range_seq]

theorem cut_genGraph : m.cut (F.genGraph f) = G.genGraph (m.arrow f) := by
  rw [AF.genGraph_ker, AF.genGraph_ker, m.cut_ker, m.arrow_sub, m.arrow_seq, m.arrow_map, m.arrow_map]

theorem rat_arrow_iff :
    (G.bundle X).Rat (G.bundle Y) (m.arrow f) ↔
      (m.bundle (F.bundle X)).Rat (m.bundle (F.bundle Y)) (m.g.map f) := by
  let X' := m.bundle (F.bundle X)
  let Y' := m.bundle (F.bundle Y)
  constructor
  · intro h
    have h' := ((X'.rat_map (G.bundle X) (m.ciso X).hom).seq h).seq
      ((G.bundle Y).rat_map Y' (m.ciso Y).inv)
    change X'.Rat Y' (((m.giso X).hom ≫ₐ m.arrow f) ≫ₐ (m.giso Y).inv) at h'
    rwa [giso_arrow, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] at h'
  · intro h
    exact ((G.bundle X).rat_map X' (m.ciso X).inv).seq
      (h.seq (Y'.rat_map (G.bundle Y) (m.ciso Y).hom))


theorem domain_arrow (hf : (F.bundle X).Rat (F.bundle Y) f) :
    (G.bundle X).domain (G.bundle Y) (m.arrow f) = m.sub ((F.bundle X).domain (F.bundle Y) f) := by
  let X' := m.bundle (F.bundle X)
  let Y' := m.bundle (F.bundle Y)
  change (G.bundle X).domain (G.bundle Y) ((G.bundle X).map X' (m.ciso X).inv ≫ₐ
      m.g.map f ≫ₐ Y'.map (G.bundle Y) (m.ciso Y).hom) = _
  rw [((m.rat hf).seq (Y'.rat_map _ _)).domain_pre, (m.rat hf).domain_post_iso,
    m.domain hf, sub, IsoA.push_eq_pull]

theorem rat_arrow (hf : (F.bundle X).Rat (F.bundle Y) f) :
    (G.bundle X).Rat (G.bundle Y) (m.arrow f) :=
  (m.rat_arrow_iff f).mpr (m.rat hf)

theorem integral_arrow (hf : (F.bundle X).Integral (F.bundle Y) f) :
    (G.bundle X).Integral (G.bundle Y) (m.arrow f) := by
  rw [← (m.rat_arrow f hf.rat).domain_eq_top, m.domain_arrow f hf.rat, hf.domain_eq_top, sub,
    IsoA.push_eq_pull, AF.sub_top, Mor.pull_top]

private theorem axis {D : Ac} [Abel D] (L : AF C D) :
    (L.prodSb ⊥ ⊤ : Sb (L (bip X Y))) = (L.map bip.fst).ker := by
  ext
  simp

theorem mem_range_arrow_iff (hm : m.g.Faithful)
    (g : Mor (G.bundle X).gen (G.bundle Y).gen) :
    g ∈ Set.range (m.arrow (X := X) (Y := Y)) ↔
      G.genGraph g ∈ Set.range (m.cut (X := bip X Y)) := by
  constructor
  · rintro ⟨f, rfl⟩; exact ⟨_, m.cut_genGraph f⟩
  rintro ⟨U, hU⟩
  have e : m.cut ((F.seq R.gen).prodSb (X := X) (Y := Y) ⊥ ⊤) = (G.seq S.gen).prodSb ⊥ ⊤ := by
    rw [axis, axis, m.cut_ker, m.arrow_map]
  unfold cut at hU e
  let i := (m.giso (bip X Y)).hom_monic
  suffices ∃ f : Mor (F.bundle X).gen (F.bundle Y).gen, F.genGraph f = U by
    obtain ⟨f, rfl⟩ := this
    exact ⟨f, (G.seq S.gen).graphSb_inj.mp ((m.cut_genGraph f).symm.trans hU)⟩
  apply (F.seq R.gen).of_complement
  · apply hm.sub_injective
    apply i.push_injective
    rw [m.exactG.sub_inf, i.push_inf, hU, e, AF.sub_bot, Mor.push_bot]
    exact (G.seq S.gen).graphSb_inf g
  · apply hm.sub_injective
    apply i.push_injective
    rw [m.exactG.sub_sup, Mor.push_sup, hU, e, AF.sub_top, Mor.push_top, (IsoA.hom_epic _).range]
    exact (G.seq S.gen).graphSb_sup g


theorem integral_arrow_iff (hm : m.c.Faithful) (hf : (F.bundle X).Rat (F.bundle Y) f) :
    (G.bundle X).Integral (G.bundle Y) (m.arrow f) ↔ (F.bundle X).Integral (F.bundle Y) f := by
  rw [← (m.rat_arrow f hf).domain_eq_top, ← hf.domain_eq_top, m.domain_arrow f hf, sub]
  refine ⟨fun e => hm.sub_injective ((m.ciso X).hom_monic.push_injective ?_), fun e => ?_⟩
  · rw [e, AF.sub_top, IsoA.push_eq_pull, Mor.pull_top]
  · rw [e, AF.sub_top, IsoA.push_eq_pull, Mor.pull_top]

end ArithmeticIntersections.Arith.BasedAddMap

theorem ArithmeticIntersections.Arith.BasedMap.rat_arrow_iff [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B} (m : BasedMap F G) (hm : m.CutExact)
    (f : Mor (F.bundle X).gen (F.bundle Y).gen) :
    (G.bundle X).Rat (G.bundle Y) (m.arrow f) ↔ (F.bundle X).Rat (F.bundle Y) f :=
  (m.toBasedAddMap.rat_arrow_iff f).trans (hm.rat_iff _ _ f)

