module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-! # Transport of domains -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace AddMap

open scoped Ac

variable {R S : Arith} (m : AddMap R S) {A B : R.Bundle}
variable {D : R.C} {u : Mor D A.obj} {w : Mor D B.obj} {f : Mor A.gen B.gen}

theorem bundle_mapIn (u : Mor D A.obj) :
    (m.bundle A).mapIn (m.c.map u) = (m.fiber.app D).hom ≫ₐ m.g.map (A.mapIn u) := by
  change (m.c.seq S.η).map u ≫ₐ (m.fiber.app A.obj).hom ≫ₐ m.g.map A.iso.hom =
    _ ≫ₐ m.g.map (R.η.map u ≫ₐ _)
  rw [← Mor.seq_assoc, m.fiber.natural, Mor.seq_assoc, AF.map_seq]; rfl

theorem roof (h : A.Roof B f u w) :
    (m.bundle A).Roof (m.bundle B) (m.g.map f) (m.c.map u) (m.c.map w) := by
  rw [Bundle.Roof,bundle_mapIn,bundle_mapIn,Mor.seq_assoc,← AF.map_seq]
  rw [show A.mapIn u ≫ₐ f = _ from h]

theorem maxRoof (h : A.MaxRoof B f u w) :
    (m.bundle A).MaxRoof (m.bundle B) (m.g.map f) (m.c.map u) (m.c.map w) where
  roof := m.roof h.roof
  gen := by
    rw [← (m.bundle A).mapIn_epic (m.c.map u), bundle_mapIn]
    exact (IsoA.hom_epic _).seq (m.exactG.map_epic ((A.mapIn_epic _).mpr h.gen))
  sat := h.map_sat m.exactC (fun _ _ => m.isBundle)


theorem rat (h : A.Rat B f) : (m.bundle A).Rat (m.bundle B) (m.g.map f) :=
  (m.maxRoof h.maxRoof).rat

theorem domain (h : A.Rat B f) :
    (m.bundle A).domain (m.bundle B) (m.g.map f) = m.c.sub (A.domain B f) := by
  rw [(m.maxRoof h.maxRoof).domain,← Bundle.range_src,m.exactC.sub_range]

theorem im (h : A.Rat B f) :
    (m.bundle A).im (m.bundle B) (m.g.map f) = m.c.sub (A.im B f) := by
  rw [(m.maxRoof h.maxRoof).im,← Bundle.range_tgt,m.exactC.sub_range]


theorem integral_iff (hm : m.c.Faithful) (h : A.Rat B f) :
    (m.bundle A).Integral (m.bundle B) (m.g.map f) ↔ A.Integral B f := by
  rw [← (m.rat h).domain_eq_top,m.domain h, ← m.c.sub_top,hm.sub_inj,h.domain_eq_top]

variable (A B)

theorem bundle_bipIso_hom :
    (m.bundle (A.bip B)).map ((m.bundle A).bip (m.bundle B)) (m.c.bipIso ..).hom =
      (m.g.bipIso ..).hom := by
  apply bip.ext_in
  · calc
      _ = (m.bundle (A.bip B)).map (m.bundle A) ((m.c.bipIso ..).hom ≫ₐ bip.fst) := by
        rw [Bundle.map_seq _ ((m.bundle A).bip (m.bundle B)),Bundle.map_fst]
      _ = _ := by simp [m.bundle_map]
  · calc
      _ = (m.bundle (A.bip B)).map (m.bundle B) ((m.c.bipIso ..).hom ≫ₐ bip.snd) := by
        rw [Bundle.map_seq _ ((m.bundle A).bip (m.bundle B)),Bundle.map_snd]
      _ = _ := by simp [m.bundle_map]

theorem bundle_bipIso_inv :
    ((m.bundle A).bip (m.bundle B)).map (m.bundle (A.bip B)) (m.c.bipIso ..).inv =
      (m.g.bipIso ..).inv :=
  Bundle.map_inv_of_hom _ _ (m.bundle_bipIso_hom A B)

end AddMap


namespace Map.CutExact

variable {R S : Arith} {m : Map R S} (h : m.CutExact) (A B : R.Bundle)
include h

theorem rat_iff (f : Mor A.gen B.gen) :
    (m.bundle A).Rat (m.bundle B) (m.g.map f) ↔ A.Rat B f := by
  refine ⟨fun k => ?_, fun k => m.rat k⟩
  rw [Bundle.Rat, ← Bundle.d_ne_bot, ← h (A.bip B), Bundle.d_ne_bot]
  have t := k.rational.pull (m.bundle (A.bip B)) (m.c.bipIso ..).hom
  rw [m.bundle_bipIso_hom, ← m.g.sub_graph,(IsoA.hom_monic _).pull_push] at t
  exact t

theorem integral_iff (hm : m.c.Faithful) (f : Mor A.gen B.gen) :
    (m.bundle A).Integral (m.bundle B) (m.g.map f) ↔ A.Integral B f :=
  ⟨fun k => (m.integral_iff hm ((h.rat_iff ..).mp k.rat)).mp k,
   fun k => m.integral_bundle_map _ _ k⟩

