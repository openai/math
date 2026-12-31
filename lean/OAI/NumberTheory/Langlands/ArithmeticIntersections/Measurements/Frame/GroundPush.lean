module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Realization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Along
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FrameRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.FramePush

/-! # Arithmetic frames under extension -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open Arith
open scoped Ac

variable {I : Type} {c : Clock I} {T S : Arith} {F : Frame c T.B}

theorem Ground.push (h : F.Ground) {m : Map T S} (hm : m.Strong) :
    (F.push m.bundleT).Ground where
  toLaw := h.toLaw.push _
  valid := (h.toLaw.push m.bundleT).generic.valid fun X =>
    (m.rank_eq _).trans (h.valid.len_obj X)
  neutral X := (hm.neutral_iff _).mpr (h.neutral X)

variable (F) (m : Map T S)

theorem gen_push_map (X Y) (M) :
    (F.push m.bundleT).generic.map X Y M = m.g.map (F.generic.map X Y M) :=
  m.bundle_map (F.bun X) (F.bun Y) (F.map X Y M)

theorem gen_push_mul (X Y) :
    ((F.push m.bundleT).generic.mul X Y).hom =
      (m.tg.mul _ _).hom ≫ₐ m.g.map (F.generic.mul X Y).hom := by
  refine (S.gen.map_seq (m.bundleT.mul _ _).hom
    (m.bundleT.map (F.mul X Y).hom)).trans ?_
  exact congrArg₂ (· ≫ₐ ·) (m.mul_hom (F.bun X) (F.bun Y))
    (m.bundle_map ((F.bun X).tensor (F.bun Y)) (F.bun _) _)

theorem gen_push_unit :
    (F.push m.bundleT).generic.unit.hom =
      m.tg.unit.hom ≫ₐ m.g.map F.generic.unit.hom := by
  refine (S.gen.map_seq m.bundleT.unit.hom (m.bundleT.map F.unit.hom)).trans ?_
  exact congrArg₂ (· ≫ₐ ·) m.unit_hom (m.bundle_map T.unit (F.bun _) _)

private theorem via_mor_left {R : I → Arith} {p : Passage c.U R S}
    {A B : ∀ i, (R i).Bundle} {X Y X' : S.Bundle}
    (a : Bridge p A X) (b : Bridge p B Y)
    (e : IsoA X.obj X'.obj) (f) :
    a.mor b f = e.hom ≫ₐ (a.via e).mor b f := by
  have h := Bridge.via_mor a b e (IsoA.refl _) f
  rw [Bridge.via_refl, IsoA.refl_hom, Mor.seq_aid] at h
  rw [h, IsoA.hom_inv_seq]

variable {F m} {R : I → Arith} {J : ∀ i, Ribbon (R i).B}
  {L : Arith} {s : Map T L} {l : ALim c.U R s}

theorem Realization.push_exists (r : F.Realization J l.pass)
    (hm : m.Strong) (reg : S.Reg) :
    Nonempty ((F.push m.bundleT).Realization J (l.passAlong m hm reg)) :=
  ⟨{
    bridge a := (r.bridge a).along m hm reg
    map a b f M h :=
      ((r.bridge a).along_mor (r.bridge b) m hm reg f).trans
        (congrArg m.c.map (r.map a b f M h))
    mul := by
      intro X Y a b t f hf
      have h := ((r.bridge a).tensor (r.bridge b)).along_mor (r.bridge t) m hm reg f
      rw [Bridge.along_tensor] at h
      refine (via_mor_left (X' := m.bundle ((F.bun X).tensor (F.bun Y))) _ _ (m.tc.mul _ _) _).trans ?_
      erw [h, r.mul a b t f hf]
      rfl
    unit := by
      intro a f hf
      have h := l.pass.unit.along_mor (r.bridge a) m hm reg f
      rw [Bridge.along_unit] at h
      refine (via_mor_left (X' := m.bundle T.unit) _ _ m.tc.unit _).trans ?_
      erw [h, r.unit a f hf]
      rfl
  }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
