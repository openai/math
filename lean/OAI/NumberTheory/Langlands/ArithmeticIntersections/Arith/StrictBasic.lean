module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowClass
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.WatchBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.AFExact

/-! # Closure of strict maps -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve
open scoped Ac

namespace Bundle

variable {R : Arith} {A B C D : R.Bundle} {f : Mor A.gen B.gen}

theorem Integral.strict (h : A.Integral B f) : A.Strict B f :=
  ⟨h.rat, fun x => x.probe.strictAt h⟩

theorem strict_map (A B : R.Bundle) (i : Mor A.obj B.obj) : A.Strict B (A.map B i) :=
  (A.integral_map B i).strict

theorem strict_aid (A : R.Bundle) : A.Strict A (aid _) := A.integral_aid.strict

theorem strict_zero (A B : R.Bundle) : A.Strict B 0 := (A.integral_zero B).strict

namespace Strict

theorem neg (h : A.Strict B f) : A.Strict B (-f) :=
  ⟨h.rat.neg, fun x => (h.strictAt x).neg⟩

theorem add {g} (h : A.Strict B f) (h' : A.Strict B g) : A.Strict B (f+g) :=
  ⟨h.rat.add h'.rat, fun x => (h.strictAt x).add x.probe (h'.strictAt x)⟩

theorem seq {g} (h : A.Strict B f) (h' : B.Strict C g) : A.Strict C (f ≫ₐ g) :=
  ⟨h.rat.seq h'.rat, fun x => (h.strictAt x).seq x.probe (h'.strictAt x)⟩

theorem tensor {g} (h : A.Strict B f) (h' : C.Strict D g) :
    (A.tensor C).Strict (B.tensor D) (f ⊗ₐ g) :=
  ⟨h.rat.tensor h'.rat, fun x =>
    x.spectator.strict_tensor x.read (h.strictAt x) (h'.strictAt x)⟩

theorem wr (h : A.Strict B f) (C : R.Bundle) :
    (A.tensor C).Strict (B.tensor C) (f ▷ₐ C.gen) := h.tensor C.strict_aid

theorem wl (h : A.Strict B f) (C : R.Bundle) :
    (C.tensor A).Strict (C.tensor B) (C.gen ◁ₐ f) := C.strict_aid.tensor h

end Strict

theorem strictIso_refl (A : R.Bundle) : A.StrictIso A (IsoA.refl _) :=
  ⟨A.strict_aid, A.strict_aid⟩

namespace StrictIso

variable {e : IsoA A.gen B.gen}

theorem symm (h : A.StrictIso B e) : B.StrictIso A e.symm :=
  ⟨h.inv, h.hom⟩

theorem trans {d} (h : A.StrictIso B e) (h' : B.StrictIso C d) :
    A.StrictIso C (e.trans d) :=
  ⟨h.hom.seq h'.hom, h'.inv.seq h.inv⟩

theorem tensor {d} (h : A.StrictIso B e) (h' : C.StrictIso D d) :
    (A.tensor C).StrictIso (B.tensor D) (e.tensor d) :=
  ⟨h.hom.tensor h'.hom, h.inv.tensor h'.inv⟩

end StrictIso
end Bundle

def strictClass (R : Arith) : ArrowClass R where
  allows := Bundle.Strict
  integral {_ _ _} := Bundle.Integral.strict
  seq {_ _ _ _ _} := Bundle.Strict.seq
  add {_ _ _ _} := Bundle.Strict.add
  tensor {_ _ _ _ _ _} := Bundle.Strict.tensor

/-- Bundles with strict rational arrows. -/
abbrev StrictCat (R : Arith) : Ac := R.strictClass.cat

namespace Bundle

variable {R : Arith} (A B C : R.Bundle)

theorem strictIso_mapIso (e : IsoA A.obj B.obj) :
    A.StrictIso B (A.mapIso B e) :=
  ⟨A.strict_map B e.hom, B.strict_map A e.inv⟩

theorem strictIso_tAssoc :
    ((A.tensor B).tensor C).StrictIso (A.tensor (B.tensor C)) (tAssoc ..) :=
  ⟨Integral.strict ⟨_, map_tAssoc_hom ..⟩, Integral.strict ⟨_, map_tAssoc_inv ..⟩⟩

theorem strictIso_tBraid : (A.tensor B).StrictIso (B.tensor A) (tBraid ..) :=
  ⟨Integral.strict ⟨_, map_tBraid_hom ..⟩, Integral.strict ⟨_, map_tBraid_inv ..⟩⟩

theorem strictIso_tLUnit : (R.unit.tensor A).StrictIso A (tLUnit ..) :=
  ⟨Integral.strict ⟨_, map_tLUnit_hom ..⟩, Integral.strict ⟨_, map_tLUnit_inv ..⟩⟩

theorem strictIso_tRUnit : (A.tensor R.unit).StrictIso A (tRUnit ..) :=
  ⟨Integral.strict ⟨_, map_tRUnit_hom ..⟩, Integral.strict ⟨_, map_tRUnit_inv ..⟩⟩

variable {A B C}

theorem strictAt_inv_iff {a} {e : IsoA A.gen B.gen} (h : A.Rat B e.hom) :
    B.StrictAt A a e.inv ↔ A.obsRank B a e.hom = a B.obj := by
  rw [obsRank, h.im_eq_domain, sub_eq_self]
  exact ⟨fun g => g.eq, fun g => ⟨h.inv,g⟩⟩

theorem Strict.strictIso {e : IsoA A.gen B.gen} (h : A.Strict B e.hom)
    (full : ∀ x : Point R, A.obsRank B x e.hom = B.rank) : A.StrictIso B e :=
  ⟨h, h.rat.inv, fun x =>
    (strictAt_inv_iff h.rat).mpr (by rw [full, x.apply_bundle, B.rank_eq_rk])⟩

variable {i : Mor A.obj B.obj} {f : Mor B.gen C.gen}

theorem Rat.cancel_epic (hi : (R.η.map i).Epic) (h : A.Rat C (A.map B i ≫ₐ f)) :
    B.Rat C f := by
  have g : B.Roof C f (A.src _ _ ≫ₐ i) (A.tgt C (A.map B i ≫ₐ f)) := by
    rw [Roof, ← mapIn_seq_map, Mor.seq_assoc]
    exact h.roof
  exact g.rat (by rw [AF.map_seq]; exact h.src_gen_epic.seq hi)

theorem Strict.cancel_epic (hi : i.Epic) (h : A.Strict C (A.map B i ≫ₐ f)) :
    B.Strict C f := by
  have hr := h.rat.cancel_epic (R.exact.map_epic hi)
  refine ⟨hr, fun x => ⟨hr, ?_⟩⟩
  rw [← (h.strictAt x).eq, obsDefect, obsDefect, hr.domain_pre]
  exact x.iso ((hi.seq (Sb.proj_epic _)).iso (Sb.proj_epic _) (by simp [Mor.ker_seq]))
