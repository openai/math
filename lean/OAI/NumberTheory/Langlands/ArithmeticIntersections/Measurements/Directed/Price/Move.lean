module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pull
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Law.Size

/-!
# Free changes of ports

A `Move` is a reversible free process.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price

open scoped Ac NNReal
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C] {H : Type}

structure Move (p : Price C H) (good : C → Prop) (A B : Ports C) (a : IsoA A.obj B.obj) :
    Prop where
  source : A.Good good
  target : B.Good good
  hom : Runs A B a.hom
  inv : Runs B A a.inv
  cheap : p.cost A B a.hom ≤ 0
  return_cheap : p.cost B A a.inv ≤ 0

variable {good : C → Prop} {A B A' B' : Ports C} {p : Price C H}

namespace Move

theorem symm {a} (h : p.Move good A B a) : p.Move good B A a.symm :=
  ⟨h.target, h.source, h.inv, h.hom, h.return_cheap, h.cheap⟩

variable [Zero H] (law : p.Law good)
include law

theorem refl (h : A.Good good) : p.Move good A A (.refl _) :=
  ⟨h, h, .id _, .id _, law.cost_id h, law.cost_id h⟩

theorem trans {a b} (i : p.Move good A B a) (j : p.Move good B A' b) :
    p.Move good A A' (a.trans b) :=
  ⟨i.source, j.target, i.hom.seq j.hom, j.inv.seq i.inv,
    (law.cost_seq i.source i.target j.target i.hom j.hom).trans
      (add_nonpos i.cheap j.cheap),
    (law.cost_seq j.target i.target i.source j.inv i.inv).trans
      (add_nonpos j.return_cheap i.return_cheap)⟩

theorem tensor {a b} (i : p.Move good A A' a) (j : p.Move good B B' b) :
    p.Move good (A ⊗ₚ B) (A' ⊗ₚ B') (a.tensor b) :=
  ⟨i.source.pair j.source, i.target.pair j.target, i.hom.tensor j.hom, i.inv.tensor j.inv,
    (law.cost_tensor i.source i.target j.source j.target i.hom j.hom).le.trans
      (add_nonpos i.cheap j.cheap),
    (law.cost_tensor i.target i.source j.target j.source i.inv j.inv).le.trans
      (add_nonpos i.return_cheap j.return_cheap)⟩

theorem instant {a t c} (h : A.Good good) (k : B.Good good)
    (i : A.At t c) (j : B.At t c) (ha : p.FreeIso c a) : p.Move good A B a :=
  ⟨h, k, .instant i j _, .instant j i _,
    (law.cost_of_at h k i j _).le.trans ha.1,
    (law.cost_of_at k h j i _).le.trans ha.2⟩

variable {L : Type} [Finite L] {F : Format (H × ℝ) L} {s : L → ℝ}

private theorem le {f a b} (hf : Allowed good A B F s f)
    (i : p.Move good A A' a) (j : p.Move good B B' b) :
    p.val A' B' F s (fun l => a.inv ≫ₐ f l ≫ₐ b.hom) ≤ p.val A B F s f :=
  (law.pre_nonpos ⟨hf.source, j.target, hf.scores, fun l => (hf.runs l).seq j.hom⟩ i.target
    i.inv i.return_cheap).trans (law.post_nonpos hf j.target j.hom j.cheap)

theorem eq {f a b} (hf : Allowed good A B F s f)
    (i : p.Move good A A' a) (j : p.Move good B B' b) :
    p.val A' B' F s (fun l => a.inv ≫ₐ f l ≫ₐ b.hom) = p.val A B F s f := by
  have h : Allowed good A' B' F s (fun l => a.inv ≫ₐ f l ≫ₐ b.hom) :=
    ⟨i.target, j.target, hf.scores, fun l => i.inv.seq ((hf.runs l).seq j.hom)⟩
  apply le_antisymm (le law hf i j)
  simpa [IsoA.symm] using le law h i.symm j.symm

end Move

namespace FreeIso

variable {X Y U V : C} {c : ℝ≥0}

theorem symm {a : IsoA X Y} (h : p.FreeIso c a) : p.FreeIso c a.symm := ⟨h.2, h.1⟩

variable [Zero H] (law : p.Law good)
include law

theorem refl (h : good X) : p.FreeIso c (.refl X) :=
  ⟨law.size_id h c, law.size_id h c⟩

theorem trans {a : IsoA X Y} {b : IsoA Y U}
    (hx : good X) (hy : good Y) (hu : good U)
    (i : p.FreeIso c a) (j : p.FreeIso c b) : p.FreeIso c (a.trans b) :=
  ⟨(law.size_seq hx hy hu c c c a.hom b.hom).trans (add_nonpos i.1 j.1),
    (law.size_seq hu hy hx c c c b.inv a.inv).trans (add_nonpos j.2 i.2)⟩

theorem tensor {a : IsoA X Y} {b : IsoA U V}
    (hx : good X) (hy : good Y) (hu : good U) (hv : good V)
    (i : p.FreeIso c a) (j : p.FreeIso c b) : p.FreeIso c (a.tensor b) :=
  ⟨(law.size_tensor hx hy hu hv _ _ a.hom b.hom).le.trans (add_nonpos i.1 j.1),
    (law.size_tensor hy hx hv hu _ _ a.inv b.inv).le.trans (add_nonpos i.2 j.2)⟩

end FreeIso
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price
