module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Answers
public import OAI.NumberTheory.Langlands.LatticeModifications.SlideView

/-! Subobject comparison for a view along a revision. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications PIT Supply Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Theme I}
variable (x : Years K S) (U : UFrame I) (c : Seal.Mode) (F : Face) (m : S.Records)
variable {Z : Type}

open Lab Probe _root_.Filter
open scoped Ac

variable {x U c F m} {n : S.Records}
  {wide wide' : Qty → Prop}
  {R : Recipe U (x.lamp m) Z} {R' : Recipe U (x.lamp n) Z} {z : Z}
  {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ F}
  {a : Wheel x m d} {b : Wheel x n d} {r r' : ℝ}
  {v : seed x U F m} {X : (x.venue U c F m).C.Obj}
  {u : (showSeed x U c F m).obj v ⟶ X}

/-- Subobject crossing law for inclusion (defeq `Tide.RiseCross`). -/
abbrev SlideCross (F : Face) (wide : Qty → Prop)
    (R : Recipe U (x.lamp m) Z) (R' : Recipe U (x.lamp n) Z) :=
  ∀ {q i w d c}, wide q → Swell (x.machine m) (m.station U F) q i w d c →
    ∀ (e : ∀ᶠ j in U.f, glow (x.lamp m) i j = glow (x.lamp n) i j) z,
      Mor.push (ULPlan.rankedJump e).hom (R.k q i z) = R'.k q i z

omit [Serre.Available] in
private theorem push_back {A : Ac} [Abel A] {X Y : A} (i : IsoA Y X)
    {p : Sb X} {q : Sb Y} (h : i.inv.push p = q) : i.hom.push q = p := by
  rw [← h, ← Mor.seq_push, i.inv_hom, Mor.aid_push]

private theorem jump_cross (cross : SlideCross F wide R R')
    {i i' q q' w mk c}
    (hi : i = i') (hq : q = q')
    (far : wide q) (sw : Swell (x.machine m) (m.station U F) q i w mk c)
    (e : ∀ᶠ j in U.f, glow (x.lamp n) i' j = glow (x.lamp m) i j) (z) :
    Mor.push (ULPlan.rankedJump e).hom (R'.k q' i' z) = R.k q i z := by
  subst i' q'
  exact push_back (ULPlan.rankedJump e) (cross far sw (e.mono fun _ => Eq.symm) z)

variable {f : (program x U F m).seeds.Map (program x U F n).seeds}

/-- Spelling to avoid re-based readers in the interface. -/
theorem slide (s : Slider (M := x.machine m) (R := (x.machine n).R)
      (program x U F m) (program x U F n) (.id _) f a b)
    (h : a.Loaded (program x U F m) (.id _))
    (rp : Reply x U c F m wide R z st r a (.id _) v u)
    (cross : SlideCross F wide R R') :
    ∃ mth : ((b.roll (program x U F n)).pre f).Match (a.roll (program x U F m)),
      ∀ t hl, far x U F m wide a v t →
        Mor.push (mth.iso v t hl).hom (cut x U F n R' z b (f.obj v) t) =
        cut x U F m R z a v t := by
  refine ⟨s.view h (x.viewer m) (fun _ _ => id), fun t hl ww => ?_⟩
  obtain ⟨_,sw⟩ := rp.swell t hl
  have eq := s.plate v t
  exact jump_cross cross (congrArg Sheet.box eq)
    (congrArg (fun p => p.tag.width) eq) ww sw (s.view_ae h (x.viewer m) v t) z

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
