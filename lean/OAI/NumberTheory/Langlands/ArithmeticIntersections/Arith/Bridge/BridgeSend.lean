module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! # Arrow passage with typed bundle-category arrows -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A B C D : ∀ i, (R i).B} {X Y Z W : S.B}
  (a : Bridge p A X) (b : Bridge p B Y) (c : Bridge p C Z) (d : Bridge p D W)

def sendB (f : ∀ i, Mor (A i) (B i)) : Mor X Y := a.mor b f

theorem sendB_congr {f g : ∀ i, Mor (A i) (B i)} (h : ∀ᶠ i in U.f, f i = g i) :
    a.sendB b f = a.sendB b g :=
  a.mor_congr b h

theorem sendB_aid : a.sendB a (fun _ => aid _) = aid _ := a.mor_aid

theorem sendB_zero : a.sendB b (fun _ => 0) = 0 := a.mor_zero b

theorem sendB_add (f g) :
    a.sendB b (fun i => f i + g i) = a.sendB b f + a.sendB b g :=
  a.mor_add b f g

theorem sendB_seq (f g) :
    a.sendB c (fun i => f i ≫ₐ g i) = a.sendB b f ≫ₐ b.sendB c g :=
  a.mor_seq b c f g

def tenB : Bridge p (fun i => A i ⊗ₒ B i) (X ⊗ₒ Y) := a.tensor b

def oneB (p : Passage U R S) :
    Bridge p (fun i => tUnit (R i).B) (tUnit S.B) := p.unit

theorem sendB_tensor (f g) :
    (a.tenB b).sendB (c.tenB d) (fun i => f i ⊗ₐ g i) = a.sendB c f ⊗ₐ b.sendB d g :=
  a.mor_tMap b c d f g

theorem sendB_wr (f) :
    (a.tenB b).sendB (c.tenB b) (fun i => f i ▷ₐ B i) = a.sendB c f ▷ₐ Y := by
  rw [sendB_tensor, sendB_aid]

theorem sendB_wl (g) :
    (a.tenB b).sendB (a.tenB c) (fun i => A i ◁ₐ g i) = X ◁ₐ b.sendB c g := by
  rw [sendB_tensor, sendB_aid]

theorem sendB_assoc :
    ((a.tenB b).tenB c).sendB (a.tenB (b.tenB c)) (fun _ => (tAssoc _ _ _).hom) =
      (tAssoc _ _ _).hom :=
  a.mor_tAssoc b c

theorem sendB_braid :
    (a.tenB b).sendB (b.tenB a) (fun _ => (tBraid _ _).hom) = (tBraid _ _).hom :=
  a.mor_tBraid b

theorem sendB_lunit :
    ((oneB p).tenB a).sendB a (fun _ => (tLUnit _).hom) = (tLUnit _).hom :=
  a.mor_tLUnit

theorem sendB_runit :
    (a.tenB (oneB p)).sendB a (fun _ => (tRUnit _).hom) = (tRUnit _).hom :=
  a.mor_tRUnit

def sendIsoB (e : ∀ i, IsoA (A i) (B i)) : IsoA X Y where
  hom := a.sendB b (fun i => (e i).hom)
  inv := b.sendB a (fun i => (e i).inv)
  hom_inv := by rw [← sendB_seq]; simp [sendB_aid]
  inv_hom := by rw [← sendB_seq]; simp [sendB_aid]

include b in
/-- Adjust the bridge so that given coordinate changes act identically. -/
theorem adjustB (e : ∀ i, IsoA (B i) (A i)) :
    ∃ b' : Bridge p B X, b'.sendB a (fun i => (e i).hom) = aid X := by
  let f := S.obj.iso (b.sendIsoB a e)
  refine ⟨b.via f, ?_⟩
  have hf := b.via_mor a f (IsoA.refl _) (fun i => (e i).hom)
  erw [via_refl, IsoA.refl_hom, Mor.seq_aid] at hf
  exact hf.trans f.inv_hom

theorem sendB_compare (c : Bridge p C X) (d : Bridge p D Y)
    {u : ∀ i, Mor (A i) (C i)} {v : ∀ i, Mor (B i) (D i)}
    (hu : a.sendB c u = aid _) (hv : b.sendB d v = aid _)
    {f : ∀ i, Mor (A i) (B i)} {g : ∀ i, Mor (C i) (D i)}
    (h : ∀ᶠ i in U.f, f i ≫ₐ v i = u i ≫ₐ g i) :
    a.sendB b f = c.sendB d g := by
  have hs := a.sendB_congr d h
  rwa [sendB_seq a b, sendB_seq a c, hu, hv, Mor.seq_aid, Mor.aid_seq] at hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge
