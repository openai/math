module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Float
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.After
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.ShelfPush

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {I : Type} {c : Clock I}
open Arith
variable {C : Ac.{0}} [Tensor C] {R : I → Arith} {S : Arith}
variable {J : Ribbon C} {G : ∀ i, TFun C (R i).B} {p : Passage c.U R S}


section

variable {X Y : ∀ i, (R i).Bundle} {A : S.Bundle}

private theorem preimage (a : Bridge p X A) (f : ∀ i, IsoA (Y i).obj (X i).obj) :
    ∃ b : Bridge p Y A, b.mor a (fun i => (f i).hom) = aid _ := by
  let := p.coherent_src
  have u : UI c.U Y := a.ui.of_iso (.of_forall fun i => ⟨(f i).symm⟩)
  let b := p.bridge u
  let e := b.morIso a f
  refine ⟨b.via e, ?_⟩
  have h := b.via_mor a e (.refl _) (fun i => (f i).hom)
  rw [a.via_refl] at h
  rw [h]
  change e.inv ≫ₐ e.hom ≫ₐ aid _ = _
  rw [Mor.seq_aid, e.inv_hom]

end

private theorem switch {X X' Y Y' : ∀ i, (R i).Bundle} {A B : S.Bundle}
    {a : Bridge p X A} {a' : Bridge p X' A} {b : Bridge p Y B} {b' : Bridge p Y' B}
    {k l} (hk : a.mor a' k = aid _) (hl : b.mor b' l = aid _)
    {f g} (h : ∀ i, f i ≫ₐ l i = k i ≫ₐ g i) : a.mor b f = a'.mor b' g := by
  have e := congrArg (a.mor b') (funext h)
  rwa [a.mor_seq b, a.mor_seq a', hk, hl, Mor.seq_aid, Mor.aid_seq] at e

structure Swim (K : ∀ i, Ribbon (R i).B) (p : Passage c.U R S) (F : Frame c S.B) where
  bridge (X : PureWire c) : Bridge p (fun i => (shelf (K i) X i).obj) (F X)
  mat (X Y) (h : X.energy = Y.energy) (m) :
    (bridge X).mor (bridge Y) (fun i => shelfMap (K i) X Y i (m i)) = F.map X Y m
  mul (X Y) :
    ((bridge X).tensor (bridge Y)).mor (bridge (X.tensor Y))
      (fun i => (shelfMul (K i) X Y i).hom) = (F.mul X Y).hom

variable {F : Frame c S.B}

theorem Swim.float [QLinear C] (s : Swim (fun i => J.push (G i)) p F) :
    Nonempty (Float J G p F) := by
  have pre (X : PureWire c) := preimage (Y := fun i => G i (shelf J X i).obj)
    (s.bridge X) (fun i => (R i).obj.iso (shelfPush J (G i) X i))
  choose b hb using pre
  change ∀ X, (b X).mor _ (fun i => (shelfPush J (G i) X i).hom) = _ at hb
  refine ⟨⟨b, ?_, ?_⟩⟩
  · intro X Y h m
    exact (switch (hb X) (hb Y) fun i => shelfPush_map J (G i) X Y i (m i)).trans (s.mat X Y h m)
  · intro X Y
    have hk := ((b X).mor_tMap (b Y) (s.bridge X) (s.bridge Y)
      (fun i => (shelfPush J (G i) X i).hom) (fun i => (shelfPush J (G i) Y i).hom))
    rw [hb, hb, tMap_aid] at hk
    refine (switch hk (hb _) ?_).trans (s.mul X Y)
    intro i
    exact (Mor.seq_assoc ..).trans (shelfPush_mul J (G i) X Y i)

def Swim.after {K : ∀ i, Ribbon (R i).B} (s : Swim K p F)
    {T : Arith} (m : Map S T) (hm : m.Strong) (reg : T.Reg) :
    Swim K (p.after m hm reg) (F.push m.bundleT) where
  bridge X := (s.bridge X).after m hm reg
  mat X Y h u :=
    ((s.bridge X).after_mor _ m hm reg _).trans (congrArg m.c.map (s.mat X Y h u))
  mul X Y := by
    let a := ((s.bridge X).after m hm reg).tensor ((s.bridge Y).after m hm reg)
    let b := (s.bridge (X.tensor Y)).after m hm reg
    let t := m.tc.mul (F X).obj (F Y).obj
    have v := a.via_mor (Z := m.bundle (F X ⊗ₒ F Y)) b t (.refl _) (fun i => (shelfMul (K i) X Y i).hom)
    rw [b.via_refl, ← (s.bridge X).after_tensor (s.bridge Y) m hm reg] at v
    dsimp only [b] at v
    erw [Bridge.after_mor, s.mul, IsoA.refl_hom, Mor.seq_aid] at v
    refine (congrArg (t.hom ≫ₐ ·) v).trans ?_ |>.symm
    rw [← Mor.seq_assoc, t.hom_inv, Mor.aid_seq]
    rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
