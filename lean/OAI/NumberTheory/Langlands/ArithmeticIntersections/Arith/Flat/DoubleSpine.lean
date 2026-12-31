module

public import OAI.NumberTheory.Langlands.CanonTail
public import OAI.NumberTheory.Langlands.ULPlan.Double
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stacking canonical comparison frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T Tw : I → Arith} {S Sw S' Sw' : Arith}
  {t : ∀ i, Map (T i) (Tw i)} {s : Map S Sw} {s' : Map S' Sw'}
  (l : ∀ i, ALim (V i) (R i) (t i))
  (k : ALim U T s)
  (w : ALim (U.bind V) (fun ij => R ij.1 ij.2) s')

variable [Serre.Available.{0}]

local notation "P" => fun i => ALim.plan (V i) (R i)
local notation "Q" => U.ranked (fun i => ULPlan.cat (ALim.plan (V i) (R i)))
local notation "H" => ALim.plan U T

abbrev mid (U : UFrame I) :=
  U.rankedFamilyT (fun i => (l i).anchor) (fun i => (l i).anchor_scales)

-- note arg order l U as l declared earlier.
abbrev stem := k.anchor.seq (mid l U)

theorem stem_scales : (stem l k).Scales 1 :=
  k.anchor_scales.seq_one (U.rankedFamily_scales ..)

theorem stem_equiv (h : ∀ i, (t i).g.IsEquiv) (e : s.g.IsEquiv) :
    (stem l k).IsEquiv :=
  (k.anchor_equiv e).seq (U.rankedFamily_equivalence _ _ (fun i => (l i).anchor_equiv (h i)))

variable {l k}
  {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C' : S.Bundle}
  (b : ∀ i, Bridge (l i).pass (A i) (B i)) (c : Bridge k.pass B C)
  (b' : ∀ i, Bridge (l i).pass (A' i) (B' i)) (c' : Bridge k.pass B' C')

abbrev stack : (Q).cat :=
  (Q).obj (fun i => (b i).atPlan) (by
    obtain ⟨r,h⟩ := c.ui.gen.2
    refine ⟨r,h.mono fun i hi => ?_⟩
    rw [(len _).iso (b i).spine, (l i).anchor_scales.len_eq]
    exact hi)

def neck : IsoA (stack b c) ((mid l U) c.atPlan) :=
  (Q).iso _ _ (fun i => (b i).spine)

def vertebra : IsoA (stack b c) ((stem l k) C.gen) :=
  (neck b c).trans ((mid l U).iso c.spine)

theorem neck_hom :
    (neck b c).hom = (Q).map _ _ (fun i => (b i).spine.hom) :=
  ULPlan.iso_hom ..

theorem vertebra_hom :
    (vertebra b c).hom = (neck b c).hom ≫ₐ (mid l U).map c.spine.hom := rfl

theorem neck_map (f : ∀ i j, Mor (A i j).obj (A' i j).obj) :
    (Q).double P (stack b c) (stack b' c')
      (fun i j => (A i j).map (A' i j) (f i j)) ≫ₐ (neck b' c').hom =
      (neck b c).hom ≫ₐ (mid l U).map
        ((H).map c.atPlan c'.atPlan
          (fun i => (B i).map (B' i) ((b i).mor (b' i) (f i)))) := by
  rw [neck_hom,neck_hom,ULPlan.double]
  erw [U.rankedFamily_map, ← (Q).map_seq,← (Q).map_seq]
  exact (Q).map_congr _ _ (fun i => (b i).spine_map ..)

theorem vertebra_map (f : ∀ i j, Mor (A i j).obj (A' i j).obj) :
    (Q).double P (stack b c) (stack b' c')
      (fun i j => (A i j).map (A' i j) (f i j)) ≫ₐ (vertebra b' c').hom =
      (vertebra b c).hom ≫ₐ (stem l k).map
        (C.map C' (c.mor c' (fun i => (b i).mor (b' i) (f i)))) := by
  erw [vertebra_hom,vertebra_hom, ← Mor.seq_assoc,neck_map,Mor.seq_assoc,
    ← AF.map_seq,c.spine_map c', AF.map_seq, ← Mor.seq_assoc]
  rfl

variable {p : ∀ i j, (A i j).Cut} {q : ∀ i, (B i).Cut} {r : C.Cut}

theorem neck_cut (h : ∀ i, (b i).Cut (p i) (q i)) :
    (neck b c).hom.push ((Q).doubleSub P (stack b c) p) =
      (mid l U).sub ((H).sub c.atPlan q) := by
  erw [neck_hom,ULPlan.doubleSub, ← (Q).sub_push, U.rankedFamily_sub]
  exact congrArg _ (funext fun i => (b i).spine_cut (h i))

theorem vertebra_cut (h : ∀ i, (b i).Cut (p i) (q i)) (e : c.Cut q r) :
    (vertebra b c).hom.push ((Q).doubleSub P (stack b c) p) =
      (stem l k).sub r := by
  have hm : (mid l U).toAF.Exact := (U.rankedFamily_scales ..).exact
  erw [vertebra_hom,Mor.seq_push,neck_cut b c h, ← hm.sub_push,c.spine_cut e,
    k.anchor_scales.exact.seq_sub]

theorem neck_tensor :
    (neck (fun i => (b i).tensor (b' i)) (c.tensor c')).hom =
      ((neck b c).hom ⊗ₐ (neck b' c').hom) ≫ₐ ((mid l U).mul _ _).hom := by
  erw [neck_hom,neck_hom,neck_hom,U.rankedFamily_mul,
    ← (Q).map_tensor,← (Q).map_seq]
  exact (Q).map_congr _ _ (fun i => (b i).spine_tensor ..)
theorem vertebra_tensor :
    (vertebra (fun i => (b i).tensor (b' i)) (c.tensor c')).hom =
      ((vertebra b c).hom ⊗ₐ (vertebra b' c').hom) ≫ₐ ((stem l k).mul _ _).hom := by
  erw [vertebra_hom,vertebra_hom,vertebra_hom,neck_tensor,c.spine_tensor,AF.map_seq,
    Mor.seq_assoc, ← Mor.seq_assoc ((mid l U).mul _ _).hom,
    ← (mid l U).mul_nat, Mor.seq_assoc (_ ⊗ₐ _) ((mid l U).mul _ _).hom,
    ← Mor.seq_assoc, tMap_seq_tMap]
  rfl

theorem neck_unit :
    (neck (fun i => (l i).pass.unit) k.pass.unit).hom = (mid l U).unit.hom := by
  erw [neck_hom,U.rankedFamily_unit]
  exact (Q).map_congr _ _ (fun i => Bridge.spine_unit)

theorem vertebra_unit :
    (vertebra (fun i => (l i).pass.unit) k.pass.unit).hom = (stem l k).unit.hom := by
  erw [vertebra_hom,neck_unit,Bridge.spine_unit]; rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat
