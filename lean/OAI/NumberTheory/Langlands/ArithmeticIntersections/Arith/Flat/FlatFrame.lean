module
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat.DoubleSpine
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-!
# Flattened generic frames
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
local notation "M" => U.rankedFlatT V (fun i j => Arith.G (R i j))
local notation "F" => ALim.plan (U.bind V) (fun ij => R (Sigma.fst ij) (Sigma.snd ij))

abbrev tip := (M).seq w.under

abbrev branch := (stem l k).seq (tip w)

theorem tip_scales : (tip w).Scales 1 :=
  (U.rankedFlat_scales ..).seq_one w.under_scales

theorem branch_scales : (branch l k w).Scales 1 :=
  (stem_scales l k).seq_one (tip_scales w)

theorem branch_equiv (h : ∀ i, (t i).g.IsEquiv) (e : s.g.IsEquiv) :
    (branch l k w).IsEquiv :=
  (stem_equiv l k h e).seq ((U.rankedFlat_isEquiv ..).seq w.under_isEquiv)

abbrev twig (X : (Q).cat) := (F).repr ((M) X)

theorem tip_mul (X Y : (Q).cat) :
    ((tip w).mul X Y).hom = (w.g.mul (twig X) (twig Y)).hom := by
  change _ ≫ₐ w.under.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]; rfl

theorem tip_unit :
    (tip w).unit.hom = w.g.unit.hom := by
  change _ ≫ₐ w.under.map (aid _) = _
  rw [AF.map_aid,Mor.seq_aid]; rfl

theorem tip_map (X Y : (Q).cat) f :
    (tip w).map ((Q).double P X Y f) =
      w.g.map ((U.bind V).seqMor (twig X) (twig Y) (fun ij => f ij.1 ij.2)) :=
  (congrArg w.under.map (U.rankedFlat_map ..)).trans (w.under_map ..)

theorem tip_sub (X : (Q).cat) p :
    (tip w).sub ((Q).doubleSub P X p) =
      w.g.sub ((U.bind V).seqCut (twig X) (fun ij => p ij.1 ij.2)) := by
  erw [(U.rankedFlat_scales ..).exact.seq_sub,U.rankedFlat_sub]
  exact w.under_sub ..

variable {l k}
  {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C' : S.Bundle}
  (b : ∀ i, Bridge (l i).pass (A i) (B i)) (c : Bridge k.pass B C)
  (b' : ∀ i, Bridge (l i).pass (A' i) (B' i)) (c' : Bridge k.pass B' C')

def frame :
    Raw w (fun ij => (A ij.1 ij.2).gen) (branch l k w C.gen) :=
  ⟨(twig (stack b c)).2,(tip w).iso (vertebra b c)⟩

theorem frame_hom :
    (frame w b c).iso.hom = (tip w).map (vertebra b c).hom := rfl

theorem frame_map (f : ∀ i j, Mor (A i j).obj (A' i j).obj) :
    (frame w b c).map (frame w b' c')
      (fun ij => (A ij.1 ij.2).map (A' ij.1 ij.2) (f ij.1 ij.2)) =
      (branch l k w).map (C.map C' (c.mor c' (fun i => (b i).mor (b' i) (f i)))) := by
  unfold Raw.map
  apply (AF.atMor_eq_iff ..).mpr
  erw [frame_hom,frame_hom,
    ← tip_map w (stack b c) (stack b' c') (fun i j => (A i j).map (A' i j) (f i j)),
    ← AF.map_seq,vertebra_map,AF.map_seq]
  rfl

theorem frame_cut {p : ∀ i j, (A i j).Cut} {q : ∀ i, (B i).Cut} {r : C.Cut}
    (h : ∀ i, (b i).Cut (p i) (q i)) (e : c.Cut q r) :
    (frame w b c).cut (fun ij => p ij.1 ij.2) = (branch l k w).sub r := by
  unfold Raw.cut AF.atSub
  erw [frame_hom, ← tip_sub w (stack b c) p, ← (tip_scales w).exact.sub_push,
    vertebra_cut b c h e,(stem_scales l k).exact.seq_sub]

theorem frame_tensor :
    frame w (fun i => (b i).tensor (b' i)) (c.tensor c') =
      ((frame w b c).tensor (frame w b' c')).via ((branch l k w).mul _ _) := by
  apply Raw.ext
  apply IsoA.ext
  erw [frame_hom,vertebra_tensor,AF.map_seq]
  let i := w.g.mul (twig (stack b c)) (twig (stack b' c'))
  apply i.hom_isIso.cancel_left.mp
  change _ = i.hom ≫ₐ (i.inv ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc i.inv,i.hom_inv_seq]
  erw [← tip_mul w, ← Mor.seq_assoc, ← (tip w).mul_nat, Mor.seq_assoc]
  rfl

theorem frame_unit :
    frame w (fun i => (l i).pass.unit) k.pass.unit = (Raw.unit w).via (branch l k w).unit := by
  apply Raw.ext; apply IsoA.ext
  erw [frame_hom,vertebra_unit]
  change _ = w.g.unit.inv ≫ₐ (tip w).unit.hom ≫ₐ _
  erw [tip_unit,IsoA.inv_hom_seq]
  rfl

theorem frame_bip :
    frame w (fun i => (b i).bip (b' i)) (c.bip c') =
      ((frame w b c).bip (frame w b' c')).via ((branch l k w).bipIso _ _).symm := by
  suffices (frame w (fun i => (b i).bip (b' i)) (c.bip c')).via
      ((branch l k w).bipIso C.gen C'.gen) =
      (frame w b c).bip (frame w b' c') by
    rw [← this,Raw.via_via]; simp
  apply Raw.ext_bip
  · have h := frame_map w (fun i => (b i).bip (b' i)) (c.bip c') b c (fun _ _ => bip.fst)
    simp only [Bundle.map_fst,Bridge.mor_fst] at h
    erw [← (frame w b c).via_refl,Raw.via_map,h,IsoA.refl_hom,Mor.seq_aid,AF.bipIso_inv_fst]
  · have h := frame_map w (fun i => (b i).bip (b' i)) (c.bip c') b' c' (fun _ _ => bip.snd)
    simp only [Bundle.map_snd,Bridge.mor_snd] at h
    erw [← (frame w b' c').via_refl,Raw.via_map,h,IsoA.refl_hom,Mor.seq_aid,AF.bipIso_inv_snd]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flat
