module

import OAI.NumberTheory.Langlands.ULPlan.Eventually

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Drive
public import OAI.NumberTheory.Langlands.ULPlan.Total
import OAI.NumberTheory.Langlands.AcReassociation

/-! Aligning totals through a drive. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications

open scoped Ac

namespace Drive

variable {I : Type} {U : UFrame I} {H : I → Heart} {r : ℝ}
variable [Serre.Available.{0}] (d : Drive U H r)

local notation "P" => Heart.plan U H

variable {X Y X' Y' : ∀ i, (H i).C}

def align {X Y : ∀ i, (H i).C} (x : (P).ok X) (y : (P).ok Y)
    (e : ∀ i, IsoA (d.arrow i (X i)) (Y i)) :
    IsoA (d.send ((P).totalObj X)) ((P).totalObj Y) :=
  (d.send.iso ((P).totalIso _ x)).trans (((P).iso (d.send ((P).obj X x)) ((P).obj Y y) e).trans
    ((P).totalIso _ y).symm)

theorem hom (x : (P).ok X) (y : (P).ok Y) (e) :
    (d.align x y e).hom ≫ₐ ((P).totalIso _ y).hom =
    d.send.map ((P).totalIso _ x).hom ≫ₐ
      (P).map (d.send ((P).obj X x)) ((P).obj Y y) (fun i => (e i).hom) := by
  simp only [align, IsoA.trans_hom, IsoA.symm_hom, Mor.seq_assoc,
    IsoA.inv_hom, Mor.seq_aid]
  rfl

theorem natural (x : (P).ok X) (y : (P).ok Y) (x' : (P).ok X') (y' : (P).ok Y')
    (e e') (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i))
    (h : ∀ i, (d.arrow i).map (f i) ≫ₐ (IsoA.hom (e' i)) = (IsoA.hom (e i)) ≫ₐ g i) :
    d.send.map ((P).totalMap _ _ f) ≫ₐ (d.align x' y' e').hom =
      (d.align x y e).hom ≫ₐ (P).totalMap _ _ g := by
  apply ((P).totalIso _ y').hom_monic.cancel.mp
  rw [Mor.seq_assoc, hom, ← Mor.seq_assoc, ← AF.map_seq,
    ULPlan.totalMap_hom _ _ _ x, AF.map_seq, d.map]
  rw [Mor.seq_assoc (IsoA.hom _), ULPlan.totalMap_hom _ _ _ y, ← Mor.seq_assoc _ (IsoA.hom _), hom]
  simp only [Mor.seq_assoc, ← ULPlan.map_seq]
  simp_rw [h]

open Filter

private theorem gather (y : (P).cat) {ι : Type} (J : Finset ι)
    (v : ι → ∀ i, Sb (y.rep i)) (t : Sb y)
    (h : ∀ j, (P).sub y (v j) ≤ t) :
    (P).sub y (fun i => J.sup (fun j => v j i)) ≤ t := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | @insert a s _ ih => simpa only [Finset.sup_insert, ULPlan.sub_sup] using sup_le (h _) ih

theorem reach (x : (P).ok X) (y : (P).ok Y) (e)
    (K : Sb ((P).totalObj X)) (L : Sb ((P).totalObj Y))
    (h : ∀ k : ∀ i, Sb (X i), ∃ n : ℕ, ∃ f : Fin n → ∀ i, Mor (X i) (Y i),
      (∀ j, ((P).totalMap X Y (f j)).push K ≤ L) ∧
      ∀ᶠ i in U.f, Mor.push (e i).hom ((d.arrow i).sub (k i)) ≤
        Finset.univ.sup fun j => (f j i).push (k i)) :
    (d.align x y e).hom.push (d.send.sub K) ≤ L := by
  obtain ⟨k,hk⟩ := (P).sub_surjective _ (((P).totalIso _ x).hom.push K)
  obtain ⟨n,f,s,h⟩ := h k
  apply ((P).totalIso _ y).hom_monic.push_le_push.mp
  rw [← Mor.seq_push, d.hom, Mor.seq_push, ← d.send_scales.exact.sub_push,
    ← hk, d.sub, ← ULPlan.sub_push]
  refine ((P).sub_mono_ae _ h).trans (gather _ _ (fun j i => (f j i).push (k i)) _ fun j => ?_)
  erw [(P).sub_push ((P).obj X x) ((P).obj Y y) (f j) k, hk, ← Mor.seq_push,
    ← ULPlan.totalMap_hom, Mor.seq_push]
  exact Mor.push_mono _ (s j)

end Drive
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
