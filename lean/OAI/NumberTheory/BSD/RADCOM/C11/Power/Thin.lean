module
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Power
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Thin powers under arbitrary renaming and splitting

The canonical isomorphisms on words give isomorphisms of thin
filtrations (`Over` both ways), with the evident grade bijections.
Thus we can use them to show that amplified-filtration data on the targets
remain valid for the sources after changing column frames.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Finset
variable {C : Sheet}

namespace Fil
open Arr
variable {γ : Type} [Finite γ] {f g : C.Fil γ}

/-- Bidirectional data, typically used with known isomorphisms.
Cf. EquivOver which instead encodes bijectivity and endpoint matching. -/
abbrev BiOver (f g : C.Fil γ) (x y : C.Arr) : Prop :=
  f.Over g x y ∧ g.Over f x.inv y.inv


private theorem square_inv {a b x y : C.Arr} (h : x ⊚ a = b ⊚ y)
    (hx : x.Iso) (hy : y.Iso) (ha : a.tgt = x.src) (hb : b.src = y.tgt) :
    x.inv ⊚ b = a ⊚ y.inv := by
  calc
    _ = x.inv ⊚ (b ⊚ (y ⊚ y.inv)) := by rw [hy.comp_inv, comp_id hb]
    _ = _ := by
      rw [← comp_assoc b, ← h, ← comp_assoc, ← comp_assoc, hx.inv_comp, id_comp ha]

theorem Valid.isomorphic {x y : C.Arr} (hf : f.Valid) (hg : g.Valid)
    (hx : x :ₒ f.base ⟶ g.base) (hy : y :ₒ f.gr ⟶ g.gr)
    (m k : γ → C.Arr)
    (hm : ∀ i, m i :ₒ (f.cell i).mid ⟶ (g.cell i).mid)
    (hk : ∀ i, k i :ₒ f.stack.part i ⟶ g.stack.part i)
    (ix : x.Iso) (iy : y.Iso) (im : ∀ i, (m i).Iso) (ik : ∀ i, (k i).Iso)
    (hi : ∀ i, x ⊚ (f.cell i).i = (g.cell i).i ⊚ m i)
    (hp : ∀ i, k i ⊚ (f.cell i).p = (g.cell i).p ⊚ m i)
    (hs : ∀ i, y ⊚ f.stack.inc i = g.stack.inc i ⊚ k i) :
    f.BiOver g x y := by

  have cell (i : γ) : (f.cell i).Over (g.cell i) x (k i) :=
    ⟨hf.cell i, hg.cell i, by rwa [hf.host, hg.host], by rw [hf.obj, hg.obj]; exact hk i,
      m i, hm i, hi i, hp i⟩
  refine ⟨hf.over_of_inc hg hx hy cell hs,
    hg.over_of_inc hf (by wt) (by wt) (k := fun i => (k i).inv) ?_ ?_⟩
  · intro i
    refine (cell i).inv ix (ik i) ?_
    rw [Slice.hi, Slice.hi, ← Arr.im_comp, hi,
      (im i).epi.im_comp (((hm i).tgt.trans (hg.cell i).i.src.symm))]
  · intro i
    have := hk i
    exact square_inv (hs i) iy (ik i) (by rw [hy.src]; exact f.stack.tgt_inc i) (by wt)

end Fil

variable [C.Tensor]

namespace Slice
variable {ι : Type*} (s : Finset ι) (f : ι → C.Slice)

private theorem mid_product : (s.ten f).mid = (s.ten fun j => (f j).mid) :=
  map_ten' mid rfl (fun _ _ => rfl) s f

private theorem i_product : (s.ten f).i = (s.ten fun j => (f j).i) :=
  map_ten' i rfl (fun _ _ => rfl) s f

private theorem p_product : (s.ten f).p = (s.ten fun j => (f j).p) :=
  map_ten' p rfl (fun _ _ => rfl) s f

end Slice
namespace Fil
open Ob
variable {γ : Type} [Finite γ] (f : C.Fil γ)
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem thin_cell (x : I → γ) :
    (f.thin I).cell x = (univ.ten fun j => f.cell (x j)) := rfl

variable {f} [C.Biexact] [C.Reg] [Nonempty I] [Nonempty J]

omit [C.Tensor] [C.Biexact] [C.Reg] in
private theorem Valid.i_on (hf : f.Valid) (x : γ) :
    (f.cell x).i :ₒ (f.cell x).mid ⟶ f.base := by
  rw [← hf.host x]
  exact (hf.cell x).i

omit [C.Tensor] [C.Biexact] [C.Reg] in
private theorem Valid.p_on (hf : f.Valid) (x : γ) :
    (f.cell x).p :ₒ (f.cell x).mid ⟶ f.stack.part x := by
  rw [← hf.obj x]
  exact (hf.cell x).p

theorem Valid.thin_rename (hf : f.Valid) (e : J ≃ I) :
    (f.thin I).BiOver ((f.thin J).reindex (e.symm.arrowCongr (Equiv.refl _)))
      (reTen (fun _ => f.base) e) (reTen (fun _ => f.gr) e) := by
  refine (hf.thin I).isomorphic ((hf.thin J).reindex _) (reTen_on ..) (reTen_on ..)
    (fun x => reTen (fun j => (f.cell (x j)).mid) e)
    (fun x => reTen (fun j => f.stack.part (x j)) e)
    ?_ (fun _ => reTen_on ..) (iso_reTen ..) (iso_reTen ..)
    (fun _ => iso_reTen ..) (fun _ => iso_reTen ..) ?_ ?_ ?_
  · intro x
    simp only [reindex_cell, thin_cell, Slice.mid_product]
    exact reTen_on ..
  · intro x
    simp only [reindex_cell, thin_cell, Slice.i_product]
    exact reTen_nat_on e (fun j => hf.i_on (x j))
  · intro x
    simp only [reindex_cell, thin_cell, Slice.p_product]
    exact reTen_nat_on e (fun j => hf.p_on (x j))
  · intro x
    exact reTen_nat_on e (fun j => f.stack.inc_on (x j))

theorem Valid.thin_split [Nonempty K] (hf : f.Valid) (e : J ⊕ K ≃ I) :
    (f.thin I).BiOver (((f.thin J).tensor (f.thin K)).reindex (splitPi e _))
      (splitTen (fun _ => f.base) e) (splitTen (fun _ => f.gr) e) := by
  refine (hf.thin I).isomorphic (((hf.thin J).tensor (hf.thin K)).reindex _)
    (splitTen_on ..) (splitTen_on ..)
    (fun x => splitTen (fun j => (f.cell (x j)).mid) e)
    (fun x => splitTen (fun j => f.stack.part (x j)) e)
    ?_ (fun _ => splitTen_on ..) (iso_splitTen ..) (iso_splitTen ..)
    (fun _ => iso_splitTen ..) (fun _ => iso_splitTen ..) ?_ ?_ ?_
  · intro x
    simp only [reindex_cell, tensor_cell, thin_cell, Slice.mid_mul, Slice.mid_product]
    exact splitTen_on ..
  · intro x
    simp only [reindex_cell, tensor_cell, thin_cell, Slice.i_mul, Slice.i_product]
    exact splitTen_nat_on e (fun j => hf.i_on (x j))
  · intro x
    simp only [reindex_cell, tensor_cell, thin_cell, Slice.p_mul, Slice.p_product]
    exact splitTen_nat_on e (fun j => hf.p_on (x j))
  · intro x
    simp only [reindex_stack, tensor_stack, Stack.reindex_inc, Stack.tensor_inc]
    exact splitTen_nat_on e (fun j => f.stack.inc_on (x j))

end Fil
end OAI.NumberTheory.BSD.RADCOM.Sheet
