module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Pair

/-!
# Matching action of pair arrows

An array of pair arrows between two Weaves acts on the tensor of all
sites by zipping the matched arrows. If the arrows act locally, the
result is independent of matching.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace Sheet.Weave
open Arr

variable [C.Tensor] (V W : C.Weave (J × Bool))

/-- Zipped family, before evaluation at univ. -/
def pairZipOn (π : Equiv.Perm J) (x : J → J → C.Arr) :=
  (V.paired π).zip (W.paired π)
    (fun i => W.pairMul i (π i) ⊚ x i (π i) ⊚ (V.pairMul i (π i)).inv)

def pairZip [Fintype J] (π : Equiv.Perm J) (x : J → J → C.Arr) : C.Arr :=
  V.pairZipOn W π x univ

/-- Typing abbreviation. -/
abbrev PairOn (x : J → J → C.Arr) :=
  ∀ i j, x i j :ₒ V.pack.obj i j ⟶ W.pack.obj i j

variable {V W} {π : Equiv.Perm J} {x : J → J → C.Arr}

namespace Good
variable (hv : V.Good) (hw : W.Good)
include hv hw

theorem pairZipOn (π : Equiv.Perm J) (x) :
    (V.paired π).Hom (W.paired π) (V.pairZipOn W π x) :=
  (hv.paired π).hom_zip (hw.paired π) _

theorem pairZipOn_singleton (π : Equiv.Perm J) (x i) :
    V.pairZipOn W π x {i} = W.pairMul i (π i) ⊚ x i (π i) ⊚ (V.pairMul i (π i)).inv :=
  (hv.paired π).zip_singleton (hw.paired π) _ (by wt)

theorem pairZipOn_square (hx : V.PairOn W x) (π : Equiv.Perm J) (i) :
    V.pairZipOn W π x {i} ⊚ V.pairMul i (π i) = W.pairMul i (π i) ⊚ x i (π i) := by
  have := hx i (π i)
  rwₒ [hv.pairZipOn_singleton hw, comp_assoc, comp_assoc, Iso.inv_comp, comp_id]

omit hw in
theorem pairZipOn_id {s : Finset J} (he : ∀ i ∈ s, x i (π i) = (V.pack.obj i (π i)).id) :
    V.pairZipOn V π x s = ((V.paired π).obj s).id := by
  refine (hv.paired π).zip_id_of (fun i hi => ?_)
  rwₒ [he i hi, id_comp, Iso.comp_inv, hv.tgt_pairMul, paired_obj_singleton]

variable [Fintype J]

theorem pairZip_on (π : Equiv.Perm J) (x) :
    V.pairZip W π x :ₒ V.obj univ ⟶ W.obj univ := by
  rw [← paired_obj_univ V π, ← paired_obj_univ W π]
  exact (hv.pairZipOn hw π x).typed _

@[wt] theorem src_pairZip (π : Equiv.Perm J) (x) :
    (V.pairZip W π x).src = V.obj univ :=
  (hv.pairZip_on hw π x).src
@[wt] theorem tgt_pairZip (π : Equiv.Perm J) (x) :
    (V.pairZip W π x).tgt = W.obj univ :=
  (hv.pairZip_on hw π x).tgt

/-- Main identification criterion. -/
theorem pairZip_eq {F : Finset J → C.Arr}
    (hf : (V.paired π).Hom (W.paired π) F)
    (hs : ∀ i, F {i} ⊚ V.pairMul i (π i) = W.pairMul i (π i) ⊚ x i (π i)) :
    V.pairZip W π x = F univ := by
  symm
  apply hf.eq_zip (hv.paired π) (hw.paired π)
  intro i _
  have := hf.typed {i}
  rwₒ [← comp_assoc, ← hs, comp_assoc, Iso.comp_inv, comp_id]

theorem pairZip_iso (hx : V.PairOn W x) (hi : ∀ i j, (x i j).Iso)
    (π : Equiv.Perm J) : (V.pairZip W π x).Iso := by
  refine (hv.paired π).zip_iso (hw.paired π) (fun _ _ => by wt) ?_
  intro i _
  have := hx i (π i)
  wt

omit hw in
theorem pairZip_id (π : Equiv.Perm J) :
    V.pairZip V π (fun i j => (V.pack.obj i j).id) = (V.obj univ).id := by
  rw [pairZip, hv.pairZipOn_id (fun _ _ => rfl), paired_obj_univ]

theorem pairZip_comp {T : C.Weave (J × Bool)} (ht : T.Good)
    {y} (hx : V.PairOn W x) (hy : W.PairOn T y) (π : Equiv.Perm J) :
    V.pairZip T π (fun i j => y i j ⊚ x i j) = W.pairZip T π y ⊚ V.pairZip W π x := by
  apply hv.pairZip_eq ht ((hw.pairZipOn ht π y).comp (hv.pairZipOn hw π x))
  intro i
  rw [comp_assoc, hv.pairZipOn_square hw hx, ← comp_assoc,
    hw.pairZipOn_square ht hy, comp_assoc]

theorem pairZip_local (π : Equiv.Perm J) {f : J × Bool → C.Arr}
    (hf : ∀ i, f i :ₒ V.obj {i} ⟶ W.obj {i}) :
    V.pairZip W π (fun i j => f (i,false) * f (j,true)) = V.zip W f univ := by
  rw [← pairs_univ π]
  apply hv.pairZip_eq hw ((hv.hom_zip hw f).group (pairwise_pairs π))
  intro i
  rw [singleton_biUnion, pairSites_eq, pairMul, (hv.hom_zip hw f).mul (disjoint_pair ..),
    hv.zip_singleton hw _ (hf _), hv.zip_singleton hw _ (hf _)]
  rfl

end Good

variable [Fintype J]

def pairBack (V : C.Weave (J × Bool)) (i j : J) : C.Ob := V.obj (pairSites i j)ᶜ

/-- Present total tensor via pair (i,j) and remaining sites. -/
def pairCone (V : C.Weave (J × Bool)) (i j : J) : C.Arr :=
  V.mul (pairSites i j) (pairSites i j)ᶜ ⊚
    V.pairMul i j * (V.obj (pairSites i j)ᶜ).id

namespace Good
variable (hv : V.Good)
include hv

omit hv in
private theorem pairCone_eq (π : Equiv.Perm J) (i : J) :
    V.pairCone i (π i) =
    (V.paired π).mul {i} {i}ᶜ ⊚
      V.pairMul i (π i) * ((V.paired π).obj {i}ᶜ).id := by
  rw [paired_mul_rest, paired_obj_rest]
  rfl

@[wt] theorem src_pairCone (i j : J) :
    (V.pairCone i j).src = V.pack.obj i j * V.pairBack i j := by
  unfold pairCone pairBack; wt

@[wt] theorem tgt_pairCone (i j : J) :
    (V.pairCone i j).tgt = V.obj univ := by
  have := union_compl (pairSites i j)
  unfold pairCone; wt

@[wt] theorem pairCone_iso (i j : J) : (V.pairCone i j).Iso := by
  have : Disjoint (pairSites i j) (pairSites i j)ᶜ := disjoint_compl_right
  unfold pairCone; wt

private theorem pairZip_cone (hw : W.Good) (hx : V.PairOn W x)
    (π : Equiv.Perm J) (i : J) :
    V.pairZip W π x ⊚ V.pairCone i (π i) =
    W.pairCone i (π i) ⊚ x i (π i) * V.pairZipOn W π x {i}ᶜ := by
  have h := hv.pairZipOn hw π x
  have := h.typed
  have := hx i (π i)
  rw [pairZip, ← union_compl ({i} : Finset J), pairCone_eq, pairCone_eq]
  rwₒ [← comp_assoc, h.mul disjoint_compl_right, comp_assoc, comp_assoc,
    ← comp_mul_comp, ← comp_mul_comp, hv.pairZipOn_square hw hx, comp_id, id_comp]

theorem pairZip_zero (hw : W.Good) (hx : V.PairOn W x)
    {i} (he : x i (π i) = (V.pack.obj i (π i)).zero (W.pack.obj i (π i))) :
    V.pairZip W π x = (V.obj univ).zero (W.obj univ) := by
  apply (hv.pairCone_iso i (π i)).epi.cancel (by wt) (by wt)
  rw [hv.pairZip_cone hw hx, he, zero_mul_arr, comp_zero, zero_comp,
    (hv.pairZipOn hw π x).src, paired_obj_rest, hw.tgt_pairCone, hv.src_pairCone]
  rfl

theorem pairZip_single (hx : V.PairOn V x) (i : J)
    (he : ∀ j, j ≠ i → x j (π j) = (V.pack.obj j (π j)).id) :
    V.pairZip V π x ⊚ V.pairCone i (π i) =
    V.pairCone i (π i) ⊚ x i (π i) * (V.pairBack i (π i)).id := by
  rw [hv.pairZip_cone hv hx, hv.pairZipOn_id (fun j hj => he j (by simpa using hj)), paired_obj_rest]
  rfl

end Good
end Sheet.Weave
end OAI.NumberTheory.BSD.RADCOM
