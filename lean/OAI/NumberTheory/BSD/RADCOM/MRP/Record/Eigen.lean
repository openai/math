module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.PairZip
public import Mathlib.Data.ZMod.Basic

/-!
# Signs of a matching action on a rectangle

If the pair arrows have specified signs on given cuts, then the
matching action has their product sign on the resulting rectangle.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace Sheet.Arr

/-- Acts on the cut with a specified sign. -/
def EigenSign (f : C.Arr) (U : C.Cut) (b : ZMod 2) : Prop :=
  ∀ x ∈ U, f x = if b = 0 then x else -x

variable {X Y : C.Ob} {f g : C.Arr} {U V : C.Cut} {b c : ZMod 2}

theorem eigenSign_bot (f : C.Arr) (b) : f.EigenSign ⊥ b := by
  intro x hx
  rw [Cut.mem_bot.mp hx]; simp

theorem eigenSign_id (hu : U ≤ X.full) : X.id.EigenSign U 0 := by
  intro x hx
  rw [ite_eq_left rfl]
  exact Ob.id_apply (hu hx)

theorem EigenSign.map (h : f.EigenSign U b) {i : C.Arr} (hs : g ⊚ i = i ⊚ f) :
    g.EigenSign (i.map U) b := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  rw [← comp_apply, hs, comp_apply, h x hx]
  split <;> simp

theorem eigenSign_im {i : C.Arr} (ht : f.tgt = i.tgt) :
    f.EigenSign i.im b ↔ f ⊚ i = if b = 0 then i else -i := by
  constructor
  · intro h
    refine ext (by split <;> wt) (by split <;> wt) (fun x => ?_)
    rw [comp_apply, h _ (i.apply_mem_im _)]
    split <;> rfl
  · intro h y hy
    obtain ⟨x,_,rfl⟩ := mem_im.mp hy
    rw [← comp_apply, h]
    split <;> rfl

variable [C.Tensor] [C.Rectangle] [C.Reg]

theorem EigenSign.mul (h : f.EigenSign U b) (k : g.EigenSign V c)
    (hf : f :ₒ X ⟶ X) (hg : g :ₒ Y ⟶ Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (f*g).EigenSign (U*V) (b+c) := by
  rw [← Ob.im_incl hu, eigenSign_im (by wt)] at h
  rw [← Ob.im_incl hv, eigenSign_im (by wt)] at k
  rw [← Ob.im_incl hu, ← Ob.im_incl hv, ← im_mul, eigenSign_im (by wt),
    ← comp_mul_comp (by wt) (by wt), h, k]
  have d : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases d b with rfl|rfl <;> rcases d c with rfl|rfl <;>
    simp [show (1:ZMod 2) + 1 = 0 by decide]
  exact ext rfl rfl fun _ => neg_neg _

end Sheet.Arr

namespace Sheet.Weave
open Arr
variable [C.Tensor] [C.Rectangle] [C.Reg]

theorem Hom.eigenSign {V : C.Weave J} {F : Finset J → C.Arr} (h : V.Hom V F)
    (hv : V.Good) {U : J → C.Cut} {b : J → ZMod 2} (hu : ∀ i, U i ≤ (V.obj {i}).full)
    (he : ∀ i, (F {i}).EigenSign (U i) (b i)) (s : Finset J) :
    (F s).EigenSign (V.rect U s) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, h.empty hv, hv.unit_iso.comp_inv, hv.unit_on.tgt]
    exact eigenSign_id (hv.rect_le_full ..)
  | @insert i s hi ih =>
    have d : Disjoint ({i} : Finset J) s := disjoint_singleton_left.mpr hi
    rw [sum_insert hi, ← singleton_union, (hv.isRect U).mul d, hv.rect_singleton _ (hu i)]
    exact ((he i).mul ih (h.typed _) (h.typed _) (hu i) (hv.rect_le_full ..)).map (h.mul d)

variable [Fintype J]

theorem Good.pairZip_eigenSign {V : C.Weave (J × Bool)} (hv : V.Good)
    {x} (hx : V.PairOn V x) {π : Equiv.Perm J} {U : J → C.Cut} {b : J → ZMod 2}
    (he : ∀ i, (x i (π i)).EigenSign (U i) (b i)) :
    (V.pairZip V π x).EigenSign (V.pairRect π U) (∑ i, b i) :=
  (hv.pairZipOn hv π x).eigenSign (hv.paired π) (hv.pairCuts_le π U)
    (fun i => (he i).map (hv.pairZipOn_square hv hx π i)) univ

end Sheet.Weave
end OAI.NumberTheory.BSD.RADCOM
