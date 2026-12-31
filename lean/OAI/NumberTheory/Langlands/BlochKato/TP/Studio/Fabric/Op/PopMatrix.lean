module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Pop
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op.MatrixOp

/-!
# Residue matrix expansion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

open Function

variable {R : Type} [Ring R]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F G H : Fabric R D} {a b d e r s : D} {K L M : Set D} {i j : ℤ}
variable {ι J T : Type} [Fintype ι]

theorem mpop_mh (g : Matrix J ι (F.Op G {a} r)) (K d i x j) :
    mpop g K d i x j =
      G.delta K (insert a K) d (d+a) (i-1) i
        (mh (mcut g (layer a K)) (i-1) (bill d a r) x j) := by
  rw [mpop_apply, mh_apply, map_sum]
  rfl

theorem mh_delta (g : Matrix J ι (F.Op G K r))
    (h : F.Row K L a b) (k : G.Row K L d e)
    (ad : a+r ≤ d) (be : b+r ≤ e) (ij : i+1 = j)
    (x : ι → (F.slot L b).H i) (l : J) :
    mh g j ad (fun t => F.delta K L a b i j (x t)) l =
      G.delta K L d e i j (mh (mcut g h.sub) i be x l) := by
  rw [mh_apply, mh_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => (g _ _).map_delta h k ad be ij _

theorem mh_cut_delta (g : Matrix J ι (F.Op G M r)) (sub : M ⊆ K)
    (h : F.Row K L a b) (k : G.Row K L d e)
    (ad : a+r ≤ d) (be : b+r ≤ e) (ij : i+1 = j)
    (x : ι → (F.slot L b).H i) (l : J) :
    mh (mcut g sub) j ad (fun t => F.delta K L a b i j (x t)) l =
      G.delta K L d e i j (mh (mcut g (sub.trans h.sub)) i be x l) := by
  rw [mh_apply, mh_apply, map_sum]
  exact Finset.sum_congr rfl fun t _ => (g _ _).cut_delta sub h k ad be ij _

theorem dues (de : d+s ≤ e) (r a : D) : d-r+a+(r+s) ≤ e+a := by
  rw [← add_assoc, add_right_comm (d-r), sub_add_cancel, add_right_comm]
  exact add_le_add_left de _

theorem mh_mpop [Fintype J] (f : Matrix T J (G.Op H K s))
    (g : Matrix J ι (F.Op G {a} r))
    (u : G.Monic K a) (v : H.Monic K a)
    (i : ℤ) (de : d+s ≤ e) (x) (l : T) :
    mh f i de (mpop g K d i x) l =
      H.delta K (insert a K) e (e+a) (i-1) i
        (mh (mcomp (mcut f (Set.subset_insert a K)) (mcut g (layer a K)))
          (i-1) (dues de r a) x l) := by
  have h : d+a+s ≤ e+a := by rw [add_right_comm]; exact add_le_add_left de _
  rw [mh_mcomp _ _ _ (bill d a r) h, LinearMap.comp_apply,
    show mpop g K d i x = _ from funext (mpop_mh g K d i x)]

  exact mh_delta f (u.pierce.row rfl) (v.pierce.row rfl) de h (sub_add_cancel ..) _ _

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op
