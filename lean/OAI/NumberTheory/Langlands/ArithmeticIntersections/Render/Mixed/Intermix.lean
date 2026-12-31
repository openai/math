module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.ShapeBatch
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Acting on doubled cylinders

How the shuffled tensor product of two crossings acts. All the
cylinders here impose the cut on the **first** factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Render

open scoped Ac

variable {C : Ac} [Tensor C] {P P' Q Q' U U' V V' : C} {S : WireSys C}

/-- k shuffled to the tensor product of f and g. -/
def Mixed (f : Mor (P ⊗ₒ U) (P' ⊗ₒ U')) (g : Mor (Q ⊗ₒ V) (Q' ⊗ₒ V'))
    (k : Mor ((P ⊗ₒ Q) ⊗ₒ (U ⊗ₒ V)) ((P' ⊗ₒ Q') ⊗ₒ (U' ⊗ₒ V'))) : Prop :=
  k ≫ₐ (tInterchange ..).hom = (tInterchange ..).hom ≫ₐ f ⊗ₐ g

namespace Mixed

private theorem swap (Q U V : C) (p : S.pred P) :
    S.map (tInterchange ..).hom (S.ten.cyl (U ⊗ₒ V) (S.ten.cyl Q p)) =
      S.ten.cyl (Q ⊗ₒ V) (S.ten.cyl U p) := by
  unfold tInterchange
  rw [IsoA.trans_hom, S.map_seq, S.ten.cyl_assoc, IsoA.trans_hom, S.map_seq,
    IsoA.tensor_hom, IsoA.refl_hom, S.ten.cyl_iso, IsoA.symm_hom,
    S.map_inv_eq_iff, S.ten.cyl_assoc]

variable {f : Mor (P ⊗ₒ U) (P' ⊗ₒ U')} {g : Mor (Q ⊗ₒ V) (Q' ⊗ₒ V')}
  {k : Mor ((P ⊗ₒ Q) ⊗ₒ (U ⊗ₒ V)) ((P' ⊗ₒ Q') ⊗ₒ (U' ⊗ₒ V'))}
  {p : S.pred P} {p' : S.pred P'}

theorem map_le (h : Mixed f g k)
    (hm : S.map f (S.ten.cyl U p) = S.ten.cyl U' p') :
    S.map k (S.ten.cyl (U ⊗ₒ V) (S.ten.cyl Q p)) ≤ S.ten.cyl (U' ⊗ₒ V') (S.ten.cyl Q' p') := by
  apply (S.map_hom_le_iff (tInterchange ..)).mp
  rw [S.map_hom_map _ _ h, swap, swap, ← hm]
  exact S.ten.map_cyl_le _ _ _

theorem map (h : Mixed f g k) (hg : g.IsIso)
    (hm : S.map f (S.ten.cyl U p) = S.ten.cyl U' p') :
    S.map k (S.ten.cyl (U ⊗ₒ V) (S.ten.cyl Q p)) = S.ten.cyl (U' ⊗ₒ V') (S.ten.cyl Q' p') := by
  apply S.map_hom_injective (tInterchange ..)
  rw [S.map_hom_map _ _ h, swap, swap, ← hm]
  exact S.ten.map_cyl f hg.iso _

theorem pre (h : Mixed f g k) (hg : g.IsIso)
    (hm : S.pre f (S.ten.cyl U' p') = S.ten.cyl U p) :
    S.pre k (S.ten.cyl (U' ⊗ₒ V') (S.ten.cyl Q' p')) = S.ten.cyl (U ⊗ₒ V) (S.ten.cyl Q p) := by
  apply S.map_hom_injective (tInterchange ..)
  rw [S.map_hom_pre _ _ h, swap, swap, ← hm, ← wr_seq_wl, S.pre_seq, S.ten.cyl_pre]
  congr 1
  change S.pre (((tLeft _).iso hg.iso).hom) _ = _
  rw [← S.map_inv]
  exact S.ten.cyl_iso hg.iso.symm _

end Mixed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Render
