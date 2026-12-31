module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Residue.Right
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BColim
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Probe

/-! # Torsion Künneth, independent of constructibility -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Function CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y Z : Spc} {S : Site}

namespace Coeff

lemma transfer [S.Spatial] [QcqsScheme X] {I : Type 1} [Preorder I]
    [IsDirectedOrder I] [Nonempty I] {A : I → Coeff X} {B : Coeff X}
    (t : ∀ {i j}, i ≤ j → (A i).Hom (A j)) (f : ∀ i, (A i).Hom B)
    (hid : ∀ i, t (le_refl i) = (A i).id)
    (comp : ∀ {i j k} (a : i ≤ j) (b : j ≤ k), (t b).comp (t a) = t (a.trans b))
    (w : ∀ {i j} (a : i ≤ j), (f j).comp (t a) = f i)
    (da : ∀ i, (A i).Descent S) (db : B.Descent S)
    (mono : ∀ {i j} (a : i ≤ j) n, Injective ((t a).atX.H n))
    (inj : ∀ p n i, Injective (((f i).coh S n).pt p))
    (surj : ∀ p n y, ∃ i x, ((f i).coh S n).pt p x = y)
    (n : ℕ) :
    (∀ i, Injective ((f i).atX.H n)) ∧
    (∀ y, ∃ i x, (f i).atX.H n x = y) := by
  have col := (fixed_colim t f hid comp w da db ?_ n)
  · refine ⟨fun i => (injective_iff_map_eq_zero _).2 fun x hx => ?_, col.rep⟩
    obtain ⟨j,a,h⟩ := col.kill x hx
    exact (injective_iff_map_eq_zero _).1 (mono (leOfHom a) _) x h
  · intro p n
    change Colim (fun a => ((t (leOfHom a)).coh S n).pt p) (fun i => ((f i).coh S n).pt p)
    exact {
      rep := surj p n
      id := fun i x => by rw [hid,id_coh]; rfl
      comp := fun a b x => by rw [← comp (leOfHom a) (leOfHom b),Hom.comp_coh]; rfl
      w := fun a x => by rw [← w (leOfHom a),Hom.comp_coh]; rfl
      kill := fun {i} x h => ⟨i,𝟙 i, by
        rw [(injective_iff_map_eq_zero _).1 (inj p n i) x h,map_zero]⟩ }

end Coeff

namespace Residue

open GAlg Sh

lemma kunneth [S.Spatial] [QcqsScheme X] (m : ℕ) [Fact m.Prime]
    (f : Z ⟶ X) (g : Z ⟶ Y)
    (hr : ∀ (p : S.Pt X) n, Bijective (right m f g p n)) :
    GMod.Kunneth (cross (pull S m f) (pull S m g)) := by
  classical
  obtain ⟨ι,d,v,hv⟩ := exists_frame (alg S m Y)
  obtain ⟨z,e⟩ := exists_classes (d := d) (fun i => pull S m g _ (v i))
  have hz := congrFun e
  let r {U V : Finset ι} (h : U ≤ V) : U → V := Set.inclusion h
  let R := res S m X
  have h := Coeff.transfer (A := fun U => R.slot (part d U))
    (fun {U V} a => R.reindex (part d V) (r a)) (fun U => comparison f (cut z U))
    (fun U => R.reindex_id _)
    (fun {_ _ W} a b => R.reindex_comp (r a) (part d W) (r b))
    (fun {_ V} a => comparison_reindex f (cut z V) (r a))
    (fun _ => descent_slot _ _) (descent_dp _ _)
    (fun {_ V} a => R.reindex_H_injective (part d V) (r a)
      (Set.inclusion_injective _) _)
    (fun p n => right_inj f g p v z hz hv n (hr p n))
    (fun p n => right_joint f g p v z hz hv n (hr p n))
  exact kunneth_of_global f g v z hz hv (fun n => (h n).1) (fun n => (h n).2)

end Residue

public theorem residueKunneth [Concrete] [ProperBC] : ResidueKunneth where
  product {K} _ _ ℓ _ _ {_ Y _ x y} hx hy {f g} sq := by
    have : QcqsScheme (spec K) := IsAffine.qcqs (.spec _)
    have := hx.qcqsMap.scheme
    apply Residue.kunneth
    intro p n
    refine Residue.right_bijective _ _ _ _ x y sq.w.symm
      (Site.split_probe (S := etale) (GeoFld.of K) _) n
      (ProperBC.base (n := 1) hy ?_ sq.flip (InvertibleOn.over x
        (isUnit_iff_ne_zero.mpr (NeZero.ne (ℓ : K)))) n)
    rw [pow_one]
    apply Sh.killed_residue

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
