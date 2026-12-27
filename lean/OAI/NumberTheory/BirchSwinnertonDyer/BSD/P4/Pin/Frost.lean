module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinIce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# Finite coefficient coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Opposite P3.Raw Common SharedCat

abbrev Zp (p : Nat.Primes) := ℤ_[p]
abbrev Zpm (p : Nat.Primes) (n : ℕ) := ZMod (p.val ^ n)
abbrev red (p : Nat.Primes) (n : ℕ) : Zp p →+* Zpm p n := PadicInt.toZModPow n

abbrev unit₀ (p : Nat.Primes) (n : ℕ) : (flake p n).obj := (1 : Zpm p n)

def entry {M N : FAb} (x : M.obj) : (M ⟶ N) →+ N.obj :=
  AddMonoidHom.mk' (fun f => f.hom x) (fun _ _ => rfl)

lemma entry_comp {M N P : FAb} (f : M ⟶ N) (g : N ⟶ P) (x) :
    entry x (f ≫ g) = entry (entry x f) g := rfl

lemma entry_id (M : FAb) (x) : entry x (𝟙 M) = x := rfl

lemma mono_flake {p : Nat.Primes} {n : ℕ} {M : FAb} {f g : flake p n ⟶ M}
    (e : entry (unit₀ p n) f = entry (unit₀ p n) g) :
    f = g := by
  change f.hom _ = g.hom _ at e
  refine FAb.hom_ext fun x => ?_
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x
  have h : x = k • unit₀ p n := hk.symm.trans (zsmul_one _).symm
  rw [h,map_zsmul,map_zsmul,e]
namespace Frost
variable (X : Coeff) (p : Nat.Primes) (n : ℕ)

def vector : (X.ι → Zp p) →+ (X.floe p n).obj := ModPow.mk p n

lemma onto : Function.Surjective (vector X p n) := ModPow.mk_surjective p n

def column (j : X.ι) : flake p n ⟶ X.floe p n :=
  let f : Zpm p n →+ ModPow p n (X.ι → Zp p) :=
    AddMonoidHom.mk' (fun a => a • ModPow.mk p n (Pi.single j 1)) (fun _ _ => add_smul ..)
  ⟨ModuleCat.ofHom f.toIntLinearMap⟩

lemma column_red (j : X.ι) (a : Zp p) :
    entry (red p n a) (column X p n j) = vector X p n (Pi.single j a) := by
  have e : (Pi.single j a : X.ι → Zp p) = a • (Pi.single j 1 : X.ι → Zp p) := by
    funext
    simp [Pi.single_apply]
  rw [e]
  exact (ModPow.mk_smul ..).symm

def test (j : X.ι) : (X.ι → Zp p) →+ Zpm p n :=
  AddMonoidHom.mk' (fun x => red p n (x j)) (fun _ _ => map_add ..)

lemma killed (j : X.ι) (x) : p.val^n • test X p n j x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

def row (j : X.ι) : X.floe p n ⟶ flake p n :=
  ⟨ModuleCat.ofHom (ModPow.lift p n (test X p n j) (killed X p n j)).toIntLinearMap⟩

lemma row_vector (j : X.ι) (x) :
    entry (vector X p n x) (row X p n j) = red p n (x j) :=
  ModPow.lift_mk p n (test X p n j) (killed X p n j) x

lemma column_one (j : X.ι) :
    entry (unit₀ p n) (column X p n j) = vector X p n (Pi.single j 1) := by
  simpa only [map_one] using column_red X p n j 1

lemma ext {M : FAb} {f g : X.floe p n ⟶ M}
    (e : ∀ x, entry (vector X p n x) f = entry (vector X p n x) g) :
    f = g :=
  FAb.hom_ext ((onto X p n).forall.mpr e)


lemma total : (∑ j, row X p n j ≫ column X p n j) = 𝟙 _ := by
  refine ext X p n fun x => ?_
  have e : ∑ j, (Pi.single j (x j) : X.ι → Zp p) = x := by
    funext; simp [Pi.single_apply]
  rw [map_sum,entry_id]
  exact (Finset.sum_congr rfl (fun j _ => show
    entry (vector X p n x) (row X p n j ≫ column X p n j) = vector X p n (Pi.single j (x j))
    from by rw [entry_comp,row_vector,column_red])).trans (by rw [← map_sum,e])
@[instance_reducible]
def parts : Parts (fun _ : X.ι => flake p n) (X.floe p n) where
  ι := column X p n
  π := row X p n
  ι_π _ := mono_flake (by
    rw [entry_comp,column_one,row_vector,entry_id, Pi.single_eq_same,map_one])
  ι_π_ne h := mono_flake (by
    rw [entry_comp,column_one,row_vector,Pi.single_eq_of_ne h.symm,map_zero,map_zero])
  sum_id := ⟨Finset.univ,total X p n⟩

open scoped _root_.Matrix

lemma spin_vector (g) (x) :
    entry (vector X p n x) ((X.ice p n).spin g) =
      vector X p n (X.act p g *ᵥ x) :=
  (X.matRep p).toCRep.modPow_ρ_mk n g x

lemma thaw_vector {n m : ℕ} (u : op n ⟶ op m) (x) :
    entry (vector X p n x) (X.thaw p u) = vector X p m x :=
  (X.matRep p).toCRep.modPowDesc_mk (leOfHom u.unop) x

lemma floe_vector {Y} (f : X ⟶ Y) (x) :
    entry (vector X p n x) (f.floe p n) =
      vector Y p n ((f.matrix.castInt (Zp p)) *ᵥ x) :=
  CRep.map_modPow_mk (f.isEquivariant.matRep p).hom n x

end Frost

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin
