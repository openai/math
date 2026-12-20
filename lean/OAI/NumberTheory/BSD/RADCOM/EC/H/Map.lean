module
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Pic
import OAI.NumberTheory.BSD.RADCOM.EC.H.Raw

/-!
# Action of bundle maps on cohomology
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory Space Function

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}
variable {m p q : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype q] [DecidableEq q]
variable {ι κ : Type}

namespace Bundle

variable {V : Bundle X m} {W : Bundle X p} {U : Bundle X q}
variable {a a' : Matrix p m X.Fn} {b : Matrix q p X.Fn} {n : ℕ}

lemma Hmap_toH0 (ha : a ∈ V.hom W) (s : V.sects) :
    Hmap ha 0 (V.toH0 s) = W.toH0 (Γmap ha s) :=
  Cech.map_section ha s

lemma Hmap_congr (ha : a ∈ V.hom W) (ha' : a' ∈ V.hom W) (e : a = a') :
    Hmap ha n = Hmap ha' n := by subst a'; rfl

lemma Hmap_one (x : V.H n) : Hmap V.one_mem n x = x :=
  Cech.cMap_one x

lemma Hmap_mul (hb : b ∈ W.hom U) (ha : a ∈ V.hom W) (x : V.H n) :
    Hmap (mul_mem hb ha) n x = Hmap hb n (Hmap ha n x) :=
  Cech.cMap_mul ha hb x

lemma Hmap_add (ha : a ∈ V.hom W) (ha' : a' ∈ V.hom W) (x : V.H n) :
    Hmap ((V.hom W).add_mem ha ha') n x = Hmap ha n x + Hmap ha' n x :=
  Cech.cMap_add ha ha' x

lemma Hmap_smul (ha : a ∈ V.hom W) (r : A) (x : V.H n) :
    Hmap ((V.hom W).smul_of_tower_mem r ha) n x = r • Hmap ha n x :=
  Cech.cMap_smul ha r x

/-- Linear action of bundle maps on cohomology. -/
def Hhom (V : Bundle X m) (W : Bundle X p) (n : ℕ) :
    V.hom W →ₗ[A] V.H n →ₗ[A] W.H n where
  toFun f := Hmap f.2 n
  map_add' f g := LinearMap.ext (Hmap_add f.2 g.2)
  map_smul' r f := LinearMap.ext (Hmap_smul f.2 r)

lemma Hhom_apply (f : V.hom W) : Hhom V W n f = Hmap f.2 n := rfl

lemma Hmap_zero (x : V.H n) :
    Hmap (V.hom W).zero_mem n x = 0 :=
  DFunLike.congr_fun (map_zero (Hhom V W n)) x

lemma Hmap_neg (ha : a ∈ V.hom W) (x : V.H n) :
    Hmap ((V.hom W).neg_mem ha) n x = - Hmap ha n x :=
  DFunLike.congr_fun (map_neg (Hhom V W n) ⟨a,ha⟩) x

lemma Hmap_sub (ha : a ∈ V.hom W) (ha' : a' ∈ V.hom W) (x : V.H n) :
    Hmap ((V.hom W).sub_mem ha ha') n x = Hmap ha n x - Hmap ha' n x :=
  DFunLike.congr_fun (map_sub (Hhom V W n) ⟨a,ha⟩ ⟨a',ha'⟩) x

lemma Hmap_sum [Fintype ι] {f : ι → Matrix p m X.Fn}
    (h : ∀ i, f i ∈ V.hom W) (ha : a ∈ V.hom W)
    (e : ∑ i, f i = a) (x : V.H n) :
    ∑ i, Hmap (h i) n x = Hmap ha n x := by
  let g : ι → V.hom W := fun i => ⟨_,h i⟩
  have : ∑ i, g i = ⟨a,ha⟩ := Subtype.ext ((map_sum (V.hom W).subtype g _).trans e)
  exact (map_sum ((Hhom V W n).flip x) g _).symm.trans (congrArg _ this)

lemma Hmap_leftInverse (ha : a ∈ V.hom W) {c : Matrix m p X.Fn}
    (hc : c ∈ W.hom V) (e : c * a = 1) (n : ℕ) :
    LeftInverse (Hmap hc n) (Hmap ha n) := by
  intro x
  rw [←Hmap_mul, Hmap_congr _ V.one_mem e, Hmap_one]

lemma Hmap_bijective (ha : a ∈ V.hom W) {c : Matrix m p X.Fn}
    (h : c * a = 1) (k : a * c = 1) (n : ℕ) :
    Bijective (Hmap ha n) :=
  let hc := inv_mem ha h k
  ⟨(Hmap_leftInverse ha hc h n).injective, (Hmap_leftInverse hc ha k n).surjective⟩

lemma Hmap_bijective_unit {V' : Bundle X m} {f : Matrix m m X.Fn}
    (hf : f ∈ V.hom V') (u : IsUnit f) (n : ℕ) :
    Bijective (Hmap hf n) :=
  Hmap_bijective hf u.unit.inv_val u.unit.val_inv n

/-- Congruence of cohomology under literal equality of bundles. -/
def Hcongr {V' : Bundle X m} (e : V = V') (n : ℕ) : V.H n ≃ₗ[A] V'.H n :=
  e ▸ LinearEquiv.refl _ _

@[simp] lemma Hcongr_rfl : Hcongr (V := V) rfl n = LinearEquiv.refl _ _ := rfl

lemma Hcongr_apply {V' : Bundle X m} (e : V = V') (x : V.H n) :
    Hcongr e n x = Hmap (show 1 ∈ V.hom V' from by subst V'; exact V.one_mem) n x := by
  subst V'; exact (Hmap_one _).symm

end Bundle

namespace Line

variable {L M N : Line X} {s t : X.Fn} {n : ℕ}

lemma Hmap_congr (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) (e : s = t) :
    Hmap hs n = Hmap ht n := by subst t; rfl

lemma one_mem_sub (L : Line X) : 1 ∈ (L-L).sects := by rw [sub_self]; exact one_mem

lemma mul_mem_comp (ht : t ∈ (N-M).sects) (hs : s ∈ (M-L).sects) :
    t * s ∈ (N-L).sects := by
  simpa only [sub_add_sub_cancel] using mul_mem ht hs

lemma Hmap_one (x : L.H n) : Hmap L.one_mem_sub n x = x := Bundle.Hmap_one x

lemma Hmap_mul (ht : t ∈ (N-M).sects) (hs : s ∈ (M-L).sects) (x : L.H n) :
    Hmap (mul_mem_comp ht hs) n x = Hmap ht n (Hmap hs n x) := by
  unfold Hmap
  rw [←Bundle.Hmap_mul, Bundle.Hmap_congr _
    (Bundle.mul_mem (bundle_hom ht) (bundle_hom hs)) (by ext; simp [Matrix.mul_apply])]

lemma Hmap_add (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) (x : L.H n) :
    Hmap ((M-L).sects.add_mem hs ht) n x = Hmap hs n x + Hmap ht n x :=
  Bundle.Hmap_add (bundle_hom hs) (bundle_hom ht) x

lemma Hmap_smul (hs : s ∈ (M-L).sects) (r : A) (x : L.H n) :
    Hmap ((M-L).sects.smul_of_tower_mem r hs) n x = r • Hmap hs n x :=
  Bundle.Hmap_smul (bundle_hom hs) r x

def Hhom (L M : Line X) (n : ℕ) :
    (M-L).sects →ₗ[A] L.H n →ₗ[A] M.H n where
  toFun s := Hmap s.2 n
  map_add' s t := LinearMap.ext (Hmap_add s.2 t.2)
  map_smul' r s := LinearMap.ext (Hmap_smul s.2 r)

lemma Hhom_apply (s : (M-L).sects) : Hhom L M n s = Hmap s.2 n := rfl

lemma Hmap_zero (M : Line X) (x : L.H n) : Hmap (M-L).sects.zero_mem n x = 0 :=
  DFunLike.congr_fun (map_zero (Hhom L M n)) x

lemma Hmap_neg (hs : s ∈ (M-L).sects) (x : L.H n) :
    Hmap ((M-L).sects.neg_mem hs) n x = - Hmap hs n x :=
  DFunLike.congr_fun (map_neg (Hhom L M n) ⟨s,hs⟩) x

lemma Hmap_sub (hs : s ∈ (M-L).sects) (ht : t ∈ (M-L).sects) (x : L.H n) :
    Hmap ((M-L).sects.sub_mem hs ht) n x = Hmap hs n x - Hmap ht n x :=
  DFunLike.congr_fun (map_sub (Hhom L M n) ⟨s,hs⟩ ⟨t,ht⟩) x

lemma Hmap_toH0 (hs : s ∈ (M-L).sects) (t : L.sects) :
    Hmap hs 0 (L.toH0 t) = M.toH0 (Γmap hs t) := by
  unfold Hmap toH0
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Bundle.Hmap_toH0]
  apply congrArg M.bundle.toH0
  apply Subtype.ext
  simp only [Bundle.Γmap_val, LinearEquiv.coe_coe, sectsEquiv_val, Γmap_val]
  exact Matrix.ext fun _ _ => by simp [Matrix.mul_apply]

lemma Hmap_leftInverse (hs : s ∈ (M-L).sects) (ht : t ∈ (L-M).sects)
    (e : t * s = 1) (n : ℕ) :
    LeftInverse (Hmap ht n) (Hmap hs n) := by
  intro x
  rw [← Hmap_mul, Hmap_congr _ L.one_mem_sub e, Hmap_one]

lemma Hmap_bijective (hs : s ∈ (M-L).sects) (hu : IsUnit s) (n : ℕ) :
    Bijective (Hmap hs n) := by
  have ht : (hu.unit⁻¹ : X.Fnˣ).val ∈ (L-M).sects := by
    rw [←neg_sub M L]; exact inv_mem hs
  exact ⟨(Hmap_leftInverse hs ht hu.unit.inv_val n).injective,
    (Hmap_leftInverse ht hs hu.unit.val_inv n).surjective⟩

def Hequiv (hs : s ∈ (M-L).sects) (u : IsUnit s) (n : ℕ) :
    L.H n ≃ₗ[A] M.H n :=
  LinearEquiv.ofBijective _ (Hmap_bijective hs u n)

lemma Hequiv_apply (hs : s ∈ (M-L).sects) (u : IsUnit s) (x : L.H n) :
    Hequiv hs u n x = Hmap hs n x := rfl

lemma nonempty_H_equiv (h : L.pic = M.pic) (n : ℕ) :
    Nonempty (L.H n ≃ₗ[A] M.H n) := by
  obtain ⟨_,hs,u⟩ := pic_eq.mp h
  exact ⟨Hequiv hs u n⟩

def Hcongr (h : L = M) (n : ℕ) : L.H n ≃ₗ[A] M.H n :=
  Bundle.Hcongr (congrArg bundle h) n

@[simp] lemma Hcongr_rfl : Hcongr (L := L) rfl n = LinearEquiv.refl _ _ := rfl

lemma Hcongr_apply (e : L = M) (x : L.H n) :
    Hcongr e n x = Hmap (show 1 ∈ (M-L).sects from by subst M; exact L.one_mem_sub) n x := by
  subst M; exact (Hmap_one _).symm

lemma Concentrated.of_pic {i : ℕ} (h : L.Concentrated i) (e : L.pic = M.pic) :
    M.Concentrated i :=
  fun n hn => let := h n hn; (nonempty_H_equiv e n).some.surjective.subsingleton

lemma Vanishes.of_pic (h : L.Vanishes) (e : L.pic = M.pic) : M.Vanishes :=
  fun n => let := h n; (nonempty_H_equiv e n).some.surjective.subsingleton

end Line
end OAI.NumberTheory.BSD.RADCOM.AG
