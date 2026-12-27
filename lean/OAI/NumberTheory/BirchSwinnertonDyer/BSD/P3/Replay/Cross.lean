module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic

/-!
# Interchanging fiber and total

On a bicomplex map, take the fiber in each column and totalize.
This is naturally isomorphic to taking total complexes and then
taking fiber. The sign on the second component is `(-1)^i`, `i`
the horizontal degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

namespace Cross

open Category Preadditive mappingFiber

variable {D : Type*} [Category* D] [Preadditive D] [HasBinaryBiproducts D]
    {A B A' B' : Bichain D}
    (φ : A ⟶ B) (φ' : A' ⟶ B')

set_option backward.isDefEq.respectTransparency false

lemma map_nil {X Y U V : CochainComplex D ℤ} (f : X ⟶ Y) (g : U ⟶ V) :
    map f g 0 0 (by simp) = 0 := by
  ext i
  apply mappingFiber.hom_ext g (i-1) (by omega) <;> simp

/-- Columnwise fiber. -/
def row : Bichain D where
  X i := mappingFiber (φ.f i)
  d i k := map _ _ _ _ (φ.comm i k).symm
  shape i k h := by simp only [A.shape i k h, B.shape i k h, map_nil]
  d_comp_d' i k l _ _ := by rw [← map_comp]; simp only [d_comp_d, map_nil]

def pr : row φ ⟶ A where
  f i := π (φ.f i)
  comm' i k _ := (map_π _ _ _ _ (φ.comm i k).symm).symm

def rowMap (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ φ' = φ ≫ b) :
    row φ ⟶ row φ' where
  f i := map _ _ _ _ (congrArg (fun g ↦ g.f i) h)
  comm' i k _ := by dsimp only [row]; simp [← map_comp]


lemma row_X (i : ℤ) : (row φ).X i = mappingFiber (φ.f i) := rfl

lemma row_d (i k : ℤ) : (row φ).d i k = map _ _ _ _ (φ.comm i k).symm := rfl

lemma rowMap_f (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ φ' = φ ≫ b) (i : ℤ) :
    (rowMap φ φ' a b h).f i =
      map _ _ (a.f i) (b.f i) (congrArg (fun g ↦ g.f i) h) := rfl

lemma rowMap_pr (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ φ' = φ ≫ b) :
    rowMap φ φ' a b h ≫ pr φ' = pr φ ≫ a := by
  ext i : 1
  dsimp only [comp_f, pr]
  rw [rowMap_f, map_π]


instance [A.Lower] [B.Lower] : (row φ).Lower := by
  obtain ⟨a,b,h⟩ := Bichain.Lower.bound (K := A)
  obtain ⟨c,d,k⟩ := Bichain.Lower.bound (K := B)
  refine ⟨⟨min a c, min b d, fun i j hij ↦ ?_⟩⟩
  rw [row_X, IsZero.iff_id_eq_zero]
  exact hom_ext (φ.f i) (j-1) (by omega)
    ((h i j (by omega)).eq_of_tgt ..)
    ((k i (j-1) (by omega)).eq_of_tgt ..)

abbrev s (i : ℤ) : ℤ := i.negOnePow

lemma s_next (i : ℤ) : s (i+1) = -s i := by
  simp [s, Int.negOnePow_succ]

lemma s_sq (i : ℤ) : s i * s i = 1 := by simp [s]


variable [HasFiniteBiproducts D] [A.Lower] [B.Lower]

def shade (n m : ℤ) (h : m+1=n) : (row φ).tot.X n ⟶ B.tot.X m :=
  (row φ).desc fun i j _ ↦
    s i • (snd (φ.f i) j (j-1) (by omega) ≫ B.ι i (j-1) m (by omega))

@[reassoc] lemma ι_shade (i j n : ℤ) (e : i+j=n)
    (l m : ℤ) (w : l+1=j) (h : m+1=n) :
    (row φ).ι i j n e ≫ shade φ n m h =
      s i • (snd (φ.f i) j l w ≫ B.ι i l m (by omega)) := by
  obtain rfl : l = j-1 := by omega
  rw [shade, Bichain.ι_desc]

@[reassoc] lemma ι_pr (i j n : ℤ) (e : i+j=n) :
    (row φ).ι i j n e ≫ (Bichain.map (pr φ)).f n =
      fst (φ.f i) j ≫ A.ι i j n e :=
  Bichain.ι_map ..

lemma cancel (n p m : ℤ) (hp : n+1=p) (hm : m+1=n) :
    (Bichain.map (pr φ)).f n ≫ (Bichain.map φ).f n =
      (row φ).tot.d n p ≫ shade φ p n hp + shade φ n m hm ≫ B.tot.d m n := by
  subst p
  apply Bichain.ι_ext
  intro i j e
  let l := j-1
  have w : l+1=j := by omega
  rw [ι_pr_assoc, Bichain.ι_map, comp_add, Bichain.ι_d_assoc,
    add_comp, assoc, zsmul_comp, assoc]

  rw [ι_shade_assoc φ i j n e l m w hm, zsmul_comp, assoc, B.ι_d' _ _ _ _ rfl w hm,
      ι_shade φ (i+1) j _ _ l n w rfl, ι_shade φ i (j+1) _ _ j n rfl rfl,
      s_next, comp_zsmul, row_d, map_f_snd_assoc, comp_zsmul]
  dsimp only [row]
  rw [d_snd_assoc (φ.f i) j (j+1) l rfl w,
      smul_smul, s_sq, one_smul, sub_comp, assoc, assoc,
      comp_add, comp_zsmul, smul_add, smul_smul, s_sq, one_smul, neg_smul]
  abel


/-- The interchange. -/
def switch : (row φ).tot ⟶ mappingFiber (Bichain.map φ) :=
  lift _ _ _ (cancel φ)

lemma switch_π :
    switch φ ≫ π (Bichain.map φ) = Bichain.map (pr φ) :=
  lift_π _ _ _ (cancel φ)

lemma switch_fst (n : ℤ) :
    (switch φ).f n ≫ fst _ n = (Bichain.map (pr φ)).f n :=
  lift_f_fst _ _ _ (cancel φ) _

lemma switch_snd (n m : ℤ) (h : m+1=n) :
    (switch φ).f n ≫ snd _ n m h = shade φ n m h :=
  lift_f_snd _ _ _ (cancel φ) ..

@[reassoc]
lemma left (i j n : ℤ) (e : i+j=n) :
    inl (φ.f i) j ≫ (row φ).ι i j n e ≫ (switch φ).f n =
      A.ι i j n e ≫ inl (Bichain.map φ) n := by
  apply mappingFiber.hom_ext _ (n-1) (by omega)
  · rw [assoc, assoc, switch_fst, ι_pr, inl_fst_assoc, assoc, inl_fst, comp_id]
  · rw [assoc, assoc, switch_snd, ι_shade _ _ _ _ _ (j-1) _ (by omega),
      comp_zsmul, inl_snd_assoc, zero_comp, smul_zero, assoc, inl_snd, comp_zero]

@[reassoc]
lemma right (i j n : ℤ) (e : i+j=n) (l m : ℤ) (w : l+1=j) (h : m+1=n) :
    inr (φ.f i) j l w ≫ (row φ).ι i j n e ≫ (switch φ).f n =
      s i • (B.ι i l m (by omega) ≫ inr (Bichain.map φ) n m h) := by
  apply mappingFiber.hom_ext _ m h

  · rw [assoc, assoc, switch_fst, ι_pr, inr_fst_assoc, zero_comp,
      zsmul_comp, assoc, inr_fst, comp_zero, smul_zero]
  · rw [assoc, assoc, switch_snd, ι_shade _ _ _ _ _ l _ w,
      comp_zsmul, inr_snd_assoc, zsmul_comp, assoc, inr_snd, comp_id]

def rev (n m : ℤ) (h : m+1=n) :
    (mappingFiber (Bichain.map φ)).X n ⟶ (row φ).tot.X n :=
  descX _ n m h
    (A.desc fun i j e ↦ inl (φ.f i) j ≫ (row φ).ι i j n e)
    (B.desc fun i l _ ↦ s i • (inr (φ.f i) (l+1) l rfl ≫ (row φ).ι i (l+1) n (by omega)))

@[reassoc] lemma rev_left (n m : ℤ) (h : m+1=n) (i j : ℤ) (e : i+j=n) :
    A.ι i j n e ≫ inl _ n ≫ rev φ n m h =
      inl (φ.f i) j ≫ (row φ).ι i j n e := by
  rw [rev, inl_descX, Bichain.ι_desc]

@[reassoc] lemma rev_right (n m : ℤ) (h : m+1=n) (i l : ℤ) (e : i+l=m)
    (j : ℤ) (w : l+1=j) :
    B.ι i l m e ≫ inr _ n m h ≫ rev φ n m h =
      s i • (inr (φ.f i) j l w ≫ (row φ).ι i j n (by omega)) := by
  subst j
  rw [rev, inr_descX, Bichain.ι_desc]

instance compIso (n : ℤ) : IsIso ((switch φ).f n) := by
  let m := n-1
  have h : m+1=n := by omega
  refine ⟨rev φ n m h, ?_, ?_⟩
  · apply Bichain.ι_ext
    intro i j e
    let l := j-1
    have w : l+1=j := by omega
    rw [comp_id]
    apply mappingFiber.hom_ext' (φ.f i) l w
    · rw [left_assoc, rev_left]
    · rw [right_assoc φ i j n e l m w h, zsmul_comp, assoc,
          rev_right φ n m h i l _ j w, smul_smul, s_sq, one_smul]
  · apply mappingFiber.hom_ext' _ m h
    · rw [comp_id]
      apply A.ι_ext
      intro i j e
      rw [rev_left_assoc, left]
    · rw [comp_id]
      apply B.ι_ext
      intro i l e
      rw [rev_right_assoc φ n m h i l e _ rfl, zsmul_comp, assoc,
          right φ i _ n _ l m rfl h, smul_smul, s_sq, one_smul]

instance switchIso : IsIso (switch φ) :=
  Hom.isIso_of_components _


variable [A'.Lower] [B'.Lower] (a : A ⟶ A') (b : B ⟶ B') (h : a ≫ φ' = φ ≫ b)

lemma shade_nat (n m : ℤ) (r : m+1=n) :
    (Bichain.map (rowMap φ φ' a b h)).f n ≫ shade φ' n m r =
    shade φ n m r ≫ (Bichain.map b).f m := by
  apply Bichain.ι_ext
  intro i j e
  let l := j-1
  have w : l+1=j := by omega
  rw [Bichain.ι_map_assoc, ι_shade φ' i j n e l m w r, comp_zsmul,
      rowMap_f, map_f_snd_assoc, ι_shade_assoc φ i j n e l m w r,
      zsmul_comp, assoc, Bichain.ι_map]

lemma switch_nat :
    Bichain.map (rowMap φ φ' a b h) ≫ switch φ' =
    switch φ ≫ map _ _ (Bichain.map a) (Bichain.map b)
      (by rw [← Bichain.map_comp, ← Bichain.map_comp, h]) := by
  ext n
  rw [comp_f, comp_f]
  apply mappingFiber.hom_ext _ (n-1) (by omega)
  · rw [assoc, switch_fst, ← comp_f, ← Bichain.map_comp, rowMap_pr, Bichain.map_comp, comp_f,
        assoc, map_f_fst, ← assoc, switch_fst]
  · rw [assoc, switch_snd, shade_nat, assoc, map_f_snd, ← assoc, switch_snd]

end Cross

/-! ### Products through totalization -/

namespace TotFan

variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    {A : Bichain D} [A.Lower]
    {V : Type*} {B : V → Bichain D} [∀ v, (B v).Lower]
    (p : ∀ v, A ⟶ B v)
    (ok : ∀ i j, IsLimit (Fan.mk _ fun v ↦ ((p v).f i).f j))
    (n : ℤ)

abbrev family (B : V → Bichain D) [∀ v, (B v).Lower] (n : ℤ) :=
  fun v ↦ (B v).tot.X n

abbrev proj (v : V) : A.tot.X n ⟶ family B n v :=
  (Bichain.map (p v)).f n

def slice (s : Fan (family B n)) (i j : ℤ) (e : i+j=n) :
    Fan (fun v ↦ ((B v).X i).X j) :=
  Fan.mk _ fun v ↦ s.proj v ≫ (B v).π i j n e

def lift (s : Fan (family B n)) : s.pt ⟶ A.tot.X n :=
  A.lift fun i j e ↦ (ok i j).lift (slice n s i j e)

lemma lift_proj (s : Fan (family B n)) (v : V) :
    lift p ok n s ≫ proj p n v = s.proj v := by
  apply Bichain.π_ext
  intro i j e
  rw [Category.assoc, Bichain.map_π, lift, Bichain.lift_π_assoc]
  exact (ok i j).fac (slice n s i j e) ⟨v⟩


include ok in
lemma ext {Z : D} {f g : Z ⟶ A.tot.X n}
    (h : ∀ v, f ≫ proj p n v = g ≫ proj p n v) : f = g := by
  apply Bichain.π_ext
  intro i j e
  apply (ok i j).hom_ext
  rintro ⟨v⟩
  change (f ≫ _) ≫ ((p v).f i).f j = (g ≫ _) ≫ ((p v).f i).f j
  rw [Category.assoc, Category.assoc, ← Bichain.map_π]
  simpa only [Category.assoc] using congrArg (· ≫ (B v).π i j n e) (h v)

/-- Totals of products are products, granted the local lower bounds
and if product projections are limiting pointwise.
Termwise formulation. -/
def limit : IsLimit (Fan.mk _ (proj p n)) :=
  Fan.IsLimit.mk _ (lift p ok n) (lift_proj p ok n) fun s _ hs ↦
    ext p ok n fun v ↦ (hs v).trans (lift_proj p ok n s v).symm

end TotFan

end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
