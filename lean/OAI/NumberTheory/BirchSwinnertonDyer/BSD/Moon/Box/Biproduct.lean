module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom

/-!
# Biproducts; detection on cohomology
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X : Land} {A B C T : Box X} {i j : ℤ}

section
variable (A : Box X) (k : ℤ)

@[reassoc (attr := simp)] theorem dcl_lower_raiser :
    dcl (A.lower k) ≫ dcl (A.raiser k) = 𝟙 _ := by
  rw [← (A.closed_raiser k).dcl_comp (A.closed_lower k),raiser_lower,dcl_rid]

@[reassoc (attr := simp)] theorem dcl_raiser_lower :
    dcl (A.raiser k) ≫ dcl (A.lower k) = 𝟙 _ := by
  rw [← (A.closed_lower k).dcl_comp (A.closed_raiser k),lower_raiser,dcl_rid]

instance : IsIso (dcl (A.raiser k)) :=
  ⟨_, dcl_raiser_lower A k, dcl_lower_raiser A k⟩
instance : IsIso (dcl (A.lower k)) :=
  ⟨_, dcl_lower_raiser A k, dcl_raiser_lower A k⟩

theorem inv_dcl_raiser : inv (dcl (A.raiser k)) = dcl (A.lower k) := by
  rw [← cancel_epi (dcl (A.raiser k)),IsIso.hom_inv_id,dcl_raiser_lower]

theorem inv_dcl_lower : inv (dcl (A.lower k)) = dcl (A.raiser k) := by
  rw [← cancel_epi (dcl (A.lower k)),IsIso.hom_inv_id,dcl_lower_raiser]

end

theorem Vanishes.raise (a : A.Vanishes i) (k) : (A.raise k).Vanishes (i+k) :=
  ((A.closed_raiser k).deg_dcl.vanishes_iff i).mp a

theorem GE.raise (a : A.GE i) (k) : (A.raise k).GE (i+k) :=
  ((A.closed_raiser k).deg_dcl.ge_iff i).mp a

theorem LE.raise (a : A.LE i) (k) : (A.raise k).LE (i+k) :=
  ((A.closed_raiser k).deg_dcl.le_iff i).mp a

theorem Single.raise (a : A.Single i) (k) : (A.raise k).Single (i+k) :=
  ((A.closed_raiser k).deg_dcl.single_iff i).mp a

/-- Ungraded biproduct equations. -/
structure Biproduct (a : A ⟶ C) (b : B ⟶ C) (p : C ⟶ A) (q : C ⟶ B) : Prop where
  ap : a ≫ p = 𝟙 A
  bq : b ≫ q = 𝟙 B
  aq : a ≫ q = 0
  bp : b ≫ p = 0
  total : p ≫ a + q ≫ b = 𝟙 C

attribute [reassoc] Biproduct.ap Biproduct.bq Biproduct.aq Biproduct.bp Biproduct.total

namespace prod

theorem biproduct (A B : Box X) :
    Biproduct (dcl (inl A B)) (dcl (inr A B)) (dcl (fst A B)) (dcl (snd A B)) where
  ap := by rw [← (closed_fst ..).dcl_comp (closed_inl ..),fst_inl,dcl_rid]
  bq := by rw [← (closed_snd ..).dcl_comp (closed_inr ..),snd_inr,dcl_rid]
  aq := by rw [← (closed_snd ..).dcl_comp (closed_inl ..),snd_inl,dcl_zero]
  bp := by rw [← (closed_fst ..).dcl_comp (closed_inr ..),fst_inr,dcl_zero]
  total := by
    rw [← (closed_inl ..).dcl_comp (closed_fst ..),← (closed_inr ..).dcl_comp (closed_snd ..),
      ← dcl_add ((closed_inl ..).comp (closed_fst ..)).cyc ((closed_inr ..).comp (closed_snd ..)).cyc,
      total,dcl_rid]

end prod

variable {a : A ⟶ C} {b : B ⟶ C} {p : C ⟶ A} {q : C ⟶ B}

namespace Biproduct
variable (s : Biproduct a b p q)
include s

theorem base {A' B' : Box X} (f : A' ⟶ A) (g : B' ⟶ B) [IsIso f] [IsIso g] :
    Biproduct (f ≫ a) (g ≫ b) (p ≫ inv f) (q ≫ inv g) := by
  constructor <;> simp [s.ap_assoc,s.aq_assoc,s.bp_assoc,s.bq_assoc,s.total]

theorem map (m : C ⟶ T) [IsIso m] :
    Biproduct (a ≫ m) (b ≫ m) (inv m ≫ p) (inv m ≫ q) where
  ap := by simp [s.ap]
  aq := by simp [s.aq]
  bp := by simp [s.bp]
  bq := by simp [s.bq]
  total := by
    rw [← cancel_epi m,Preadditive.comp_add,Category.assoc (inv m),
      Category.assoc (inv m),IsIso.hom_inv_id_assoc,IsIso.hom_inv_id_assoc,
      ← Category.assoc,← Category.assoc,← Preadditive.add_comp,s.total]
    simp

theorem map' (m : T ⟶ C) [IsIso m] :
    Biproduct (a ≫ inv m) (b ≫ inv m) (m ≫ p) (m ≫ q) := by simpa using s.map (inv m)

@[reassoc] theorem descL (f : A ⟶ T) (g : B ⟶ T) :
    a ≫ (p ≫ f + q ≫ g) = f := by
  rw [Preadditive.comp_add,s.ap_assoc,s.aq_assoc]; simp

@[reassoc] theorem descR (f : A ⟶ T) (g : B ⟶ T) :
    b ≫ (p ≫ f + q ≫ g) = g := by
  rw [Preadditive.comp_add,s.bp_assoc,s.bq_assoc]; simp

theorem liftL (f : T ⟶ A) (g : T ⟶ B) :
    (f ≫ a + g ≫ b) ≫ p = f := by
  simp [Preadditive.add_comp,s.ap,s.bp]

theorem liftR (f : T ⟶ A) (g : T ⟶ B) :
    (f ≫ a + g ≫ b) ≫ q = g := by
  simp [Preadditive.add_comp,s.aq,s.bq]

theorem out (m : C ⟶ T) : p ≫ a ≫ m + q ≫ b ≫ m = m := by
  rw [← Category.assoc,← Category.assoc,← Preadditive.add_comp,s.total,Category.id_comp]

theorem into (m : T ⟶ C) : (m ≫ p) ≫ a + (m ≫ q) ≫ b = m := by
  rw [Category.assoc,Category.assoc,← Preadditive.comp_add,s.total,Category.comp_id]

theorem bij_pre (T : Box X) :
    Function.Bijective (fun m : C ⟶ T ↦ (a ≫ m, b ≫ m)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ p ≫ z.1 + q ≫ z.2, s.out, fun _ ↦ Prod.ext (s.descL ..) (s.descR ..)⟩

theorem bij_post (T : Box X) :
    Function.Bijective (fun m : T ⟶ C ↦ (m ≫ p, m ≫ q)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun z ↦ z.1 ≫ a + z.2 ≫ b, s.into, fun _ ↦ Prod.ext (s.liftL ..) (s.liftR ..)⟩

private theorem stalk_inverses (x : X.Pt) :
    let inl (z : A.H.stalk x × B.H.stalk x) := Hmap a x z.1 + Hmap b x z.2
    let out (z : C.H.stalk x) := (Hmap p x z, Hmap q x z)
    Function.LeftInverse out inl ∧ Function.RightInverse out inl := by
  dsimp only
  constructor
  · rintro ⟨z,t⟩
    change (Hmap p x (Hmap a x z + Hmap b x t), Hmap q x (Hmap a x z + Hmap b x t)) = _
    rw [map_add,map_add,← Hmap_comp_apply,← Hmap_comp_apply,← Hmap_comp_apply,
      ← Hmap_comp_apply,s.ap,s.aq,s.bp,s.bq]
    simp
  · intro z
    change Hmap a x (Hmap p x z) + Hmap b x (Hmap q x z) = z
    rw [← Hmap_comp_apply,← Hmap_comp_apply]
    simpa using congrArg (fun f : C ⟶ C ↦ Hmap f x z) s.total

theorem bij_in (x) :
    Function.Bijective (fun z : A.H.stalk x × B.H.stalk x ↦ Hmap a x z.1 + Hmap b x z.2) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,s.stalk_inverses x⟩

theorem bij_out (x) :
    Function.Bijective (fun z : C.H.stalk x ↦ (Hmap p x z, Hmap q x z)) :=
  Function.bijective_iff_has_inverse.mpr ⟨_,(s.stalk_inverses x).symm⟩

end Biproduct

theorem biproduct_pre_iff :
    (∃ p q, Biproduct a b p q) ↔
      ∀ T, Function.Bijective (fun m : C ⟶ T ↦ (a ≫ m, b ≫ m)) := by
  constructor
  · rintro ⟨p,q,s⟩; exact s.bij_pre
  · intro h
    obtain ⟨p,e⟩ := (h A).surjective (𝟙 A,0)
    obtain ⟨q,e'⟩ := (h B).surjective (0,𝟙 B)
    obtain ⟨ap,bp⟩ := Prod.mk.inj e
    obtain ⟨aq,bq⟩ := Prod.mk.inj e'
    refine ⟨p,q,ap,bq,aq,bp,(h C).injective ?_⟩
    simp only [Preadditive.comp_add]
    rw [← Category.assoc,← Category.assoc,← Category.assoc,← Category.assoc,ap,aq,bp,bq]
    simp

theorem biproduct_post_iff :
    (∃ a b, Biproduct a b p q) ↔
      ∀ T, Function.Bijective (fun m : T ⟶ C ↦ (m ≫ p, m ≫ q)) := by
  constructor
  · rintro ⟨a,b,s⟩; exact s.bij_post
  · intro h
    obtain ⟨a,e⟩ := (h A).surjective (𝟙 A,0)
    obtain ⟨b,e'⟩ := (h B).surjective (0,𝟙 B)
    obtain ⟨ap,aq⟩ := Prod.mk.inj e
    obtain ⟨bp,bq⟩ := Prod.mk.inj e'
    exact ⟨a,b,ap,bq,aq,bp,(h C).injective (by simp [Preadditive.add_comp,ap,aq,bp,bq])⟩

open prod in
theorem exists_biproduct (A B : Box X) (i j : ℤ) :
    ∃ (C : Box X) (a : A ⟶ C) (b : B ⟶ C), ∃ p q,
      Biproduct a b p q ∧ Deg i a ∧ Deg j b ∧ Deg (-i) p ∧ Deg (-j) q := by
  have d := (A.closed_raiser i).deg_dcl
  have d' := (B.closed_raiser j).deg_dcl
  exact ⟨_,_,_,_,_, (biproduct _ _).base (dcl (A.raiser i)) (dcl (B.raiser j)),
    d.compR (closed_inl ..).deg_dcl, d'.compR (closed_inr ..).deg_dcl,
    (closed_fst ..).deg_dcl.compL d.inv, (closed_snd ..).deg_dcl.compL d'.inv⟩

/-- Detect inclusions of a biproduct on cohomology. -/
theorem biproduct_of_in (da : Deg i a) (db : Deg j b)
    (h : ∀ x, Function.Bijective
      (fun z : A.H.stalk x × B.H.stalk x ↦ Hmap a x z.1 + Hmap b x z.2)) :
    ∃ p q, Biproduct a b p q ∧ Deg (-i) p ∧ Deg (-j) q := by
  obtain ⟨T,c,d,p,q,s,_,_,dp,dq⟩ := exists_biproduct A B i j
  let m := p ≫ a + q ≫ b
  have dm : Deg 0 m :=
    ((dp.comp da).cast (neg_add_cancel _)).add ((dq.comp db).cast (neg_add_cancel _))
  have cm : c ≫ m = a := s.descL a b
  have dme : d ≫ m = b := s.descR a b
  have : IsIso m := by
    apply dm.iso_of_Hmap
    intro x
    rw [show Hmap m = (Hmap a).comp (Hmap p) + (Hmap b).comp (Hmap q) by simp [m]]
    exact (h x).comp (s.bij_out x)
  have r := s.map m
  rw [cm,dme] at r
  exact ⟨_,_,r, dm.inv₀.compL dp, dm.inv₀.compL dq⟩

/-- Detect projections of a biproduct on cohomology. -/
theorem biproduct_of_out (dp : Deg i p) (dq : Deg j q)
    (h : ∀ x, Function.Bijective (fun z : C.H.stalk x ↦ (Hmap p x z, Hmap q x z))) :
    ∃ a b, Biproduct a b p q ∧ Deg (-i) a ∧ Deg (-j) b := by
  obtain ⟨T,a,b,r,t,s,da,db,_⟩ := exists_biproduct A B (-i) (-j)
  let m := p ≫ a + q ≫ b
  have dm : Deg 0 m :=
    ((dp.comp da).cast (add_neg_cancel _)).add ((dq.comp db).cast (add_neg_cancel _))
  have mr : m ≫ r = p := s.liftL p q
  have mt : m ≫ t = q := s.liftR p q
  have : IsIso m := by
    apply dm.iso_of_Hmap
    intro x
    rw [show Hmap m = (Hmap a).comp (Hmap p) + (Hmap b).comp (Hmap q) by simp [m]]
    exact (s.bij_in x).comp (h x)
  have s' := s.map' m
  rw [mr,mt] at s'
  exact ⟨_,_,s', da.compR dm.inv₀, db.compR dm.inv₀⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
