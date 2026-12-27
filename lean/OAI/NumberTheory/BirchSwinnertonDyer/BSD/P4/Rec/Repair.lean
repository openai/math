module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


/-- Complex supported in degrees 1 and 0 (the latter padding),
with trivial differential. -/
structure Head (C : Type*) [Category C] [Preadditive C] where
  val : ℤ → C
  sparse (i) : i ≠ 0 → i ≠ 1 → IsZero (val i)

@[instance_reducible]
def Head.cx (H : Head C) : CochainComplex C ℤ where
  X := H.val
  d _ _ := 0

@[simp] lemma Head.d (H : Head C) (i j) : H.cx.d i j = 0 := rfl

structure Collapse (L : CochainComplex C ℤ) (H : Head C) where
  zero : IsZero (L.X 0)
  v : L ⟶ H.cx
  j : H.cx ⟶ L
  retr (i) : i ≠ 0 → j.f i ≫ v.f i = 𝟙 _
  h : Homotopy (𝟙 _) (v ≫ j)

namespace Deck.Optic
variable {r : Radii} {X K : CochainComplex C ℤ} {D : Deck r X K}
  {Cpt L : CochainComplex C ℤ} (P : D.Optic Cpt)

/-- The chain error descends along the low-frequency quotient. -/
structure Crack (p : Cpt ⟶ L) where
  epi i : Epi (p.f i)
  e (i) : L.X i ⟶ D.Y.X (i+1)
  factor i : p.f i ≫ e i = P.aim i ≫ D.Y.d i (i+1) - Cpt.d i (i+1) ≫ P.aim (i+1)
  bounded i : e i ≫ (D.high _).ι ≫ (D.s _).tail r.a = 0

namespace Crack

variable {P} {p : Cpt ⟶ L} (c : P.Crack p)
attribute [reassoc] factor bounded

@[reassoc]
lemma anti (i) :
    c.e i ≫ D.Y.d (i+1) (i+1+1) = -(L.d i (i+1) ≫ c.e (i+1)) := by
  have := c.epi i
  rw [← cancel_epi (p.f i), comp_neg, p.comm_assoc, factor, factor_assoc]
  simp

end Crack

/-- Data for repairing the error. -/
structure Repair (L : CochainComplex C ℤ) (H : Head C) where
  col : Collapse L H
  low : Cpt ⟶ L
  crack : P.Crack low
  sum i : BinSum (H.val i) (D.Y.X i)

namespace Repair

variable {P} {H : Head C} (R : P.Repair L H)

def cross (i) : H.val i ⟶ D.Y.X (i+1) :=
  -(R.col.j.f i ≫ R.crack.e i)

@[reassoc]
lemma cross_d (i) : R.cross i ≫ D.Y.d (i+1) (i+1+1) = 0 := by
  rw [cross, neg_comp, assoc, Crack.anti, comp_neg, R.col.j.comm_assoc, Head.d]
  simp

lemma cross_zero {i} (h : i ≠ 1) : R.cross i = 0 := by
  by_cases hi : i = 0
  · subst i
    rw [cross, R.col.zero.eq_of_tgt (R.col.j.f 0) 0, zero_comp, neg_zero]
  exact (H.sparse i hi h).eq_of_src ..

def diff (i) : (R.sum i).pt ⟶ (R.sum (i+1)).pt :=
  (R.sum i).desc (R.cross i) (D.Y.d i (i+1)) ≫ (R.sum _).inr

@[reassoc]
lemma diff_fst (i) : R.diff i ≫ (R.sum _).fst = 0 := by simp [diff]

@[reassoc]
lemma inl_diff (i) : (R.sum _).inl ≫ R.diff i = R.cross i ≫ (R.sum _).inr := by
  simp [diff]

@[reassoc]
lemma inr_diff (i) : (R.sum _).inr ≫ R.diff i = D.Y.d i (i+1) ≫ (R.sum _).inr := by
  simp [diff]

@[reassoc]
lemma diff_sq (i) : R.diff i ≫ R.diff (i+1) = 0 :=
  (R.sum i).hom_ext' (by simp [inl_diff_assoc,inr_diff,cross_d_assoc])
    (by simp [inr_diff_assoc, inr_diff])

/-- Compact horizontal residue complex, with padded Lie. -/
@[instance_reducible]
def cx : CochainComplex C ℤ := .of _ R.diff R.diff_sq

lemma cx_d (i) : R.cx.d i (i+1) = R.diff i := CochainComplex.of_d _ R.diff i

def put : D.Y ⟶ R.cx :=
  CochainComplex.ofHom (fun i => (R.sum i).inr) (fun i => by rw [cx_d,inr_diff])

def get : R.cx ⟶ H.cx :=
  CochainComplex.ofHom (fun i => (R.sum i).fst) (fun i => by rw [cx_d,diff_fst,Head.d,comp_zero])

/-- The low correction: `h` followed by `e`. -/
def mend (i) : L.X i ⟶ D.Y.X i :=
  R.col.h.hom i (i-1) ≫ R.crack.e (i-1) ≫
    eqToHom (congrArg D.Y.X (sub_add_cancel i 1))

lemma mend_add (i) :
    R.mend (i+1) = R.col.h.hom (i+1) i ≫ R.crack.e i := by
  suffices ∀ m (hm : m=i), R.col.h.hom (i+1) m ≫ R.crack.e m ≫
      eqToHom (congrArg D.Y.X (show m+1=i+1 by omega)) =
      R.col.h.hom (i+1) i ≫ R.crack.e i from this _ (by simp)
  rintro m rfl
  simp

lemma mend_one : R.mend 1 = 0 := by
  erw [R.mend_add 0, R.col.zero.eq_of_src (R.crack.e 0) 0, comp_zero]

@[reassoc]
lemma mend_bound (i) :
    R.mend i ≫ (D.high _).ι ≫ (D.s _).tail r.a = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  simp [mend_add, Crack.bounded]

open HomologicalComplex in
lemma mend_comm (i) :
    R.col.v.f i ≫ R.cross i + R.mend i ≫ D.Y.d i (i+1) + R.crack.e i =
      L.d i (i+1) ≫ R.mend (i+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by simp⟩
  have key := R.col.h.comm (j+1) =≫ R.crack.e _
  rw [id_f,id_comp,dNext_eq _ (i' := j+1+1) rfl,prevD_eq _ (j' := j) rfl,comp_f] at key
  rw [cross, comp_neg, mend_add, mend_add, assoc, Crack.anti, comp_neg]
  simp only [add_comp, assoc] at key
  rw [add_comm _ (R.crack.e (j+1)), ← neg_add_rev, ← sub_eq_add_neg]
  exact sub_eq_iff_eq_add.mpr ((key.trans (add_assoc ..)))

def foot (i) : Cpt.X i ⟶ D.Y.X i :=
  R.low.f i ≫ R.mend i + P.aim i

lemma foot_comm (i) :
    (R.low.f i ≫ R.col.v.f i) ≫ R.cross i + R.foot i ≫ D.Y.d i (i+1) =
      Cpt.d i (i+1) ≫ R.foot (i+1) := by
  rw [assoc, foot, add_comp, assoc, ← add_assoc, ← comp_add,
    eq_sub_of_add_eq (R.mend_comm i), comp_sub, Crack.factor,
    R.low.comm_assoc, foot, comp_add]
  rw [sub_sub_eq_add_sub, sub_add_cancel]

/-- The repaired map. -/
def patch : Cpt ⟶ R.cx :=
  CochainComplex.ofHom
    (fun i => (R.sum i).lift (R.low.f i ≫ R.col.v.f i) (R.foot i)) (by
      intro i
      rw [cx_d,diff,BinSum.lift_desc_assoc,foot_comm]
      have hv : Cpt.d i (i+1) ≫ R.low.f (i+1) ≫ R.col.v.f (i+1) = 0 := by
        rw [← R.low.comm_assoc, ← R.col.v.comm, Head.d, comp_zero, comp_zero]
      rw [assoc,BinSum.comp_lift,hv]
      simp [BinSum.lift])

@[reassoc]
lemma patch_fst (i) : R.patch.f i ≫ (R.sum i).fst = R.low.f i ≫ R.col.v.f i :=
  BinSum.lift_fst ..

@[reassoc]
lemma patch_snd (i) : R.patch.f i ≫ (R.sum i).snd = R.low.f i ≫ R.mend i + P.aim i :=
  BinSum.lift_snd ..

@[reassoc]
lemma patch_get : R.patch ≫ R.get = R.low ≫ R.col.v := by
  ext i; exact R.patch_fst i

@[reassoc]
lemma patch_germ {G : CochainComplex C ℤ} {g : G ⟶ Cpt} {k : G ⟶ K}
    (h : P.Links g k) (zero : g ≫ R.low = 0) :
    g ≫ R.patch = k ≫ D.includeK ≫ R.put := by
  ext i
  have e : g.f i ≫ R.low.f i = 0 := congrArg (·.f i) zero
  change g.f i ≫ R.patch.f i = k.f i ≫ D.ins i ≫ (R.sum i).inr
  apply (R.sum i).hom_ext
  · rw [assoc,patch_fst,reassoc_of% e]
    simp
  · rw [assoc,patch_snd,comp_add,reassoc_of% e,h.aim]
    simp

lemma patch_one : R.patch.f 1 ≫ (R.sum 1).snd = P.aim 1 := by
  simp [patch_snd,mend_one]

def toA (i) : R.cx.X i ⟶ D.A i := (R.sum i).snd ≫ (D.high _).ι

def high (i) : R.cx.X i ⟶ D.A i := R.toA i ≫ (D.s _).tail r.a

@[reassoc]
lemma diff_high (i) :
    R.diff i ≫ R.high (i+1) =
    R.toA i ≫ D.m i ≫ (D.s _).tail r.a := by
  apply (R.sum i).hom_ext'
  · rw [inl_diff_assoc]
    simp [high,toA,cross,R.crack.bounded]
  · rw [inr_diff_assoc]
    simp [high,toA,Y_d,D.d_ι_assoc]

@[reassoc]
lemma patch_high {M : CochainComplex C ℤ} {f : M ⟶ Cpt} {q : M ⟶ X}
    (h : P.Reads f q) (i) :
    (f ≫ R.patch).f i ≫ R.high i =
      q.f i ≫ (D.s i).p ≫ (D.s i).tail r.a := by
  simp [high,toA,patch_snd_assoc,mend_bound,aim_ι_assoc,h.high]

variable (w : ∀ i, X.X i ⟶ H.val i)

/-- Direct term reading with Lie part `w`. -/
def tap (i) : X.X i ⟶ R.cx.X i :=
  (R.sum i).lift (w i) ((D.s i).p ≫ (D.high i).π)

@[reassoc] lemma tap_fst (i) : R.tap w i ≫ (R.sum i).fst = w i :=
  BinSum.lift_fst ..

@[reassoc] lemma tap_toA (i) :
    R.tap w i ≫ R.toA i = (D.s i).p ≫ (D.s i).tail r.ν := by
  rw [tap,toA,BinSum.lift_snd_assoc, assoc, SharedCat.IdemSplit.π_ι]

@[reassoc] lemma tap_high (i) :
    R.tap w i ≫ R.high i = (D.s i).p ≫ (D.s i).tail r.a := by
  rw [high,tap_toA_assoc,(D.s _).tail_tail (by radii r)]

@[reassoc] lemma tap_diff_high (i) :
    R.tap w i ≫ R.cx.d i (i+1) ≫ R.high (i+1) =
      X.d i (i+1) ≫ R.tap w (i+1) ≫ R.high (i+1) := by
  rw [cx_d,diff_high,tap_toA_assoc,(D.flight _).tail (by radii r),D.p_m_assoc,
    (D.s _).tail_tail (by radii r),tap_high]

lemma hom_ext {i} {T : C} (f g : T ⟶ R.cx.X i)
    (h : f ≫ (R.sum i).fst = g ≫ (R.sum i).fst)
    (k : f ≫ R.toA i = g ≫ R.toA i) : f = g :=
  (R.sum i).hom_ext h (by rw [← cancel_mono (D.high i).ι,assoc,assoc]; exact k)

end Repair
end Deck.Optic
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
