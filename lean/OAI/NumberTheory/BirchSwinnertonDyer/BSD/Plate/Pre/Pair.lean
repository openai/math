module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair

/-! # Pairings on sheaves by local presentations -/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
open Filter Topology

variable {X A B : Type} [TopologicalSpace X] [AddCommGroup A] [AddCommGroup B]
variable {P : Pre X A} {Q : Pre X B} {F : Sheaf X}

lemma pair_ext {u v : P.sheaf.Pair Q.sheaf F}
    (h : ∀ x a b, P.Good a x → Q.Good b x →
      u x (P.germ x a) (Q.germ x b) = v x (P.germ x a) (Q.germ x b)) : u = v := by
  ext x y z
  obtain ⟨a,ha,rfl⟩ := P.exists_germ y
  obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
  exact h x a b ha hb

structure IsPairLift (P : Pre X A) (Q : Pre X B) (F : Sheaf X)
    (φ : ∀ x, A → B → F.stalk x) : Prop where
  good (x a b) : P.Good a x → Q.Good b x → F.Good x (fun z => φ z a b)
  add_left (x a a' b) : P.Good a x → P.Good a' x → Q.Good b x →
    φ x (a+a') b = φ x a b + φ x a' b
  add_right (x a b b') : P.Good a x → Q.Good b x → Q.Good b' x →
    φ x a (b+b') = φ x a b + φ x a b'
  nul_left (x a b) : P.Null a x → Q.Good b x → φ x a b = 0
  nul_right (x a b) : P.Good a x → Q.Null b x → φ x a b = 0
  deg (x i j a b) : P.Good a x → Q.Good b x → P.Deg i a → Q.Deg j b →
    (F.stalk x).Deg (i+j) (φ x a b)
  d (x i a b) : P.Good a x → Q.Good b x → P.Deg i a →
    (F.stalk x).d (φ x a b) = φ x (P.d a) b + φ x (tw i a) (Q.d b)

variable {φ : ∀ x, A → B → F.stalk x}

namespace IsPairLift

variable (h : P.IsPairLift Q F φ)
include h

private def fn (_ : P.IsPairLift Q F φ) (x : X) (y : P.sheaf.stalk x) (z : Q.sheaf.stalk x) : F.stalk x :=
  φ x (P.representative y) (Q.representative z)

private lemma fn_germ {x a b} (ha : P.Good a x) (hb : Q.Good b x) :
    h.fn x (P.germ x a) (Q.germ x b) = φ x a b := by
  unfold fn
  have hk := Q.good_representative (Q.germ x b)
  trans φ x a (Q.representative (Q.germ x b))
  · exact agree_of_null (φ := (φ x · _))
      (fun _ _ hy hz => h.add_left x _ _ _ hy hz hk) (fun _ hy => h.nul_left _ _ _ hy hk)
      ha (P.representative_germ ha)
  · exact agree_of_null (fun _ _ => h.add_right _ _ _ _ ha)
      (fun _ => h.nul_right _ _ _ ha) hb (Q.representative_germ hb)

private lemma fn_add_left (x y y' z) :
    h.fn x (y+y') z = h.fn x y z + h.fn x y' z := by
  obtain ⟨a,ha,rfl⟩ := P.exists_germ y
  obtain ⟨a',ha',rfl⟩ := P.exists_germ y'
  obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
  rw [← P.germ_add ha ha', h.fn_germ (ha.add ha') hb, h.fn_germ ha hb, h.fn_germ ha' hb]
  exact h.add_left x a a' b ha ha' hb

/-- Pairing from values on germs. -/
def lift : P.sheaf.Pair Q.sheaf F where
  at_ x := DG.Pair.mk' (h.fn x) (h.fn_add_left x)
    (by
      intro y z z'
      obtain ⟨a,ha,rfl⟩ := P.exists_germ y
      obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
      obtain ⟨b',hb',rfl⟩ := Q.exists_germ z'
      rw [← Q.germ_add hb hb', h.fn_germ ha (hb.add hb'), h.fn_germ ha hb, h.fn_germ ha hb']
      exact h.add_right x a b b' ha hb hb')
    (by
      intro i j y z dy dz
      obtain ⟨a,ha,da,rfl⟩ := P.exists_germ_deg dy
      obtain ⟨b,hb,db,rfl⟩ := Q.exists_germ_deg dz
      rw [h.fn_germ ha hb]
      exact h.deg x i j a b ha hb da db)
    (by
      intro y z
      induction y using DG.induction with
      | add _ _ i j =>
        simp only [fn_add_left, map_add, i, j]
        exact add_add_add_comm ..
      | deg i y dy =>
        obtain ⟨a,ha,da,rfl⟩ := P.exists_germ_deg dy
        obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
        rw [h.fn_germ ha hb, P.d_germ ha, Q.d_germ hb, dy.odd, ← P.germ_tw,
          h.fn_germ ha.d hb, h.fn_germ (ha.tw i) hb.d]
        exact h.d x i a b ha hb da)
  good' {x s t} hs ht := by
    obtain ⟨a,ha,e⟩ := P.sheaf_good.mp hs
    obtain ⟨b,hb,f⟩ := Q.sheaf_good.mp ht
    apply (h.good x a b ha hb).congr
    filter_upwards [ha.eventually,hb.eventually,e,f] with y hy ky ey fy
    rw [← ey, ← fy]
    exact (h.fn_germ hy ky).symm

lemma lift_germ {x a b} (ha : P.Good a x) (hb : Q.Good b x) :
    h.lift x (P.germ x a) (Q.germ x b) = φ x a b :=
  h.fn_germ ha hb

end IsPairLift

variable {C : Type} [AddCommGroup C]

structure IsPair (P : Pre X A) (Q : Pre X B) (T : Pre X C) (g : A → B → C) : Prop where
  good (x a b) : P.Good a x → Q.Good b x → T.Good (g a b) x
  add_left (x a a' b) : P.Good a x → P.Good a' x → Q.Good b x →
    T.Rel x (g (a+a') b) (g a b + g a' b)
  add_right (x a b b') : P.Good a x → Q.Good b x → Q.Good b' x →
    T.Rel x (g a (b+b')) (g a b + g a b')
  nul_left (x a b) : P.Null a x → Q.Good b x → T.Null (g a b) x
  nul_right (x a b) : P.Good a x → Q.Null b x → T.Null (g a b) x
  deg (x i j a b) : P.Good a x → Q.Good b x → P.Deg i a → Q.Deg j b →
    T.Rel x (T.part (i+j) (g a b)) (g a b)
  d (x i a b) : P.Good a x → Q.Good b x → P.Deg i a →
    T.Rel x (T.d (g a b)) (g (P.d a) b + g (tw i a) (Q.d b))

variable {T : Pre X C} {g : A → B → C}

namespace IsPair

variable (h : P.IsPair Q T g)
include h

lemma isPairLift : P.IsPairLift Q T.sheaf (fun x a b => T.germ x (g a b)) where
  good x a b ha hb := (h.good x a b ha hb).germ
  nul_left x a b ha hb := (h.nul_left x a b ha hb).germ
  nul_right x a b ha hb := (h.nul_right x a b ha hb).germ
  add_left x a a' b ha ha' hb := by
    rw [← T.germ_add (h.good _ _ _ ha hb) (h.good _ _ _ ha' hb)]
    exact (h.add_left _ _ _ _ ha ha' hb).germ
  add_right x a b b' ha hb hb' := by
    rw [← T.germ_add (h.good _ _ _ ha hb) (h.good _ _ _ ha hb')]
    exact (h.add_right _ _ _ _ ha hb hb').germ
  deg x i j a b ha hb da db :=
    (T.deg_germ_iff (h.good _ _ _ ha hb)).mpr (h.deg x i j a b ha hb da db)
  d x i a b ha hb da := by
    rw [T.d_germ (h.good _ _ _ ha hb), ← T.germ_add
      (h.good _ _ _ ha.d hb) (h.good _ _ _ (ha.tw i) hb.d)]
    exact (h.d x i a b ha hb da).germ

/-- Pairing from compatible raw data. -/
def pair : P.sheaf.Pair Q.sheaf T.sheaf := h.isPairLift.lift

lemma pair_germ {x a b} (ha : P.Good a x) (hb : Q.Good b x) :
    h.pair x (P.germ x a) (Q.germ x b) = T.germ x (g a b) :=
  h.isPairLift.lift_germ ha hb

lemma rel {x a a' b b'} (ha : P.Good a x) (hb : Q.Good b x)
    (e : P.Rel x a a') (f : Q.Rel x b b') :
    T.Rel x (g a b) (g a' b') := by
  have ha' := ha.congr e
  have hb' := hb.congr f
  rw [← T.germ_eq (h.good _ _ _ ha hb) (h.good _ _ _ ha' hb'),
    ← h.pair_germ ha hb, ← h.pair_germ ha' hb', e.germ, f.germ]

end IsPair

variable {R : Type} [CommRing R] [Module R A] [Module R B] [P.Linear R] [Q.Linear R]

lemma bilinear [∀ x, Module R (F.stalk x)] {p : P.sheaf.Pair Q.sheaf F}
    (l : ∀ x (r : R) a b, P.Good a x → Q.Good b x →
      p x (P.germ x (r • a)) (Q.germ x b) = r • p x (P.germ x a) (Q.germ x b))
    (r : ∀ x (r : R) a b, P.Good a x → Q.Good b x →
      p x (P.germ x a) (Q.germ x (r • b)) = r • p x (P.germ x a) (Q.germ x b)) :
    p.Bilinear R := by
  intro x
  constructor <;> intro c y z <;>
    obtain ⟨a,ha,rfl⟩ := P.exists_germ y <;>
    obtain ⟨b,hb,rfl⟩ := Q.exists_germ z
  · rw [← P.germ_smul ha, l x c a b ha hb]
  · rw [← Q.germ_smul hb, r x c a b ha hb]

lemma IsPairLift.lift_bilinear [∀ x, Module R (F.stalk x)] (h : P.IsPairLift Q F φ)
    (l : ∀ x (r : R) a b, P.Good a x → Q.Good b x → φ x (r • a) b = r • φ x a b)
    (r : ∀ x (r : R) a b, P.Good a x → Q.Good b x → φ x a (r • b) = r • φ x a b) :
    h.lift.Bilinear R := by
  apply bilinear <;> intro x c a b ha hb <;> rw [h.lift_germ ha hb]
  · rw [h.lift_germ (ha.smul c) hb, l x c a b ha hb]
  · rw [h.lift_germ ha (hb.smul c), r x c a b ha hb]

lemma IsPair.pair_bilinear [Module R C] [T.Linear R] (h : P.IsPair Q T g)
    (l : ∀ x (r : R) a b, P.Good a x → Q.Good b x → T.Rel x (g (r • a) b) (r • g a b))
    (r : ∀ x (r : R) a b, P.Good a x → Q.Good b x → T.Rel x (g a (r • b)) (r • g a b)) :
    h.pair.Bilinear R := by
  apply bilinear <;> intro x c a b ha hb <;>
    rw [h.pair_germ ha hb, ← T.germ_smul (h.good _ _ _ ha hb)]
  · rw [h.pair_germ (ha.smul c) hb]
    exact (l x c a b ha hb).germ
  · rw [h.pair_germ ha (hb.smul c)]
    exact (r x c a b ha hb).germ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pre
