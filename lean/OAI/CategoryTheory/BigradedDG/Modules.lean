import OAI.CategoryTheory.BigradedDG.Cochain

/-!
Bigraded complexes form the morphism spaces of a DG semicategory. A left and a right module over it
supply the coefficients of a two-sided bar construction.
-/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

/-- Dg category shape needed for sewing, not requiring units. -/
structure Semicategory where
  Obj : Type
  homComplex : Obj → Obj → Cochain
  comp : ∀ a b c, Pairing (homComplex b c) (homComplex a b) (homComplex a c)
  assoc' : ∀ {a b c d} z y x, (comp a c d).e z ((comp a b c).e y x) =
                                (comp a b d).e ((comp b c d).e z y) x

structure RightModule (D : Semicategory) where
  C : D.Obj → Cochain
  act : ∀ a b, Pairing (C b) (D.homComplex a b) (C a)
  assoc' : ∀ {a b c} z y x, (act a c).e z ((D.comp a b c).e y x) =
                              (act a b).e ((act b c).e z y) x

structure LeftModule (D : Semicategory) where
  C : D.Obj → Cochain
  act : ∀ a b, Pairing (D.homComplex a b) (C a) (C b)
  assoc' : ∀ {a b c} y x k, (act b c).e y ((act a b).e x k) =
                              (act a c).e ((D.comp a b c).e y x) k

structure BarData where
  D : Semicategory
  R : RightModule D
  L : LeftModule D

namespace BarData
variable (M : BarData)

abbrev Obj := M.D.Obj

abbrev HomComplex := M.D.homComplex

abbrev RightComplex := M.R.C

abbrev LeftComplex := M.L.C

end BarData

end

end OAI.CategoryTheory.BigradedDG

/-! ## Associativity on cohomology -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

variable (D : Semicategory)

lemma Semicategory.H_assoc {a b c d} (z y x) :
    (D.comp a c d).H.e z ((D.comp a b c).H.e y x) =
      (D.comp a b d).H.e ((D.comp b c d).H.e z y) x := by
  obtain ⟨_, _, rfl⟩ := (D.homComplex c d).surj z
  obtain ⟨_, _, rfl⟩ := (D.homComplex b c).surj y
  obtain ⟨_, _, rfl⟩ := (D.homComplex a b).surj x
  exact (D.homComplex _ _).cl_congr (D.assoc' ..)

variable {D}

lemma RightModule.H_assoc (R : RightModule D) {a b c} (z y x) :
    (R.act a c).H.e z ((D.comp a b c).H.e y x) =
      (R.act a b).H.e ((R.act b c).H.e z y) x := by
  obtain ⟨_, _, rfl⟩ := (R.C c).surj z
  obtain ⟨_, _, rfl⟩ := (D.homComplex b c).surj y
  obtain ⟨_, _, rfl⟩ := (D.homComplex a b).surj x
  exact (R.C _).cl_congr (R.assoc' ..)

lemma LeftModule.H_assoc (L : LeftModule D) {a b c} (y x k) :
    (L.act b c).H.e y ((L.act a b).H.e x k) =
      (L.act a c).H.e ((D.comp a b c).H.e y x) k := by
  obtain ⟨_, _, rfl⟩ := (D.homComplex b c).surj y
  obtain ⟨_, _, rfl⟩ := (D.homComplex a b).surj x
  obtain ⟨_, _, rfl⟩ := (L.C a).surj k
  exact (L.C _).cl_congr (L.assoc' ..)

end

end OAI.CategoryTheory.BigradedDG

/-! ## Koszul interchanges -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

def koszulSign (i j : Degree) := (-1 : ℂ)^(i.1*j.1)

lemma koszulSign_comm (i j) : koszulSign i j = koszulSign j i := by simp [koszulSign, mul_comm]

lemma koszulSign_add (i j k) : koszulSign i (j+k) = koszulSign i j * koszulSign i k := by
  simp [koszulSign, mul_add, zpow_add₀]

lemma add_koszulSign (i j k) : koszulSign (i+j) k = koszulSign i k * koszulSign j k := by
  rw [koszulSign_comm, koszulSign_add, koszulSign_comm k i, koszulSign_comm k j]

@[simp] lemma koszulSign_step (i) : koszulSign i step = sign ℂ i := by simp [koszulSign, sign]

@[simp] lemma step_koszulSign (i) : koszulSign step i = sign ℂ i := by
  rw [koszulSign_comm, koszulSign_step]

lemma koszulSign_sq (i j) : koszulSign i j * koszulSign i j = 1 := sign_sq (i.1*j.1, 0)

variable {A B C D : Cochain}

namespace Pairing

private def braidedMap (p : Pairing A B C) : B →ₗ[ℂ] A →ₗ[ℂ] C :=
  B.cx.sumBilinearMaps A.cx.toGrading (fun j i => koszulSign i j • p.e.flip)

variable (p : Pairing A B C)

private lemma braidedMap_apply {x y i j} (hx : x ∈ A.G i) (hy : y ∈ B.G j) :
    p.braidedMap y x = koszulSign i j • p.e x y := by rw [braidedMap,B.cx.sumBilinearMaps_apply _ hy hx]; rfl

/-- Exchange arguments, with Koszul sign in h. -/
def braided : Pairing B A C where
  e := p.braidedMap
  deg j i y x hy hx := by rw [p.braidedMap_apply hx hy,add_comm]; exact (C.G _).smul_mem _ (p.deg hx hy)
  diff j y hy x := by
    induction x using A.cx.toGrading.induction with
    | A => simp only [map_add,smul_add, *]; abel
    | H i x hx =>
      rw [p.braidedMap_apply hx hy, map_smul, p.diff hx y, p.braidedMap_apply hx (B.cx.d_mem hy),
        p.braidedMap_apply (A.cx.d_mem hx) hy, smul_add, koszulSign_add, add_koszulSign, koszulSign_step, step_koszulSign,
        smul_smul, smul_smul, mul_left_comm (sign ℂ j), sign_sq, mul_one, add_comm]

lemma braided_apply {x y i j} (hx : x ∈ A.G i) (hy : y ∈ B.G j) :
    p.braided.e y x = koszulSign i j • p.e x y := p.braidedMap_apply hx hy

@[simp] lemma braided_braided : p.braided.braided = p := by
  have h : p.braided.braided.e = p.e := by
    refine A.cx.hom_ext (fun i x hx => B.cx.hom_ext (fun j y hy => ?_))
    rw [p.braided.braided_apply hy hx, p.braided_apply hx hy, smul_smul, koszulSign_comm j i,
        koszulSign_sq, one_smul]
  exact (by intro u v e; cases u; cases v; congr :
    ∀ {u v : Pairing A B C}, u.e = v.e → u = v) h

lemma braided_H {x : A.coh} {y : B.coh} {i j} (hx : x ∈ A.coh.G i) (hy : y ∈ B.coh.G j) :
    p.braided.H.e y x = koszulSign i j • p.H.e x y := by
  obtain ⟨a, ha, wa, rfl⟩ := A.surj_G hx
  obtain ⟨b, hb, wb, rfl⟩ := B.surj_G hy
  rw [H_cl, H_cl, ← C.cl_smul]
  exact C.cl_congr (p.braided_apply ha hb)

variable {U V W P Q R : Cochain}

lemma braided_assoc (p : Pairing U V P) (q : Pairing V W Q) (r : Pairing P W R) (s : Pairing U Q R)
    (h : ∀ z y x, r.e (p.e z y) x = s.e z (q.e y x)) (z y x) :
    r.braided.e x (p.braided.e y z) = s.braided.e (q.braided.e x y) z := by
  induction z using U.cx.toGrading.induction with
  | A => simp [*]
  | H i z hz =>
    induction y using V.cx.toGrading.induction with
    | A => simp [*]
    | H j y hy =>
      induction x using W.cx.toGrading.induction with
      | A => simp [*]
      | H k x hx =>
        rw [p.braided_apply hz hy, q.braided_apply hy hx, map_smul, map_smul s.braided.e,
          LinearMap.smul_apply, r.braided_apply (p.deg hz hy) hx, s.braided_apply hz (q.deg hy hx),
          h, smul_smul, smul_smul, koszulSign_add, add_koszulSign]
        congr 1
        rw [mul_comm (koszulSign j k), mul_assoc]

end Pairing

/-- DG opposite, with Koszul exchange. -/
def Semicategory.op (I : Semicategory) : Semicategory where
  Obj := I.Obj
  homComplex a b := I.homComplex b a
  comp a b c := (I.comp c b a).braided
  assoc' := @fun a b c d z y x =>
    Pairing.braided_assoc (I.comp c b a) (I.comp d c b) (I.comp d c a) (I.comp d b a) (fun _ _ _ => (I.assoc' ..).symm) x y z

/-- Convert an actual dg *left* action of the opposite into the right-action convention for
sewing. The factor from this exchange is the Koszul sign on the Z-side. -/
def LeftModule.asRight {I : Semicategory} (L : LeftModule I.op) : RightModule I where
  C := L.C
  act a b := (L.act b a).braided
  assoc' := @fun a b c z y x => by
    -- Use reflected associativity over op.
    have h := Pairing.braided_assoc (I.op.comp c b a) (L.act c b) (L.act c a) (L.act b a)
      (fun _ _ _ => (L.assoc' ..).symm) x y z

    change (L.act c a).braided.e z ((I.comp a b c).braided.braided.e y x) = _ at h
    rw [Pairing.braided_braided] at h
    exact h

end

end OAI.CategoryTheory.BigradedDG
