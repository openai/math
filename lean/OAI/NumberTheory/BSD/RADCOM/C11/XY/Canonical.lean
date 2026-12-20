module

public import OAI.NumberTheory.BSD.RADCOM.C11.XY.Scalars
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare

/-!
Canonical family of lines with moving point parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY

open CategoryTheory AG AG.Space C11EC

variable {A : Type} [CommRing A] [Algebra KB A]
variable {z : Spec KB A ⟶ M}

local notation "Y" => Spec KB A
local notation "X" => M.prod (Spec KB A)
local notation "c" => Spec.coord KB A

/-- Pull an actor scalar. -/
def scalar : A →ₐ[KB] (X).Fn := (snd M Y).comap.comp c

lemma scalar_mem (a : A) : scalar a ∈ (0 : Line X).sects := by
  have h : c a ∈ (0 : Line Y).sects := by rw [Line.mem_zero]; exact Spec.coord_mem KB a
  exact Line.comap_mem _ _ h

lemma mul_scalar_mem {L : Line X} {f} (hf : f ∈ L.sects) (a) :
    f * scalar a ∈ L.sects := by
  simpa using Line.mul_mem hf (scalar_mem a)

def atPoint (x : Y ⟶ M) : Y ⟶ X := x.pair (𝟙 _)

@[simp] lemma atPoint_fst (x : Y ⟶ M) :
    atPoint x ≫ fst _ _ = x := rfl

@[simp] lemma atPoint_snd (x : Y ⟶ M) :
    atPoint x ≫ snd _ _ = 𝟙 _ := rfl

@[simp] lemma atPoint_snd_assoc {Z} (x : Y ⟶ M) (f : Y ⟶ Z) :
    atPoint x ≫ snd _ _ ≫ f = f := rfl

@[simp] lemma scalar_at (a : A) (x : Y ⟶ M) :
    (atPoint x).comap (scalar a) = c a := rfl

def shifted (z : Y ⟶ M) : X ⟶ M :=
  fst _ _ + (snd _ _ ≫ z)

lemma at_shifted (x : Y ⟶ M) :
    atPoint x ≫ shifted z = x + z := by simp [shifted]

def canon (z : Y ⟶ M) (d : ℕ) : Line X :=
  (d • theta).pull (fst _ _) + theta.pull (shifted z) - theta.pull (fst _ _)

lemma canon_one : canon z 1 = theta.pull (shifted z) := by
  simp [canon]

lemma canon_add (d n : ℕ) :
    canon z (d+n) = (n • theta).pull (fst _ _) + canon z d := by
  rw [canon, canon, add_smul, Line.pull_add]
  abel

lemma canon_mul {d n : ℕ} {f : M.Fn} {g} (hf : f ∈ (n • theta).sects)
    (hg : g ∈ (canon z d).sects) :
    (fst _ _).comap f * g ∈ (canon z (d+n)).sects := by
  rw [canon_add]; exact Line.mul_mem (Line.comap_mem _ _ hf) hg

lemma canon_pull (hz : Avoids z) (r : Γ) (d) :
    (canon z d).pull (atPoint (tor r)) = 0 := by
  simp [canon, ← Line.pull_comp, at_shifted, (hz r).pull_theta]

lemma canon_pull_neg (hz : Avoids z) (d) :
    (canon z d).pull (atPoint (-z)) = 0 := by
  simp [canon, ← Line.pull_comp, at_shifted, (finite_neg hz.finite).pull_theta]

def sectionOne (z : Y ⟶ M) : (X).Fn := (shifted z).comap sz

lemma sectionOne_mem : sectionOne z ∈ (canon z 1).sects := by
  rw [canon_one]; exact Line.comap_mem _ _ sz_mem

lemma comap_chain {B C D : Space KB} (f : B ⟶ C) (g : C ⟶ D) (b) :
    f.comap (g.comap b) = (f ≫ g).comap b := rfl

lemma sectionOne_tor (hz : Avoids z) (r : Γ) :
    (atPoint (tor r)).comap (sectionOne z) = 1 := by
  rw [sectionOne, comap_chain, at_shifted]
  exact (hz r).comap_sz

lemma sectionOne_neg :
    (atPoint (-z)).comap (sectionOne z) = 0 := by
  rw [sectionOne, comap_chain, at_shifted, neg_add_cancel]
  exact Fn.ext _ _ fun _ => rfl

lemma canon_formula (hz : FiniteXY z) (d) :
    canon z d = (d • theta).pull (fst _ _) +
      Curve.aux.poincare (fst _ _) (snd _ _ ≫ z) := by
  rw [canon, shifted, Curve.aux.pull_theta_add, Line.pull_comp, hz.pull_theta, Line.pull_zero]
  abel

variable [CubeLaw]

lemma canon_step (hz : Avoids z) (d) (t : Γ) :
    ((pointL t).pull (fst _ _) + canon (tor t + z) d).pic =
      (canon z (d+1)).pic := by
  have h : (pointL t).pull (fst M Y) =
      theta.pull (fst _ _) + Curve.aux.poincare (fst _ _) (tor (-t)) := by
    unfold pointL stepM
    rw [← Line.pull_comp]
    simp
    rw [add_comm, Curve.aux.pull_theta_add]; simp
  rw [h, canon_formula (hz t), canon_formula hz.finite, Hom.comp_add, comp_tor,
    add_smul, one_smul, Line.pull_add, tor_neg]
  simp only [map_add, Curve.pic_poincare_add_right, Curve.pic_poincare_neg_right]
  abel

lemma step_section (hz : Avoids z) (d) (t : Γ) {g}
    (hg : g ∈ (canon (tor t + z) d).sects) :
    ∃ u : (X).Fn, IsUnit u ∧
      u * ((fst _ _).comap (pointS t) * g) ∈ (canon z (d+1)).sects := by
  obtain ⟨u, hm, hu⟩ := Line.pic_eq.mp (canon_step hz d t)
  have h := Line.mul_mem hm
    (Line.mul_mem (Line.comap_mem _ (fst M Y) (pointS_mem t)) hg)
  rw [sub_add_cancel] at h
  exact ⟨u,hu,h⟩

/-- Vanish at d sites and take unit values at the others. -/
lemma separate (hz : Avoids z) (D : Finset Γ) :
    ∃ f ∈ (canon z (D.card+1)).sects,
      (∀ r ∈ D, (atPoint (tor r)).comap f = 0) ∧
      ∀ r ∉ D, IsUnit ((atPoint (tor r)).comap f) := by
  classical
  induction D using Finset.induction_on generalizing z with
  | empty =>
    exact ⟨sectionOne z,sectionOne_mem,by simp,
      fun r _ => by rw [sectionOne_tor hz]; exact isUnit_one⟩
  | @insert t D ht ih =>
    obtain ⟨g,hg,gv,gu⟩ := ih (hz.step t)
    obtain ⟨u,hu,h⟩ := step_section hz _ t hg
    rw [Finset.card_insert_of_notMem ht]
    refine ⟨_,h,?_,?_⟩
    · intro r hr
      rw [map_mul,map_mul,comap_chain,atPoint_fst,
        (isTwist_pointL t).comap_tor (pointS_mem t)]
      rcases Finset.mem_insert.mp hr with hr | hr
      · rw [(evalT_pointS_zero ..).mpr hr, map_zero, zero_mul, mul_zero]
      · rw [gv r hr, mul_zero, mul_zero]
    · intro r hr
      rw [Finset.mem_insert,not_or] at hr
      rw [map_mul,map_mul,comap_chain,atPoint_fst,
        (isTwist_pointL t).comap_tor (pointS_mem t),
        evalT_pointS_one hr.1,map_one,one_mul]
      exact (hu.map _).mul (gu r hr.2)

lemma separate_neg (hz : Avoids z) :
    ∃ f ∈ (canon z 2).sects, IsUnit ((atPoint (-z)).comap f) := by
  obtain ⟨t,ht⟩ := exists_ne (0 : Γ)
  obtain ⟨u,hu,h⟩ := step_section hz 1 t sectionOne_mem
  have he : -z + (tor t + z) = tor t := by abel
  have hp : (-z).comap (pointS t) = 1 := by
    have ha : (-z) ≫ stepM (-t) 1 = -(tor t + z) := by
      simp [stepM, tor_neg]; abel
    rw [pointS, comap_chain, ha]
    exact (finite_neg (hz t)).comap_sz
  refine ⟨_,h,?_⟩
  rw [map_mul,map_mul,comap_chain,atPoint_fst,hp,one_mul,
    sectionOne,comap_chain,at_shifted,he,isTwist_theta.comap_tor sz_mem,
    show evalT sz t = 1 from tz_one ht,map_one,mul_one]
  exact hu.map _

end OAI.NumberTheory.BSD.RADCOM.C11.XY
