module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim.PuritySeed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.GermClosed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.PDComm

public noncomputable section

/-!
# Purity and Gysin maps

For a holomorphic closed embedding `i` of complex codimension `c`,
purity identifies cohomology of the source with supported
cohomology of the target (shift `2*c`). It is normalized using
the Thom class: image of 1, characterized by all transverse
probes. Here we give the construction, naturality and projection
formula. Any additive coefficients.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim

open Sing Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {C : Scene X} {E : Scene Y} {i : Y → X} {c : ℕ}

variable (h : E.ClosedCodim C i c)
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R : Type} [CommRing R]

/-- Integral normalized class. -/
def fundamental : BettiIn (range i) ℤ :=
  h.purity_support.choose

theorem fundamental_iff (z) :
    z = h.fundamental ↔
      (BettiIn (range i) ℤ).Deg (2*(c:ℤ)) z ∧
      ∀ {Z : Type} [TopologicalSpace Z] {D : Scene Z}
        {q : Z → X} {x : Z} {y : Y} (t : h.Probe D q x y),
        (kPullIn t.hol.continuous t.sub ℤ).H z = D.orientation.point x (1:ℤ) :=
  h.purity_support.choose_spec.1 z

theorem deg_fundamental :
    (BettiIn (range i) ℤ).Deg (2*(c:ℤ)) h.fundamental :=
  ((h.fundamental_iff _).mp rfl).1

abbrev onGerm (M : Type) [AddCommGroup M] :=
  (gRestr h.continuous Subset.rfl M).H

theorem onGerm_bijective (M : Type) [AddCommGroup M] :
    Bijective (h.onGerm M) := by
  have := C.metrizableSpace
  have := C.openLC
  have := E.openLC
  exact gRestr_qi_closed h.closed rfl M

abbrev zAct (s : Set X) (M : Type) [AddCommGroup M] :=
  (gActWith s (AddMonoidHom.smul.flip : M →+ ℤ →+ M)).H

private theorem exists_purity (M : Type) [AddCommGroup M] :
    ∃ f : (Betti Y M).Hom (BettiIn (range i) M) (2*(c:ℤ)),
      ∀ a, f (h.onGerm M a) = zAct _ M a h.fundamental := by
  have hb := h.onGerm_bijective M
  refine ⟨((zAct (range i) M).right h.fundamental h.deg_fundamental
    (by simp)).composeRight ((h.onGerm M).inverse₀ hb), fun a => ?_⟩
  rw [DG.Hom.composeRight_apply, DG.Hom.inverse₀_apply, DG.Pair.right_apply]
  simp [DG.par]

/-- Purity isomorphism. -/
def purity (M : Type) [AddCommGroup M] :
    (Betti Y M).Hom (BettiIn (range i) M) (2*(c:ℤ)) :=
  (exists_purity h M).choose

theorem purity_onGerm (a : (CoGerm (range i) M).H) :
    h.purity M (h.onGerm M a) = zAct _ M a h.fundamental :=
  (exists_purity h M).choose_spec a

theorem purity_bijective (M : Type) [AddCommGroup M] :
    Bijective (h.purity M) := by
  apply ((h.onGerm_bijective M).of_comp_iff _).mp
  have hz : Bijective (fun a => zAct (range i) M a h.fundamental) :=
    h.purity_support.choose_spec.2 M
  rwa [← funext h.purity_onGerm] at hz

@[expose] section

/-- Gysin map: purity followed by forgetting supports. -/
def gysin (M : Type) [AddCommGroup M] :
    (Betti Y M).Hom (Betti X M) (2*(c:ℤ)) :=
  (kι _ M).H.composeLeft (h.purity M)

theorem gysin_eq (a : Betti Y M) :
    h.gysin M a = (kι _ M).H (h.purity M a) := rfl

/-- Thom class: purity of unity. -/
def thom (R : Type) [CommRing R] : BettiIn (range i) R :=
  h.purity R (bOne Y R)

theorem deg_thom (R : Type) [CommRing R] :
    (BettiIn (range i) R).Deg (2*(c:ℤ)) (h.thom R) := by
  simpa only [zero_add, thom] using (h.purity R).deg (deg_bOne Y R)

theorem purity_coeff (u : M →+ N) (a : Betti Y M) :
    h.purity N (bCoeff Y u a) = (kCoeff _ u).H (h.purity M a) := by
  obtain ⟨a,rfl⟩ := (h.onGerm_bijective M).surjective a
  rw [← gRestr_gCoeff_H, h.purity_onGerm, h.purity_onGerm,
    kCoeff_gActWith_H _ (AddMonoidHom.smul.flip : N →+ ℤ →+ N) u (.id ℤ) u
      (fun _ _ => map_zsmul ..)]
  simp

theorem gysin_coeff (u : M →+ N) (a : Betti Y M) :
    h.gysin N (bCoeff Y u a) = bCoeff X u (h.gysin M a) := by
  rw [gysin_eq, purity_coeff, kι_kCoeff_H, gysin_eq]

theorem purity_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (h.purity M).Linear R := by
  intro r a
  rw [← bCoeff_scale, purity_coeff, kCoeff_scale_H]; rfl

theorem gysin_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (h.gysin M).Linear R := by
  intro r a
  rw [← bCoeff_scale, gysin_coeff, bCoeff_scale]; rfl

theorem purity_bCnst (m : M) :
    h.purity M (bCnst Y M m) = infuse h.fundamental M m := by
  rw [← bPull_bCnst h.continuous, ← gRestr_gMk_H h.continuous Subset.rfl, h.purity_onGerm,
    gActWith_gMk_H, kLeftWith_bCnst]
  rw [show AddMonoidHom.smul.flip m = zmultiplesHom M m from
    AddMonoidHom.ext_int (by simp)]
  rfl

theorem thom_eq (R : Type) [CommRing R] :
    h.thom R = infuse h.fundamental R 1 :=
  h.purity_bCnst 1

theorem thom_int :
    h.thom ℤ = h.fundamental := by rw [thom_eq, infuse_one]

theorem thom_coeff {S : Type} [CommRing S] (u : R →+* S) :
    (kCoeff _ u.toAddMonoidHom).H (h.thom R) = h.thom S := by
  rw [thom, ← purity_coeff, bCoeff_bOne, thom]

/-! ### Projection formula -/

/-- Purity intertwines the left germ action with that of ordinary
cohomology on the closed subspace. -/
theorem purity_gAct (u : M →+ N →+ L)
    (a : (CoGerm (range i) M).H) (b : Betti Y N) :
    h.purity L (bCupWith Y u (h.onGerm M a) b) =
      (gActWith _ u).H a (h.purity N b) := by
  obtain ⟨b,rfl⟩ := (h.onGerm_bijective N).surjective b
  rw [← gRestr_gCupWith_H, h.purity_onGerm, h.purity_onGerm]
  exact gActWith_assoc_H u (AddMonoidHom.smul.flip : L →+ ℤ →+ L)
    (AddMonoidHom.smul.flip : N →+ ℤ →+ N) u
    (fun x y z => (map_zsmul (u x) z y).symm) a b h.fundamental

theorem purity_cup_left (u : M →+ N →+ L)
    (a : Betti X M) (b : Betti Y N) :
    h.purity L (bCupWith Y u (bPull h.continuous M a) b) =
      (kLeftWith _ u).H a (h.purity N b) := by
  rw [← gRestr_gMk_H h.continuous Subset.rfl, h.purity_gAct, gActWith_gMk_H]

theorem purity_cup_right (u : M →+ N →+ L)
    (a : Betti Y M) (b : Betti X N) :
    h.purity L (bCupWith Y u a (bPull h.continuous N b)) =
      (kRightWith _ u).H (h.purity M a) b := by
  induction a using DG.induction with
  | add _ _ e e' => simp [e,e']
  | deg k a ha =>
    induction b using DG.induction with
    | add _ _ e e' => simp [e,e']
    | deg l b hb =>
      rw [kRightWith_comm u ((h.purity M).deg ha) hb,
        bCupWith_comm u ha ((bPull h.continuous N).deg₀ hb),
        map_tw, purity_cup_left, add_mul, tw_add_apply,
        tw_even _ (show Even (2*(c:ℤ)*l) by simp [mul_assoc])]

theorem gysin_cup_left (u : M →+ N →+ L)
    (a : Betti X M) (b : Betti Y N) :
    h.gysin L (bCupWith Y u (bPull h.continuous M a) b) =
      bCupWith X u a (h.gysin N b) := by
  rw [gysin_eq, purity_cup_left, kι_kLeftWith_H, gysin_eq]

theorem gysin_cup_right (u : M →+ N →+ L)
    (a : Betti Y M) (b : Betti X N) :
    h.gysin L (bCupWith Y u a (bPull h.continuous N b)) =
      bCupWith X u (h.gysin M a) b := by
  rw [gysin_eq, purity_cup_right, kι_kRightWith_H, gysin_eq]

theorem purity_germ (a : (CoGerm (range i) R).H) :
    h.purity R (h.onGerm R a) = (gAct _ R).H a (h.thom R) := by
  rw [← bCup_bOne (h.onGerm R a)]
  exact h.purity_gAct (.mul : R →+ R →+ R) a (bOne Y R)

theorem purity_mul_left (a : Betti X R) (b : Betti Y R) :
    h.purity R (bCup Y R (bPull h.continuous R a) b) =
      (kLeft _ R).H a (h.purity R b) :=
  h.purity_cup_left (.mul : R →+ R →+ R) a b

theorem purity_mul_right (a : Betti Y R) (b : Betti X R) :
    h.purity R (bCup Y R a (bPull h.continuous R b)) =
      (kRight _ R).H (h.purity R a) b :=
  h.purity_cup_right (.mul : R →+ R →+ R) a b

theorem gysin_mul_left (a : Betti X R) (b : Betti Y R) :
    h.gysin R (bCup Y R (bPull h.continuous R a) b) =
      bCup X R a (h.gysin R b) :=
  h.gysin_cup_left (.mul : R →+ R →+ R) a b

theorem gysin_mul_right (a : Betti Y R) (b : Betti X R) :
    h.gysin R (bCup Y R a (bPull h.continuous R b)) =
      bCup X R (h.gysin R a) b :=
  h.gysin_cup_right (.mul : R →+ R →+ R) a b

theorem purity_pull (a : Betti X R) :
    h.purity R (bPull h.continuous R a) = (kLeft _ R).H a (h.thom R) := by
  rw [thom, ← purity_mul_left, bCup_bOne]

/-! ### Probes -/

section

variable {h}
variable {Z : Type} [TopologicalSpace Z] {D : Scene Z}
  {q : Z → X} {z : Z} {y : Y}

theorem Probe.pull_fundamental (t : h.Probe D q z y) :
    (kPullIn t.hol.continuous t.sub ℤ).H h.fundamental =
      D.orientation.point z (1:ℤ) :=
  ((h.fundamental_iff _).mp rfl).2 t

theorem Probe.pull_const (t : h.Probe D q z y) (m : M) :
    (kPullIn t.hol.continuous t.sub M).H (h.purity M (bCnst Y M m)) =
      D.orientation.point z m := by
  rw [purity_bCnst, kPull_infuse, t.pull_fundamental, D.orientation.infuse_point]

theorem Probe.pull_thom (t : h.Probe D q z y) (R : Type) [CommRing R] :
    (kPullIn t.hol.continuous t.sub R).H (h.thom R) =
      D.orientation.point z (1:R) :=
  t.pull_const 1

end

section

variable [Subsingleton Y]

theorem purity_point (y : Y) (m : M) :
    h.purity M (bCnst Y M m) =
      (kSubset (singleton_subset_iff.mpr (mem_range_self y)) M).H
        (C.orientation.point (i y) m) := by
  rw [← (h.probe_point y).pull_const, kIncl_kPull_H]
  erw [kPull_id (outside (range i)) M]
  simp

theorem gysin_point (y : Y) (m : M) :
    h.gysin M (bCnst Y M m) =
      (kι _ M).H (C.orientation.point (i y) m) := by
  rw [gysin_eq, h.purity_point y, kι_kIncl_H]

theorem thom_point (y : Y) (R : Type) [CommRing R] :
    h.thom R =
      (kSubset (singleton_subset_iff.mpr (mem_range_self y)) R).H
        (C.orientation.point (i y) (1:R)) :=
  h.purity_point y (1:R)

theorem classic_gysin_point [CompactSpace X] {n : ℕ} (hd : ∀ x, C.dim x = n)
    (y : Y) (m : M) :
    C.orientation.classic M (h.gysin M (bCnst Y M m)) = m := by
  rw [h.gysin_point y, C.orientation.classic_point hd]

end

/-! ### Transverse naturality -/

namespace Square

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
  {C' : Scene X'} {E' : Scene Y'} {i' : Y' → X'}
  {h} {h' : E'.ClosedCodim C' i' c}
  {f : X' → X} {g : Y' → Y}

variable (s : h'.Square h f g)

include s

theorem mapsTo : MapsTo f (range i') (range i) := by
  rintro _ ⟨y,rfl⟩
  exact ⟨_,(s.comm y).symm⟩

theorem pull_fundamental :
    (kPullIn s.hol.continuous s.sub ℤ).H h.fundamental = h'.fundamental := by
  apply (h'.fundamental_iff _).mpr
  refine ⟨(kPullIn s.hol.continuous s.sub ℤ).H.deg₀ h.deg_fundamental, ?_⟩
  intro Z _ D q x y t
  rw [kPull_kPull_H]
  exact (s.probe t).pull_fundamental

theorem onGerm_gPull (a : (CoGerm (range i) M).H) :
    h'.onGerm M ((gPull s.hol.continuous s.mapsTo M).H a) =
      bPull s.hol'.continuous M (h.onGerm M a) := by
  rw [gRestr_gPull_H, bPull_gRestr]
  congr 2
  exact gRestr_congr _ _ _ _ M s.comm

theorem pull_purity (a : Betti Y M) :
    (kPullIn s.hol.continuous s.sub M).H (h.purity M a) =
      h'.purity M (bPull s.hol'.continuous M a) := by
  obtain ⟨a,rfl⟩ := (h.onGerm_bijective M).surjective a
  rw [← s.onGerm_gPull, purity_onGerm, purity_onGerm,
    kPull_gActWith_H s.hol.continuous s.mapsTo, s.pull_fundamental]

theorem pull_gysin (a : Betti Y M) :
    bPull s.hol.continuous M (h.gysin M a) =
      h'.gysin M (bPull s.hol'.continuous M a) := by
  rw [gysin_eq, gysin_eq, ← s.pull_purity, kι_kPull_H]

theorem pull_thom (R : Type) [CommRing R] :
    (kPullIn s.hol.continuous s.sub R).H (h.thom R) = h'.thom R := by
  rw [thom, s.pull_purity, bPull_bOne, thom]

end Square
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.ClosedCodim
