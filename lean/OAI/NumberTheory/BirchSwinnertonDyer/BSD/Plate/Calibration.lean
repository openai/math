module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Orientation

@[expose] public noncomputable section

/-!
# Calibration for orientations

A calibration is a type of trace map on compactly supported cohomology
of oriented manifolds. It must satisfy simple compatibilities (external
product, orientation-signed open embeddings), plus two special values
(point, positive real line).

We will construct a calibration via smooth integration. Meanwhile, we
can construct positive point classes locally from first principles, with the
property that *any* calibration would give 1 on these. Thus the existence
of even *one* calibration then suffices to show our data are well-defined
independently of choices, ruling out e.g. a sign ambiguity between charts.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Function Set Topology TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Stage X} {B : Stage Y}
  {M N : Type} [AddCommGroup M] [AddCommGroup N] {R : Type} [CommRing R]

namespace Sing

/-! ### Support helpers -/

/-- From support at x to compact supports. -/
abbrev pack (x : X) (M : Type) [AddCommGroup M] :
    (BettiIn {x} M).Hom (CompactBetti X M) :=
  (kCompact isCompact_singleton M).H

theorem pack_kCoeff (x : X) (u : M →+ N) (a : BettiIn {x} M) :
    pack x N ((kCoeff _ u).H a) = (kCoeff _ u).H (pack x M a) :=
  kIncl_kCoeff_H ..

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem outside_pair (x : X) (y : Y) :
    outside {(x,y)} ≤ (outside {x}).coprod (outside {y}) := by
  rw [← singleton_prod_singleton, outside_prod]

theorem pack_outerWith {L : Type} [AddCommGroup L] (p : M →+ N →+ L)
    (x : X) (y : Y) (a : BettiIn {x} M) (b : BettiIn {y} N) :
    pack (x,y) L ((kOuterWith (outside_pair x y) p).H a b) =
      (compactOuterWith X Y p).H (pack x M a) (pack y N b) :=
  kIncl_kOuterWith_H ..

open Filter

variable {F : Filter X}

/-- Change coefficients from integral supported class. -/
def infuse (p : (KCo F ℤ).H) (M : Type) [AddCommGroup M] :
    M →+ (KCo F M).H :=
  AddMonoidHom.mk' (fun m => (kCoeff F (zmultiplesHom M m)).H p) (by
    intro a b
    rw [show zmultiplesHom M (a+b) = zmultiplesHom M a + zmultiplesHom M b from
      AddMonoidHom.ext_int (by simp), kCoeff_add, DG.Hom.H_add]
    rfl)

@[simp] theorem infuse_one (p : (KCo F ℤ).H) : infuse p ℤ 1 = p := by
  change (kCoeff F (zmultiplesHom ℤ 1)).H p = p
  rw [show zmultiplesHom ℤ 1 = AddMonoidHom.id ℤ from AddMonoidHom.ext_int (by simp)]
  simp

theorem deg_infuse {p : (KCo F ℤ).H} {i : ℤ} (hp : (KCo F ℤ).H.Deg i p) (m : M) :
    (KCo F M).H.Deg i (infuse p M m) :=
  (kCoeff F (zmultiplesHom M m)).H.deg₀ hp

theorem kCoeff_infuse (u : M →+ N) (p : (KCo F ℤ).H) (m : M) :
    (kCoeff F u).H (infuse p M m) = infuse p N (u m) := by
  rw [show infuse p M m = (kCoeff F (zmultiplesHom M m)).H p from rfl, kCoeff_kCoeff_H,
    show u.comp (zmultiplesHom M m) = zmultiplesHom N (u m) from
      AddMonoidHom.ext_int (by simp)]
  rfl

theorem kPull_infuse {f : X → Y} {G : Filter Y}
    (hf : Continuous f) (ht : Tendsto f F G) (p : (KCo G ℤ).H) (m : M) :
    (kPull hf ht M).H (infuse p M m) = infuse ((kPull hf ht ℤ).H p) M m :=
  kPull_kCoeff_H ..

theorem kIncl_infuse {F' : Filter X} (h : F' ≤ F) (p : (KCo F ℤ).H) (m : M) :
    (kIncl h M).H (infuse p M m) = infuse ((kIncl h ℤ).H p) M m :=
  kIncl_kCoeff_H ..

theorem infuse_int (p : (KCo F ℤ).H) (n : ℤ) :
    infuse p ℤ n = n • p := by
  rw [show n = n • (1:ℤ) by simp, map_zsmul, infuse_one]; simp

theorem infuse_zsmul (n : ℤ) (p : (KCo F ℤ).H) (m : M) :
    infuse (n • p) M m = n • infuse p M m :=
  map_zsmul (kCoeff F (zmultiplesHom M m)).H n p

theorem kOuter_infuse {G : Filter Y} {U : Filter (X × Y)}
    {L : Type} [AddCommGroup L]
    (h : U ≤ F.coprod G) (p : M →+ N →+ L)
    (a : (KCo F ℤ).H) (b : (KCo G ℤ).H) (m : M) (n : N) :
    (kOuterWith h p).H (infuse a M m) (infuse b N n) =
      infuse ((kOuter h ℤ).H a b) L (p m n) := by
  refine (kCoeff_kOuterWith_H h .mul p (zmultiplesHom M m) (zmultiplesHom N n)
    (zmultiplesHom L (p m n)) ?_ a b).symm
  intro i j
  simp [mul_smul]

theorem supp_d_selector (s : Set X) :
    supp ((Co X ℤ).d (selector s)) ⊆ frontier s := by
  rw [frontier_eq_closure_inter_closure]
  refine subset_inter ((supp_d _).trans (supp_selector _)) ?_
  have : (Co X ℤ).d (selector s) = -(Co X ℤ).d (selector sᶜ) := by
    rw [eq_neg_iff_add_eq_zero, ← map_add, selector_add_compl, d_one]
  rw [this, supp_neg]
  exact (supp_d _).trans (supp_selector _)


section

variable [Subsingleton X]

omit [TopologicalSpace X] in
theorem outside_singleton (x : X) : outside {x} = ⊥ := by
  simp [outside, show ({x} : Set X) = univ from eq_univ_of_forall fun _ => Subsingleton.elim _ _]

theorem infuse_seed (x : X) (m : M) :
    infuse ((kFull (outside_singleton x) ℤ).H (bOne X ℤ)) M m =
      (kFull (outside_singleton x) M).H (bCnst X M m) := by
  change (kCoeff _ (zmultiplesHom M m)).H _ = _
  rw [← kFull_bCoeff_H, bOne, bCoeff_bCnst, zmultiplesHom_apply, one_smul]

theorem pack_seed (x : X) (a : Betti X M) :
    pack x M ((kFull (outside_singleton x) M).H a) =
      (compactFull X M).H a := by
  induction a using DG.H_induction
  simp [pack]; rfl

end

namespace Ray

def step := selector (Ici (0 : ℝ))

def dStep : CoIn {(0 : ℝ)} ℤ :=
  ⟨(Co ℝ ℤ).d step, mem_KSub_in.mpr (by
    simpa [step] using supp_d_selector (Ici (0 : ℝ)))⟩

theorem cycle_dStep : (CoIn {(0 : ℝ)} ℤ).Cycle dStep :=
  Subtype.ext ((Co ℝ ℤ).d_d _)

def spark : BettiIn {(0 : ℝ)} ℤ := (CoIn _ ℤ).cl dStep cycle_dStep

theorem deg_spark : (BettiIn {(0 : ℝ)} ℤ).Deg 1 spark := by
  apply DG.Deg.cl
  exact Subtype.ext (deg_selector (Ici (0:ℝ))).d.eq

end Ray
end Sing

namespace Stage.Orientation

open Sing

/-- Calibration: just enough integration theory to unambiguously pin
orientation classes on the singular side. -/
structure Calibration where
  J {X : Type} [TopologicalSpace X] {A : Stage X} (o : A.Orientation) :
    CompactBetti X ℤ →+ ℂ
  push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Stage X} {B : Stage Y}
    (o : A.Orientation) (p : B.Orientation)
    {f : X → Y} (w : A.Window B f) (s : ℤ)
    (h : ∀ x, o.SignedAt p f x s) (a : CompactBetti X ℤ) :
    J p (bCompactPush w.openEmbedding ℤ a) = s • J o a
  seed {X : Type} [TopologicalSpace X] [Subsingleton X]
    {A : Stage X} (o : A.Orientation) (x : X) :
    J o ((compactFull X ℤ).H (bOne X ℤ)) = 1
  line : J Axis.line.room (pack (0:ℝ) ℤ Ray.spark) = 1
  outer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Stage X} {B : Stage Y}
    (o : A.Orientation) (p : B.Orientation)
    (a : CompactBetti X ℤ) (b : CompactBetti Y ℤ) :
    J (o.prod p) ((compactOuter X Y ℤ).H a b) = J o a * J p b

/-- A calibration-tested positive local generator. -/
structure Plumb (o : A.Orientation) (x : X) (z : BettiIn {x} ℤ) : Prop where
  deg : (BettiIn {x} ℤ).Deg (A.dim x) z
  bijective (M : Type) [AddCommGroup M] : Bijective (infuse z M)
  norm (C : Calibration) : C.J o (pack x ℤ z) = 1

theorem Plumb.J_injective {o : A.Orientation} {x : X} {z : BettiIn {x} ℤ}
    (h : Plumb o x z) (C : Calibration) :
    Injective (fun a => C.J o (pack x ℤ a)) := by
  intro a b he
  obtain ⟨i,rfl⟩ := (h.bijective ℤ).surjective a
  obtain ⟨j,rfl⟩ := (h.bijective ℤ).surjective b
  simp only [infuse_int, map_zsmul, h.norm, zsmul_eq_mul, mul_one] at he
  rw [Int.cast_injective he]

/-- Existence of one Euclidean template in dimension n. -/
def Template (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (a : Axis E) (z : BettiIn {(0:E)} ℤ),
    Module.finrank ℝ E = n ∧ Plumb a.room 0 z ∧
    ∀ M : Type, [AddCommGroup M] → Bijective (pack (0:E) M)

end Stage.Orientation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
