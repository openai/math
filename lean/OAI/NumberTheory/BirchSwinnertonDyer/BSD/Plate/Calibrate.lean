module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Seat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.HodgeZip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.AlgForm

/-!
# Calibration of realization tests

A formalism to combine the several fields of the “morphism of realizations”
predicate. A tester acts after scalar extension; a calibration explains
the action on diagrams via a Zip. Assuming enough calibrated testers
(`Calibrated`), we can verify that e.g. a map between diagrams on
rational Betti cohomology is a morphism of realizations with a given twist
by **scaling at every good Zip**.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Rzn

open TensorProduct ExtQ Filter

variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- A test on realizations, acting on scalar-extension of the underlying space.
Here we record only: coefficient field automorphism, scaling on Tate,
behavior on Tate twists and unit object. -/
structure Tester (A : Type) [Field A] [CharZero A] where
  op {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V) :
    (A ⊗[ℚ] V) → (A ⊗[ℚ] V)
  auto : A ≃+* A
  m : A
  twisted {V : Type} [AddCommGroup V] [Module ℚ V] (X : Rzn V) (n : ℕ) (x) :
    op (X.twist (-n)) x = m ^ n • op X x
  base (x) : aug A (op unit x) = auto (aug A x)

namespace Tester

theorem tate_op {A : Type} [Field A] [CharZero A] (t : Tester A) (n : ℕ) (x) :
    aug A (t.op (tate (-n)) x) = t.m ^ n * t.auto (aug A x) := by
  rw [tate, t.twisted, map_smul, t.base, smul_eq_mul]

def gal (g : GalAbs ℚ) : Tester ℚ_[2] where
  op X := X.ρ g
  auto := .refl _
  m := (cycl₂ g)⁻¹
  twisted X n x := by rw [twist_ρ, zpow_neg, zpow_natCast, inv_pow]; rfl
  base _ := rfl

def hodge (c : Bool) : Tester ℂ where
  op X := X.H.dial c
  auto := .refl _
  m := 6
  twisted X n x := X.good.dial_twist n c x
  base x := by simpa [unit_H] using congrArg (aug ℂ) (Hodge.dial_tate 0 c x)

variable (σ : AlgAut)

theorem twist_act (X : Rzn V) (n : ℕ) (x) :
    (X.twist (-n)).form.act σ x = (tpi / σ tpi)^n • X.form.act σ x := by
  induction x using (X.twist (-n)).form.induction with
  | d x hx =>
    rw [(X.twist _).form.act_of_mem σ hx, div_eq_mul_inv, mul_pow, inv_pow,
      ← map_pow, ← map_inv₀]
    rw [twist_D, zpow_neg, zpow_natCast] at hx
    have e := X.form.act_of_mem σ hx
    rw [map_smulₛₗ, AlgAut.ring_apply] at e
    rw [mul_smul, e, smul_inv_smul₀ (pow_ne_zero _ tpi_ne_zero)]
  | add => simp_all [smul_add]
  | smul a x ih => rw [map_smulₛₗ, map_smulₛₗ, ih, smul_comm]

theorem aug_unit_act (x) : aug ℂ (unit.form.act σ x) = σ (aug ℂ x) := by
  induction x using unit.form.induction with
  | d x hx =>
    rw [unit.form.act_of_mem σ hx]
    exact (alg_fixed.mp (unit_D.mp hx) σ).symm
  | add => simp_all
  | smul => simp_all [map_smulₛₗ]

def deRham : Tester ℂ where
  op X := X.form.act σ
  auto := σ.toRingEquiv
  m := tpi / σ tpi
  twisted := twist_act σ
  base := aug_unit_act σ

end Tester

variable {R : Type} [CommRing R] (b : R →+* Qbar)

/-- Calibration of a family of testers. Their action on diagram realizations
is given by an actual transport on diagram Betti cohomology, with good Tate factor. -/
structure Calibration {A I : Type} [Field A] [CharZero A]
    (l : Filter I) (t : I → Tester A) where
  z : QP.Zip (arch b) (arch b) A l
  auto (i) : z.auto i = (t i).auto
  good : z.Good (fun i => (t i).m)
  cmp (D : Dia (QP R)) :
    ∀ᶠ i in l, ∀ x, (D.pt (arch b)).inflate A ((t i).op (D.realize b) x) =
      z.move D i ((D.pt (arch b)).inflate A x)

/-- Enough calibrated testers to detect morphisms of realizations. -/
structure Calibrated : Prop where
  g : Nonempty (Calibration b (seat b) Tester.gal)
  h (c) : Nonempty (Calibration b (pure ()) (fun _ => Tester.hodge c))
  d (σ) : Nonempty (Calibration b (pure ()) (fun _ => Tester.deRham σ))

namespace Calibrated

variable {W U : Type} [AddCommGroup W] [Module ℚ W] [AddCommGroup U] [Module ℚ U]
variable {b} (s : Calibrated b) (X : Rzn V) (Y : Rzn W) (Z : Rzn U)
include s

theorem hom (f : V →ₗ[ℚ] W)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I} {t : I → Tester A},
      Calibration b l t → ∀ᶠ i in l, ∀ x, (t i).op Y (f.baseChange A x) =
        f.baseChange A ((t i).op X x)) :
    X.Hom Y f (seat b) where
  d x hx := Y.form.mem_iff.mpr fun σ =>
    (ok (s.d σ).some x).trans (congrArg _ (X.form.act_of_mem σ hx))
  mh := (Hodge.filtered_iff_dial X.good Y.good).mpr fun c => ok (s.h c).some
  gal := (ok s.g.some).mono fun _ hi x => (hi x).symm

theorem pair (f : V →ₗ[ℚ] W →ₗ[ℚ] U)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I} {t : I → Tester A},
      Calibration b l t → ∀ᶠ i in l, ∀ x y, (t i).op Z (ext₂ A f x y) =
        ext₂ A f ((t i).op X x) ((t i).op Y y)) :
    X.Pair Y Z f (seat b) where
  d x y hx hy := Z.form.mem_iff.mpr fun σ =>
    (ok (s.d σ).some x y).trans (congrArg₂ (fun u v => ext₂ ℂ f u v)
      (X.form.act_of_mem σ hx) (Y.form.act_of_mem σ hy))
  mh := (Hodge.product_iff_dial X.good Y.good Z.good).mpr fun c => ok (s.h c).some
  gal := (ok s.g.some).mono fun _ hi x y => (hi x y).symm

end Calibrated
end BSD.Plate.Rzn

namespace BSD.Plate.Dia

open TensorProduct ExtQ Filter

variable {A : Type} [Field A] [CharZero A]
variable {D E : Dia TopCat.{0}}

theorem inflate_span (x : D.B ℚ) (y : A ⊗[ℚ] ℚ) :
    D.inflate A ((LinearMap.toSpanSingleton ℚ _ x).baseChange A y) =
      aug A y • D.extB (algebraMap ℚ A) x := by
  obtain ⟨a,rfl⟩ : ∃ a : A, y = a • emb A (1:ℚ) :=
    ⟨aug A y, (aug A).injective (by simp)⟩
  simp

theorem inflate_pair
    (f : D.B ℚ →ₗ[ℚ] E.B ℚ →ₗ[ℚ] ℚ) (g : D.B A →ₗ[A] E.B A →ₗ[A] A)
    (e : ∀ x y, g (D.extB (algebraMap ℚ A) x) (E.extB (algebraMap ℚ A) y) =
      algebraMap ℚ A (f x y))
    (x y) :
    aug A (ext₂ A f x y) = g (D.inflate A x) (E.inflate A y) := by
  induction x using induction_emb with
  | emb =>
    induction y using induction_emb with
    | emb => rw [ext₂_emb, aug_emb, inflate_emb, inflate_emb, e]; simp
    | add _ _ hx hy => simp [hx,hy]
    | smul _ _ hx => simp [hx]
  | add _ _ hx hy => simp [hx,hy]
  | smul _ _ hx => simp [hx]

end BSD.Plate.Dia

namespace BSD.Plate.Rzn.Calibrated

open QP TensorProduct ExtQ Filter

variable {R : Type} [CommRing R] {b : R →+* Qbar} (s : Calibrated b)
variable (D E : Dia (QP R)) (n : ℕ)
include s

theorem hom_twist_source (f : (D.pt (arch b)).B ℚ →ₗ[ℚ] (E.pt (arch b)).B ℚ)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I}
      (z : Zip (arch b) (arch b) A l) (m : I → A), z.Good m →
      ∃ g : (D.pt (arch b)).B A →ₗ[A] (E.pt (arch b)).B A,
        (∀ x, (E.pt (arch b)).extB (algebraMap ℚ A) (f x) =
          g ((D.pt (arch b)).extB (algebraMap ℚ A) x)) ∧
        ∀ᶠ i in l, ∀ x, z.move E i (g x) = m i ^ n • g (z.move D i x)) :
    ((D.realize b).twist (-n)).Hom (E.realize b) f (seat b) := by
  apply s.hom
  intro A I _ _ l t c
  obtain ⟨g,e,h⟩ := ok c.z _ c.good
  filter_upwards [c.cmp D, c.cmp E, h] with i d k u x
  apply (E.pt (arch b)).inflate_injective A
  have v := Dia.inflate_linear A f g e
  rw [(t i).twisted, k, v, map_smul, map_smul, v, d, u]

theorem hom_twist_target (f : (D.pt (arch b)).B ℚ →ₗ[ℚ] (E.pt (arch b)).B ℚ)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I}
      (z : Zip (arch b) (arch b) A l) (m : I → A), z.Good m →
      ∃ g : (D.pt (arch b)).B A →ₗ[A] (E.pt (arch b)).B A,
        (∀ x, (E.pt (arch b)).extB (algebraMap ℚ A) (f x) =
          g ((D.pt (arch b)).extB (algebraMap ℚ A) x)) ∧
        ∀ᶠ i in l, ∀ x, g (z.move D i x) = m i ^ n • z.move E i (g x)) :
    (D.realize b).Hom ((E.realize b).twist (-n)) f (seat b) := by
  apply s.hom
  intro A I _ _ l t c
  obtain ⟨g,e,h⟩ := ok c.z _ c.good
  filter_upwards [c.cmp D, c.cmp E, h] with i d k u x
  apply (E.pt (arch b)).inflate_injective A
  have v := Dia.inflate_linear A f g e
  rw [(t i).twisted, map_smul, k, v, v, d, u]

theorem pair_tate (f : (D.pt (arch b)).B ℚ →ₗ[ℚ] (E.pt (arch b)).B ℚ →ₗ[ℚ] ℚ)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I}
      (z : Zip (arch b) (arch b) A l) (m : I → A), z.Good m →
      ∃ g : (D.pt (arch b)).B A →ₗ[A] (E.pt (arch b)).B A →ₗ[A] A,
        (∀ x y, g ((D.pt (arch b)).extB (algebraMap ℚ A) x)
            ((E.pt (arch b)).extB (algebraMap ℚ A) y) =
          algebraMap ℚ A (f x y)) ∧
        ∀ᶠ i in l, ∀ x y, g (z.move D i x) (z.move E i y) =
          m i ^ n * z.auto i (g x y)) :
    (D.realize b).Pair (E.realize b) (tate (-n)) f (seat b) := by
  apply s.pair
  intro A I _ _ l t c
  obtain ⟨g,e,h⟩ := ok c.z _ c.good
  filter_upwards [c.cmp D, c.cmp E, h] with i d k u x y
  apply (aug A).injective
  have v := Dia.inflate_pair f g e
  rw [(t i).tate_op, v, v, d, k, u, c.auto]

theorem hom_from_tate (x : (D.pt (arch b)).B ℚ)
    (ok : ∀ {A I : Type} [Field A] [CharZero A] {l : Filter I}
      (z : Zip (arch b) (arch b) A l) (m : I → A), z.Good m →
        ∀ᶠ i in l, z.move D i ((D.pt (arch b)).extB (algebraMap ℚ A) x) =
          m i ^ n • (D.pt (arch b)).extB (algebraMap ℚ A) x) :
    (tate (-n)).Hom (D.realize b) (LinearMap.toSpanSingleton ℚ _ x) (seat b) := by
  apply s.hom
  intro A I _ _ l t c
  filter_upwards [c.cmp D, c.z.semi D, ok c.z _ c.good] with i d a u y
  apply (D.pt (arch b)).inflate_injective A
  rw [d, Dia.inflate_span, Dia.inflate_span, a, u, ← mul_smul, (t i).tate_op, c.auto, mul_comm]
  rfl

end BSD.Plate.Rzn.Calibrated

end OAI.NumberTheory.BirchSwinnertonDyer
