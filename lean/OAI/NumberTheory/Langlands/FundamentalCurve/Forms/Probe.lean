module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.SingleTheory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Projection
public import OAI.NumberTheory.Langlands.RatPSD.QMap
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local

/-!
# The physical ring

A probe is an action into a metered ring. The physical ring inverts all full
denominators (those acting by units). Hence many units. We use the entire
completion at the height price on this physical ring as one Hilbert space P.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory

variable {k : Type} [Field k]

structure Probe (R : CommAlgCat.{0} k) where
  L : Type
  [ring : Ring L]
  [alg : Algebra k L]
  act : R →ₐ[k] L
  meter : Meter k L

attribute [instance] Probe.ring Probe.alg

namespace Probe

open RingTheory.Langlands

variable {R S T : CommAlgCat.{0} k} (B : Probe R) (C : Probe S)

def Full (x : R) := IsUnit (B.act x)

abbrev Rational := B.meter.Rational B.act

abbrev reading := Reading.fixed B.act

/-- Physical ring. -/
abbrev total := B.reading.localAlg

abbrev inc : R ⟶ B.total := B.reading.toLocal

abbrev eval : B.total →ₐ[k] B.L := B.reading.localize.eval 0

theorem mem_denom (x : R) : x ∈ B.reading.denom ↔ B.Full x := ⟨(· 0), fun h _ => h⟩

@[simp] theorem unit_inc (x : R) : IsUnit (B.inc x) ↔ B.Full x :=
  (Reading.inc_isUnit_iff _).trans (B.mem_denom x)

@[simp] theorem eval_inc (x : R) : B.eval (B.inc x) = B.act x :=
  Reading.localize_inc ..

lemma surj (x : B.total) : ∃ a b, B.Full b ∧ x * B.inc b = B.inc a := by
  obtain ⟨⟨a,b⟩,hx⟩ := IsLocalization.surj B.reading.denom (S := B.reading.Local) x
  exact ⟨_,_,b.2 0,hx⟩

@[simp] lemma unit_eval (x : B.total) : IsUnit (B.eval x) ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨a,b,hb,hx⟩ := B.surj x
  have ha : B.Full a := by
    rw [Full, ← B.eval_inc, ← hx, map_mul, B.eval_inc]
    exact h.mul hb
  exact isUnit_of_mul_isUnit_left (hx.symm ▸ (B.unit_inc a).mpr ha)

instance : Epi B.inc where
  left_cancellation g g' h := by
    apply CommAlgCat.hom_ext
    exact (LocalizationNC.ext_iff B.reading.denom (S := B.reading.Local)).mpr
      (fun _ => ConcreteCategory.congr_hom h _)

def Extends (f : R ⟶ S) : Prop := ∀ ⦃x⦄, B.Full x → C.Full (f x)

variable {B C} {f : R ⟶ S}

/-- Map of physical rings. -/
def Extends.map (h : B.Extends C f) : B.total ⟶ C.total :=
  CommAlgCat.ofHom (LocalizationNC.liftAlgHom (f := (f ≫ C.inc).hom)
    (S := B.reading.Local)
    (fun x : B.reading.denom => (C.unit_inc _).mpr (h (x.2 0))))

@[simp] lemma Extends.map_inc (h : B.Extends C f) (x) :
    h.map (B.inc x) = C.inc (f x) := LocalizationNC.lift_algebraMap B.reading.Local
      (f := (f ≫ C.inc).hom) (fun x : B.reading.denom => (C.unit_inc _).mpr (h (x.2 0))) x

@[reassoc] theorem Extends.comm (h : B.Extends C f) : B.inc ≫ h.map = f ≫ C.inc :=
  ConcreteCategory.hom_ext _ _ h.map_inc

theorem rational_eval [B.meter.Regular] (h : B.Rational) :
    B.meter.Rational B.eval := h.ok.localize.rat _

lemma manyUnits [B.meter.Regular] (h : B.Rational) : Trop.ManyUnits k B.total :=
  h.ok.manyUnits

lemma extends_of_through {c : ℝ} {t : B.L → C.L}
    [B.meter.Regular] (h : B.Rational) (ht : B.meter.Through C.meter c t)
    (hf : ∀ x, C.act (f x) = t (B.act x)) : B.Extends C f := by
  intro x hx
  change IsUnit (B.act x) at hx
  have hy : B.meter.rat (hx.unit⁻¹ : B.Lˣ) := Meter.Regular.rat_inv _ (h x)
  rw [Full, hf]
  refine ⟨⟨_, t (hx.unit⁻¹ : B.Lˣ), ?_, ?_⟩, rfl⟩
  · rw [← ht.mul (h x) hy, IsUnit.mul_val_inv, ht.one]
  · rw [← ht.mul hy (h x), IsUnit.val_inv_mul, ht.one]

lemma Extends.eval [B.meter.Regular]
    (h : B.Extends C f) {c : ℝ} {t : B.L → C.L}
    (hB : B.Rational) (ht : B.meter.Through C.meter c t)
    (hf : ∀ x, C.act (f x) = t (B.act x))
    (x) : C.eval (h.map x) = t (B.eval x) := by
  obtain ⟨a,b,hb,hx⟩ := B.surj x
  apply (h hb).mul_right_cancel
  calc
    _ = C.act (f a) := by
      rw [← C.eval_inc, ← C.eval_inc (f a), ← h.map_inc, ← map_mul,
        ← map_mul (CommAlgCat.Hom.hom h.map), hx, h.map_inc]
    _ = _ := by
      rw [hf, hf, ← B.eval_inc a, ← hx, map_mul, B.eval_inc, ht.mul (rational_eval hB x) (hB _)]

variable [Points k] (B)

/-- Physical price on the total ring. -/
abbrev q := B.meter.q B.eval

abbrev P := B.q.H

variable {B} [Points.HeightAPI k]
  [B.meter.Regular] [B.meter.Carries B.meter.height]
  [C.meter.Regular] [C.meter.Carries C.meter.height]

lemma q_inc (hB : B.Rational) (p) :
    B.q (Phi.map B.inc p) = B.meter.q B.act p := by
  rw [q, ← (rational_eval hB).q_comp,
    show B.eval.comp B.inc.hom = B.act from AlgHom.ext B.eval_inc]

lemma Extends.q (h : B.Extends C f) {c : ℝ} {t : B.L → C.L}
    (hB : B.Rational) (hC : C.Rational) (ht : B.meter.Through C.meter c t)
    (hf : ∀ x, C.act (f x) = t (B.act x)) (p) :
    C.q (Phi.map h.map p) = c * B.q p :=
  ht.q_map (rational_eval hB) (rational_eval hC) _ (h.eval hB ht hf) p
