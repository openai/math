module

public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.Calibration.Defs
import all OAI.NumberTheory.Langlands.Price.MassDef

/-!
# Local calibration theorem (statement)

A price with calibrated readings has calibrated readings throughout
an absolute neighborhood in the calibrated slice of the chart.
There the direction spaces coincide.

The statement is given at a fixed coefficient category. In particular,
any seed requirement in the proof of the joining principle can enter
as a hypothesis on that category when supplying this interface.
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

class LocalAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  two {C : TriCat.{0}} {S : ActionA C.ac A} {P : Price C} {a b : ℝ} :
    Regular S → a < b → b < a + 1 → Probe S (P.r a) → Probe S (P.r b) → Lit S P
  deform {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C} :
    Regular S → Lit S P → P.Complete → P.Disp Q (1 / 8) →
    P.Error Q.Z (1 / 100) → (Lit S Q ↔ Admits S P Q.Z)
  constant {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C} :
    Regular S → Lit S P → Lit S Q → P.Complete → Q.Complete →
    P.Disp Q (1 / 8) → P.Error Q.Z (1 / 100) → dir S P = dir S Q

end OAI.NumberTheory.Langlands.Calibration

end

/-!
# Calibration propagates through connected sets
-/

public section

namespace OAI.NumberTheory.Langlands.Calibration

open Set
open scoped ENNReal

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [LocalAPI A]
  {C : TriCat.{0}} {S : ActionA C.ac A} {P Q : Price C}

private lemma step (r : Regular S) (lp : Lit S P) (cp : P.Complete) (cq : Q.Complete)
    (h : edist P Q < ENNReal.ofReal (1 / 200)) (ext : Lit S Q ∨ Admits S P Q.Z) :
    Lit S Q ∧ dir S P = dir S Q := by
  obtain ⟨a, c, lt⟩ := Price.edist_lt_iff.mp h
  have small : a ≤ 1 / 200 := le_of_not_gt fun ht => lt.not_ge (ENNReal.ofReal_le_ofReal ht.le)
  have d := c.disp.mono (b := 1 / 8) (by linarith)
  have e : P.Error Q.Z (1 / 100) := by
    have h1 := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1 / 200 by norm_num)
      (by norm_num)
    have le : Real.exp a - 1 ≤ 1 / 100 :=
      sub_le_iff_le_add.mpr ((Real.exp_le_exp.mpr small).trans (h1.trans (by norm_num)))
    intro X
    exact (c.error X).trans (mul_le_mul_of_nonneg_right le ENNReal.toReal_nonneg)
  have lq := ext.elim id (LocalAPI.deform r lp cp d e).mpr
  exact ⟨lq, LocalAPI.constant r lp lq cp cq d e⟩

/-- Continue in an admissible family, or through a connected family
already known to be lit (or a mixture). -/
theorem Lit.continueOn (lp : Lit S P) (r : Regular S) {s : Set (Price C)}
    (conn : IsPreconnected s) (hp : P ∈ s) (hq : Q ∈ s)
    (complete : ∀ X ∈ s, Price.Complete X)
    (ext : ∀ X ∈ s, Lit S X ∨ Admits S P X.Z) :
    Lit S Q ∧ dir S P = dir S Q := by
  let good (X : Price C) := Lit S X ∧ dir S P = dir S X
  have st {X Y : Price C} (hx : X ∈ s) (hy : Y ∈ s)
      (h : edist X Y < ENNReal.ofReal (1 / 200)) (g : good X) : good Y := by
    have e := ext Y hy
    unfold Admits at e
    rw [g.2] at e
    obtain ⟨l, eq⟩ := step r g.1 (complete X hx) (complete Y hy) h e
    exact ⟨l, g.2.trans eq⟩
  refine (conn.induction₂ (fun X Y => good X ↔ good Y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hp hq).mp ⟨lp, rfl⟩
  intro X hx
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨Metric.eball X (ENNReal.ofReal (1 / 200)), Metric.eball_mem_nhds _ (by positivity),
    ?_⟩
  rintro Y ⟨h, hy⟩
  exact ⟨st hx hy (by rw [edist_comm]; exact h), st hy hx h⟩

end OAI.NumberTheory.Langlands.Calibration

end

/-!
# Square data for calibration gluing

Only a fragment of the pointwise triangle needs to be functorial: the
span arrow. Moreover exactness of each functor suffices in the
two-arrow sense; no compatibility with rotation or functorial
suspension is required here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Limits

variable {C : TriCat.{0}} {A : Ac.{0}} [Tensor A]

structure End (S : ActionA C.ac A) where
  func : C ⥤ C
  exact : TriCat.Exact func
  move : S.Move S exact.af

variable {S : ActionA C.ac A}

structure Edge (X Y : End S) where
  arrow : X.func ⟶ Y.func
  comm (Z : C) (a : A) :
    (S.map (C.packMor (arrow.app Z)) (aid a)).untri ≫
        (Y.move.app (C.pack Z) a).hom.untri =
    (X.move.app (C.pack Z) a).hom.untri ≫ arrow.app (C.unpack (S (C.pack Z) a))


structure Square (S : ActionA C.ac A) (n : ℤ) where
  /-- Jointly supported. -/
  J : End S
  L : End S
  R : End S
  left : Edge J L
  right : Edge J R
  triangle (X : C) : ∃ g : L.func.obj X ⊞ R.func.obj X ⟶ X ⊞ C.shift X n,
    C.tri (biprod.lift (left.arrow.app X) (right.arrow.app X)) g

structure Square.Meets {n : ℤ} (D : Square S n) (U V : C → Prop) : Prop where
  joint (X : C) : U (D.J.func.obj X) ∧ V (D.J.func.obj X)
  left (X : C) : U (D.L.func.obj X)
  right (X : C) : V (D.R.func.obj X)

/-- Square existence for arbitrarily wide shifts. -/
def HasSquares (S : ActionA C.ac A) (U V : C → Prop) : Prop :=
  ∀ k : ℤ, ∃ (n : ℤ), k ≤ n ∧ ∃ D : Square S n, D.Meets U V

end OAI.NumberTheory.Langlands.Calibration

end

/-!
# Abstract gluing theorem (statement)

To calibrate a glued direction we use a single price, provided it has:
* two families of supports;
* subdivision into basic-supported pieces;
* cut stability of large supports;
* squares of supported endofunctors.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open _root_.CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}}

structure IsSupport (U : ℕ → C → Prop) : Prop where
  mono : Monotone U
  zero (n : ℕ) : U n 0
  retract ⦃n X Y⦄ (f : X ⟶ Y) (r : Y ⟶ X) : f ≫ r = 𝟙 _ → U n Y → U n X
  sum ⦃n X Y⦄ : U n X → U n Y → U n (X ⊞ Y)
  susp ⦃n X Y⦄ : C.susp X Y → (U n X ↔ U n Y)
  ext ⦃m n X Y Z⦄ : C.ext X Y Z → U m X → U n Z → U (m + n) Y


structure IsCover (P : Price C) (U V : ℕ → C → Prop) (N : ℕ) : Prop where
  left : IsSupport U
  right : IsSupport V
  cut {Q : Price C} {X Y Z : C} {a} : P.Disp Q (1 / 8) →
    Q.IsCut a X Y Z → U N Y ∧ V N Y → (U N X ∧ V N X) ∧ (U N Z ∧ V N Z)
  narrow {X : C} {p : ℝ} : P.Ioc p (p + 1/100) X →
    ∃ K J, C.ext K X J ∧ U 1 K ∧ V 1 J ∧
      P.Ioc (p - 1/10) (p + 1/10) K ∧ P.Ioc (p - 1/10) (p + 1/10) J

/-- Prescribe a left and right direction agreeing on the overlap. -/
structure Matches (U V : ℕ → C → Prop) (N : ℕ) (l r g : C → ℝ) : Prop where
  agree (X : C) : U N X → V N X → l X = r X
  left (X : C) : U 1 X → g X = l X
  right (X : C) : V 1 X → g X = r X

class GlueAPI (A : Ac.{0}) [Tensor A] [Abel A] [Measured A] : Prop where
  glue {C : TriCat.{0}} {S : ActionA C.ac A} {P : Price C}
      {U V : ℕ → C → Prop} {k N : ℕ} {l r g : C → ℝ} :
    Regular S → Lit S P → P.Complete →
    HasSquares S (U k) (V k) → 2 * (k+1) ≤ N → IsCover P U V N →
    l ∈ dir S P → r ∈ dir S P → Matches U V N l r g → IsCharge g → g ∈ dir S P

end OAI.NumberTheory.Langlands.Calibration

end
