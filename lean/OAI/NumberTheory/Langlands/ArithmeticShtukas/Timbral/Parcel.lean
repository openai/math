module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Post
import OAI.NumberTheory.Langlands.UFrame.BrewDist

/-!
# Delivery through an endpoint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac
open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
open scoped WindowOp
variable (v : t.Valid)
variable {I : Type} (U : UFrame I) (x : I → Host l y) (a : Host.Posts x)

abbrev routes (i : I) := t.post v (x i).1.a (x i).2 (fun j => a ⟨i,j⟩)

variable (d : I → ℝ)

abbrev Source (X : I → B.N.op) :=
  ∀ i, Sb ((t.here (x i)).A.op.W.eval (d i) ((t.here (x i)).emb.op (X i)))

abbrev Target (m : Actual B p) (X : I → B.N.op) :=
  ∀ j : Host.Ix x, Sb (m.A.op.W.eval (d j.1) (m.emb.op (X j.1)))

variable {d} {X : I → B.N.op}

abbrev hub (q : Target x d m X) (i : I) :=
  sendSub m.A (x i).2.V (d i) ((t.here (x i)).emb.op (X i)) (fun j => q ⟨i,j⟩)

/-- Delivery up to small cost in the era. -/
def Arrives (mass : I → ℝ) (s : t.Source x d X) (q : Target x d m X) : Prop :=
  Tendsto (fun i =>
    dist ((t.routes v x a i).wash.s.sp (s i)) (t.hub x q i) / (d i * mass i))
    U.f (𝓝 0)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
open Filter
open scoped _root_.Topology Ac

lemma tendsto_rows {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
    {f : Sigma J → ℝ} {g : I → ℝ} {a : ℝ}
    (r : ∀ᶠ i in U.f, Tendsto (fun j => f ⟨i,j⟩) (V i).f (𝓝 (g i))) :
    Tendsto g U.f (𝓝 a) ↔ Tendsto f (U.bind V).f (𝓝 a) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]
  constructor <;> intro h ε he
  · rw [U.eventually_bind]
    filter_upwards [r, h (ε / 2) (half_pos he)] with i k hi
    filter_upwards [Metric.tendsto_nhds.mp k _ (half_pos he)] with j hj
    exact (dist_triangle _ _ _).trans_lt (add_lt_add hj hi |>.trans_eq (add_halves _))
  · filter_upwards [r, U.eventually_bind.mp (h (ε / 2) (half_pos he))] with i k hi
    obtain ⟨j,hj,e⟩ := (hi.and (Metric.tendsto_nhds.mp k _ (half_pos he))).exists
    exact (dist_triangle _ _ _).trans_lt
      (add_lt_add (dist_comm _ _ |>.trans_lt e) hj |>.trans_eq (add_halves _))

open LatticeModifications LatticeModifications.Place Display
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} (t : Timbral m)
open Showroom
open scoped WindowOp
variable (v : t.Valid)
variable {I : Type} (U : UFrame I) (x : I → Host l y) (a : Host.Posts x)

variable {d : I → ℝ} {X : I → B.N.op}

lemma hub_lim (s q : Target x d m X) (i : I) :
    Tendsto (fun j => dist (s ⟨i,j⟩) (q ⟨i,j⟩)) (x i).2.V.f
      (𝓝 (dist (t.hub x s i) (t.hub x q i))) := by
  rw [Sb.dist_eq (t.hub x s i)]
  unfold hub sendSub
  erw [Length.sbDist_op]
  refine ((x i).2.V.bsub_dist ..).congr (fun j => ?_)
  erw [← Length.sbDist_op, Sb.op_unop, Sb.op_unop, Sb.dist_eq]
  rfl

lemma arrives_distributed (mass : I → ℝ) (s : t.Source x d X) (q q' : Target x d m X)
    (h : ∀ᶠ i in U.f, (t.routes v x a i).wash.s.sp (s i) = t.hub x q' i) :
    t.Arrives v U x a mass s q ↔
      Tendsto (fun j => dist (q' j) (q j) / (d j.1 * mass j.1)) (Host.era U x).f (𝓝 0) := by
  apply tendsto_rows
  filter_upwards [h] with i hi
  rw [hi]
  exact (t.hub_lim x q' q i).div_const _

variable {t v U x a}

lemma Arrives.congr {mass : I → ℝ}
    {s s' : t.Source x d X} {q q' : Target x d m X}
    (h : t.Arrives v U x a mass s q)
    (hs : ∀ᶠ i in U.f, s i = s' i)
    (hq : ∀ᶠ j in (Host.era U x).f, q j = q' j) :
    t.Arrives v U x a mass s' q' := by
  refine Tendsto.congr' ?_ h
  filter_upwards [hs, U.eventually_bind.mp hq] with i e hi
  have k : t.hub x q i = t.hub x q' i := by
    apply dist_eq_zero.mp
    refine tendsto_nhds_unique (t.hub_lim x q q' i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hi] with j hj
    exact (dist_eq_zero.mpr hj).symm
  rw [k, e]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral
