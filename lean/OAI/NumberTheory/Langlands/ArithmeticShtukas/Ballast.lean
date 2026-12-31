module

public import OAI.NumberTheory.Langlands.Shallow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Rise.Slipway

/-!
# Unwashed prices survive narrowing once they compress, by finite depth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.High
open Filter LatticeModifications
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}]
variable {I : Type} {U : UFrame I}
  {A : I → Cloud} [∀ i, QLinear (A i).C]
  {W w : I → Width}
  {m : Sky A U W} {n : Sky A U w}

lemma compress_of_shallow (h : High m n) (X : Stems A) {p q}
    (g : ∀ᶠ i in U.f, (A i).Shallow (h.wide i) (X i) (p i) (q i)) :
    h.Compress X (m.plan.sub _ p) (n.plan.sub _ q) := by
  rw [Compress, reduction, ← ULPlan.sub_ker, ← ULPlan.sub_sup, reach_sub]
  apply ULPlan.sub_congr_ae
  filter_upwards [g] with i hi
  unfold Cloud.Shallow at hi
  rw [← hi,Mor.pull_push]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vista.High

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open Filter LatticeModifications
open scoped Ac

open PIT Supply Place
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {hp : m.Polished} {v : t.Valid}
open Timbral Vista

namespace Rise

open High
variable (rd : x.RawD s r) (z : x.Pose v)

namespace Season

/-- Narrower width still deep relative to unit. -/
def Deep (k : x.Season) (U : UFrame I) :=
  ∀ n : ℕ, ∀ᶠ i in U.f, (n:ℝ) * x.W i ≤ (k.level i).val

lemma depth (i) (X) : ((j.lamp t i).film).depth X =
    ((x.shell t i).scalar (j.level i) (x.W i)).app X := by
  cases j
  · exact ((x.shell t i).scalar_kill _ _).symm
  · rfl


lemma force (i) (X) (n : ℕ) : ((j.lamp t i).film).force X n =
    ((x.shell t i).scalar (j.level i) (n * x.W i)).app X := by
  have pos : 0 ≤ x.W i := (Cloud.normalize _).2.le
  induction n with
  | zero =>
    erw [Nat.cast_zero,zero_mul,Cloud.scalar_nonpos _ _ le_rfl]
    rfl
  | succ n ih =>
    erw [Film.force, depth, ih, Nat.cast_succ, add_mul, one_mul, add_comm,
      Cloud.scalar_add _ _ pos (mul_nonneg (Nat.cast_nonneg n) pos)]
    rfl

lemma buried (i) (X) {w : Width} (e : w ≤ j.level i) (n : ℕ)
    (h : (n:ℝ) * x.W i ≤ w.val) :
    ((x.shell t i).reduce e X).ker ≤
      ((j.lamp t i).film).foot ((j.lamp t i).eval X) n := by
  have pos : 0 ≤ x.W i := (Cloud.normalize _).2.le
  rw [Cloud.ker_reduce, Film.foot, force,
    ← sub_add_cancel w.val (n * x.W i), Cloud.scalar_add _ _ (sub_nonneg.mpr h)
      (mul_nonneg (Nat.cast_nonneg n) pos),
    Mor.range_seq]
  exact Mor.push_le_range ..

namespace Vase

variable (a : j.Vase s r U f D ι) {k : x.Season}


lemma ker_le_foot (e : k.level ≤ j.level) (h : k.Deep U) (X : Stems (x.shell t))
    {c : ∀ i, Sb ((j.lamp t i).eval (X i))}
    (foot : Footed U (fun i => (j.lamp t i).film) c) :
    ((Season.high t U e).reduction X).ker ≤ (j.dome t U).plan.sub _ c := by
  rw [High.reduction, ← ULPlan.sub_ker]
  apply ULPlan.sub_mono_ae
  obtain ⟨n,g⟩ := foot
  filter_upwards [g,h n] with i hi hi'
  exact (buried i (X i) (e i) n hi').trans hi

lemma ker_le_price (e : k.level ≤ j.level) (h : k.Deep U) (p : a.Cargo) (b) :
    ((Season.high t U e).reduction (rd.quay p.box).wire).ker ≤ a.ridgeLine p b :=
  ker_le_foot e h (rd.quay p.box).wire (a.office.footed a.old.st p b)

lemma reach_price (e : k.level ≤ j.level) (h : k.Deep U) {p : a.Cargo} {b q}
    (g : (Season.high t U e).Compress (rd.quay p.box).wire (a.ridgeLine p b) q) :
    a.ridgeLine p b = (Season.high t U e).reach (rd.quay p.box).wire q :=
  (sup_of_le_left (a.ker_le_price rd e h p b)).symm.trans g

end Vase
end Season
end Rise
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
