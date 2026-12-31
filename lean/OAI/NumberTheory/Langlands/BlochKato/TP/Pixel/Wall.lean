module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Scrip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Alias
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.ScaleFits

/-!
# Pixel: paying for wall ink

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

set_option linter.unusedSectionVars false

open Real TimeGroup Set Filter _root_.Topology
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]


variable {B : Type} [Fintype B]

variable (R : Rates K) [R.Valid]

lemma vessel_scale (l : LieQuotient K) (A : ℝ) {H L} (h : 0 ≤ H) (u : 1 ≤ L)
    (x : PinPoint) :
    vessel R l A H L x ≤ (vessel R l A 1 1 x * L) * H := by
  have a : 0 ≤ R.pots l A x := Rates.Valid.pots_nonneg l A x
  have hp : H * R.pots l A x ≤ L * (H * R.pots l A x) :=
    le_mul_of_one_le_left (by positivity) u
  simp [vessel,Rates.pail]
  linarith

def Cheap (l : LieQuotient K) (T u : ℝ) : Prop :=
  ∀ H, 0 ≤ H → ∀ x : PinPoint, vessel R l (exp 2) H (10*T) x ≤ u*H

open Scale in
lemma eventually_cheap (l : LieQuotient K) :
    ∀ᶠ n in uf.f, Cheap R l (gain n) (n^2) := by
  obtain ⟨C,c⟩ := (Pin.finite_range (vessel R l (exp 2) 1 1)).bddAbove
  filter_upwards [gain_small (C*10), gain_large] with n hn t H h x
  refine (vessel_scale R _ _ h (by linarith) x).trans (mul_le_mul_of_nonneg_right ?_ h)
  rw [mul_assoc] at hn
  exact (mul_le_mul_of_nonneg_right (c (mem_range_self x)) (by linarith)).trans hn

open Studio

lemma face_print {p : Seam K} {P : Profile K} (pr : Print p P) (side : Bool) (z) :
    (face side P).dual z = if side then p.flip z else p z := by
  cases side
  · simpa [face] using pr.eqn z
  · exact pr.dual.eqn z

lemma wall_pays {l m : LieQuotient K} {P : Profile K} {α : B → TimeGroup K → ℝ}
    {A T} (f : Fits m A T P α) (r : ∀ b, Letter l (α b))
    {p : Seam K} (pr : Print p P)
    (span : ∃ t : ℝ, ∀ z, 0 < p z → |z.1.toAdd - t| ≤ 1)
    {u} (cheap : Cheap R m T u) {Y : Pin} (yy : 0 ≤ Y) {side : Bool}
    (pay : ∀ x : PinPoint, (∃ v : FinPlace ℚ, x.rational = v.toPlace ∧ Good l v.p) ∨
      ∀ z, u * (if side then p.flip z else p z) ≤ Y x) :
    (f.stock none).Pays R side Y := by
  have d (a b) (i : 0 < P a) (j : 0 < P b) : |a.1.toAdd - b.1.toAdd| ≤ 2 := by
    obtain ⟨t,h⟩ := span
    rw [pr.eqn] at i j
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (h a i),abs_le.mp (h b j)]
  obtain ⟨z,hz⟩ :=
    (face_bound side f.bound).dual.continuous.exists_forall_ge_of_hasCompactSupport
      (face side P).dual.hasCompactSupport
  have nn := (face side P).dual.nonneg_apply z
  refine ⟨yy, exp 2, _, one_le_exp (by norm_num), nn,
    fun a b i j => exp_le_exp.mpr (d a b i j),hz,?_⟩
  intro x
  rcases pay x with ⟨v,e,g⟩|y
  · left; intro a b o i j
    rw [e, ← pier_fin] at o
    have c := o.color g (o.near ((d a b i j).trans_lt (by linarith [g.tall])))
    exact funext fun k => (r k).fiber c
  · right
    apply (cheap _ nn x).trans
    rw [face_print pr]
    exact y z

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel
