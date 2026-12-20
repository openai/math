module
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope
public import OAI.NumberTheory.RankCircuits.NSA.RSum
public import OAI.NumberTheory.RankCircuits.NSA.Cast
public import Mathlib.Algebra.Ring.Subring.Defs

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA.Scale

set_option synthInstance.maxSize 4096
variable {G H : Scale}

def intRing (G : Scale) : Subring ℤˢ where
  carrier := {a | G.Mod a}
  zero_mem' := by change G.Mod ((0 : ℤˢ) : ℝˢ); push_cast; trop
  one_mem' := by change G.Mod ((1 : ℤˢ) : ℝˢ); push_cast; trop
  add_mem' {a b} ha hb := by change G.Mod ↑(a+b); push_cast; exact Mod.add ha hb
  neg_mem' {a} ha := by change G.Mod ↑(-a); push_cast; exact Mod.neg ha
  mul_mem' {a b} ha hb := by change G.Mod ↑(a*b); push_cast; exact Mod.mul ha hb

/-- Value-moderate internal integers at `G`; a signed sum of a small number of
  ones (`pos_sub_neg`), useful e.g. for telescoping over that many steps. -/
abbrev Integer (G : Scale) := ↥G.intRing
namespace Integer

variable (a b : G.Integer)

theorem mod : G.Mod (a : ℤˢ) := a.property

@[legal] theorem legal_add : Legal (fun a b : G.Integer => a+b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val + b.val, (a+b).property⟩ : G.Integer))
  legal

@[legal] theorem legal_sub : Legal (fun a b : G.Integer => a-b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val - b.val, (a-b).property⟩ : G.Integer))
  legal

@[legal] theorem legal_mul : Legal (fun a b : G.Integer => a*b) := by
  change Legal (fun a b : G.Integer =>
    (⟨a.val * b.val, (a*b).property⟩ : G.Integer))
  legal

@[legal] theorem legal_neg : Legal (fun a : G.Integer => -a) := by
  change Legal (fun a : G.Integer =>
    (⟨-a.val, (-a).property⟩ : G.Integer))
  legal

/-- Scalar inclusion into a larger growth bound. -/
def widen (h : G ≤ H) (a : G.Integer) : H.Integer := ⟨a.val,a.mod.mono h⟩
@[legal] theorem legal_widen : Legal (@widen G H) := by unfold widen; legal
@[simp] theorem coe_widen (h : G ≤ H) : (widen h a : ℤˢ) = (a : ℤˢ) := rfl

universe u
variable {I : Obj.{u}} [G.Small I]

def real (a : G.Integer) : ℝˢ := (a : ℤˢ)

@[legal] theorem legal_real : Legal (@real G) := by unfold real; legal
theorem real_mod : G.Mod (real a) := a.mod

theorem round_sum {f : I → G.Integer} (hf : Legal f) :
    (haveI := G.small_hFinite I
     let r := hsum (fun i => real (f i))
     (hfloor r : ℝˢ) = r) := by
  have := G.small_hFinite I
  have fi : Legal (fun i => (f i : ℤˢ)) := by legal
  obtain ⟨g,hg⟩ := fi.internal
  unfold real
  simp_rw [fun i => congrFun hg i]
  standardize
  simp
  norm_cast
  exact Int.floor_intCast _

open Classical in
/-- Hyperfinite sum (expects a legal family); through `real_sum` agnostic to
  implementation via floors. -/
def sum (f : I → G.Integer) : G.Integer :=
 if hf : Legal f then
  haveI := G.small_hFinite I
  ⟨hfloor (hsum (fun i => real (f i))), by
    change G.Mod (hfloor _)
    rw [round_sum hf]
    exact heval_mod _ (by legal) (fun i _ => (f i).mod)⟩
 else 0

@[legal] theorem legal_sum : Legal (@sum G) := by
  legal_intro T I hI m hm f hf
  simp only [sum, dite_eq_left (hf.legal _)]
  legal

theorem real_sum {f : I → G.Integer} (hf : Legal f := by legal) :
    (haveI := G.small_hFinite I; real (sum f) = hsum (fun i => real (f i))) := by rw [sum, dite_eq_left hf]; exact round_sum hf

theorem real_inj : Function.Injective (@real G) := by
  intro a b h
  apply Subtype.ext
  unfold real at h
  exact_mod_cast h

@[simp] theorem real_add : real (a + b) = real a + real b := by simp [real]; push_cast; rfl
@[simp] theorem real_sub : real (a - b) = real a - real b := by simp [real]; push_cast; rfl
@[simp] theorem real_mul : real (a * b) = real a * real b := by simp [real]; push_cast; rfl
@[simp] theorem real_zero : real (0 : G.Integer) = 0 := by simp [real]
@[simp] theorem real_one : real (1 : G.Integer) = 1 := by simp [real]

@[simp] theorem sum_zero : sum (fun _ : I => (0 : G.Integer)) = 0 := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum]; simp only [real_zero]
  standardize; simp

theorem sum_congr {f g : I → G.Integer}
    (h : ∀ i, f i = g i) : sum f = sum g := by cases funext h; rfl

theorem sum_eq_single (i : I) (f : I → G.Integer)
    (h : ∀ j, j ≠ i → f j = 0) (hf : Legal f := by legal) :
    sum f = f i := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum]
  classical
  rw [show (fun j => (f j).real) = fun j => if j = i then (f i).real else 0 from
    funext (fun j => by by_cases e:j=i <;> simp [e,h])]
  generalize (f i).real = r
  standardize; simp

theorem sum_add {f g : I → G.Integer}
    (hf : Legal f := by legal) (hg : Legal g := by legal) :
    sum (fun i => f i + g i) = sum f + sum g := by
  apply real_inj; have := G.small_hFinite I
  rw [real_sum,real_add,real_sum,real_sum]
  obtain ⟨r,hr⟩ := (show Legal (fun i => real (f i)) by legal).internal
  obtain ⟨s,hs⟩ := (show Legal (fun i => real (g i)) by legal).internal
  simp only [real_add,fun i => congrFun hr i,fun i => congrFun hs i]
  standardize; simp [Finset.sum_add_distrib]

theorem sum_ite_eq [DecidableEq I] (i : I) (a : G.Integer) :
    sum (fun j => if j = i then a else 0) = a := by
  rw [sum_eq_single i _ (by simp +contextual),ite_eq_left rfl]

open Classical in
def partSum (f : I → G.Integer) (p : IPred I) : G.Integer :=
  sum (fun i => if i ∈ p then f i else 0)

@[legal] theorem legal_partSum : Legal (@partSum G) := by unfold partSum; legal

@[simp] theorem partSum_emptyP (f : I → G.Integer) : partSum f IPred.emptyP = 0 := by simp [partSum]
@[simp] theorem partSum_fullP (f : I → G.Integer) : partSum f IPred.fullP = sum f := by simp [partSum]

theorem partSum_plus (f : I → G.Integer) {p : IPred I} {i : I} (hi : i ∉ p)
    (hf : Legal f := by legal) : partSum f (IPred.plus i p) = f i + partSum f p := by
  classical
  unfold partSum
  rw [←sum_ite_eq i (f i), ←sum_add]
  apply sum_congr; intro j
  by_cases h : j = i
  · subst j; simp [hi]
  · simp [h]

@[internal] def posZ (a : ℤˢ) : ℕˢ := ★(a.toNat)

def pos (a : G.Integer) : ℕˢ := posZ a.val
@[legal] theorem legal_pos : Legal (@pos G) := by unfold pos; legal

theorem pos_real : (pos a : ℝˢ) = max (real a) 0 := by
  unfold pos real; generalize (a : ℤˢ) = z
  standardize; norm_cast; omega

theorem mod_pos : G.Mod (pos a) := by
  rw [pos_real]; exact a.real_mod.max (by trop)

instance small_pos : G.Small (HFin (pos a)) := small_hFin a.mod_pos

theorem real_pos_sum :
    real (sum (fun _ : HFin (pos a) => (1 : G.Integer))) = pos a := by
  rw [real_sum]; simp only [real_one]
  exact (show ∀ n : ℕˢ, hsum (fun _ : HFin n => 1) = n by
    intro n; standardize; simp; rw [← @Nat.card_eq_fintype_card _ (Fintype.ofFinite _)]; simp) (pos a)

theorem pos_sub_neg :
    sum (fun _ : HFin (pos a) => (1 : G.Integer)) -
    sum (fun _ : HFin (pos (-a)) => (1 : G.Integer)) = a := by
  apply real_inj
  rw [real_sub, real_pos_sum,real_pos_sum]
  unfold pos real; rw [Subring.coe_neg]; generalize (a : ℤˢ) = z
  standardize
  exact_mod_cast (show (z.toNat : ℤ) - (-z).toNat = z by omega)

end Integer
end OAI.NumberTheory.RankCircuits.NSA.Scale
