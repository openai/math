module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RMap
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Rank limits with complete carrier

Simple bundle with the operations needed here; existence later from
the common RankLimit construction.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open Topology LocalLaw

structure Roll {ι : Type} (U : UFrame ι) (X : ι → Type)
    [∀ n, Lattice (X n)] [∀ n, BoundedOrder (X n)] [∀ n, Ranked (X n)] (c : ι → ℝ) where
  L : Type
  [lat : CompleteLattice L]
  [ranked : Ranked L]
  [ok : CutOK L]
  cls : BoundedLatticeHom (∀ n, X n) L
  onto : Function.Surjective cls
  limit (x) : Tendsto (fun n => c n * rk (x n)) U.f (𝓝 (rk (cls x)))

attribute [instance] Roll.lat Roll.ranked Roll.ok

class HasRoll : Prop where
  exists_roll {ι : Type} (U : UFrame ι) [U.CI]
    (X : ι → Type) [∀ n, Lattice (X n)] [∀ n, BoundedOrder (X n)] [∀ n, Ranked (X n)]
    (c : ι → ℝ) (b : ℝ)
    (hc : ∀ n, 0 < c n)
    (hz : ∀ n, rk (⊥ : X n) = 0)
    (hb : ∀ n, c n * rk (⊤ : X n) = b) :
    Nonempty (Roll U X c)

namespace Roll

variable {ι : Type} {U : UFrame ι}
  {X : ι → Type} [∀ n, Lattice (X n)] [∀ n, BoundedOrder (X n)] [∀ n, Ranked (X n)]
  {c : ι → ℝ} (R : Roll U X c)

lemma gaps (x y) :
    Tendsto (fun n => c n * gap (x n) (y n)) U.f
      (𝓝 (gap (R.cls x) (R.cls y))) := by
  simp only [gap,mul_sub,← map_inf]
  exact (R.limit x).sub (R.limit (x ⊓ y))

lemma mono {x y} (h : ∀ᶠ n in U.f, x n ≤ y n) : R.cls x ≤ R.cls y := by
  apply gap_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq (R.gaps x y) tendsto_const_nhds ?_
  filter_upwards [h] with n hn
  exact mul_eq_zero_of_right _ (gap_eq_zero.mpr hn)

lemma cong {x y} (h : ∀ᶠ n in U.f, x n = y n) : R.cls x = R.cls y :=
  le_antisymm (R.mono (h.mono fun _ e => e.le)) (R.mono (h.mono fun _ e => e.ge))

lemma inf_cls (x y) : R.cls x ⊓ R.cls y = R.cls (fun n => x n ⊓ y n) := (map_inf ..).symm
lemma sup_cls (x y) : R.cls x ⊔ R.cls y = R.cls (fun n => x n ⊔ y n) := (map_sup ..).symm
lemma bot_cls : ⊥ = R.cls (fun _ => ⊥) := (map_bot ..).symm
lemma top_cls : ⊤ = R.cls (fun _ => ⊤) := (map_top ..).symm

lemma compl {x y} (h : ∀ᶠ n in U.f, IsCompl (x n) (y n)) : IsCompl (R.cls x) (R.cls y) := by
  constructor
  · rw [disjoint_iff,R.inf_cls,R.bot_cls]
    exact R.cong (h.mono fun _ h => h.inf_eq_bot)
  · rw [codisjoint_iff,R.sup_cls,R.top_cls]
    exact R.cong (h.mono fun _ h => h.sup_eq_top)

def rep (x : R.L) := (R.onto x).choose

lemma val_rep (x) : R.cls (R.rep x) = x := (R.onto x).choose_spec

section
variable (t : ∀ n, RMap (X n))

private lemma adj (x y) :
    gap (R.cls fun n => (t n).img (x n)) (R.cls y) =
      gap (R.cls x) (R.cls fun n => (t n).pre (y n)) :=
  tendsto_nhds_unique_of_eventuallyEq (R.gaps ..) (R.gaps ..)
    (.of_forall fun n => congrArg (_ * ·) ((t n).gap_img ..))

def op : RMap R.L where
  img x := R.cls fun n => (t n).img (R.rep x n)
  pre x := R.cls fun n => (t n).pre (R.rep x n)
  img_le x := (R.mono (.of_forall fun n => (t n).img_le (R.rep x n))).trans (R.val_rep _).le
  gap_img x y := by
    simpa only [val_rep] using R.adj t (R.rep x) (R.rep y)

lemma img (x) : (R.op t).img (R.cls x) = R.cls fun n => (t n).img (x n) := by
  refine eq_of_forall_ge_iff fun y => ?_
  rw [(R.op t).gc]
  change R.cls x ≤ R.cls (fun n => (t n).pre (R.rep y n)) ↔ _
  rw [← gap_eq_zero, ← R.adj, val_rep, gap_eq_zero]

lemma pre (x) : (R.op t).pre (R.cls x) = R.cls fun n => (t n).pre (x n) := by
  refine eq_of_forall_le_iff fun y => ?_
  obtain ⟨y,rfl⟩ := R.onto y
  rw [← (R.op t).gc, img, ← gap_eq_zero, R.adj, gap_eq_zero]

lemma commute (s) (h : ∀ᶠ n in U.f, Commute (t n) (s n)) : Commute (R.op t) (R.op s) := by
  refine RMap.ext _ _ fun x => ?_
  obtain ⟨x,rfl⟩ := R.onto x
  rw [RMap.mul_img,RMap.mul_img,img,img,img,img]
  exact R.cong (h.mono fun n hn => congrArg (·.img (x n)) hn.eq)

end

variable {Y : ι → Type} [∀ n, Lattice (Y n)] [∀ n, BoundedOrder (Y n)] [∀ n, Ranked (Y n)]
    {d : ι → ℝ} (Q : Roll U Y d)

/-- A family of maps scaling gaps in box units. -/
structure Lift (_ : Roll U X c) (_ : Roll U Y d) where
  f (n) : LatticeHom (X n) (Y n)
  scale : ℝ
  comm (n) (x y) : d n * gap (f n x) (f n y) = scale * (c n * gap x y)

namespace Lift
variable {R Q} (p : R.Lift Q)

def app (x : R.L) := Q.cls fun n => p.f n (R.rep x n)

private lemma gap_cls (x y) :
    gap (Q.cls fun n => p.f n (x n)) (Q.cls fun n => p.f n (y n)) =
      p.scale * gap (R.cls x) (R.cls y) :=
  tendsto_nhds_unique_of_eventuallyEq (Q.gaps ..) ((R.gaps ..).const_mul _)
    (.of_forall fun n => p.comm n _ _)

lemma app_cls (x) : p.app (R.cls x) = Q.cls fun n => p.f n (x n) := by
  apply le_antisymm <;> rw [← gap_eq_zero, app, p.gap_cls, R.val_rep, gap_self, mul_zero]

def lift : LatticeHom R.L Q.L where
  toFun := p.app
  map_sup' x y := by
    obtain ⟨x,rfl⟩ := R.onto x
    obtain ⟨y,rfl⟩ := R.onto y
    rw [R.sup_cls, p.app_cls, p.app_cls,p.app_cls,Q.sup_cls]
    simp only [map_sup]
  map_inf' x y := by
    obtain ⟨x,rfl⟩ := R.onto x
    obtain ⟨y,rfl⟩ := R.onto y
    rw [R.inf_cls, p.app_cls, p.app_cls,p.app_cls,Q.inf_cls]
    simp only [map_inf]

lemma lift_cls (x) : p.lift (R.cls x) = Q.cls fun n => p.f n (x n) := p.app_cls x

lemma gaps (x y) : gap (p.lift x) (p.lift y) = p.scale * gap x y := by
  obtain ⟨x,rfl⟩ := R.onto x
  obtain ⟨y,rfl⟩ := R.onto y
  rw [p.lift_cls,p.lift_cls,p.gap_cls]

end Lift
end Roll

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
