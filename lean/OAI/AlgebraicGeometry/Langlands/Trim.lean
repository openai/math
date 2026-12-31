module
import Mathlib.LinearAlgebra.FreeModule.PID
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.TrCurve.Shelf

/-!
Exact-step criterion for soundness, and its preservation by tests.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands
@[expose] public section

namespace EtaleTheory.Tower

variable {ℓ : ℕ} {T : Tower ℓ}
open Function (Surjective)

/-- Exact-step criterion. -/
structure Trim (T : Tower ℓ) : Prop where
  finite : T.FiniteLevels
  surj (n) : Surjective (T.step n)
  ker (n) : Function.Exact ((ℓ^(n+1) : ℕ) • ·) (T.step n)
  tidy (n) : Function.Exact ((ℓ^(n+1) : ℕ) • ·) (fun x : T.obj (n+1) => ℓ • x)

namespace Trim

theorem surj_lim (h : T.Trim) (n) : Surjective (T.π n) := by
  obtain ⟨m,e,H⟩ := h.finite.stable n
  have hdrop (k) (e : n ≤ k) : Surjective (T.drop e) := by
    induction k, e using Nat.le_induction with
    | base =>
      rw [drop_self]
      exact Function.surjective_id
    | succ k e ih =>
      rw [drop_succ T e]
      exact ih.comp (h.surj _)
  intro x
  obtain ⟨y,rfl⟩ := hdrop _ e x
  exact H y

theorem ker_lim (h : T.Trim) (n) (x : T.lim) (hx : x.val n = 0) :
    ∃ y, (ℓ ^ (n+1) : ℕ) • y = x := by
  have (k : ℕ) : ∃ y, (ℓ^(n+1) : ℕ) • y = x.val k := by
    rcases le_total k n with le|le
    · exact ⟨0, by rw [smul_zero, ← x.drop le, hx, map_zero]⟩
    induction k, le using Nat.le_induction with
    | base => exact ⟨0, by rw [smul_zero,hx]⟩
    | succ k le ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,rfl⟩ := h.surj _ y
      obtain ⟨t,ht⟩ := (h.ker k (x.val _ - (ℓ^(n+1) : ℕ) • z)).mp (by
        rw [map_sub, map_nsmul, x.compat, hy, sub_self])
      beta_reduce at ht
      refine ⟨(ℓ^(k-n) : ℕ) • t + z, ?_⟩
      rw [smul_add, ← mul_smul, ← pow_add, show n+1+(k-n) = k+1 by omega,
        ht, sub_add_cancel]
  choose y hy using this
  obtain ⟨z,hz⟩ := h.finite.cluster y
  refine ⟨z, lim.ext' fun k => ?_⟩
  obtain ⟨m,e,he⟩ := hz k
  rw [lim.nsmul_val, ← he, ← map_nsmul, hy, x.drop]

variable [Fact ℓ.Prime]

theorem fg (h : T.Trim) : T.FG := by
  rw [fg_iff]
  let u := modLift ℓ 1 (T.killed 0) (T.π 0)
  have := h.finite 0
  apply Finite.of_injective u
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y,rfl⟩ := mod_surjective ℓ _ _ x
  exact (mod_zero _ _ _ _).mpr (h.ker_lim 0 y hx)

theorem torsionFree (h : T.Trim) : Module.IsTorsionFree ℤ_[ℓ] T.lim := by
  have cancel (x : T.lim) (e : ℓ • x = 0) : x = 0 := by
    refine lim.ext' fun n => ?_
    have hh : ℓ • x.val (n+1) = 0 := by rw [← lim.nsmul_val, e]; rfl
    exact (x.compat n).symm.trans ((h.ker n _).mpr ((h.tidy n _).mp hh))
  have : Module.IsTorsionFree ℤ_[ℓ] T.Q := .trans ℚ_[ℓ]
  refine Function.Injective.moduleIsTorsionFree T.of ?_ (map_smul T.of)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n,hn⟩ := (of_eq_zero _).mp hx
  clear hx
  induction n with
  | zero => rwa [pow_zero,one_smul] at hn
  | succ n ih =>
    rw [pow_succ',mul_smul] at hn
    exact ih (cancel _ hn)

theorem sound (h : T.Trim) : T.Sound :=
  letI := h.fg.module
  letI := h.torsionFree
  ⟨inferInstance, inferInstance, h.surj_lim, h.ker_lim⟩

end Trim

theorem Sound.trim [Fact ℓ.Prime] (h : T.Sound) : T.Trim where
  finite := h.finiteLevels
  surj n x := by
    obtain ⟨y,rfl⟩ := h.surj _ x
    exact ⟨_, y.compat n⟩
  ker n x := by
    constructor
    · obtain ⟨y,rfl⟩ := h.surj _ x
      rw [π_apply, y.compat]
      intro hx
      obtain ⟨z,rfl⟩ := h.ker n _ hx
      exact ⟨_,(lim.nsmul_val _ _ _).symm⟩
    · rintro ⟨_,rfl⟩
      beta_reduce
      rw [map_nsmul, T.killed]
  tidy n x := by
    constructor
    · obtain ⟨y,rfl⟩ := h.surj _ x
      intro hx
      obtain ⟨z,hz⟩ := h.ker (n+1) (ℓ • y) (by rw [lim.nsmul_val]; exact hx)
      have := h.free
      have : IsAddTorsionFree T.lim := .of_isTorsionFree ℤ_[ℓ] _
      rw [pow_succ', mul_smul, nsmul_right_inj (Fact.out : ℓ.Prime).ne_zero] at hz
      subst y
      exact ⟨_,(lim.nsmul_val _ _ _).symm⟩
    · rintro ⟨_,rfl⟩
      beta_reduce
      rw [← mul_smul, ← pow_succ', T.killed]

end EtaleTheory.Tower

namespace TrCurve

open EtaleTheory
variable {ℓ : ℕ} {S : Site} {X : Spc}

abbrev Liss (A : Adic ℓ S X) : Prop := ∀ n, (A.obj n).FinLisse

variable {A : Adic ℓ S X}

def Liss.level (l : Liss A) (n : ℕ) : Entry ℓ S X :=
  ⟨A.obj n, l n, n+1, A.killed n⟩

abbrev Liss.step (l : Liss A) (n : ℕ) : (l.level (n+1)).F.Hom (l.level n).F := A.step n
abbrev Liss.app (l : Liss A) (a : A.Hom A) (n : ℕ) : (l.level n).F.Hom (l.level n).F :=
  a.app n

namespace Test
variable (T : Test ℓ S X) (l : Liss A)

def tower (l : Liss A) : Tower ℓ where
  obj n := T.V (l.level n)
  step n := T.map (A.step n)
  killed _ := T.killed

def twist (a : A.Hom A) : (T.tower l).Hom (T.tower l) where
  app n := (T.map (l.app a n)).comp (T.op (l.level n))
  comm n x := by
    have congr := congrArg T.map (show (l.step n).comp (l.app a _) =
      (l.app a n).comp (l.step n) from a.comm n)
    rw [T.comp,T.comp] at congr
    change T.map (l.step n) (T.map (l.app a _) (T.op _ x)) =
      T.map (l.app a n) (T.op _ (T.map (l.step n) x))
    erw [T.natural]
    exact DFunLike.congr_fun congr _

set_option backward.isDefEq.respectTransparency.types false in
theorem sound [Fact ℓ.Prime] (h : S.PathBase X) {p : S.Pt X}
    (hs : (A.pt p).Sound) : (T.tower l).Sound := by
  apply Tower.Trim.sound
  let C := shelf ℓ p
  let E := T.exactOp h p
  let f (n : ℕ) := Entry.atPoint p (l.step n)
  have ef (n : ℕ) : ⇑(E.map (f n)) = ⇑((T.tower l).step n) :=
    funext fun x => T.exactOp_at h p _ x
  constructor
  · exact fun _ => T.finite _
  · intro n
    rw [← ef n]
    exact E.map_surj _ (hs.trim.surj n)
  · intro n
    have q := E.map_exact ((ℓ^(n+1) : ℕ) • C.id (l.level (n+1))) (f n) (hs.trim.ker n)
    rw [ef, map_nsmul, E.map_id] at q
    exact q
  · intro n
    have q := E.map_exact ((ℓ^(n+1) : ℕ) • C.id (l.level (n+1))) (ℓ • C.id _) (hs.trim.tidy n)
    rw [map_nsmul, map_nsmul, E.map_id] at q
    exact q

end Test
end TrCurve
end
end OAI.AlgebraicGeometry.Langlands
