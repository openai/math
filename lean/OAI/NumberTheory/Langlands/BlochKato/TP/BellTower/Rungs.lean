module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLattice.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.BellTower.Lake
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone
import Mathlib.Data.PNat.Basic

/-!
# On a bell tower, matching a pro-lattice to finite gauges
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace BellTower

variable {E : Point}

open Set

structure Rungs (T : BellTower E) (A : ProLattice E T.Full) (low : T.Banks) : Prop where
  stone (m) [NeZero m] : E.Stone (T.V m)
  onto (m) [NeZero m] : Function.Surjective (T.proj m)
  ker (m) [NeZero m] (x : T.Full) : T.proj m x = 0 ↔ ∃ y, x = m • y
  compact (m) [NeZero m] {r} (hr : 1 ≤ r) : E.Compact (low m r)
  ball {r} (hr : 1 ≤ r) : A.ball r = T.lake low r
  image (m) [NeZero m] {r} (hr : 1 ≤ r) : T.proj m '' A.ball r = low m r

namespace Rungs

variable {T U : BellTower E} {A : ProLattice E T.Full} {B : ProLattice E U.Full}
  {low : T.Banks} {dst : U.Banks}
  (o : T.Rungs A low)
include o

theorem proj (m) [NeZero m] {r} (hr : 1 ≤ r) {x} (hx : x ∈ A.ball r) :
    T.proj m x ∈ low m r := by
  rw [← o.image _ hr]
  exact ⟨x,hx,rfl⟩

theorem red {m n} [NeZero m] [NeZero n] (d : m ∣ n) {r} (hr : 1 ≤ r) :
    MapsTo (T.red d) (low n r) (low m r) := by
  rw [← o.image n hr]
  rintro _ ⟨x,h,rfl⟩
  rw [red_proj]
  exact o.proj _ hr h

theorem ball_compact {r} (hr : 1 ≤ r) : E.Compact (A.ball r) := by
  have : A.ball r = ⋂ m, ⋂ _ : NeZero m, T.proj m ⁻¹' low m r := by
    rw [o.ball hr]
    ext
    simp [lake]
  rw [this]
  exact A.stone.iInter fun _ => A.stone.iInter fun _ =>
    A.stone.preimage (o.stone _) (E.equivar_linearMap _) (o.compact _ hr)

/-- Pointwise-cost criterion for estimating a pulse given all reductions. -/
theorem force {r c} (hr : 1 ≤ r) {x : T.Full}
    (h : ∀ m [NeZero m], E.Force c (fun g => g • T.proj m x ∈ low m r)) :
    E.Force c (fun g => g • x ∈ A.ball r) := by
  let p (m : ℕ+) := T.proj m ⁻¹' low m r
  have dstep (m n : ℕ+) (d : (m : ℕ) ∣ n) : p n ⊆ p m := by
    intro y hy
    have : T.red d (T.proj n y) ∈ low m r := o.red d hr hy
    rwa [red_proj] at this
  have dp : Directed (· ⊇ ·) p :=
    fun m n => ⟨m*n, dstep _ _ (dvd_mul_right ..), dstep _ _ (dvd_mul_left ..)⟩
  have cp m : E.Compact (p m) :=
    A.stone.preimage (o.stone _) (E.equivar_linearMap _) (o.compact _ hr)
  have sub : (⋂ m, p m) ⊆ A.ball r := by
    rw [o.ball hr]
    exact fun y hy m _ => mem_iInter.mp hy ⟨m,NeZero.pos m⟩

  refine ⟨(h 1).1, ?_⟩
  rw [← E.h_orbit]
  refine (E.h_mono Subset.rfl sub).trans ?_
  rw [A.stone.h_iInter dp cp]
  refine iSup_le fun m => ?_
  rw [E.h_orbit]
  have : E.Force c (fun g => g • x ∈ p m) := (h m).imp fun g hg => by
    change T.proj m (g • x) ∈ low m r
    rwa [E.equivar_linearMap _ g x]
  exact this.2

theorem bound (b : U.Rungs B dst) {f} (hf : T.Compat U f)
    {k c : ℝ} (hk : 1 ≤ k)
    (h : ∀ m [NeZero m] {r : ℝ}, 1 ≤ r → ∀ {x}, x ∈ low m r →
      E.Force c (fun g => g • f m x ∈ dst m (k*r))) :
    A.Bound B (T.map U f) k c := by
  intro r hr
  refine Point.Force.h_le fun x hx =>
    (b.force (one_le_mul_of_one_le_of_one_le hk hr)
      (x := T.map U f x) (c := c) ?_).imp fun g hg => ?_
  · intro m _
    rw [hf.proj_map]
    exact h _ hr (o.proj _ hr hx)
  · change T.map U f (g • x) ∈ B.ball (k*r)
    rwa [E.equivar_linearMap _ g x]

end Rungs
end BellTower

end OAI.NumberTheory.Langlands.BlochKato.TP
