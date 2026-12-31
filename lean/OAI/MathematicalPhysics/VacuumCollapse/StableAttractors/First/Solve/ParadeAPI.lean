module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.EffDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear

/-!
# Using stationary labels
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

public section
noncomputable section

variable {n m : ℕ} {k : ℋ ℕ} {D : Set (X 4)} {x y : ℋ (X 4 → Frame)}

open Red
open scoped FastGear

lemma rate_anti (le : m ≤ n) : rate n ≤ rate m := by
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (add_le_add_left (Nat.cast_le.mpr le) _) (by norm_num))

lemma gentle_lower {g : Met} (h : Gentle g (rate n)) (le : m ≤ n) : Gentle g (rate m) := by
  obtain ⟨K, hk, μ, b, a⟩ := h
  exact ⟨K, hk, μ, ⟨b.1, b.2.trans (sub_le_sub_right (rate_anti le) _)⟩, a⟩

theorem Usable.lower {u : Frame} (h : Usable n u) (le : m ≤ n) : Usable m u :=
  { h with
    reg := h.reg.lower (Nat.cast_le.mpr (by unfold fee; omega))
    gentle := gentle_lower h.gentle (Nat.add_le_add_right le _)
    fuel := fun _ l r => h.fuel _ l (r.trans le) }

lemma Usable.has {u : Frame} (h : Usable n u) (k : ℕ) :
    Gear.Has k (10 * n + 50000) u := by
  apply (h.reg.has h.css.periodic).lower
  exact_mod_cast (show 10 * n + 50000 ≤ fee n by unfold fee; omega)

theorem Cyclic.has (h : Cyclic n k D x) (t : ℋ (X 4)) (ht : Ev (t ∈ D)) :
    Ev (Gear.Has k (10 * n + 50000) (x t)) := by
  evt [h.reg, ht] with a ht
  exact (a t ht).1

theorem Cyclic.lower (h : Cyclic n k D x) (le : m ≤ n) : Cyclic m k D x := by
  have l : 10 * (m : ℝ) + 50000 ≤ 10 * n + 50000 := by
    exact_mod_cast (show 10 * m + 50000 ≤ 10 * n + 50000 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · evt [h.reg] with a
    exact fun t ht => ⟨(a t ht).1.lower l, (a t ht).2⟩
  · evt [h.reg, h.cont] with a b
    exact b.lower (fun t ht => (a t ht).1) l
  · exact fun t ht => (h.err t ht).lower (add_le_add_left (Nat.cast_le.mpr le) _)
  · obtain ⟨K, u, z, p⟩ := h.parade
    refine ⟨K, u, z, { p with
      usable := fun s hs => (p.usable s hs).lower le
      cont := p.cont.lower (fun s hs => (p.usable s hs).has 1) l
      strip := ?_ }⟩
    exact fun t ht i s hs c => (p.strip t ht i s hs c).lower
      ((h.has t ht).mono fun a => (a.patch i).punc) ((p.usable s hs).has 0) l

theorem Closed.lower {k : ℕ} {x : X 4 → Frame}
    (h : Closed n k D x) (le : m ≤ n) : Closed m k D x := by
  have l : (m : ℝ) + 100 ≤ n + 100 := add_le_add_left (Nat.cast_le.mpr le) _
  exact ⟨fun t ht => ⟨(h.1 t ht).1.lower l, (h.1 t ht).2⟩,
    h.2.lower (fun t ht => (h.1 t ht).1) l⟩

/-- Frozen profile at any annulus. -/
theorem Cyclic.lim (h : Cyclic n k D x) (t : ℋ (X 4)) (ht : Ev (t ∈ D))
    (i : ℋ ℤ) :
    ∃ u : Frame, Usable n u ∧
      Gear.StripLim (10 * n + 50000) (Gear.scale (2 ^ i) (x t)) u := by
  obtain ⟨K, u, z, p⟩ := h.parade
  have e : Ev (z t i ∈ K) := by
    evt [p.labels, ht] with a ht
    exact (a t ht i).1
  obtain ⟨s, hs, c⟩ := exists_cv_mem p.compact e
  exact ⟨u s, p.usable s hs, p.strip t ht i s hs c⟩

theorem Cyclic.bounded (h : Cyclic n k D x) (t : ℋ (X 4)) (ht : Ev (t ∈ D)) :
    Gear.Bounded k (10 * n + 50000) (x t) := by
  refine Gear.bounded_of_strip (h.has t ht) fun i => ?_
  obtain ⟨u, b, l⟩ := h.lim t ht i
  exact ⟨u, b.has 0, l⟩

/-- Nearby exact cycles inherit the frozen profiles (thus are cyclic at lower level). -/
theorem Cyclic.of_close (h : Cyclic n k D x)
    (hk : Ev (0 < k))
    (le : 10 * m + 50000 ≤ n)
    (hy : Ev (Closed n k D y))
    (hc : ∀ t : ℋ (X 4), Ev (t ∈ D) → Gear.o k (n + 100) (y t - x t) 1) :
    Cyclic m k D y := by
  have l : 10 * (m : ℝ) + 50000 ≤ n + 100 := by
    exact_mod_cast (show 10 * m + 50000 ≤ n + 100 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · evt [hy]
    exact fun t ht => ⟨(hy.1 t ht).1.lower l, (hy.1 t ht).2.1⟩
  · evt [hy]
    exact hy.2.lower (fun t ht => (hy.1 t ht).1) l
  · intro t ht
    apply (Gear.pace_zero (Ev.all zero_le_one)).congr
    evt [hy, ht]
    exact (hy.1 t ht).2.2.symm
  · have h' := h.lower (show m ≤ n by omega)
    obtain ⟨K, u, z, p⟩ := h'.parade
    refine ⟨K, u, z, { p with strip := ?_ }⟩
    intro t ht i s hs c
    exact (p.strip t ht i s hs c).change
      ((h'.has t ht).mono fun a => (a.patch i).punc)
      ((p.usable s hs).has 0)
      ((((hc t ht).lower l).uloc hk).patch i |>.congr (Ev.all (Gear.scale_sub ..)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
