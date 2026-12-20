module
public import OAI.NumberTheory.EllipticRank.Particle.Game
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Particle

open OAI.NumberTheory.RankCircuits.NSA
open Finset
open scoped Classical

namespace Game

variable (g : Game)

abbrev S := Fin (g.R^2)
abbrev Torus := ZMod (g.R^3)
abbrev V := g.Torus × g.Torus

theorem card_S : Fintype.card g.S = g.R^2 := Fintype.card_fin _

theorem card_V : Fintype.card g.V = g.R^6 := by
  rw [Fintype.card_prod,ZMod.card]
  ring

private theorem inject {z : ℤ} (h : (z : g.Torus) = 0) (hz : |z| < (g.R:ℤ)^3) :
    z = 0 := by
  have d := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h
  by_contra e
  exact hz.not_ge (by simpa using Int.le_of_dvd (abs_pos.mpr e) (show ((g.R^3 : ℕ) : ℤ) ∣ |z| by simpa using d))

def slot (i : g.I) : ℤ := ((Fintype.equivFin g.I) i).val

private theorem slot_inj : Function.Injective g.slot :=
  fun _ _ h => (Fintype.equivFin g.I).injective (Fin.ext (Int.ofNat_inj.mp h))

private theorem slot_bound i j : |g.slot i - g.slot j| < (g.R : ℤ) := by
  have := g.ok.many
  unfold slot; rw [abs_lt]; omega

private theorem torus_inj : Function.Injective (fun i => (g.slot i : g.Torus)) := by
  intro i j h
  refine g.slot_inj (sub_eq_zero.mp (g.inject ?_ ?_))
  · rw [Int.cast_sub, sub_eq_zero]
    exact h
  · exact (g.slot_bound ..).trans_le (le_self_pow₀ (by have := g.ok.two; omega) (by decide))

/-- Visit each vertex at task i once as line varies (fixed slope). -/
def visit (b : g.S) (i : g.I) : Equiv.Perm g.V :=
  Equiv.addRight ((g.slot i : g.Torus), (b.val : g.Torus) * (g.slot i : g.Torus))

def line (b : g.S) (u : g.V) (i : g.I) : g.V := g.visit b i u

theorem line_inj b u : Function.Injective (g.line b u) :=
  fun _ _ h => g.torus_inj (add_left_cancel (congrArg Prod.fst h))

def ray (v : g.V) (i) (b) := g.line b ((g.visit b i).symm v)

theorem ray_inj v i b : Function.Injective (g.ray v i b) := g.line_inj ..

@[simp] theorem ray_at v i b : g.ray v i b i = v := Equiv.apply_symm_apply ..

private theorem ray_eq (v : g.V) (i b j) :
    g.ray v i b j =
      (v.1 + (g.slot j - g.slot i),
       v.2 + (b.val : g.Torus) * (g.slot j - g.slot i)) := by
  simp [ray,line,visit,Prod.ext_iff]
  constructor <;> ring

theorem incident (v : g.V) (i) {b b'} (hne : b ≠ b') {j k}
    (h : g.ray v i b j = g.ray v i b' k) :
    g.ray v i b j = v := by
  simp only [ray_eq, Prod.mk.injEq, add_right_inj] at h
  have : j = k := g.torus_inj (sub_left_inj.mp h.1)
  subst k
  have e : ((b.val:ℤ)-b'.val) * (g.slot j - g.slot i) = 0 := by
    apply g.inject
    · push_cast
      rw [sub_mul,sub_eq_zero]
      exact h.2
    · have : |(b.val:ℤ) - b'.val| < ((g.R^2 : ℕ) : ℤ) := by rw [abs_lt]; omega
      rw [abs_mul,pow_succ (g.R : ℤ) 2]
      exact mul_lt_mul'' (by simpa using this) (g.slot_bound ..) (abs_nonneg _) (abs_nonneg _)
  have d := (mul_eq_zero.mp e).resolve_left (by intro hz; apply hne; exact Fin.ext (by omega))
  rw [g.slot_inj (sub_eq_zero.mp d), ray_at]
