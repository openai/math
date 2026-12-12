module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.OrbitBasis
public import OAI.AlgebraicGeometry.ZilberPink.Jet.Orbit.Shift

/-!
# Depth and spacing
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Grid
open Nonstandard Period Matrix
open scoped Matrix.Norms.Elementwise

namespace Orbit
open Availability
open Band

section

variable [M : World] [Arith M] [LevelKit M] {k δ : ★ ℝ}

lemma lg_depth (k : ★ ℝ) (n : ★ ℕ) :
    lg k (2 ^ n) = level (sLog k) n := by
  rw [lg,level_apply,digitCost,
    ← RealAPI.rpow_ncast,abs_of_pos (RealAPI.rpow_pos_of_pos (by norm_num) _),
    RealAPI.log_rpow (by norm_num),coeNR,coeZR,coeNZ, ← IsScalarTower.algebraMap_apply]

omit [LevelKit M] in
lemma lg_lt (h : Huge k) {x y : ★ ℝ} (hx : 0 < y) (e : lg k x < lg k y) :
    x < y := by
  by_contra! g
  exact e.not_ge (lg_mono h hx.ne' (by simpa [abs_of_pos hx, abs_of_pos (hx.trans_le g)]))

lemma depth (h : Huge k) (d : 0 < st δ) {q : ★ ℕ} (b : Standard q) :
    ∃ m : ★ ℕ, 0 < level (sLog k) m ∧ 2 ^ (m*q) < k ^ δ := by
  obtain ⟨n,rfl⟩ := b
  have l := limited_of_st_ne_zero d.ne'
  have u : 0 < st δ / (n+1) := by positivity
  have t : n * (st δ / (n+1)) < st δ := by
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [d])
  have g : (0 : ★ ℝ) < realEmbed (st δ / (n+1)) := by
    rw [← map_zero realEmbed]; exact realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective u
  obtain ⟨J,a,b⟩ := exists_levels h.log (trim_mono g.le)
  have e : level (sLog k) J.len = realEmbed (st δ / (n+1)) := by
    rw [J.len_int,map_sub]
    change J.right _ - J.left _ = _
    rw [b,a,trim_real,map_zero,sub_zero]
  refine ⟨J.len,e.trans_gt g,lg_lt h (RealAPI.rpow_pos_of_pos h.pos _) ?_⟩
  rw [lg_depth,lg_rpow_self h,trim_of_limited l,mul_comm,coeNZ,map_mul,map_natCast,
    ← nsmul_eq_mul,map_nsmul, ← coeNZ,e,nsmul_eq_mul, ← map_natCast realEmbed, ← map_mul]
  exact realEmbed.monotone'.strictMono_of_injective realEmbed.toRingHom.injective t

lemma covers (h : Huge k) {D : ★ ℝ} (p : Poly k D) :
    ∃ reach, Limited reach ∧ ∀ {J K T : Band}, J.Split K T →
      reach < J.right (sLog k) - K.right (sLog k) →
        D ≤ 2 ^ (J.len - K.len) := by
  obtain ⟨n,e⟩ := p
  refine ⟨n,Limited.natCast _,fun {J K T} s w =>
    le_trans e (lg_lt h ?_ ?_).le⟩
  · rw [← RealAPI.rpow_ncast]; exact RealAPI.rpow_pos_of_pos (by norm_num) _
  · rw [lg_depth, ← RealAPI.rpow_natCast,lg_rpow_self h,trim_natCast]
    rw [s.len,add_tsub_cancel_left,T.len_int,s.2.2, ← s.2.1,map_sub]
    exact w

end

theorem allowance_poly : ∀ᵂ M, ∀ {k x : ★ ℝ} {q : ★ ℕ}, Huge k → Standard q →
    0 ≤ x → Poly k x → Poly k ☆(MumfordTate.allowance q x) := by
  eventually M =>
  rintro k x _ h ⟨n,rfl⟩ x0 px
  let q : ★ ℕ := n
  have e : ☆(MumfordTate.allowance q x) =
      (2 + q + x) ^ ((q + 2)^4) := by
    transfer
    exact rfl
  change Poly k ☆(MumfordTate.allowance q x)
  rw [e]
  have r : (q + 2)^4 = ((↑((n+2)^4 : ℕ) : ★ ℕ)) := by simp [q]
  rw [r]
  unfold q
  rw [coeNR,map_natCast, ← RealAPI.rpow_ncast, coeNR, map_natCast, RealAPI.rpow_natCast]
  have p := ((Limited.ofNat 2).add (Limited.natCast n)).poly h
  exact (p.add px h).pow (by positivity) ((n+2)^4) h

end Orbit
end OAI.AlgebraicGeometry.ZilberPink.Jet
