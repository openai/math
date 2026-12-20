module

public import OAI.NumberTheory.EllipticRank.Ambient.Drum
public import OAI.NumberTheory.EllipticRank.Ambient.Budget
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Dense.Canopy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

namespace Pitch

open NSA Growth ScaleSeq
open Geo (N0)
open StageSize (rolls)

@[trop_unfold] abbrev N := EjN 75
@[trop_unfold] abbrev n := QN 1000000000
def k := logUnit n * rolls

theorem log_unit (x : ℕˢ) :
    x - 1 ≤ (logUnit x : ℝˢ) * hlog 2 ∧ (logUnit x : ℝˢ) * hlog 2 ≤ x := by
  standardize
  have a := Nat.floor_le (show (0:ℝ) ≤ x / Real.log 2 by positivity)
  have b := Nat.lt_floor_add_one ((x:ℝ)/Real.log 2)
  constructor <;> lcash

def W := (k : ℝˢ) * hlog 2 / n

theorem offset :
    (rolls : ℝˢ) / 2 ≤ W ∧ W ≤ rolls := by
  have a : 2 ≤ (n : ℝˢ) := by trop
  unfold W k
  constructor <;> lcash [log_unit n]

theorem width : 1 ≤ W ∧ W ≤ Drum.G := by trop [offset]

@[trop_unfold] abbrev bell := Ej 20
abbrev env := Geo.env bell

abbrev d := ★[e := env](e.d)
abbrev s := ★[e := env](e.s)
abbrev z := ★[e := env](e.zmin)
abbrev M := ★[e := env](e.M)
abbrev eps := ★[e := env](e.eps)

@[local trop_trigger hnatCast]
theorem dtr : (d : ℝˢ) = Geo.ballast := congrArg hnatCast (Geo.env_ballast bell)

theorem str : 0 < s ∧ hlog s = - (N0 : ℝˢ)^40 := by
  unfold s
  rw [Geo.env_s (Ej 20)]
  constructor <;> lcash

theorem ztr : 0 < z ∧ hlog z = bell := by
  unfold z
  unfold bell
  rw [Geo.env_zmin (Ej 20)]
  constructor <;> lcash

theorem Mtr : 0 < M ∧ hlog M = bell^20 := by
  unfold M
  unfold bell
  rw [Geo.env_M (Ej 20)]
  constructor <;> lcash

theorem epstr : 0 < eps ∧ hlog eps = -bell^30 := by
  unfold eps
  unfold bell
  rw [Geo.env_eps (Ej 20)]
  constructor <;> lcash

theorem H_s : Drum.H^10000 ≤ s⁻¹ := by
  have : s⁻¹ = hexp ((N0 : ℝˢ)^40) := by lcash [str]
  rw [this]; exact Drum.gap

theorem s_z : s⁻¹^1000 ≤ z := by
  have : 1000 * (N0 : ℝˢ)^40 ≤ bell := by trop
  lcash [str,ztr]

theorem z_M : z ≤ M := by
  have : bell ≤ bell^20 := by trop
  lcash [ztr,Mtr]

theorem M_eps : M^(100000 * d) ≤ eps⁻¹ := by
  have : (100000 * (d : ℝˢ)) * bell^20 ≤ bell^30 := by trop
  lcash [Mtr,epstr]

theorem eps_N : hlog eps⁻¹ ^ 10000 ≤ N := by
  have : hlog eps⁻¹ = bell^30 := by lcash [epstr]
  rw [this]; trop

structure On (x : Hy Gate.Dial) : Prop where
  env : ★(x.toEnv) = env
  drum : Drum.On ★(x.I)
  N : ★(x.N) = N
  n : ★(x.n) = n
  k : ★(x.k) = k

theorem On.width {x} (h : On x) : ★(x.width) = W := by
  unfold W
  rw [←h.n,←h.k]
  standardize; rfl

theorem start : ∃ x, On x := by
  obtain ⟨i,hi⟩ := Drum.start
  suffices ∃ x : Hy Gate.Dial, ★(x.toEnv) = env ∧ ★(x.I) = i ∧
      ★(x.N) = N ∧ ★(x.n) = n ∧ ★(x.k) = k by
    obtain ⟨x,a,b,c,d',e⟩ := this
    exact ⟨x,a,b.symm ▸ hi,c,d',e⟩
  have G := hi.2.2.1
  have a0 : 1000000 ≤ (d : ℝˢ) := by rw [dtr]; trop
  have a1 := str.1
  have a2 := epstr.1
  have a3 : (d : ℝˢ)^10000 ≤ N := by trop
  have a4 : ((★(i.G) : ℕˢ) : ℝˢ)^10000 ≤ N := by rw [G]; trop
  have a5 := eps_N
  have a6 : (N : ℝˢ)^10000 ≤ n := by trop
  have a7 : (n : ℝˢ) ≤ ★(i.H) := by rw [hi.h]; trop [Drum.large]
  have a8 : ★(i.H)^10000 ≤ s⁻¹ := by rw [hi.h]; exact H_s
  have a9 := s_z
  have a10 := z_M
  have a11 := M_eps
  have a12 : 1 ≤ (k : ℝˢ) * hlog 2 / n := width.1
  have a13 : (k : ℝˢ) * hlog 2 / n ≤ ★(i.G) := by rw [G]; exact width.2
  unfold d s z M eps at *
  standardize with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  exact ⟨⟨_,_,_,_,_,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩,rfl,rfl,rfl,rfl,rfl⟩

end Pitch
end OAI.NumberTheory.EllipticRank.Casting
