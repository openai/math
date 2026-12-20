module
public import OAI.NumberTheory.EllipticRank.Apex.Mist.Flux
public import OAI.NumberTheory.EllipticRank.Apex.Prism.Bins

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

open OAI.NumberTheory.RankCircuits Spectrum
open scoped Pointwise

variable {S : Scene} {a : Chart S ι} {T : Tint}

open Filter Topology

namespace Beacon
open Mist

variable (B : Beacon A a)

/-- Depth for reading literal input bit; makes vertical valuation target
range from two to four beats on assigned band. -/
def depth (i : A.Wire) := (2*beat) / B.T.minima i

namespace Good

variable {B} (g : B.Good)
include g

lemma base_pos (i : A.Wire) : 0 < B.T.minima i := by
  cases i
  · exact zero_lt_one
  · exact g.tint.δ_pos

lemma depth_pos (i : A.Wire) : 0 < B.depth i :=
  div_pos (mul_pos (by norm_num) beat_pos) (g.base_pos i)

def band (i : A.Wire) : Band :=
  ⟨B.T.minima i,2*B.T.minima i,g.base_pos i,by linarith [g.base_pos i]⟩

lemma depth_start (i : A.Wire) : B.depth i * (g.band i).a = 2*beat :=
  div_mul_cancel₀ _ (g.base_pos i).ne'

lemma depth_end (i : A.Wire) : B.depth i * (g.band i).b = 4*beat := by
  change _ * (2*(g.band i).a) = _
  rw [mul_left_comm,g.depth_start]; ring

lemma ell (i : A.Wire) : (g.band i).ell = Real.log 2 := by
  rw [Band.ell,band]
  dsimp
  rw [mul_div_cancel_right₀ _ (g.base_pos i).ne']

/-- Window for spectral tests on this input. -/
def area (d : ℝ) (i : A.Wire) := (frame a).slab (g.band i) ∩ halo (A.color i) d

lemma moment_limit (i : A.Wire) :
    Tendsto (fun d => (frame a).moment (g.area d i)) (𝓝[>] 0)
      (𝓝 (Real.log 2 * (A.color i).mass)) := by
  rw [← g.ell i]
  exact through_limit ..

variable {d : ℝ}

/-- Inputs, windows and base threshold for bank. -/
def desk (hd : 0 < d) : Desk (frame a) A.Wire B.G.Port where
  U := g.area d
  win i := ⟨((frame a).slab_cell (g.band i)).inter (halo_cell _ hd),
    g.band i,inter_subset_left⟩
  tag := B.G.mark
  d := 2*beat

lemma fits (hd : 0 < d) : B.J.Fits (g.desk hd) where
  cover s p hp := by
    obtain ⟨i,e,cone,r⟩ := g.cover s p hp
    exact ⟨i,e,r,halo_cover _ hd cone⟩
  low := g.low
  pos := mul_pos (by norm_num) beat_pos

end Good
end Beacon
end OAI.NumberTheory.EllipticRank.Apex
