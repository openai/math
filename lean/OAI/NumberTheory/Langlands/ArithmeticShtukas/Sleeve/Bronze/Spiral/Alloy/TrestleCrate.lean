module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Inlet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Pole.OnAir

/-! # Center a crate at a mark post -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze.Spiral

namespace Alloy

open Supply PIT DG Probe

variable {a : b.Spiral} {p : b.Socket} (r : a.Alloy p) (w : Width)

open Shuttle

omit [WaterLaw] [MintLaw] [RoofLaw] [PricingAPI] in
private lemma white {F : Face} {x : Qty} (s : F.supports x) (p : ∀ c ∈ F, 0 < x c) :
    F.White x := by
  refine ⟨s, fun c => ?_, fun n hn => ?_⟩
  · by_cases h : c ∈ F
    · exact (p c h).le
    · exact (s c h).symm.le
  · obtain ⟨⟨n, k⟩, q, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨k, p _ q⟩

lemma crate (u : ℚ) :
    ∃ B : Crate b.t.fx,
      (∀ v, B.inside v.grain.width → (r.cart w).HotX v (r.packet w u)) ∧
      (u = a.t → B.inside (b.o.X.width (-a.s))) := by
  let x := b.o.X.width (-a.s+a.t-u)
  let y := b.o.X.width u
  let e := (b.o.strait a.τ.a).left
  let g := b.o.threshold a.τ.a
  have scale : e.bound = (g : ℝ) := b.o.strait_bound _
  have gap : 0 < g := (a.ready p).threshold_pos (a.aperture p)
  let lo (c : Col) := if c = e.hub then g else 0
  have op : Open e (x + y) := by
    dsimp only [x, y]
    rw [← b.o.X.width_add, sub_add_cancel]
    rw [b.o.X.width_add]
    exact r.cool.mark
  have clear c (hc : c ∈ b.t.fx) : lo c - y c < x c := by
    apply sub_lt_iff_lt_add.mpr
    dsimp only [lo]
    split
    · rename_i eq
      subst c
      exact Rat.cast_lt.mp (scale.symm.trans_lt op.1.2)
    · exact op.2 c hc
  have top c := lt_add_of_pos_right (x c) (show (0:ℚ) < 1 by decide)
  refine ⟨⟨_, _, fun c h => (clear c h).trans (top c)⟩, ?_, ?_⟩
  · intro v hv
    have low c (hc : c ∈ b.t.fx) : lo c < v.grain.width c + y c :=
      sub_lt_iff_lt_add.mp (hv c hc).1
    have pos c (hc : c ∈ b.t.fx) : 0 < v.grain.width c + y c := by
      apply lt_of_le_of_lt _ (low c hc)
      dsimp only [lo]
      split
      · exact gap.le
      · exact le_rfl
    change Open e (v.grain.width + (r.DX.sheet u).tag.width)
    rw [r.DX.toPole.tag]
    refine ⟨⟨white ?_ pos, ?_⟩, pos⟩
    · intro c h
      rw [Pi.add_apply, v.grown.width.supports _ h, zero_add]
      exact b.o.X.supports _ _ h
    · have m : e.hub ∈ b.t.fx := by
        rw [show e.hub = _ from (a.ready p).hub_left a.τ.a]
        exact b.o.X.hub.property
      rw [scale]
      apply Rat.cast_lt.mpr
      simpa [lo] using low e.hub m
  · intro h c hc
    have eq : b.o.X.width (-a.s) = x := by
      dsimp only [x]; rw [h, add_sub_cancel_right]
    rw [eq]
    exact ⟨clear c hc, top c⟩
