module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner.Chart.Triangle
import Mathlib.Tactic.Linarith

/-!
# Corner: detection on a square grid

Suppose all joint readouts vanish through a given total width,
with centers in a well-separated grid. To detect vectors of
strictly bounded total frequency, advance a vanishing threshold in x
using total frequency to truncate in y, and unary interpolation to detect.
Then apply to the key identity u−v=w of three-direction
interpolation: x-readouts of u, y of v and diagonal of w agree
at grid centers via an additive family. Line contact makes
all joint readouts of the discrepancy vanish.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner

variable {A : Type} [CommRing A] {ℓ : Lens A} {ι : Type} [Fintype ι] {c : ι → A}
local notation "q" => (Fintype.card ι : ℝ)

theorem Window.detect (W : Window ℓ) (apart : ℓ.apart c)
    {x : ℕ} {t : ℝ} (nt : 0 ≤ t) (fit : q * t ≤ aperture x)
    {v} (low : v ∈ (W.P.cut x).low (q*t)) (z : ∀ i, W.P.read x (c i) t v = 0) :
    v = 0 :=
  (W.j.interpolate apart nt fit (fun _ => 0) (fun _ => Submodule.zero_mem _)).unique
    ⟨low,z⟩ ⟨Submodule.zero_mem _,fun _ => map_zero _⟩

variable {W : Window ℓ}


namespace Chart
open Sweep
variable (C : Chart W)
local notation "X" => W.P.cut C.x
local notation "Y" => W.P.cut C.y
local notation "Rx" => W.P.read C.x
local notation "Ry" => W.P.read C.y

variable [Nonempty ι]

theorem detect (apart : ℓ.apart c)
    {r e : ℝ} (nr : 0 ≤ r) (rx : q * r ≤ aperture C.x) (ry : q * r ≤ aperture C.y)
    (lt : e < q * r)
    {v} (b : v ∈ C.B e)
    (z : ∀ (i j : ι) (s t : ℝ), 0 ≤ s → 0 ≤ t → s+t ≤ r →
      Rx (c i) s (Ry (c j) t v) = 0) :
    v = 0 := by
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let P := fun s => ∀ i, Rx (c i) s v = 0
  refine W.detect apart nr rx (C.sx.low_mono lt.le (C.low_x b)) ?_
  refine splitSteps (P:=fun s t => P s → P t) nr (div_pos (sub_pos.mpr lt) qp) ?_
    (fun _ _ _ _ h k hs => k (h hs)) (fun _ => (W.j.sweep _ _).bot_apply le_rfl v)
  intro s t ns st tr gap h i
  have nt := ns.trans st
  have rt := sub_nonneg.mpr tr
  have low : v ∈ (Y).low (q*(r-t)) := by
    rw [← rest_zero]
    apply W.detect apart ns ((mul_le_mul_of_nonneg_left (st.trans tr) qp.le).trans rx)
    · exact mem_below.mp (C.cc.below_symm b) _ _ (by linarith only [(lt_div_iff₀ qp).mp gap])
    · intro j
      erw [← ((C.compat (c j) 0).symm.rest _).comm,h,map_zero]
  apply W.detect apart rt ((mul_le_mul_of_nonneg_left (sub_le_self _ nt) qp.le).trans ry)
    (((C.compat (c i) 0).atCut t).low low)
  intro j
  rw [← ((C.compat _ _).atCut t).comm]
  exact z i j _ _ nt rt (by linarith only)

/-- Interpolation in three directions forces a relation. -/
theorem relation [Sub ι] (apart : ℓ.apart c) (close : ∀ i j, ℓ.ge (c i - (c (i-j) + c j)) 1)
    {r e : ℝ} (nr : ℓ.depth ≤ r)
    (rx : q * r ≤ aperture C.x) (ry : q * r ≤ aperture C.y)
    (lt : e < q * (r - ℓ.depth)) (room : e ≤ aperture C.y - aperture C.x)
    {F : ι → W.V} (sub : ∀ i j, F (i-j) = F i - F j) (bf : ∀ i, F i ∈ C.B e)
    {u v w} (bu : u ∈ C.B e) (bv : v ∈ C.B e) (bw : w ∈ C.B e)
    (hu : ∀ i, Rx (c i) r u = F i)
    (hv : ∀ i, Ry (c i) r v = F i)
    (hw : ∀ i, C.H (c i) r w = F i) :
    u - v = w := by
  have d := W.j.depth_nonneg
  have k := mul_le_mul_of_nonneg_left (sub_le_self r d) (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
  refine sub_eq_zero.mp (C.detect apart (sub_nonneg.mpr nr) (k.trans rx) (k.trans ry) lt
    ((C.B _).sub_mem ((C.B _).sub_mem bu bv) bw) ?_)
  intro i j s t ns nt st
  have xu : Rx (c i) s u = Rx (c i) s (F i) := by
    rw [← hu,(W.j.sweep _ _).nest_le (by linarith only [st,nt,d])]
  have yv : Ry (c j) t v = Ry (c j) t (F j) := by
    rw [← hv,(W.j.sweep _ _).nest_le (by linarith only [st,ns,d])]
  suffices h : Rx (c i) s (Ry (c j) t (w - F (i-j))) = 0 by
    have m := ((C.compat (c i) (c j)).atCut s).comm
    rw [map_sub,map_sub,sub_eq_zero,map_sub,yv,map_sub,m _ u,xu,← m,← map_sub,← map_sub,← sub]
    rw [map_sub,map_sub,sub_eq_zero] at h
    exact h.symm
  rw [← Submodule.mem_bot (R:=W.E.R), ← W.j.deep_last]
  apply W.j.deep_antitone (show ℓ.depth ≤ 0 + (s + ℓ.depth - s)*1 by linarith only)
  apply W.j.gain (close i j) zero_le_one (le_add_of_nonneg_right d) le_rfl
  · apply C.line.contact (s:=r)
    · exact C.sy.low_mono room (C.low_y ((C.B _).sub_mem bw (bf _)))
    · rw [add_sub_cancel_right, ← hw,map_sub,(C.line.sweep _).idem,sub_self]
    · linarith only [st]
  · rw [W.j.deep_zero]
    trivial

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Corner
