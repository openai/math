module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Roller
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
import OAI.NumberTheory.Langlands.BlochKato.SR.Single
import OAI.NumberTheory.Langlands.BlochKato.SR.Parcel

/-! # Recurrence slot ticket -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Roller

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

/-- Pulse available with two tests. -/
def Spoke (s : Slot L) (j k : Station D) (left : D.X) (M ε : ℝ) : Prop :=
  ∃ test, s.pane.Hot ((2 : ℝ) • s.f) (fun _ => M) (M * R.cost ((2 : ℝ) • s.f)) test ∧
    ∃ t : ℝ, t ≤ ε ∧ ∀ z,
      test z k.q j.q (2*M - t) ∧ test z k.q left (4*M - t)

structure Local (j k : Station D) (B θ : ℝ) (g : Stamp D) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  toll : d ≤ 3 * (j.a * B)
  q : g.γ j.q ≤ 3 * (j.a * B)
  p : g.γ j.p - halfDist j.p j.z ≤ j.b * dv j k/2 + 3 * (j.a * B)
  sharp : g.η j.q ^ 2 / 2 ≤ bar j k + 3*θ*(j.a*B)

private lemma sun (g : Stamp D) {x} (hx : g.γ x = 0) (y) :
    g.γ y ≤ halfDist x y := by
  have e : g.η x = 0 := by nlinarith [g.discrepancy x]
  have c := g.change x y x
  rw [e, hx, sub_zero, zero_mul, add_zero, halfDist_comm] at c
  exact c

private lemma sharpen {x y θ a b : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hy : y^2 / 2 ≤ b) (hb : b ≤ a)
    (h : x ≤ y + Real.sqrt (2 * (θ^2 * a))) :
    x^2 / 2 ≤ b + 3*θ*a := by
  have a0 : 0 ≤ a := (by positivity : 0 ≤ y^2/2).trans (hy.trans hb)
  let r := Real.sqrt (2*a)
  have rr : r^2 = 2*a := Real.sq_sqrt (by positivity)
  have yc : r*y ≤ 2*a := by
    linear_combination sq_nonneg (r-y)/2 + rr/2 + hy + hb
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht] at h
  change x ≤ y + θ * r at h
  linear_combination pow_le_pow_left₀ hx h 2 / 2 + hy + θ^2 * rr/2 + θ*yc + θ*a*ht'

variable {j k i : Station D} {left : D.X} {N M B θ : ℝ}
variable (h : Roller j k i left N M B)
include h

lemma ride (E : Exchange L w) (s : Slot L) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (sp : Spoke s j k left M (θ^2*(j.a*B))) :
    ∃ t : Ticket s, E.valid 1 t ∧ t.prize = R.fare w s.f (m j k) ∧
      ∀ z, ∃ d, Local j k B θ (t.st z) d ∧ t.toll z = -(R.M.r s.f z.z * d) := by
  obtain ⟨t₀,v₀,p₀,z₀,s₀⟩ := E.solar s two_pos (m_mem j k)
  obtain ⟨test,hot,r,hr,tested⟩ := sp
  have hv : E.valid (2*1) t₀ := by rwa [mul_one]
  rw [← mul_one (2:ℝ)] at hot
  obtain ⟨t,vt,pt,inv⟩ := E.pulse one_pos hv continuous_const hot
  rw [mul_one, p₀, R.fare_smul] at pt
  have bill := Trip.bill_const (s.tile.smul (by norm_num : (0:ℝ) ≤ 2)).test M
  unfold Trip.bill at bill
  rw [bill] at pt
  refine ⟨t,vt,by linarith only [pt], fun z => ?_⟩
  obtain ⟨d,hd,toll,localize⟩ := inv z
  refine ⟨d,?_, by simpa only [z₀, Pi.zero_apply, one_smul, zero_sub] using toll⟩
  have sun' := sun _ (s₀ z)
  have er : θ^2*(j.a*B) ≤ j.a*B :=
    mul_le_of_le_one_left (mul_nonneg j.ha.le h.nn) (pow_le_one₀ ht ht')
  obtain ⟨qloc,qcost'⟩ := localize _ _ _ (tested _).1 j.q (2*M-θ^2*(j.a*B)) (by
    rw [dist_self, mul_zero, sub_zero]
    gcongr)
  have pair : (t.st z).γ j.q + d ≤ 3*(j.a*B) := by
    linear_combination qloc + sun' j.q + sun' k.q + h.qcost + 2*h.bar_le + er
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_add_of_nonneg_left ((t.st z).γ_nonneg j.q)) pair
  · exact le_trans (le_add_of_nonneg_right hd) pair
  · have ploc := (localize _ _ _ (tested _).2 j.p _ le_rfl).1
    linear_combination ploc + hd + sun' j.p + sun' k.q + h.pcost + h.minus_cost + hr + er
  · have qn := qcost' (nose j k)
    rw [h.nose_eq, show M+M-(2*M-θ^2*(j.a*B)) = θ^2*(j.a*B) by ring] at qn
    apply sharpen ((t.st z).nonneg _) ht ht' _ h.bar_le qn
    refine ((t₀.st z).discrepancy _).trans ((sun' _).trans ?_)
    rw [halfDist_comm]
    exact nose_cost j k

omit h in
lemma stamp_bound (g : Stamp D) (x y : D.X) :
    g.γ y ≤ 2*g.γ x + 2*halfDist x y := by
  have c := g.change x y x
  rw [halfDist_comm] at c
  unfold halfDist at *
  rw [dist_comm y x] at c
  linear_combination c + sq_nonneg (g.η x-dist x y)/2 + g.discrepancy x

lemma current {g : Stamp D} {d} (l : Local j k B θ g d) :
    g.γ j.z ≤ 8*(j.a*B) := by
  have r := h.recent
  unfold Station.recent at r
  linear_combination stamp_bound g j.q j.z + 2*l.q + 2*r

lemma previous {g : Stamp D} {d} (l : Local j k B θ g d) :
    g.γ i.z ≤ 8*(i.a*B) := by
  have := h.nn
  linear_combination stamp_bound g j.q i.z + 2*l.q + 6*B*h.sa + 2*h.recentSave

end OAI.NumberTheory.Langlands.BlochKato.SR.Roller
