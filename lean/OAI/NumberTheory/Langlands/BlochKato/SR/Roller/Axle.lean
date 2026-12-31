module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Roller.Spoke
import OAI.NumberTheory.Langlands.BlochKato.SR.Single

/-! # Recurrence inequality -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Roller

open Analysis.Langlands

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D}

/-- An array of pulses, to run a single step. -/
structure Axle (L : Layer R D) (w : D.X → R.M.Space)
    (j k i : Station D) (left : D.X) (N M B θ : ℝ) where
  J : Type
  [finite : Fintype J]
  [ne : Nonempty J]
  s : J → Slot L
  disjoint (u v) : u ≠ v → ∀ z, (s u).f z = 0 ∨ (s v).f z = 0
  F : Age R.G
  sum : F = ∑ u, (s u).f
  K : ℝ
  nn : 0 ≤ K
  kernel (u z) : (s u).f z ≠ 0 →
    |R.M.r (s u).f z| ≤ K ∧ |R.M.r F z| ≤ K ∧ |R.M.r (F - (s u).f) z| ≤ K
  hm : j.a * Age.H F ≤ θ^2
  vm : j.b * Age.V F = θ
  kh : j.b * Age.H F * K * i.a ≤ θ^2
  save : Fintype.card J * i.debt N ≤ θ^2 * B
  heat (u) : Spoke (s u) j k left M (θ^2*(j.a*B))
  inner : j.b * ⟪R.M.vec F, w (m j k) - w j.z⟫ ≤ θ^2 * B

attribute [instance] Axle.finite Axle.ne

variable {w : D.X → R.M.Space}
variable {j k i : Station D} {left : D.X} {N M B θ : ℝ}

namespace Axle
variable (A : Axle L w j k i left N M B θ)

lemma nonneg : 0 ≤ A.F := by
  rw [A.sum]
  exact Finset.sum_nonneg fun u _ => (A.s u).tile.nonneg

def low := j.a * (j.b * dv j k / 2 + 19*(j.a*B)) + j.a*j.b * (27*A.K*(i.a*B))

-- keep A explicit for clarity
def high (_A : Axle L w j k i left N M B θ) :=
  j.b * (bar j k - j.recent + 19*θ*(j.a*B))

end Axle

variable (h : Roller j k i left N M B)
variable (A : Axle L w j k i left N M B θ)
include h

lemma kernel_cost (u) (z) (hz : (A.s u).f z ≠ 0) {g : Stamp D} {d}
    (l : Local j k B θ g d) :
    -(R.M.r (A.s u).f z * d) + 2 * R.M.r (A.F - (A.s u).f) z * g.γ i.z -
      R.M.r A.F z * g.γ j.z ≤ 27 * A.K * (i.a*B) := by
  obtain ⟨r,s,t⟩ := A.kernel u z hz
  have := A.nn
  have := h.nn
  have := g.γ_nonneg i.z
  have := g.γ_nonneg j.z
  have := l.nonneg
  linear_combination d*(abs_le.mp r).1 + g.γ j.z*(abs_le.mp s).1 +
    2*g.γ i.z*(abs_le.mp t).2 + A.K*l.toll + 2*A.K*h.previous l +
    A.K*h.current l + 11*A.K*B*h.sa

lemma allowed (ht : 0 ≤ θ) (ht' : θ ≤ 1) (u) (t : Ticket (A.s u))
    (z) (d) (l : Local j k B θ (t.st z) d)
    (fee : t.toll z = -(R.M.r (A.s u).f z.z * d)) :
    t.fee j i true A.F 1 z ≤ A.low + A.high * Age.u z.z := by
  have cost := h.kernel_cost A u z.z z.val.pos.ne' l
  have e : (j.a * Age.H A.F + j.b * Age.V A.F) * ((t.st z).η j.z^2 / 2) ≤
      2*θ * (8*(j.a*B)) := by
    apply mul_le_mul _ (((t.st z).discrepancy _).trans (h.current l)) (by positivity)
      (by positivity)
    nlinarith only [A.hm, A.vm, mul_nonneg ht (sub_nonneg.mpr ht')]
  have := h.nn
  have := j.ha
  have := j.hb
  have := Age.u_pos z.z
  simp only [Ticket.fee, Ticket.test, ↓reduceIte, fee, one_smul, Axle.low, Axle.high,
    Station.recent]
  linear_combination j.a*j.b*cost + (j.a+j.b*Age.u z.z)*e + j.a*l.p +
    j.a*(t.st z).γ_nonneg j.z + j.b*Age.u z.z*l.sharp + 16*j.a*j.a*B*ht'

lemma balance (ht : 0 ≤ θ) (ht' : θ ≤ 1) (E : Exchange L w) :
    j.a * j.b * (R.fare w A.F (m j k) - R.fare w A.F j.z) ≤
      j.a * j.b * (j.S + (Fintype.card A.J - 1) * i.S) + j.vgap +
      A.low * Age.H A.F + A.high * Age.V A.F := by
  choose t v p g using fun u => h.ride E _ ht ht' (A.heat u)
  have prize : R.fare w A.F (m j k) = ∑ u, (t u).prize := by
    rw [A.sum]
    simp only [Spectrum.fare, p, map_sum, sum_inner, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_mul]
  rw [prize]
  exact E.budget j i true A.s t _ _ _ one_pos (by simpa using A.sum) A.disjoint v (fun u z =>
    let ⟨d,l,f⟩ := g u z; h.allowed A ht ht' u _ z d l f)

lemma expenses :
    j.a * j.b * (j.S + (Fintype.card A.J - 1) * i.S) + j.vgap +
      A.low * Age.H A.F + A.high * Age.V A.F ≤
    j.saved + j.a*j.b*Age.H A.F*(dv j k / 2) +
      θ*(bar j k - j.recent) + 66 * θ^2 * (j.a * B) := by
  have sv := h.capSave.surplus
  rw [h.sb] at sv
  have := h.nn
  have := j.ha
  have := j.hb
  unfold Station.saved Axle.low Axle.high
  linear_combination j.a*A.save + j.a*(Fintype.card A.J : ℝ)*sv +
    j.a*j.b*i.S_nonneg + 19*j.a*B*A.hm + 27*j.a*B*A.kh +
    (bar j k - j.recent + 19*θ*(j.a*B))*A.vm

omit h in
lemma income :
    j.a*j.b*Age.H A.F*(dv j k / 2) +
      θ/2 * (j.a * (D.d.h k.z - D.d.h j.z)) - θ^2 * (j.a*B) ≤
    j.a * j.b * (R.fare w A.F (m j k) - R.fare w A.F j.z) := by
  have ch := D.d.h.concave.2 j.z_mem.1 k.z_mem.1 (t := 1/2) (by norm_num) (by norm_num)
  have cv := D.d.v.concave.2 j.z_mem.2 k.z_mem.2 (t := 1/2) (by norm_num) (by norm_num)
  have c := A.inner
  rw [inner_sub_right] at c
  have := j.ha
  have := j.hb
  have := Age.H_nonneg A.nonneg
  have := Age.V_nonneg A.nonneg
  unfold Spectrum.fare dv
  unfold m at *
  linear_combination j.a*c + j.a*j.b*Age.V A.F*ch + j.a*j.b*Age.H A.F*cv -
    j.a*(D.d.h k.z - D.d.h j.z)*A.vm/2

include A in
theorem contract (ht : 0 ≤ θ) (ht' : θ ≤ 1) (E : Exchange L w) :
    (1+θ/2) * j.new N ≤ j.debt N + (θ/2)*k.debt N + 67*θ^2*B := by
  have step := (income A).trans ((h.balance A ht ht' E).trans (h.expenses A))
  unfold bar at step
  have plus := k.old_bill N
  rw [h.ca] at plus
  apply le_of_mul_le_mul_left _ j.ha
  linear_combination step + (1+θ/2)*j.new_bill N - j.old_bill N -
    θ*plus/2 + θ*k.saved_nonneg/2

end OAI.NumberTheory.Langlands.BlochKato.SR.Roller
