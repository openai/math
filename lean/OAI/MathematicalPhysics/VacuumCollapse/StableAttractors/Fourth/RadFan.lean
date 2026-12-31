module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Near-tangent directions in power windows

Used to allow steering in the very thick case.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open scoped Dominance

/-- Transverse velocity numerator, on a host box.
For nonzero longitudinal momentum, vanishing of both components means
the ray is tangent to a surface of constant Y. -/
def Box.transverse (B : Box) (x : X 4) (p : X 3) (i : Fin 2) : ℝ :=
  B.shift i x * p 0 - B.lapse x * ∑ j, B.gamma i j x * p j.succ

/-- Near the velocity fan: nearly tangent at *some* strong point in the
allowed positions. Here `p` is the actual (not normalized) frequency,
`δ` the power width exponent of the shutter (`w` of size `K^(-δ)`),
and `m` the principal frequency exponent. -/
def NearFan (K : Scale) (d : ℋ Deck) (m δ : ℝ)
    (pos : (ℋ (X 3)) → Prop) (p : ℋ (X 3)) : Prop :=
  ∃ x : ℋ (X 4), Ev (x ∈ d.strong) ∧ Ev (x ∈ Torus.cube 4) ∧ pos (X.tail x) ∧
    ∀ i, K.Bd (m - 0.35 * δ) (d.host.transverse x p i)

/-- Stability of allowed positions modulo torus periodicity and motion up to
power price `-0.55δ`. -/
def PosStable (K : Scale) (δ : ℝ) (pos : (ℋ (X 3)) → Prop) : Prop :=
  ∀ x y : ℋ (X 3), pos x → ∀ k : ℋ (Torus.Z 3),
    K.Bd (-(0.55 * δ)) (y - x - Torus.step k) → pos y

/-- Stability at the resolution exponent; uses boundedness of host coefficients. -/
lemma NearFan.slide {K : Scale} {d : ℋ Deck} {m δ : ℝ} {loss cost : ℋ ℝ}
    {pos : (ℋ (X 3)) → Prop} {p q : ℋ (X 3)}
    (h : NearFan K d m δ pos p) (ht : Opt.Table K d loss cost)
    (hq : K.Bd (m - 0.35*δ) (q-p)) :
    NearFan K d m δ pos q := /-impl-/ by
  obtain ⟨x, hs, hc, hp, hv⟩ := h
  refine ⟨x, hs, hc, hp, fun i => ?_⟩
  suffices hd : K.Bd (m - 0.35*δ) (d.host.transverse x (q-p) i) by
    apply (hd.add (hv i)).congr
    evt []
    simp only [Box.transverse, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    abel
  have hx : Ev (x ∈ d.dom) := by
    evt [hs, ht.strong_info] with hs ht
    exact (ht _ hs).1
  have hr (j : Fin 3) : K.Bd (m - 0.35*δ) ((q-p) j) :=
    hq.mono_left (by evt []; exact norm_le_pi_norm _ j)
  simp only [Box.transverse, Fin.sum_univ_two]
  dominance! only [((ht.shift i).slow x hx).val, (ht.lapse.slow x hx).val,
    ((ht.gamma i 0).slow x hx).val, ((ht.gamma i 1).slow x hx).val,
    hr 0, hr (Fin.succ 0), hr (Fin.succ 1)]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
