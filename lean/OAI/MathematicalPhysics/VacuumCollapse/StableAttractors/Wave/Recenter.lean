module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyOutflow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionClosed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionTimeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Wave evolution under time translation

Pulling back by `plusT e`: the shifted system at time t
uses coefficients etc. at time t+e.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Recenter

set_option autoImplicit false

open Set

variable {ι : Type}

@[expose] def plusT (a : ℝ) (x : X 4) := x + X.cons a 0
@[expose] def eqShift (a : ℝ) (A : LinearEq ι) : LinearEq ι := A ∘ plusT a

lemma plus_cons (a t : ℝ) (y) : plusT a (X.cons t y) = X.cons (t+a) y := by
  simp [plusT, ← X.cons_add]

lemma zero_plus (a : ℝ) (x) : plusT a x 0 = x 0 + a := by simp [plusT]
lemma tail_plus (a : ℝ) (x) : (plusT a x).tail = x.tail := by simp [plusT]

lemma slice_shift (a : ℝ) (A : LinearEq ι) (t) : slice (eqShift a A) t = slice A (t+a) :=
  funext fun _ => by simp [slice, eqShift, plus_cons]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}

lemma cAt_shift {a : ℝ} {x : X 4} {k : ℕ∞} (h : CAt k f (plusT a x)) :
    CAt k (f ∘ plusT a) x :=
  ContDiffAt.comp x h (contDiffAt_id.add contDiffAt_const)

lemma pds_shift (a : ℝ) (x) (w : List (Fin 4)) :
    pds w (f ∘ plusT a) x = pds w f (plusT a x) :=
  congrFun (pds_comp_add_right w f (X.cons a 0)) x

end

variable {a : LinearEq ι} {e : ℝ} {I J : Set ℝ} (he : MapsTo (· + e) J I)
include he

lemma map_plus : MapsTo (plusT e) (slab J) (slab I) := fun _ hx => he hx

lemma out_shift {B C : ℝ → Set (X 3)} (eq : ∀ t, B (t+e) = C t)
    (h : Outflow a.wp I B) : Outflow (eqShift e a).wp J C := by
  have g : tube C = plusT e ⁻¹' tube B := by
    ext
    simp [tube, zero_plus, tail_plus, eq]
  constructor
  · rw [g]
    intro x hx hd
    have hc : Continuous (plusT e) := continuous_id.add continuous_const
    exact (hc.continuousWithinAt.tendsto_nhdsWithin (map_plus he))
      (h.nhds _ (map_plus he hx) hd)
  · rw [g]
    intro x v hm hv hd
    exact h.back (plusT e ∘ x) v ((map_plus he).comp hm) hv fun t ht =>
      ⟨(hd t ht).1.add_const _, (hd t ht).2⟩

variable [Fintype ι]

lemma low_shift {M : ℝ} (h : a.Low I M) : (eqShift e a).Low J M where
  one := h.one
  c1 := fun _ hx => cAt_shift (h.c1 _ (map_plus he hx))
  cont := h.cont.comp (continuousOn_id.add continuousOn_const) (map_plus he)
  good _ hx := h.good _ (map_plus he hx)
  quad _ hx := h.quad _ (map_plus he hx)
  dt x hx := by
    change ‖pds [0] (a.wp ∘ plusT e) x‖ ≤ M
    rw [pds_shift]
    exact h.dt _ (map_plus he hx)
  bd t ht := slice_shift e a t ▸ h.bd _ (he ht)

private lemma prim_shift {u f : ℝ → State ι} (h : (Y ι).Prim u f I) :
    (Y ι).Prim (fun t => u (t+e)) (fun t => f (t+e)) J := by
  intro j p hp q hq
  obtain ⟨h₁, h₂⟩ := h j _ (he hp) _ (he hq)
  exact ⟨by simpa only [add_sub_cancel_right] using h₁.comp_add_right e,
    by rwa [intervalIntegral.integral_comp_add_right (fun t => (Y ι).read (f t) j)]⟩

private lemma solves_shift {m : Mode} {u : ℝ → State ι} (h : a.Solves m I u 0) :
    (eqShift e a).Solves m J (fun r => u (r+e)) 0 := by
  unfold LinearEq.Solves LinearEq.gen at h ⊢
  have s := prim_shift he h
  simp_rw [slice_shift]
  exact s

private lemma evolve_shift {m d} (g : (eqShift e a).Valid m J d)
    {u : ℝ → State ι} (c : (Y ι).ContOn d u I) (h : a.Solves m I u 0)
    {p q} (hp : p ∈ J) (hq : q ∈ J) {x} (hx : u (p+e) = x) :
    (eqShift e a).U m q p x = u (q+e) := by
  have c' := c.comp (φ := (· + e)) (continuousOn_id.add continuousOn_const) he
  subst x
  exact (LinearEq.run_zero g hp hq (u (p+e))).symm.trans
    (g.duhamel c' (solves_shift he h) ((Y ι).intble_zero ..) hp hq).symm

lemma U_shift {m d} (h : a.Valid m I d) (g : (eqShift e a).Valid m J d)
    {p q} (hp : p ∈ J) (hq : q ∈ J) {x : State ι} (hx : (Y ι).Has d x) :
    (eqShift e a).U m q p x = a.U m (q+e) (p+e) x := by
  have hp' : p+e ∈ I := he hp
  exact evolve_shift he g (h.cont_U hp' hx) (h.solves_U hp' hx) hp hq (h.U_self hp' hx)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Recenter
