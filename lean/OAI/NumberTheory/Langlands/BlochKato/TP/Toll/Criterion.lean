module

import OAI.NumberTheory.Langlands.Profile.ZoomBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Beacon
public import OAI.NumberTheory.Langlands.BlochKato.TP.Toll.TollProbe
public import OAI.NumberTheory.Langlands.BlochKato.TP.Join.Due

/-!
# Finite criterion from swap toll
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


open ArithmeticIntersections FundamentalCurve Join Filter

namespace Toll

variable {B : Base} [B.Valid] {T : Tower B}
variable (k : Join.Beacon (BigPole T.K) (Shutters T.K)) (n : k.I) (g : Pin)

private lemma trivial_cost {C : Ac.{0}} [Abel C] [Measured C]
    {H : Type} [Fintype H] {X : C} (w : Probe H (Sb X)) :
    w.cost ≤ rk (w .coin .mark) + rk (w .mark .coin) := by
  have nn (x : Sb X) : 0 ≤ rk x := by simpa only [Sb.rk_bot] using rk_mono (bot_le (a := x))
  rw [Probe.cost, gap, ← rk_sup_add_rk_inf, Probe.corners]
  exact (sub_le_self _ (nn _)).trans (le_add_of_nonneg_right (nn _))

lemma rough [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] [PriorAPI]
    (he : 0 < k.δ n) (hg : 0 < Pin.width g) :
    ProbeBudget T k n g (2 * k.δ n * Pin.width g) := by
  intro I U d h y x hy hx
  filter_upwards [h.takes (BigPole.pin T.K (k.coin n)), h.takes (BigPole.pin T.K g),
    h.marker_vol hx (k.coin n, ⊤), h.marker_vol hx (g, ⊤)] with i ye yg xe xg
  apply (trivial_cost _).trans
  simp only [Beacon.probe, Beacon.pole, BigPole.piers_pin, Beacon.shore, rk_tensor,
    (d i).raw_rk (hy i) ye, (d i).raw_rk (hy i) yg, xe, xg, BigPole.poles_width_pin]
  unfold Beacon.δ at *
  simp only [Twist.wWidth, Twist.Anch.width_top, add_zero, max_eq_left he.le, max_eq_left hg.le]
  exact le_of_eq (by ring)
variable {q : LieQuotient T.K} {f : Profile T.K}

omit [B.Valid] in
lemma expansion (d : Desire T)
    (t : k.Hook n → Fang q f)
    (ht : ∀ j, j.val.1 = Pole.large (Pole.anchor (t j).x) ∧
      Shutters.depth j.val.2 = (t j).y)
    (i : Node (k.Hook n)) :
    d.reserve (k.pole (BigPole.piers T.K) n g i) =
      d.reserve (BigPole.pin T.K (k.coin n ⊔ g)) +
        xrow t (Pole.pin T.K (k.coin n)) (Pole.pin T.K g) i ∧
    d.preload (k.shore n g i) = d.preload (k.coin n ⊔ g, ⊤) +
      yrow t (Pole.pin T.K (k.coin n)) (Pole.pin T.K g) i := by
  cases i with
  | root => exact ⟨(add_zero _).symm,(add_zero _).symm⟩
  | hook j =>
    simp only [Beacon.pole, (ht j).1, Desire.reserve_pay, BigPole.piers_pin, xrow, row,
      Beacon.shore]
    rw [Desire.preload_add, (ht j).2]
    exact ⟨trivial,rfl⟩
  | coin | mark =>
    simp only [Beacon.pole, BigPole.piers_pin, BigPole.pin_apply, Desire.reserve_large,
      Beacon.shore, Desire.preload_top, map_sub, xrow, yrow, row, ← Pole.pin_sup, sub_add_sub_cancel,
      and_self]
variable [B.R.NeutralTensor] [T.Valid] [SecondCountableTopology T.K] [PriorAPI]

lemma artin (tr : TransitLaw T)
    {E : GField} (he : (k.coin n).Fits (LieQuotient.artin T.K E))
    (hg : g.Fits (LieQuotient.artin T.K E))
    (pos : 0 < Pin.width (k.coin n))
    {r} (b : Bound (LieQuotient.artin T.K E) f (Pole.pin T.K (k.coin n)) (Pole.pin T.K g) r)
    (hooks : ∀ p ∈ k.hooks n, SeamHook _ (drop (LieQuotient.artin T.K E) f) p) :
    ProbeBudget T k n g r := by
  let q := LieQuotient.artin T.K E
  have fangs (j : k.Hook n) : ∃ t : Fang q f,
      j.val.1 = Pole.large (Pole.anchor t.x) ∧ Shutters.depth j.val.2 = t.y := by
    obtain ⟨a, ha, hq, hx, hy, ht⟩ := hooks j.val j.property
    exact ⟨⟨_, _, ha, Shutters.nonneg _, hq, hy, ht⟩, hx, rfl⟩
  choose t ht using fangs
  intro I U d h y x hy hx
  filter_upwards [h.takes (BigPole.pin T.K (k.coin n ⊔ g)), h.preload (k.coin n ⊔ g, ⊤),
    h.q.eventually (eventually_ge_atTop q), h.F.eventually (eventually_ge_atTop E)]
    with i hy' hx' l m
  refine b.probe ((Pole.fits_pin _).mpr he) ((Pole.fits_pin _).mpr hg) t tr
    (y i) (x i) l (LieQuotient.artin_mono _ m) hy'.valid hx' ?_ ?_ (by simpa using pos.le) ?_
  · simp [Deck.free, hy, ← Pole.pin_sup, -BigPole.pin_sup]
  · simp [Deck.free, hx, ← Pole.pin_sup]
  intro j k'
  rw [← (expansion k n g _ t ht j).1, ← (expansion k n g _ t ht k').2]
  rfl

theorem criterion [HaveEdgeGeometry] (tr : TransitLaw T) (hc : Coin T) : BeaconCriterion T where
  rough k n he g hg := rough k n g he hg
  finite s wg ε hε := by
    have p : ∀ᶠ E : GField in atTop, ∀ g ∈ s, Pin.Fits (LieQuotient.artin T.K E) g := by
      exact (eventually_all_finset _).mpr fun g _ ↦
        g.eventually_galois.mono fun _ h ↦ ⟨_, le_rfl, h⟩
    obtain ⟨E,hg⟩ := p.exists
    obtain ⟨f,e,hf,hd,he,pos,lt,h⟩ := finite tr hc s hg wg hε
    refine ⟨E,drop _ f,e,hf.onLevel.continuous_drop.mpr hf.continuous,pos,?_,?_,?_⟩
    · rwa [hf.onLevel.mass_drop]
    · rwa [hf.onLevel.moment_drop, ← Profile.mass_dual, hd]
    rintro k n rfl hooks g hs
    exact artin k n g tr he (hg g hs) pos (h g hs) hooks

end Toll
end OAI.NumberTheory.Langlands.BlochKato.TP
