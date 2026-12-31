module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSite -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- internal

/-!
# Depth estimates used both in inner solve and repair
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public section

lemma Span.dt_positive (s : Span) (t : ℝ) : 0 < s.dt t := /-impl-/
  Real.rpow_pos_of_pos (s.d_pos _) _

lemma Span.ev_dt_pos (s : ℋ Span) (t : ℋ ℝ) : Ev (0 < s.dt t) :=
  Ev.all (s.dt_positive t)

lemma GoodSpan.dt_mono {K : Scale} {s : ℋ Span} {R t u : ℋ ℝ} (h : GoodSpan K s R)
    (htu : Ev (t ≤ u)) : Ev (s.dt t ≤ s.dt u) := /-impl-/ by
  evt [h.d_mono htu, h.m_large] with hd hm
  exact Real.rpow_le_rpow (s.d_pos _).le hd (le_trans (by positivity) hm)

namespace Test
open scoped Dominance

variable {ι : Type} {T : Test ι}

lemma Valid.dt_size (v : T.Valid) {t : ℋ ℝ} (ht : T.At t) :
    Ev (0 < T.s.dt t) ∧ T.K.g.Dom (T.s.dt t) ((T.s.d t) ^ (10 ^ 10 : ℝ)) := /-impl-/
  v.good.d_m (by dominance only [v.d_size ht])

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {p : ℋ P} {g : ℋ (P → Tube)}

/-- Losing inverse depth to unscale the equation. -/
lemma Geo.unscale (h : T.Geo p g) (v : T.Valid) {x : ℋ (X 4)} (hx : T.In x) :
    T.J p (fun z y => (T.s.d (y 3) * (g z).ν y)⁻¹)
      x (x 3) (T.s.slow T.R x) (T.R / T.s.d (x 3)) := /-impl-/ by
  have S : Inner.Site T p g x := ⟨⟨h, hx⟩, v⟩
  let L := Inner.baseScene T p x
  simp only [mul_inv]
  refine ((Gauge.Sym.mul (S.idep L) (S.ν_inv L)).mono ?_).cost ?_
  · dominance +defeq only [v.sep, S.fee_le]
  · rintro (i | i)
    · change T.K.g.Dom (T.w (x 3) i / T.R ^ (0.5 : ℝ)) (T.w (x 3) i)
      dominance only [v.sep]
    · exact .refl

end Test

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
