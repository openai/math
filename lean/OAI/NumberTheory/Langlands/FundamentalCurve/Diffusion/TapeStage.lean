module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.Stage.StageRoom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.LieTheory.Langlands.SmoothBasic
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Building the stage from a phase

Uses degree laws on the primal jet and the second rectangle law.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open TimeGroup ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}
variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

open Jet

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable (l : t.Label G) (s : Sample P G) (E : Profile G → ℝ≥0∞) (w : ℝ)


local notation "C" => t.T w
local notation "T" => Bundle.tensor C C
local notation "k" => Tape.Label.kernel l w
local notation "port" => Port.tape (L := L)
local notation "J" g:arg f:arg => jet l s port w g C (k f)
local notation "D" g:arg => Port.D port l w g C

/-- Inputs from Phase. -/
structure Tickets : Prop where
  pos : 0 < w
  setup : Setup l s
  degree : DegreeLaws l s
  affine {a : Profile G} : a.mass < w →
    (jetSource l).height w a = ENNReal.ofReal ((w-a.mass)*a.moment) + E a
  finite {a} : Fits w a → E a ≠ ∞
  thick {a} : Fits w a → (port).Thick l w a
  rect {H X A B} : (port).Fits w (H + X) → SecondRect X A B →
    (tRight (C).gen).sub (k B) ⊓ D H ≤ J (H+X) A

namespace Tickets

variable {l s E w} (h : Tickets l s E w)
include h

theorem laws : (jetSource l).RankLaws := h.setup.good.toRankLaws

theorem rk_top : rk (⊤ : (C).Cut) = t.mult*w :=
  h.laws.rk_top h.pos.le

theorem neutral : (C).Neutral := h.laws.source.neutral h.pos.le

theorem d (a : Profile G) :
    (C).d (k a) = -((t.mult : EReal) * ↑((jetSource l).height w a)) :=
  h.laws.d_ker h.pos.le a


theorem exact_cost {a} (ha : Fits w a) :
    (C).d (k a) = ((-(t.mult * charge E w a) : ℝ) : EReal) := by
  have p := (mul_nonneg (sub_nonneg.mpr ha.mass_lt.le) a.moment_nonneg)
  rw [h.d, h.affine ha.mass_lt, charge, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
    max_eq_left p, EReal.coe_neg, EReal.coe_mul (x := t.mult), EReal.coe_add,
    EReal.coe_ennreal_toReal (h.finite ha)]

theorem lower {a : Profile G} (ha : a.mass < w) (r : ℝ) (hr : ENNReal.ofReal r < E a) :
    (C).d (k a) < ((-(t.mult * r) : ℝ) : EReal) := by
  have p : 0 < t.mult := h.laws.mult_pos
  have b : ENNReal.ofReal (t.mult*r) <
      ENNReal.ofReal t.mult * (jetSource l).height w a := by
    rw [ENNReal.ofReal_mul p.le, h.affine ha]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr p).ne'
      ENNReal.ofReal_ne_top (hr.trans_le le_add_self)
  have e := EReal.coe_ennreal_strictMono b
  rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal,
    max_eq_left p.le] at e
  rw [h.d,EReal.coe_neg,EReal.neg_lt_neg_iff]
  exact (EReal.coe_le_coe_iff.mpr (le_max_left ..)).trans_lt e

theorem rk_k {a : Profile G} (ha : a.mass < w) :
    rk (k a) = t.mult*(w-a.mass) :=
  h.laws.rk_ker_of_le ha.le

theorem compare {g} (hg : Fits w g) {f a b : Profile G} {δ : ℝ} (pos : 0 < δ)
    (ineq : ∀ x r, a x < g x → 0 < f r →
      g x - a x + scale r * f r + δ ≤ scale r * b (r*x)) :
    Sb.tensor (k b) (k a) ≤ J g f := by
  let H := a ⊓ g
  let X := g - H
  have eq : H + X = g := add_tsub_cancel_of_le inf_le_right
  have r : SecondRect X f b := by
    intro u x xp fp
    have ex := congrArg (fun p : Profile G => p x) eq
    change min (a x) (g x) + X x = g x at ex
    rcases lt_or_ge (a x) (g x) with le|le
    · rw [min_eq_left le.le] at ex
      rw [← le_sub_iff_add_le', div_le_iff₀ (scale_pos u)]
      linarith only [ex,pos,ineq x u le fp]
    · rw [min_eq_right le] at ex
      linarith only [ex,xp]
  have cmp := h.rect (by rw [eq]; exact hg.mass_lt.le) r
  rw [eq] at cmp
  have kmono : k a ≤ k H := h.laws.ker_antitone h.pos.le inf_le_left
  exact (Sb.tensor_mono le_rfl kmono).trans ((Sb.tensor_eq_inf (k b) (k H)).le.trans cmp)

theorem k_zero : k 0 = ⊤ := h.laws.ker_zero h.pos.le

theorem j_zero {g} (hg : Fits w g) : J g 0 = ⊤ := by
  have e := h.compare hg (a := 0) (b := 0) (f := 0) zero_lt_one (by simp)
  exact top_unique (by simpa only [h.k_zero, Sb.top_tensor_top] using e)

variable [Ambient R] [KernelAPI]

theorem core (f) : s.Core C (k f) :=
  h.setup.good.sectionLaws.core_ker h.pos.le f

theorem j_rank {g f} (hg : Fits w g) (hf : Fits w f) :
    rk (J g f) = t.mult^2*(w^2-g.mass*f.mass) := by
  have d : rk (D g) = rk (⊤ : (C).Cut) * rk (k g) := by
    rw [← Axis.rk_strip .y]
    exact congrArg rk (Sb.top_tensor _ (k g)).symm
  have r := (h.degree.lift (h.thick hg).fits).rank (h.core f)
  exact r.trans (by rw [d,h.rk_top,h.rk_k hf.mass_lt,h.rk_k hg.mass_lt]; ring)

theorem cross {g g' f f'} (hg : Fits w g) (hg' : Fits w g') (u : g' ≤ g) (v : f ≤ f') :
    J g f ⊔ J g' f' = J g' f := by
  have e := (h.degree.lift (h.thick hg).fits).restrict (h.core f) u
  have fit := (h.thick hg').fits
  apply le_antisymm
  · exact sup_le (le_sup_left.trans_eq e)
      (h.degree.toGenericLaws.mono fit (h.core f') (h.core f)
        (h.laws.ker_antitone h.pos.le v))
  · exact e.symm.le.trans (sup_le_sup le_rfl ((h.degree.lift fit).den_le (h.core f')))

theorem j_deg_aux {g f} (hg : Fits w g) (hf : (C).Rational (k f)) :
    ((T).d (J g f)).toReal - ((T).d (D g)).toReal =
      rk (k f) * (t.mult * charge E w g) + t.mult*g.moment*((C).d (k f)).toReal := by
  have price : (C).coDeg (k g) = t.mult * charge E w g := by
    rw [Bundle.coDeg,h.exact_cost hg,h.neutral.deg,EReal.toReal_coe]
    ring
  rw [← price]
  exact (h.degree.thick (h.thick hg) (show s.Code C (k f) from ⟨h.core f,hf⟩)).degree

theorem j_deg {g f} (hg : Fits w g) (hf : Fits w f) :
    (T).d (J g f) =
      ((-(t.mult^2*(f.mass*charge E w g + g.moment*charge E w f)) : ℝ) : EReal) := by
  have q : s.Code C (k f) := by
    refine ⟨h.core f, ?_⟩
    rw [← Bundle.d_ne_bot, h.exact_cost hf]
    exact EReal.coe_ne_bot _
  have r : (T).Rational (J g f) := (h.degree.thick (h.thick hg) q).rational
  rw [← real_d r]
  congr 1
  have b := h.j_deg_aux hg q.2
  rw [h.rk_k hf.mass_lt, h.exact_cost hf, EReal.toReal_coe] at b
  have u := h.j_deg_aux hg (f := 0) (by rw [h.k_zero]; exact (C).rational_top)
  rw [h.j_zero hg, h.k_zero, h.rk_top, Bundle.d_top, Bundle.d_top, h.neutral.deg,
    (h.neutral.tensor h.neutral).deg, EReal.toReal_coe] at u
  linarith only [b,u]

theorem slope {a} (ha : Fits w a) (X : (C).Cut) (le : X ≤ k a) :
    (C).d X ≤ ((-(a.moment*rk X) : ℝ) : EReal) := by
  have c : (C).degree.capacity (k a) a.moment = 0 :=
    h.setup.good.regular.slope ha.smooth.continuous.lowerSemicontinuous h.pos.le
  rw [EReal.coe_neg, ← zero_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))]
  have b := (C).degree.reward_le_capacity a.moment le
  rw [c, EReal.coe_zero] at b
  exact b

def stage : Stage E w t.mult C where
  «k» := k
  jet g f := J g f
  mw := h.laws.mult_pos
  pos := h.pos
  neutral := h.neutral
  rank := h.laws.source.rank h.pos.le
  anti := h.laws.ker_antitone h.pos.le
  paste m := h.laws.ker_inf m.le
  continuous := h.laws.continuous_ker h.pos.le
  zero := h.k_zero
  rk_k := h.rk_k
  degree := h.exact_cost
  lower := h.lower
  slope := h.slope
  compare := by
    intro _ _ hg _ _ _ _ _ _ _ _
    exact h.compare hg
  cross hg hg' _ _ := h.cross hg hg'
  jet_d := h.j_deg
  jet_rk := h.j_rank

end Tickets
end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
