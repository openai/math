module
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimal
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope

/-!
# Moving saturated slices

`MoveSlice`: compare saturated slices with endpoints translating as codes.
Pressure scales; in particular slope scales. With `Optimal`, extremal
optimizers correspond after pulling to the ambient neutral.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Set

variable {W : Coh} {G : QGroup} {Φ : CoreAction W G} {A : W.C.Ob}
  {z : Z G} {s t : W.C.Slice}
  {ι : Type*} [Fintype ι] {p q : Pens ι W.G.Cut}

namespace CoreAction

/-- A saturated slice with code endpoints in the generic fiber. -/
structure Slice (Φ : CoreAction W G) (A : W.C.Ob) (s : W.C.Slice) : Prop where
  sat : W.Sat s
  host : s.host = A
  lo : Φ.Code A (W.η.slice s).lo
  hi : Φ.Code A (W.η.slice s).hi

/-- Relation between two slices. -/
structure MoveSlice (Φ : CoreAction W G) (A : W.C.Ob) (s t : W.C.Slice) (z : Z G) :
    Prop extends Φ.Slice A s where
  sat' : W.Sat t
  host' : t.host = A
  lower : Φ.tr A (W.η.slice s).lo z = (W.η.slice t).lo
  upper : Φ.tr A (W.η.slice s).hi z = (W.η.slice t).hi

namespace MoveSlice
variable (m : Φ.MoveSlice A s t z)
include m

lemma target [Φ.Basic] [Φ.Scaling] : Φ.Slice A t where
  sat := m.sat'
  host := m.host'
  lo := m.lower ▸ m.lo.tr z
  hi := m.upper ▸ m.hi.tr z

variable [Φ.PScaling] [W.Metric]
section
variable (hp : p.Nonneg)
  (hc : ∀ i, Φ.Code A ((W.η.slice s).pull (p.tgt i)))
  (eq : Φ.trPens A (p.map (W.η.slice s).pull) z = q.map (W.η.slice t).pull)
include hp hc eq

lemma P (u : ℝ) :
    (W.D t.obj).P q (z.R * u) = z.R * (W.D s.obj).P p u := by
  rw [m.sat.P_pull, m.sat'.P_pull, m.host, m.host', ← m.lower, ← m.upper,
    ← eq, m.lo.P_tr_Icc m.hi (Slice.lo_le_hi _) (hp.map (W.η.slice s).pull) hc,
    ← mul_neg, m.lo.score_tr, mul_sub]

lemma slope_penalize :
    ((W.D t.obj).penalize q).slope =
      ((W.D s.obj).penalize p).slope.dilate z.R := by
  have hq : q.Nonneg := by
    change (q.map (W.η.slice t).pull).Nonneg
    rw [← eq]
    exact (hp.map _).tr Φ A z
  refine SLaw.call_ext fun u => ?_
  rw [← mul_inv_cancel_left₀ z.R_pos.ne' u, SLaw.call_dilate _ z.R_pos.le,
    (m.sat.obj.fullOn.penalize hp).call,
    (m.sat'.obj.fullOn.penalize hq).call]
  simpa only [Deg.P,mul_neg,neg_neg] using m.P hp hc eq (-(z.R⁻¹ * u))

end

lemma slope : W.slope t.obj = (W.slope s.obj).dilate z.R := by
  simpa [Coh.slope] using m.slope_penalize (q := .empty)
    Pens.empty_nonneg (by simp) (by simp [Φ.trPens_empty])

end MoveSlice
end CoreAction

namespace Coh.Sat
variable [W.Metric] (h : W.Sat s) (hp : p.Nonneg)
include h hp

lemma pull_PHi (u : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).PHi p u) =
      ((W.D s.host).restrict (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).PHi
        (p.map (W.η.slice s).pull) u :=
  (h.sliced.penalize_pull p).pull_hi (h.host.good.closedLaw.penalize (hp.map _)) (-u)

lemma pull_PLo (u : ℝ) :
    (W.η.slice s).pull ((W.D s.obj).PLo p u) =
      ((W.D s.host).restrict (· ∈ Icc (W.η.slice s).lo (W.η.slice s).hi)).PLo
        (p.map (W.η.slice s).pull) u :=
  (h.sliced.penalize_pull p).pull_lo (h.host.good.closedLaw.penalize (hp.map _)) (-u)

end Coh.Sat

namespace CoreAction
variable [Φ.Optimal] [W.Metric]

namespace Slice
variable (h : Φ.Slice A s)
include h

section
variable (hp : p.Nonneg) (hc : ∀ i, Φ.Code A ((W.η.slice s).pull (p.tgt i)))
include hp hc

lemma code_pull_PHi (u : ℝ) :
    Φ.Code A ((W.η.slice s).pull ((W.D s.obj).PHi p u)) := by
  rw [h.sat.pull_PHi hp, h.host]
  exact h.lo.code_PHi_Icc h.hi (Slice.lo_le_hi _) (hp.map (W.η.slice s).pull) hc u

lemma code_pull_PLo (u : ℝ) :
    Φ.Code A ((W.η.slice s).pull ((W.D s.obj).PLo p u)) := by
  rw [h.sat.pull_PLo hp, h.host]
  exact h.lo.code_PLo_Icc h.hi (Slice.lo_le_hi _) (hp.map (W.η.slice s).pull) hc u

end

lemma code_pull_hi (u : ℝ) : Φ.Code A ((W.η.slice s).pull ((W.D s.obj).hi u)) := by
  simpa using h.code_pull_PHi Pens.empty_nonneg (by simp) (-u)

lemma code_pull_lo (u : ℝ) : Φ.Code A ((W.η.slice s).pull ((W.D s.obj).lo u)) := by
  simpa using h.code_pull_PLo Pens.empty_nonneg (by simp) (-u)

end Slice

namespace MoveSlice
variable (m : Φ.MoveSlice A s t z)
include m
section
variable (hp : p.Nonneg)
  (hc : ∀ i, Φ.Code A ((W.η.slice s).pull (p.tgt i)))
  (eq : Φ.trPens A (p.map (W.η.slice s).pull) z = q.map (W.η.slice t).pull)
include hp hc eq

lemma tr_pull_PHi (u : ℝ) :
    Φ.tr A ((W.η.slice s).pull ((W.D s.obj).PHi p u)) z =
      (W.η.slice t).pull ((W.D t.obj).PHi q (z.R * u)) := by
  have hq : q.Nonneg := by
    change (q.map (W.η.slice t).pull).Nonneg
    rw [← eq]
    exact (hp.map _).tr Φ A z
  rw [m.sat.pull_PHi hp, m.sat'.pull_PHi hq, m.host, m.host',
    m.lo.tr_PHi_Icc m.hi (Slice.lo_le_hi _) (hp.map (W.η.slice s).pull) hc,
    m.lower, m.upper, eq]

lemma tr_pull_PLo (u : ℝ) :
    Φ.tr A ((W.η.slice s).pull ((W.D s.obj).PLo p u)) z =
      (W.η.slice t).pull ((W.D t.obj).PLo q (z.R * u)) := by
  have hq : q.Nonneg := by
    change (q.map (W.η.slice t).pull).Nonneg
    rw [← eq]
    exact (hp.map _).tr Φ A z
  rw [m.sat.pull_PLo hp, m.sat'.pull_PLo hq, m.host, m.host',
    m.lo.tr_PLo_Icc m.hi (Slice.lo_le_hi _) (hp.map (W.η.slice s).pull) hc,
    m.lower, m.upper, eq]

end

lemma tr_pull_hi (u : ℝ) :
    Φ.tr A ((W.η.slice s).pull ((W.D s.obj).hi u)) z =
      (W.η.slice t).pull ((W.D t.obj).hi (z.R * u)) := by
  simpa using m.tr_pull_PHi (q := .empty) Pens.empty_nonneg (by simp)
    (by simp [Φ.trPens_empty]) (-u)

lemma tr_pull_lo (u : ℝ) :
    Φ.tr A ((W.η.slice s).pull ((W.D s.obj).lo u)) z =
      (W.η.slice t).pull ((W.D t.obj).lo (z.R * u)) := by
  simpa using m.tr_pull_PLo (q := .empty) Pens.empty_nonneg (by simp)
    (by simp [Φ.trPens_empty]) (-u)

end MoveSlice
end CoreAction
end OAI.NumberTheory.BSD.RADCOM
