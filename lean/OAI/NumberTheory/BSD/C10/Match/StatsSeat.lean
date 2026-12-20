module

public import OAI.NumberTheory.BSD.C10.Match.Stats
public import OAI.NumberTheory.BSD.C10.Match.Subquot
public import OAI.NumberTheory.BSD.C10.Seat.Reads

/-!
# Statistics at a seat

Passing from ambient cube to a word by the seat presentation of
a layout interval, including centering. Applies also to a seat
with a spectator for the width assertion.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Layout.Stats
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] {c : Carrier L M}
    {D : L.Obj} {R P I : Type} [Fintype R] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {X : M.Obj} {s : c.Seat (.of I) X}
    {d : Layout D s.coeff R P I}
    {π : c.Profile} {pair : Span (c.cube (.of Bool) D)}
    {tiny : ℝ} {q : QHerm Bool} {a ε : ℝ}
    (h : d.Stats π pair tiny q a ε)
    (hc : d.Center tiny q a s.q)
    (hf : s.sub.frame = d.interval c pair)
    {D' : QDegree I X.Cut} {V : QCol I → ℝ → Penalty X.Cut → ℝ}
    (k : s.Agrees π D' V)

include h hf

theorem vol : X.vol = d.mass tiny := by
  rw [← s.sub.vol_frame, hf, Span.vol]
  exact h.len_eq

theorem ready_of (he : d.form tiny q = d.mass tiny • s.q) : s.Ready π := by
  have lo := h.lo
  have hi := h.hi
  have eq := h.d_eq
  rw [← hf] at lo hi eq
  rw [he, ← h.vol hf] at eq
  exact ⟨lo, hi, eq⟩

include hc in
theorem ready : s.Ready π := h.ready_of hf hc.eq

include hc k in
theorem width (x : QCol I) :
    V x (-(a * ‖x‖^2)) 0 = 0 ∧ V x (a * ‖x‖^2) 0 = a * ‖x‖^2 * total X.Cut := by
  have pressure (t : ℝ) :
      V x t 0 = WOn (π.W (.of I) _) x (d.interval c pair).lo (d.interval c pair).hi
        (t - s.q.eval x) 0 := by
    rw [k.pressure _ _ _ (by simp), Carrier.Seat.W, ← hf]
    rfl
  rw [pressure, pressure, h.upper, h.lower]
  · refine ⟨rfl, ?_⟩
    change _ = _ * len (⊤ : X.Cut)
    rw [X.len_top, h.vol hf, hc.eq, QHerm.eval_smul]
    ring
  · rw [sub_nonneg, ← QHerm.eval_one, ← QHerm.eval_smul]
    exact hc.le _
  · have := QHerm.nonneg_iff.mp hc.nonneg x
    linarith

variable {r : R} {U : X.Cut} (hr : s.sub.pull U = d.zone c pair r)
include hr

theorem len_cut : len U = d.weight tiny r := by
  rw [← s.sub.len_pull, hr, ← h.len_zone, ← hf]
  rfl

theorem law_cut (x : QCol I) :
    (s.law π x ⊥ U).Concentrated (d.weight tiny r)
      ((((d.ribbon r).mu q) - s.q).eval x) (ε * ∑ i, ‖x i ()‖^4) := by
  have hz := h.spectrum_zone r x
  rw [← hf, ← hr] at hz
  rw [QHerm.eval_sub, sub_eq_add_neg]
  exact hz.shift _

include k

omit hf in
theorem reg_cut : D'.reg U := by
  rw [k.reg, hr]
  exact h.reg_zone r

theorem d_cut : D'.d U = d.weight tiny r • ((d.ribbon r).mu q - s.q) := by
  rw [k.d (h.reg_cut k hr), h.len_cut hf hr, hr, smul_sub, ← h.d_zone, ← hf]
  rfl

end OAI.NumberTheory.BSD.C10.Layout.Stats
