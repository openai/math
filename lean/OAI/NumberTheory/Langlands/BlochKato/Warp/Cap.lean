module

public import OAI.NumberTheory.Langlands.BlochKato.Warp.Scale
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.PaintAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.PaintBasics
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.SunAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.OrdinaryAPI
import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Model.Relax
public import OAI.NumberTheory.Langlands.Degree.EnergyGuard
import OAI.NumberTheory.Langlands.FuelChain
import OAI.NumberTheory.Langlands.Degree.DegreeRaw

/-!
# Painting by separated prices on one factor

How a model modification tests the entire grid of the flag used for it:
paint its prices onto a slot of unit mass. The degree gain at x dominates
generic pairing (by room geometry); moreover we can also paint with prices
raised to a threshold. Squeezing gives exact gain at cuts within a step of
the grid. Thus pricing via the modified model like this doesn't blow up
calls: `cap_call`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Warp

open Section Section.Fam

variable {D : DivSys} {F : Fam D} [F.Sound]
variable [AxisAPI]

theorem finite {i} {x : F.Generic} (hx : F.Good x) : F.free.axis i x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (hx.2 i) (F.ax.charge_le_axis _ i hx.1)

private theorem cap {M N : F.Model} (h : M ≤ N) (i x) :
    N.axis i x ≤ M.axis i x + ↑(N.charges i - M.charges i) := by
  obtain ⟨_,q,_,mono,_,eq⟩ := Model.bonus_extension h i
  have e := eq ⊤
  rw [← Degree.coe_total, ← Degree.coe_total, F.ax.axis_total, F.ax.axis_total,
      ← EReal.coe_add, EReal.coe_eq_coe_iff] at e
  rw [eq x]
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by
    linarith only [e, mono (show x ≤ ⊤ from le_top)]))

variable [BasicAPI] [OrdinaryAPI] [PaintAPI] [Scope.SunAPI]
variable {n : ℕ} {C : FlagChain F.Generic n} {i : Bool} {d : D} {s : Fin n → ℝ}
variable (a : ∀ j, F.Good (C.cut j))
  (hd : 0 ≤ d) (one : D.deg d i = 1)

include a hd one

omit [AxisAPI] in
theorem bonus (s : Fin n → ℝ) (x) :
    F.free.axis i x + ↑((Score.ind x).pair (C.point s)) ≤
      (F.free.paint d (C.point s)).axis i x := by
  have pos : 0 < D.deg d i := by rw [one]; norm_num
  have b := (C.finiteStep_point s).bounded
  have act t : F.Actual ((C.point s).ge t) := (a _).1
  rw [F.ord.axis_J hd (F.free.near_paint hd b), one, one_mul]
  rw [F.pf.pt_paint (F.ord.isHeight hd F.free pos) b act]
  have h := (F.valid_axisScope hd F.free pos).sf.J_sun (.ind x) (C.point s)
  rw [Score2.pairing_eq] at h
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr h)

omit [OrdinaryAPI] [Scope.SunAPI] in
private theorem raised (hs : Antitone s) (x t) :
    (F.free.paint d (C.point s)).axis i x ≤
      F.free.axis i x + ↑(t * rk x + (∑ j, max (s j - t) 0 * C.mass j)) := by
  let u : Fin n → ℝ := fun j => max (s j) t
  have mono : Antitone u := fun _ _ h => max_le_max (hs h) le_rfl
  have b := (C.finiteStep_point u).bounded
  have act t : F.Actual ((C.point u).ge t) := (a _).1
  have le := F.free.paint_lower hd b (by
    rw [← C.point_const t]
    exact C.point_mono (fun _ => le_max_right _ _))
  have h := cap le i x
  rw [F.ax.axis_twist, F.pf.charges hd _ b act, F.ax.charges_twist, F.ax.charges_free,
      Pi.add_apply, Pi.zero_apply, C.mean_point mono, map_smul, Pi.smul_apply, smul_eq_mul,
      one] at h
  have cost : (∑ j, max (s j - t) 0 * C.mass j) = (∑ j, C.mass j * u j) - t := by
    simp_rw [show ∀ j, max (s j - t) 0 * C.mass j = C.mass j * u j - C.mass j * t from
      fun j => by dsimp [u]; rw [← sub_self t, max_sub_sub_right]; ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, C.sum_mass, F.basic.rk_top, one_mul]
  rw [cost]
  refine (F.ax.axis_mono (Model.paint_mono hd (C.finiteStep_point s).bounded b le_rfl
    (C.point_mono (fun _ => le_max_left _ _))) i x).trans ?_
  simpa only [mul_one, one_mul, zero_add, EReal.coe_add, add_assoc] using h

private theorem exact_step (hs : Antitone s) {x k}
    (lo : C.lo k ≤ x) (hi : x ≤ C.hi k) :
    (F.free.paint d (C.point s)).axis i x =
      F.free.axis i x + ↑(s k * rk x + (∑ j, max (s j - s k) 0 * C.mass j)) := by
  refine le_antisymm (raised a hd one hs x (s k)) ?_
  rw [← charge_call C hs lo hi, add_sub_cancel, ← pair_test C (C.slice_point hs) lo hi]
  exact bonus a hd one s x

theorem cap_call (hs : Antitone s) (t) :
    ((F.free.paint d (C.point s)).axis i).profit t ≤
      ∑ k, ((F.free.axis i).slice' (C.le k)).profit (t-s k) := by
  let G := F.free.axis i
  let E := (F.free.paint d (C.point s)).axis i
  have g k : G.rawP (C.cut k) := finite (a k)
  have e k : E.rawP (C.cut k) :=
    ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨g k, EReal.coe_ne_bot _⟩)
      (bonus a hd one s _)
  rw [← Degree.rawProfit_eq]
  refine (C.rawProfit_le_sum E.goodRaw e t).trans (Finset.sum_le_sum fun k _ => ?_)
  let B := ∑ j, max (s j - s k) 0 * C.mass j
  have step {z} (l : C.lo k ≤ z) (u : z ≤ C.hi k) (h : E.rawP z) :
      G.rawP z ∧ E.rawD z = (G z).toReal + (s k * rk z + B) := by
    have h0 : E z ≠ ⊥ := h
    have eq : E z = G z + ↑(s k * rk z + B) := exact_step a hd one hs l u
    rw [eq, EReal.add_ne_bot_iff] at h0
    refine ⟨h0.1, EReal.coe_eq_coe_iff.mp ?_⟩
    rw [E.coe_rawD h, EReal.coe_add, G.coe_of_ne_bot h0.1, eq]
  refine (C.goodRaw_cell E.goodRaw e k).toIsRaw.profit_le fun x hx => ?_
  obtain ⟨hg,h⟩ := step x.lower x.upper hx
  rw [cellD, h, (step le_rfl (C.le k) (e _)).2, RankIcc.rk_eq]
  refine Eq.trans_le ?_ (G.profit_slice_bound (C.le k) (g _) (g _) x.lower x.upper hg _)
  unfold Degree.netR
  ring

end OAI.NumberTheory.Langlands.BlochKato.Warp
