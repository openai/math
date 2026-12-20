module
public import OAI.NumberTheory.BSD.C05.Energy.Limit.LimitAPI
import OAI.NumberTheory.BSD.C05.Energy.Limit.EnergyTransfer
import OAI.NumberTheory.BSD.C05.Energy.Limit.Construction
import OAI.NumberTheory.BSD.C05.Energy.Promotion
import OAI.NumberTheory.BSD.C05.Energy.Grad.Tilt
import OAI.NumberTheory.RankCircuits.Cash

/-!
# EI mix with shifts and single energy convergence;
# LimitAPI proof
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Paints
namespace MatrixDegree

open HeckeWeil.AR Filter Topology

variable {P : Paint} {e : P.Euler}

section Stage
variable {L : Type*} [RankLat L] (D : MatrixDegree P L)
    {q r m : Request P L}

def rise (u : ℝ) : Request P L :=
  atom (shift 0 u) 1

lemma on_rise (u : ℝ) : Request.On D.Simple (rise (P := P) u) :=
  Request.on_atom (D.simple_zero.shift u) zero_le_one

lemma dchannel (hq : 0 ≤ q) {x : L} (hx : D.reg x) :
    (D.channel q).d x = D.eval q (ShaFiniteness.indic x) := by
  rw [D.d_channel hq hx, eval, spread_indic]

lemma eval_rise (u : ℝ) (F : ShaFiniteness.F L) :
    D.eval (rise u) F = u * len F := by
  simp [rise, eval_atom, pair_shift_left]

lemma eval_const (hq : 0 ≤ q) (u : ℝ) :
    D.eval q (shift 0 u) = u * (D.channel q).d ⊤ := by
  rw [D.eval_shift_simple q ShaFiniteness.simple_zero, D.dchannel hq D.reg_top]
  simp

lemma channel_rises (hq : 0 ≤ q) (u v : ℝ) :
    D.channel (q + (rise u + rise v)) = (D.channel q).shift (u+v) := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) fun x hx => ?_
  change D.reg x at hx
  rw [D.dchannel (add_nonneg hq ((D.on_rise u).add (D.on_rise v)).nonneg) hx,
    Degree.d_shift (D.channel q) hx, D.dchannel hq hx, eval_add, eval_add, eval_rise, eval_rise, add_mul]
  simp

lemma pay_rises (hq : 0 ≤ q) (hr : 0 ≤ r) (u v : ℝ) :
    D.pay e (q + rise u) (r + rise v)
      = D.pay e q r + u * (D.channel r).d ⊤ + v * (D.channel q).d ⊤ + u*v*len (⊤ : L) := by
  rw [pay_add_right, pay_add_left, rise, rise, pay_atom_left, pay_atom_right,
    eval_const _ hr, eval_add, eval_const _ hq, eval_atom, pair_shift_left]
  simp [len_shift, ShaFiniteness.rate_F]
  ring

variable {D}

lemma EI.mix_shift (h : D.EI e) (j : q.Joint D.Simple r m)
    {i : P.I} {x y : P.axis i → ℝ}
    (hx : P.probe i x ≤ q.1) (hy : P.probe i y ≤ r.1) (he : m.1 = P.mix i x y)
    (u v : ℝ) :
    D.pay e q r - P.k i * D.tax m + u * (D.channel r).d ⊤ + v * (D.channel q).d ⊤
      + u*v*len (⊤ : L) ≤
    ((D.channel (q+r)).shift (u+v)).energy := by
  have j' := (j.add_left (D.on_rise u)).add_right (D.on_rise v)
  have k := h.mix_simple j' (by simpa [rise]) (by simpa [rise]) he
  have g : 0 ≤ D.energy (q + rise u) := (h.finite.ok j'.left.nonneg).energy_nonneg
  rw [← D.channel_rises (add_nonneg j.left.nonneg j.right.nonneg), add_add_add_comm q r, ← energy]
  apply le_trans _ k
  rw [D.pay_rises j.left.nonneg j.right.nonneg]
  cash only [g]

public lemma EI.mixed (h : D.EI e) (i : P.I) (x y : P.axis i → ℝ) :
    D.Mixed e i x y := by
  intro J _ V hv a b c ha hb hc u v
  have hx := P.probe_nonneg i x
  have hy := P.probe_nonneg i y
  rw [← D.channel_bid _ hy hb, ← D.channel_bid _ hx ha,
    ← D.channel_bid _ (add_nonneg hx hy) (add_nonneg ha hb), bid_add]
  exact h.mix_shift (D.joint_bid hv hx hy _ ha hb hc).simple le_rfl le_rfl rfl u v

end Stage

variable {ι : Type*} {U : Ultrafilter ι}
    {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
    {D : ∀ i, MatrixDegree P (L i)} {E : MatrixDegree P K} {R : RLim U 1 L K}
    (h : IsLimit R D E)
include h

section
variable {X : P.Swatch} {J : Type} [Fintype J] {V : ∀ i, J → L i} {W : J → K}

lemma IsLimit.d_fee_top (hx : 0 ≤ X) (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (a : J → ℝ) :
    Tendsto (fun i => (((D i).view X).fee (V i) a).d ⊤) U (𝓝 (((E.view X).fee W a).d ⊤)) :=
  h.rec_top.d_view_fee tendsto_const_nhds (.of_forall fun _ => hx) (fun j => (hv j).lim) a

lemma IsLimit.energy_shift (hx : 0 ≤ X) (k : Keeps U D E X)
    (hv : ∀ j, Rec R D E (fun i => V i j) (W j)) (a : J → ℝ) (u : ℝ) :
    Tendsto (fun i => ((((D i).view X).fee (V i) a).shift u).energy)
      U (𝓝 (((E.view X).fee W a).shift u).energy) := by
  have m : Tendsto (fun i => total (L i)) U (𝓝 (total K)) := by simpa using h.rec_top.len
  rw [Degree.energy_shift _ ((h.finite hx).fee W a)]
  apply ((h.tendsto_energy_fee hx k hv a).add
    (((h.d_fee_top hx hv a).const_mul u).add ((m.mul_const _).div_const 2))).congr'
  filter_upwards [h.eventually_finite_view] with i hi
  exact (Degree.energy_shift _ ((hi _ hx).fee (V i) a) u).symm

end

lemma IsLimit.mixed_of_keeps (fit : Fit U D e)
    (j : P.I) (x y : P.axis j → ℝ)
    (k : Keeps U D E (P.probe j x + P.probe j y)) :
    E.Mixed e j x y := by
  intro J _ W hw a b c ha hb hc u v
  obtain ⟨f,hf,hei⟩ := fit.ei
  choose w g using fun j => h.recover (hw j)
  let V (i : ι) j := w j i
  have hv : ∀ j, Rec R D E (fun i => V i j) (W j) := g
  have tr := tracks_of_rec hv
  have hx := P.probe_nonneg j x
  have hy := P.probe_nonneg j y
  apply le_of_tendsto_of_tendsto
    (((((tr.pay hf ..).sub ((tr.tax ..).const_mul _)).add
      ((h.d_fee_top hy hv b).const_mul u)).add ((h.d_fee_top hx hv a).const_mul v)).add
      (h.rec_top.len.const_mul (u*v)))
    (h.energy_shift (add_nonneg hx hy) k hv (a+b) (u+v))
  filter_upwards [hei, tr.reg] with i hi hr
  exact hi.mixed j x y hr ha hb hc u v

end MatrixDegree

public theorem limitAPI : LimitAPI where
  exists_limit := MatrixDegree.Fit.exists_limit
  ei := MatrixDegree.IsLimit.ei_of_keeps
  mixed := MatrixDegree.IsLimit.mixed_of_keeps

end OAI.NumberTheory.BSD.Paints
