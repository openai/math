module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Grid
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Restricted
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.CellPressure
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C10.Var.DivPull

/-!
# Applying DualVar on the knot path

Pressure terms split into two groups:
* cost: by the vertical threshold property it adds up to
  N times trace difference, plus mesh error.
* gain: the layer-move inequality bounds the competitor payback
  by knot gains plus changes multiplied by "rent" (knot + bin score).
  First sum across bins (telescoping loss), then across knots
  (hinge expansion), with the restricted pressure telescoping from
  zero to one that permits all levels of the competitor.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

namespace Plan
variable (s : Plan L D)

def costAt (N : ℝ) (i : s.Bin) (j : s.Knot) :=
  cost (s.c.test s.Y) s.node (s.move N i j) (s.offer i j)

def gainAt (N : ℝ) (i : s.Bin) (j : s.Knot) :=
  gain s.c.h s.node (s.move N i j) (s.offer i j)

/-- Vertical increment over the lower strike. -/
def gainV (i : s.Bin) :=
  s.vertical.score (s.score i) (s.B i) - s.vertical.score (s.score i) (s.A i)

namespace Valid
variable {s} (h : s.Valid)
include h

lemma gainV_nonneg (i) : 0 ≤ s.gainV i :=
  sub_nonneg.mpr (h.best _ (h.label.reg _))

lemma gainV_le (i) : s.gainV i ≤ s.g.mesh * s.mass i := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.g.jump_le i) (s.mass_nonneg i))
  have hh : s.vertical.score (s.g i.succ) (s.B i) ≤ s.vertical.score _ (s.A i) :=
    h.best _ (h.label.reg _)
  simp only [gainV, Deg.score, score, mass, Levels.jump] at *
  linarith

lemma sum_gainV :
    ∑ i, s.gainV i = len s.T - ∑ i, s.score i * s.mass i := by
  have eq (i) : s.gainV i =
      (s.vertical.deg (s.B i) - s.vertical.deg (s.A i)) - s.score i * s.mass i := by
    simp only [gainV, Deg.score, mass]; ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, h.telesc]
  simp [vertical, Deg.charge, Deg.plus, Cell.test, Deg.map, h.fit.top, h.base.ebase.deg_bot]
  change pair s.T (ind ⊤) - pair s.T (ind ⊥) = _
  simp

lemma pressure_eq (k) :
    (s.c.test s.Y).P (charges s.t s.T) (s.t.hi - k) =
      s.vertical.score k (cut s.P k) := by
  rw [Deg.P_eq_sSup]
  refine IsGreatest.csSup_eq ⟨⟨_, h.winner k, charge_obj h.support ..⟩, ?_⟩
  rintro _ ⟨V,hV,rfl⟩
  rw [charge_obj h.support]
  exact h.best _ hV

lemma costAt_eq (N i j) :
    s.costAt N i j = (width N (s.z i) j -
      if j = s.first then width N (s.z i) j else 0) * s.gainV i := by
  simp only [costAt, cost, offer, move, h.pressure_eq, charge_obj h.support, Plan.strike]
  split
  · rw [sub_self, zero_mul]
    exact (mul_eq_zero_of_right _ (sub_self _))
  · rw [sub_zero]
    rfl

lemma width_first (N i) :
    N - s.R ≤ width N (s.z i) s.first := by
  obtain ⟨j,e⟩ : ∃ j : Fin s.k.n, j.succ = s.first :=
    ⟨⟨s.k.n - 1, by have := h.edges; omega⟩,
      Fin.ext (Nat.sub_add_cancel h.edges)⟩
  rw [width, higher, Fin.snoc_last, ← e, lower, Fin.cons_succ]
  exact sub_le_sub_left (le_of_abs_le (h.bound i j)) _

lemma cost_bin (N i) :
    ∑ j, s.costAt N i j ≤ N * s.gainV i + s.R * s.g.mesh * s.mass i := by
  simp_rw [h.costAt_eq]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, sum_width,
    Finset.sum_ite_eq' _ s.first, ite_eq_left (Finset.mem_univ _)]
  have hh := mul_le_mul_of_nonneg_right (h.width_first N i) (h.gainV_nonneg i)
  have hk := mul_le_mul_of_nonneg_left (h.gainV_le i) h.nonneg
  linarith

lemma cost_bound (N) :
    ∑ i, ∑ j, s.costAt N i j ≤
      N * (len s.T - ∑ i, s.score i * s.mass i) + s.err := by
  refine (Finset.sum_le_sum (fun i _ => h.cost_bin N i)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.sum_gainV, ← Finset.mul_sum, h.total_mass]
  rfl

variable {N : ℝ}

lemma gain_eq (hN : s.R < N) (i j p) :
    spread (part s.c.h s.node (s.move N i j) p) s.T =
      s.gainAt N i j p + s.strike i j * s.changeAt N i j p := by
  rw [h.support.spread_eq (part_bot _),
    part_top _ (s.node_mono (h.ok hN i j).le)]
  simp only [gainAt, gain, changeAt, offer, charges, part, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, jumps]
  ring

lemma gain_edge (hN : s.R < N) {p : Position D} {f} (hf : s.Bid p f)
    (j) :
    let q := translate N p
    let acc := account s.c.h s.node q f
    ∑ i, (acc ((s.move N i j).state (s.move N i j).hi) -
          acc ((s.move N i j).state (s.move N i j).lo)) ≤
      (∑ i, (s.gainAt N i j q + s.changeAt N i j q * s.rent i j)) +
        s.loss N f j := by
  intro q acc
  obtain ⟨M,hM,e⟩ := h.loss_at_theta hf N j
  rw [e, ← toll_call, ← h.telesc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := (h.base.full q.1).toGood
  have hm := h.ok hN i j
  apply (layer_move s.c.h (p := q) hh s.node_mono hm hf.reg.simple
    h.charge.simple (s.theta j) (hM i)).trans
  refine add_le_add ?_ le_rfl
  rw [h.gain_eq hN, ← changeAt]
  have nn : 0 ≤ s.changeAt N i j q :=
    delta_nonneg _ hh s.node_mono hm
  linarith only [mul_le_mul_of_nonneg_left (h.strike i j) nn]

lemma account_endpoints {p : Position D} (hz : p ∈ s.Zone N)
    {f} (hf : s.Bid p f) :
    let q := translate N p
    let acc := account s.c.h s.node q f
    (s.c.h p.1).fd f + q.2 * len f ≤
      acc (Pi.single ⊤ (2*N)) - acc (Pi.single ⊥ (2*N)) := by
  intro q acc
  have hg := (h.base.full p.1).toGood
  have start := h.base.start h.fit hz.2.le
  have finish := h.base.finish h.fit hz.1.le (2*N)
  change (s.c.h p.1).P _ q.2 = _ at start finish
  have e (n) : acc (Pi.single n (2*N)) =
      spread (phi (s.c.h p.1) (.single (2*N) (s.node n)) q.2) f := by
    unfold acc account
    refine congrArg (spread · f) (funext fun V => ?_)
    exact Deg.P_loss_congr _ (fun _ _ => by rw [loss_single_w, Pens.loss_single])
  rw [e, e, h.label.top_eq, h.label.bot]
  have zero : phi (s.c.h p.1) (.single (2*N) ⊥) q.2 = (fun _ => 0) :=
    funext fun V => le_antisymm ((phi_le _ _ hg V).trans_eq start) (phi_nonneg _ _ hg V)
  have zero' : spread (X := F L) (fun (_ : L) => 0) f = 0 := by simp [spread, layer]
  rw [zero, zero', sub_zero, ← spread_len f, ← spread_mul]
  change spread _ _ + _ ≤ _
  rw [← hf.reg.simple.spread_add hg.deg_bot (by rw [len_bot, mul_zero])]
  apply hf.reg.simple.spread_mono (by rw [len_bot, hg.deg_bot]; ring)
    (phi_bot _ _ hg)
  · rw [phi_top _ _ hg, finish, h.base.htop h.fit, zero_add]; rfl
  · intro u
    apply le_trans _ (le_phi _ _ hg (hf.reg.mem u) le_rfl)
    rw [Deg.pObj, Pens.loss_single, gap_of_le le_top, mul_zero, sub_zero]

lemma gain_bound (hN : s.R < N) {p} (hz : p ∈ s.Zone N) :
    let q := translate N p
    s.J p + N * len s.T + (s.curve * s.k.lo^2 + N * s.k.lo) * total L ≤
      (∑ i, ∑ j, s.gainAt N i j q) +
        ∑ i, ∑ j, s.changeAt N i j q * s.rent i j := by
  intro q
  obtain ⟨f,hf⟩ := h.bid p
  have g := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.gain_edge hN hf j)
  rw [Finset.sum_comm, s.telescope, Finset.sum_add_distrib, hf.loss, Finset.sum_comm] at g
  simp_rw [Finset.sum_add_distrib] at g
  have e := (h.account_endpoints hz hf).trans g
  dsimp only [q, translate] at *
  linarith only [e, hf.le]

lemma centered_rent (N p) :
    (∑ i, ∑ j, s.centered N p i j * s.rent i j) =
    (∑ i, ∑ j, s.changeAt N i j (translate N p) * s.rent i j) -
      N * (s.k.lo * total L + ∑ i, s.score i * s.mass i) := by
  simp only [centered, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  rw [← h.total_mass, Finset.mul_sum _ _ s.k.lo, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rent, Levels.lo]; ring

variable [Finite D]

omit h in
lemma translate_bound {f : Position D → Position D} {g : Position D → ℝ}
    (hh : DivBound (region s.a (2*N)) f g) :
    DivBound (s.Zone N) (fun p => f (translate N p)) (fun p => g (translate N p)) := by
  have e (p : Position D) : translate N p = (0,N) + ContinuousLinearMap.id ℝ _ p :=
    Prod.ext (zero_add _).symm rfl
  simp_rw [e]
  apply hh.pull _ _ hh.continuousOn (fun _ _ => rfl)
  have hopen : IsOpen (region (D := D) s.a (2*N)) := by
    rw [region, Set.ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop))
  intro p hp
  rw [hopen.interior_eq]
  change translate N p ∈ region s.a (2*N) at hp
  rw [e p] at hp; exact hp

lemma initial (hN : s.R < N) : DivBound (s.Zone N)
    (fun p => ∑ i, ∑ j, s.changeAt N i j (translate N p) • s.flow i j)
    (fun p => (∑ i, ∑ j, (s.costAt N i j - s.gainAt N i j (translate N p))) -
      s.e p.1.cov s.Y) := by
  have := h.stage
  have k := h.dual (o := fun p : s.Step => s.offer p.1 p.2) h.y
    (h.path hN) h.label (fun _ => h.ok_offer _ _)
  simp only [Fintype.sum_prod_type] at k
  exact translate_bound (s := s) k

lemma balance (hN : s.R < N) : s.Balance (s.Zone N) (s.centered N) := by
  let v := -(∑ i, ∑ j, (if j = 0 then N * s.mass i else 0) • s.flow i j)
  apply ((h.initial hN).add (DivBound.const v)).change
  · apply Continuous.continuousOn
    have cd (i j) : Continuous (fun p => s.centered N p i j) :=
      ((h.base.continuous_delta (h.ok hN i j) h.label.reg).comp
        (by unfold translate; fun_prop)).sub continuous_const
    have := h.cont
    unfold due
    fun_prop
  · intro p _
    simp only [centered, v, sub_smul, Finset.sum_sub_distrib]
    abel
  · intro p hp
    simp only [Finset.sum_sub_distrib, add_zero]
    rw [h.centered_rent, due]
    linarith only [h.gain_bound hN hp, h.cost_bound N]

end Valid
end Plan

public theorem finiteBalance : FiniteBalance :=
  fun _ h _ => h.balance

end OAI.NumberTheory.BSD.RADCOM.Variation
