module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Charge
public import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Blend
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Services

/-!
# EI survives matrix charges

We work without closedness. After updating, mixed inequalities are
exactly inherited from the uncharged system by prepending the new flag.
Since this prepending is linear in the sides, it also preserves the blend
rule for adding lower bounds for marginal gains on energy. In particular
we have the forward inequalities by adding the (mixed) probe bounds,
and reversal gives the entire EI rule on the updated system.

As a consequence we get invariance under central shifts (here on a
single lattice).

Also a bonus criterion: when opposite flags certify a bonus amount
on probes, we can add that amount in the pure inequality. Use cancelling
charges in the mixed inequality, then again blend and reversal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Energy
open scoped Energy.Euler.Cache

variable {B : Blocks} {v : Dims B} {L : Type*} [RankLat L] {ι : Type*} [Fintype ι]
variable {d : Deg L (Form v)} {e : Euler v} {f : ι → F L}

section Blendable

/-- A marginal lower bound for the energy at one side in direction b. -/
def Gain (d : Deg L (Form v)) (f : ι → F L) (a b : Side v ι) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (d.side f a).s + t * r ≤ (d.side f (a + t • b)).s

/-- Additivity rule for lower bounds on directional gains. -/
def Blendable (d : Deg L (Form v)) (f : ι → F L) : Prop :=
  ∀ ⦃a b c⦄, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    ∀ ⦃r s⦄, d.Gain f a b r → d.Gain f a c s → d.Gain f a (b+c) (r+s)

theorem EI.blendable (h : d.EI e) (hf : ∀ i, d.Adm (f i)) :
    d.Blendable f :=
  fun _ _ _ ha hb hc _ _ => h.blend_add hf ha hb hc

theorem Blendable.charge {x : F L} (h : d.Blendable (prepend x f))
    {M : Form v} (hM : 0 ≤ M) :
    (d.charge x M).Blendable f := by
  intro a b c ha hb hc r s
  simp only [Gain, charge_side, map_add, map_smul]
  exact h (Side.flatten_nonneg hM ha) (Side.flatten_nonneg hM hb)
    (Side.flatten_nonneg hM hc) (r := r) (s := s)

/-- It suffices to prove Forward on pairs of probes if the list is blendable. -/
theorem Blendable.forward (h : d.Blendable f)
    (hp : ∀ (p q : Probe v) {m n : ι → ℝ}, 0 ≤ m → 0 ≤ n →
      d.Pure e f (p.sq, m) (q.sq, n)) :
    d.Forward e f := by
  intro p m hm b hb
  let a : Side v ι := (p.sq, m)
  have ha : 0 ≤ a := ⟨p.sq_nonneg, hm⟩
  suffices d.Gain f a b (d.cross e f a b) by
    simpa only [one_smul, one_mul, Pure] using this 1 zero_lt_one
  induction b, hb using Side.psd_induction with
  | probe q n hn =>
    intro t ht
    rw [← smul_eq_mul, ← map_smul]
    rw [Prod.smul_mk]
    have heq : t • q.sq = (√t • q).sq := by rw [Probe.sq_smul, Real.sq_sqrt ht.le]
    rw [heq]
    exact hp _ _ hm (smul_nonneg ht.le hn)
  | add b c hb hc ih ih' =>
    rw [map_add]
    exact h ha hb hc ih ih'

end Blendable

namespace EI

theorem mixed_charge (h : d.EI e) {x : F L} (hx : d.Adm x)
    {M : Form v} (hM : 0 ≤ M) (hf : ∀ i, d.Adm (f i)) :
    (d.charge x M).Mixed (d.chargeEuler e x M) f := by
  intro p q m n z hc
  rw [charge_side, charge_adjust d e hx hf, charge_side, map_add]
  exact h.ineq_s (prepend_all hx hf) ((Compatible.mixed p q hc).flatten hM)

/-- Matrix charge persistence, without assuming closedness. -/
theorem charge (h : d.EI e) {x : F L} (hx : d.Adm x)
    {M : Form v} (hM : 0 ≤ M) :
    (d.charge x M).EI (d.chargeEuler e x M) := by
  refine (h.toEGrowth.charge x hM).ei_of_forward (chargeEuler_symm d e h.symm _ _) ?_
  intro ι _ f hf
  replace hf : ∀ i, d.Adm (f i) := fun i => h.adm (hf i)
  have hm := h.mixed_charge hx hM hf
  have hb := Blendable.charge (h.blendable (prepend_all hx hf)) hM
  exact ⟨Blendable.forward hb (fun p q _ _ => Mixed.pure hm p q), hm⟩

theorem charge_safe (h : d.EI e) {x : F L} {M : Form v} (hx : d.SafeCharge x M) :
    (d.charge x M).EI (d.chargeEuler e x M) :=
  hx.extend e (fun d' e' => d'.EI e') (fun _ _ h' _ _ hx hm => h'.charge hx hm) h

theorem charges_safe (h : d.EI e) {m : ι → Form v}
    (hf : ∀ i, d.SafeCharge (f i) (m i)) :
    (d.charges f m).EI (d.chargesEuler e f m) :=
  SafeCharge.extend_list e (fun d' e' => d'.EI e') (fun _ _ h' _ _ hx hm => h'.charge hx hm) h _ _ hf

theorem charges (h : d.EI e) {m : ι → Form v}
    (hf : ∀ i, d.Adm (f i)) (hm : ∀ i, 0 ≤ m i) :
    (d.charges f m).EI (d.chargesEuler e f m) :=
  h.charges_safe (fun i => .nonneg (hf i) (hm i))

end EI

theorem EIGood.charge (h : d.EIGood e) {x : F L} (hx : d.Adm x)
    {M : Form v} (hM : 0 ≤ M) :
    (d.charge x M).EIGood (d.chargeEuler e x M) :=
  ⟨h.toEI.charge hx hM, h.closed.charge x M⟩

theorem EIGood.charges (h : d.EIGood e) {m : ι → Form v}
    (hf : ∀ i, d.Adm (f i)) (hm : ∀ i, 0 ≤ m i) :
    (d.charges f m).EIGood (d.chargesEuler e f m) :=
  ⟨h.toEI.charges hf hm, h.closed.charges f m⟩

section Central

theorem SafeCharge.indic_top (h : d.EBase) (M : Form v) :
    d.SafeCharge (indic ⊤) M := by
  refine ⟨h.adm_indic h.top, Or.inr ⟨anchor (-1), h.adm_shift h.adm_zero _, ?_, ?_⟩⟩
  · rw [anchor, h.fd_shift h.adm_zero, h.fd_zero, h.fd_indic, neg_one_smul, zero_add]
  · intro z
    rw [OAI.NumberTheory.BSD.RADCOM.indic_top, pair_anchor_left, pair_anchor_left, neg_mul]

theorem EBase.chargeEuler_top (h : d.EBase) (e : Euler v) (M : Form v) :
    d.chargeEuler e (indic ⊤) M = e + d.shiftIncrement M := by
  refine chargeEuler_of_mass d e ?_ ?_ M
  · rw [size_indic, Real.sq_sqrt (len_nonneg _)]
    rfl
  · rw [h.fd_indic, total_smul_avg d h.deg_bot]

/-- EI after shifting by a central rank multiple. -/
theorem EI.charge_top (h : d.EI e) (M : Form v) :
    (d.charge (indic ⊤) M).EI (e + d.shiftIncrement M) := by
  rw [← h.chargeEuler_top]
  exact h.charge_safe (.indic_top h.toEBase _)

theorem EIGood.charge_top (h : d.EIGood e) (M : Form v) :
    (d.charge (indic ⊤) M).EIGood (e + d.shiftIncrement M) :=
  ⟨h.toEI.charge_top M, h.closed.charge _ _⟩

end Central

section Bonus

/-- A bonus claim realized by opposite flags. For each pair p,q,
choose flags x,y (in our application, plus and minus the central
mean score vector for mixed degree). They must cancel both for pairings
and degree. The bonus is a bilinear form b whose value on probe squares
is bounded above as displayed. -/
def OppositeBonus (d : Deg L (Form v)) (b : Euler v) : Prop :=
  b.IsSymm ∧ ∀ p q : Probe v,
    ∃ x y, d.Adm x ∧ d.Adm y ∧ d.fd y = -d.fd x ∧
      (∀ z, pair y z = -pair x z) ∧
      b p.sq q.sq ≤ p.k q * (2 * (p.xy q).dot (d.fd x) - size x ^ 2)

variable {x y : F L} {a c : Side v ι} {b : Euler v}

theorem side_cons_opposite (hp : ∀ z, pair y z = -pair x z) (s : ℝ) :
    d.side (prepend x (prepend y f)) ((a.cons s).cons s) = d.side f a := by
  rw [side_cons, side_cons]
  refine Deg.ext (fun _ => Iff.rfl) fun _ => ?_
  rw [deg_charge, deg_charge, hp, neg_smul, add_assoc, neg_add_cancel, add_zero]

theorem cross_cons_opposite (hx : d.Adm x) (hy : d.Adm y) (hd : d.fd y = -d.fd x)
    (hp : ∀ z, pair y z = -pair x z) (s t : ℝ) :
    d.cross e (prepend x (prepend y f)) ((a.cons s).cons s) ((c.cons t).cons t) =
      d.cross e f a c := by
  have hd' (a : Side v ι) : (d.side f a).fd y = -(d.side f a).fd x := by
    have hp' (z) : pair z y = -pair z x := by rw [pair_comm z y, hp, pair_comm x]
    simp only [hy.fd_side, hx.fd_side, hd, hp', map_neg, neg_mul,
      Finset.sum_neg_distrib, neg_add]
  have hs : size y ^ 2 = size x ^ 2 := by
    rw [← pair_self, ← pair_self, hp, pair_comm x y, hp, neg_neg]
  rw [cross_cons (hx := hx), cross_cons (hx := hy), side_cons, side_cons,
    (hx.side _ _).fd_charge, (hx.side _ _).fd_charge, hd', hd', hp, pair_self, hs,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Gain the bonus in a pure inequality by adding two cancelling
charges to both sides; same-sign diagonal coefficients give us the
latitude to use a mixed coefficient −1 on just one of the charges. -/
theorem EI.forward_bonus (h : d.EI e) (hb : d.OppositeBonus b) (hf : ∀ i, d.Adm (f i)) :
    d.Forward (e + b) f := by
  refine Blendable.forward (h.blendable hf) fun p q {m n} hm hn => ?_
  obtain ⟨x, y, hx, hy, hd, hp, hbonus⟩ := hb.2 p q
  let a : Side v ι := (p.sq, m)
  let c : Side v ι := (q.sq, n)
  let z : Side v (Option ι) := (p.xy q, 0)
  have hc₀ : Coeff (prepend 1 m) (prepend 1 n) 0 :=
    .pure (prepend_nonneg zero_le_one hm) (prepend_nonneg zero_le_one hn)
  have hc : Compatible ((a.cons 1).cons 1) ((c.cons 1).cons 1) (z.cons (-1)) (p.k q) :=
    .mixed p q (hc₀.cons zero_le_one zero_le_one (by norm_num))
  have h' := h.ineq_s (prepend_all hx (prepend_all hy hf)) hc
  rw [Side.cons_add, Side.cons_add, side_cons_opposite hp, side_cons_opposite hp] at h'
  refine le_trans (add_le_add le_rfl ?_) h'
  rw [adjust, cross_cons_opposite hx hy hd hp, cross_cons (hx := hx)]
  change d.cross (e + b) f a c ≤ _
  rw [cross_euler (e := e+b), cross_euler (e := e)]
  dsimp only [z]
  rw [cross_test, side_test, hx.fd_test]
  have pay : (e + b) a.1 c.1 = e a.1 c.1 + b p.sq q.sq := rfl
  rw [pay, zero_apply, zero_apply]
  linarith

theorem EI.gain_bonus (h : d.EI e) (hb : d.OppositeBonus b)
    (hf : ∀ i, d.Adm (f i)) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    d.Gain f a c (d.cross (e+b) f a c) := by
  intro t ht
  rw [← smul_eq_mul, ← map_smul]
  exact h.reversal (h.symm.add hb.1)
    (fun _ hx => h.forward_bonus hb (prepend_all (h.adm hx) hf)) ha (smul_nonneg ht.le hc)

end Bonus

end OAI.NumberTheory.BSD.RADCOM.Deg
