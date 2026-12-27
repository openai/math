module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Grain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Market
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Coil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Spin.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Ordinary

noncomputable section

/-!
Rigging the market.

Dyadic round: reveal the sum of old target, coil output, and tape.
The residual entropy is at most that of the old target (decode coil
using tape divisibility). Therefore may shift this comparison from
the new price back to the old price. Then reveal the slots,
finally probe (after which all entropy is exhausted).
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet

open NumberField

variable {F K A B L : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]
    {β : Basis K} {g : K →ₐ[ℚ] F} {C : ℕ} {R : ℝ} {v : FPlace F}

lemma Shows.sell [Finite L] [Nonempty L]
    {r : Request} {X : Stock F A} {x : A → L → 𝓞 K} (h : Shows β g r X x)
    (ready : X.Ready r.sector.axis) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) (p : ℝ) :
    ∃ q Y, Possible β g r q ∧ X.Yields r.sector.axis Y id ∧
      (Y.map x).Also r.sector.axis.val ∧
      size L * Φ a p q + Y.pot r.sector.axis a p ≤ X.pot r.sector.axis a p + ε := by
  obtain ⟨q,Y,b,r,c,f,-,en,ht⟩ := h.reveal ready (div_pos he ha)
  refine ⟨q,Y,b,c.yields r,f,?_⟩
  have s := mul_le_mul_of_nonneg_left ht ha.le
  rw [mul_add _ X.height,mul_div_cancel₀ _ ha.ne'] at s
  unfold Stock.pot Φ
  linear_combination s - p * en

namespace Spin
variable (w : Spin C R)

lemma joint (X : Stock F A) (Y : Stock F B) :
    ∃ Z : Stock F (A × B), X.Yields w.e Z Prod.fst ∧ Y.Yields w.e Z Prod.snd ∧
      w.now Z ≤ w.now X + w.now Y := by
  let T := X.prod Y
  have d := T.continues_promote w.e
  have r := T.ready_promote w.e
  refine ⟨_,⟨(X.continues_prod_left ..).trans (d.map _),r⟩,
    ⟨(X.continues_prod_right ..).trans (d.map _),r⟩,?_⟩
  unfold now Stock.pot T
  rw [Stock.entropy_promote,Stock.entropy_prod]
  linear_combination mul_le_mul_of_nonneg_left
    ((T.height_promote w.e).trans (X.height_prod Y)) w.pos.le

lemma shift (X : Stock F A) (Y : Stock F B)
    (h : Y.entropy w.e.val ≤ X.entropy w.e.val) :
    w.now X - w.now Y ≤ w.later X - w.later Y := by
  unfold now later Stock.pot
  linear_combination mul_le_mul_of_nonneg_left h (sub_nonneg.mpr w.prices.2)

variable {w} (c : Coil w.toSpool β g v L) (t : w.Tape β g v L)
  {X : Stock F (L → 𝓞 K)}
local notation "Card" => (L → 𝓞 K) × c.A × t.Card

def sum (a : Card) : L → 𝓞 K := a.1 + c.out a.2.1 + t.tape a.2.2

def slotOut (a : Card) := c.slot a.2.1

structure Linked (X : Stock F (L → 𝓞 K)) (Y : Stock F (Card)) : Prop where
  prior : X.Yields w.e Y Prod.fst
  coil : c.stock.Yields w.e Y (fun a => a.2.1)
  tape : t.X.Yields w.e Y (fun a => a.2.2)

variable {c t} {Y : Stock F ((L → 𝓞 K) × c.A × t.Card)}

namespace Linked
variable (h : Linked c t X Y)
include h

lemma yields {Z} (d : Y.Yields w.e Z id) : Linked c t X Z :=
  ⟨h.prior.trans d,h.coil.trans d,h.tape.trans d⟩

lemma shows (fit : Fits β g w.target X) :
    Shows β g w.enlarged Y (sum c t) := by
  have p := fit.shows.pull h.prior.cont
  have q := c.shows.pull h.coil.cont
  have r := t.shows.pull h.tape.cont
  refine ⟨fun _ m => (Finset.notMem_empty _ m).elim,?_,fun l =>
    ((p.tag l).add (q.tag l)).add (r.tag l)⟩
  intro a ha l i
  have x := p.cube a ha l i
  have y := q.cube a ha l i
  have z := r.cube a ha l i
  simp only [Function.comp_apply,id_eq,enlarged,Spool.target,Request.resize,
    sum,Pi.add_apply,map_add,Finsupp.add_apply,Set.mem_Ico] at x y z ⊢
  have n : w.side+w.side+(w.Q+2)*w.side ≤ (w.Q+10)*w.side := by
    rw [Nat.add_mul,Nat.add_mul]
    omega
  constructor <;> omega

lemma decode (total : Y.Agree w.e v (sum c t)) (prior : Y.Agree w.e v Prod.fst) :
    Y.Agree w.e v id := by
  have dif (u : Y.QuietPair w.e v) :
      c.out u.a.2.1 - c.out u.b.2.1 = -(t.tape u.a.2.2 - t.tape u.b.2.2) := by
    have e := total u
    rw [sum,sum,prior u,add_assoc,add_assoc] at e
    rw [neg_sub,sub_eq_sub_iff_add_eq_add]
    exact (add_left_cancel e).trans (add_comm ..)
  have coil : Y.Agree w.e v (fun a => a.2.1) := by
    apply c.decode h.coil
    intro l u
    rw [← Pi.sub_apply,dif,Pi.neg_apply,dvd_neg]
    have m := t.multiple h.tape u l
    rw [M,Nat.cast_pow] at m
    exact m
  have tape : Y.Agree w.e v (fun a => a.2.2) := by
    apply t.recover h.tape
    intro u
    have e := dif u
    have k := coil u
    dsimp only at k
    simpa [k,eq_comm,sub_eq_zero] using e
  exact fun u => Prod.ext (prior u) (Prod.ext (coil u) (tape u))

lemma shift_price (fixed : (Y.map (sum c t)).Also w.e.val) :
    w.now X - w.now Y ≤ w.later X - w.later Y := by
  apply shift
  rw [carries h.prior.ready _ v
    (fun d => (h.yields d).decode (fixed.yields_agree d v))]
  exact h.prior.cont.entropy_le _

lemma close (total : Y.Agree w.e v (sum c t)) (slots : Y.Agree w.e v (slotOut c t))
    (tape : Y.Agree w.e v (fun a => a.2.2)) : 0 ≤ w.later Y := by
  have all : Y.Agree w.e v id := by
    intro u
    have c' : u.a.2.1 = u.b.2.1 := c.recover h.coil slots u
    have t' : u.a.2.2 = u.b.2.2 := tape u
    refine Prod.ext ?_ (Prod.ext c' t')
    have e := total u
    rw [sum,sum,c',t'] at e
    exact add_right_cancel (add_right_cancel e)
  rw [later,Stock.pot,all.exhaust h.prior.ready,mul_zero,sub_zero]
  exact mul_nonneg w.pos.le Y.height_nonneg

end Linked

variable (c t) [Finite L] [Nonempty L]
local notation "dK" => (Module.finrank ℚ K : ℝ)

include t in
/-- The two sales. -/
lemma compare (fit : Fits β g w.target X) {ε : ℝ} (he : 0 < ε) :
    ∃ y z, Possible β g w.enlarged y ∧ Possible β g w.slot z ∧
      size L * (Φ w.a w.P' y + w.m * Φ w.a w.P z) ≤
        w.later X + w.now c.stock + size L * dK * w.n * w.ticket + ε := by
  obtain ⟨ct,hc,ht,bc⟩ := w.joint c.stock t.X
  obtain ⟨U,x,gap,bu⟩ := w.joint X ct
  have h : Linked c t X U := ⟨x,hc.trans gap,ht.trans gap⟩
  obtain ⟨y,Y,hy,yield,total,first⟩ :=
    (h.shows fit).sell x.ready w.pos (half_pos he) w.P'
  have k := h.yields yield
  have sh := k.shift_price total
  have slot : Shows β g w.slot Y (slotOut c t) := c.inputs.pull k.coil.cont
  have : Nonempty (Fin w.m) := Fin.pos_iff_nonempty.mp w.m_pos
  obtain ⟨z,Z,hz,d,slots,second⟩ :=
    slot.sell k.prior.ready w.pos (half_pos he) w.P
  obtain ⟨W,w',agree,last⟩ := t.pay (k.yields d).tape
  have low := (k.yields (d.trans w')).close
    (total.yields_agree (d.trans w') v) (slots.yields_agree w' v) (agree w'.ready.self)
  refine ⟨y,z,hy,hz,?_⟩
  change _ + w.now Y ≤ w.now U + _ at first
  change _ + w.later Z ≤ w.later Y + _ at second
  rw [size_prod, size_card, Fintype.card_fin] at second
  linarith only [bc,bu,first,second,sh,last,low]

omit [NumberField K] in
lemma scaled (w : Spin C R)
    (X : Stock F (L → 𝓞 K)) {q : Quote}
    (en : (val w.e X).E = q.E) (ht : (val w.e X).h ≤ q.h) (P : ℝ) :
    X.pot w.e w.a P ≤ size L * Φ w.a P q := by
  rw [Φ,mul_sub,← en,mul_left_comm _ P,size_mul_E]
  refine sub_le_sub ?_ le_rfl
  rw [mul_left_comm,← size_mul_h w.e X]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (size_pos L).le) w.pos.le

variable (w)

lemma loss_tally (hc : 1 ≤ C) (d : ℝ) :
    w.P' * (w.m / w.N) + d * w.n * w.ticket + w.m / (w.Q : ℝ) ≤
      w.loss d - w.saving d := by
  have hp := w.prices.1.trans w.prices.2
  have cost := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg w.m)
    w.Qpos (w.qval.trans_le w.precision)) hp
  have bound := div_le_div_of_nonneg_right (le_mul_of_one_le_left
    (show 0 ≤ w.m * (1+w.P') by positivity) (show (1:ℝ) ≤ C by exact_mod_cast hc)) w.Qpos.le
  unfold loss saving ticket
  linear_combination cost + bound

lemma round (gr : Grain β R) (hc : 1 ≤ C)
    (hprefix : Gates.prefixCost + 2 ≤ C) (hmarker : markerCost ≤ C)
    {q t} (hq : Possible β g w.slot q) (ht : Possible β g w.target t) :
    ∃ y z, Possible β g w.enlarged y ∧ Possible β g w.slot z ∧
      Φ w.a w.P' y + w.m * Φ w.a w.P z ≤
        Φ w.a w.P t + w.m * Φ w.a w.P' q + w.loss dK - w.saving dK := by
  obtain ⟨L,_,_,S,X,slot,target,se,sh,xe,xh⟩ := hq.two ht
  obtain ⟨v,hv⟩ := exists_fplace F Nat.prime_two
  obtain ⟨c,ch,ce⟩ := w.coil hprefix gr hv slot
  have spend : w.now c.stock ≤ w.m * S.pot w.e w.a w.P' + size L * (w.P' * (w.m / w.N)) := by
    unfold now Stock.pot
    linarith only [mul_le_mul_of_nonneg_left ch w.pos.le,
      mul_le_mul_of_nonneg_left ce (w.prices.1.trans w.prices.2)]
  obtain ⟨tape⟩ := Tape.exists_tape w β g hv hmarker L
  obtain ⟨y,z,hy,hz,h⟩ := compare c tape target (mul_pos (size_pos L)
    (div_pos (Nat.cast_pos.mpr w.m_pos) w.Qpos))
  refine ⟨y,z,hy,hz,le_of_mul_le_mul_left (h.trans ?_) (size_pos L)⟩
  unfold later
  linear_combination spend + scaled w X xe xh w.P +
    mul_le_mul_of_nonneg_left (scaled w S se sh w.P') (Nat.cast_nonneg w.m) +
    mul_le_mul_of_nonneg_left (w.loss_tally hc dK) (size_pos L).le

end Spin

public def rigCost : ℕ := max 10000 (max (Gates.prefixCost+2) Spin.markerCost)

public theorem market_rig [IsGalois ℚ F] (g : K →ₐ[ℚ] F)
    (gr : Grain β R) (hc : rigCost ≤ C) : Rig (market β g) C R := by
  rw [rigCost,max_le_iff,max_le_iff] at hc
  exact ⟨hc.1,gr.one_le,ordinary g gr,
    (fun w => w.raise hc.2.1 gr),
    (fun w => w.round gr ((by decide : 1 ≤ 10000).trans hc.1) hc.2.1 hc.2.2)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
