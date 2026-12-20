module
public import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Act

noncomputable section

open OAI.NumberTheory.RankCircuits Filter Topology

namespace OAI.NumberTheory.BSD.RADCOM.CT
open Fan Rostrum Dusk

variable {F : NF} {M : Tape.WeightPlan} {A : Finset Nat.Primes} {c : Camp F M A}
variable {D : Deck} {p : Nat.Primes} {Ω α β ξ : Type}

section Market

/-- A submission with the claimed charge and behavior. -/
lemma submit_sketch [Finite α] [Finite ξ] [Nonempty ξ] (q : Sketch F α ξ)
    (hq : ∀ i j, q.Blurs i j → i = j) (P : Package D F α) :
    ∃ showpiece : Show F α ξ, showpiece.charge = q.charge ∧
      ∀ v j t, stash (P.add showpiece v j t) =
        stage P v j + q.submit P v t := by
  let piece : Show F α ξ := {
    q with
    separate := by
      intro i j h
      by_contra! k
      exact h (hq i j k)
  }
  refine ⟨piece,rfl,fun v j t => ?_⟩
  have add_eq : P.add piece v j t =
    pre Prod.fst (P.state v j) + pre (Prod.map P.read id) (
      (∑ i, (q.hit i).card.dusk v ((q.hit i).sym ∘ Prod.snd)
        (D.a.site (t • (q.hit i).col)) (D.a.site (t • (q.hit i).row)) t t) +
      ∑ i, stamp _ _ (D.a.site (t • (q.note i).p)) (q.note i).read) := rfl
  simp only [add_eq, map_add, map_sum, Charge.Card.pre_dusk, pre_stamp]
  rfl

def rent (P : Package D F α) (v : FinPlace F) (j) (d) :=
  pay d (P.state v j)

lemma crate_price {P : Package D F α} (ready : P.Ready) (v j d) :
    tab d (crate P v j) = rent P v j d :=
  ready.price ..

lemma turn_price_le {P : Package D F α} (ready : P.Ready)
    (w : Wind P.Ω ξ) (cover : ∀ {i j}, w.Matches i j → P.read i = P.read j)
    {r b : ℝ} {v : FinPlace F} {j : Clock} {d}
    (h : tab d (crate P v j + w.launch D v.1 r) ≤ b) :
    rent P v j d + P.turn r v j d ≤ b := by
  have l : badge D v.1 (r • core) P.read ≤ w.launch D v.1 r :=
    badge_le_sum _ fun _ _ => cover
  have e : P.turn r v j d =
      (tab d (crate P v j + badge D v.1 (r • core) P.read)).toReal - rent P v j d := by
    rw [← stash_stamp, show D.a.site (r • core) = D.S.core r by simp [core]]
    rfl
  rw [e, add_sub_cancel]
  have h' := ((tab d).monotone (add_le_add_right l (crate P v j))).trans h
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal ((lt_of_le_of_lt h' (by simp)).ne) ?_]
  exact h'
  apply ne_of_gt
  apply lt_of_lt_of_le _ ((tab d).monotone (le_add_of_nonneg_right (token_nn _)))
  rw [crate_price ready]; simp

end Market

variable [Fintype (Tape.Local F A)]
variable {G : Gala c} {s r k b U : ℝ}
variable {P : Package c.deck F α}
variable {q : Show F α ξ} {a : Act F α P.Ω ξ} {x : Play c ξ}
variable {z : Bool → ∀ v, c.Sample v → ℝ}
variable [Finite ξ]

/-- Victory with chosen award. -/
structure Settle (P : Package c.deck F α) (G : Gala c) (s r k : ℝ)
    (x : Play c ξ) (b : ℝ) (z : Bool → ∀ v, c.Sample v → ℝ)
    (a : Act F α P.Ω ξ) (q : Show F α ξ) (U : ℝ) : Prop where
  hs : 0 < s
  hr : 0 < r
  hk : 0 < k
  hA : A.Nonempty
  valid : Act.Valid P G s r x Eq (fun i j => P.read i = P.read j)
    (k*b - packageFee P c.rhythm.mass r) a
  ready : P.Ready
  revenue : Revenue (means c.table G.lift) P
  award : Award (means c.table G.lift) P q U
  charge : q.charge = a.q.charge
  submit (v j t) : stash (P.add q v j t) = stage P v j + a.q.submit P v t
  bounded (l v) : Mean.Bounded (z l v)
  price (l v d) : tab (G.day v d) (Play.glance l v x) = ↑(k * (factor s l * z l v d))

lemma cash_test [Finite Ω] {d : Day D.S p} {x y : Pouch D p Ω} {b r : ℝ}
    (hx : x ≤ y + cash r) (hy : tab d y ≤ b) :
    tab d x ≤ ↑(b+r) := by
  apply ((tab d).monotone hx).trans
  rw [tab_cash, EReal.coe_add]
  exact add_le_add_left hy _

namespace Settle

variable (H : Settle P G s r k x b z a q U)
include H

lemma tick_price {t : ℝ} (ht : 0 ≤ t) (v j d) :
    tab d (stage P v j + a.q.submit P v t) = ↑(rent P v j d + P.tick q t v j d) := by
  rw [← H.submit, tab_stash, H.award.price _ _ _ ht]
  simp [rent, Package.tick]

/-- At unit scale, Show increment is bounded by short scenario cost plus payment. -/
lemma early {ε : ℝ} (he : 0 < ε) (v : Tape.Local F A) :
    ∀ᶠ j in horizon, ∀ d, P.tick q 1 v.val j (G.day v d) ≤
      k*z false v d + (a.short + ε) := by
  obtain ⟨S',hd⟩ := H.valid.deals v
  filter_upwards [hd.short.deal _ he] with j hj d
  have hp := (hd.discount d).cheaper.trans_eq (H.price false v d)
  rw [factor, one_mul] at hp
  apply le_of_add_le_add_left (a:=rent P v.val j (G.day v d))
  rw [← EReal.coe_le_coe_iff, ← H.tick_price zero_le_one, ← add_assoc]
  apply cash_test hj
  rw [stage, tab_joint _ (crate_price H.ready ..), EReal.coe_add]
  exact add_le_add_right hp _

/-- At long scale, secant backs out a bound after forward delivery. -/
lemma late [WardAPI] [SecantAPI] [Nonempty ξ] {ε : ℝ} (he : 0 < ε)
    (v : Tape.Local F A) :
    ∀ᶠ j in horizon, ∀ d,
      k * (s * z true v d) + 2 * P.turn (s*r) v.val j (G.day v d) ≤
        P.tick q s v.val j (G.day v d) + s*(a.long + a.back + 2*a.fwd) + 4*ε := by
  obtain ⟨_,hd⟩ := H.valid.deals v
  filter_upwards [hd.long.deal _ he, hd.back.deal _ he, hd.fwd.deal _ he]
    with j jl jb jf d
  rw [← add_assoc, stage] at jl
  rw [add_zero] at jb
  have hp := crate_price H.ready v.val j (G.day v d)
  have h := SecantAPI.bound (WardAPI.day G v d) a.w hp (H.price true v d) hd.hold
    (cash_test jb hp.le) (cash_test jl (H.tick_price H.hs.le ..).le)
  have t := turn_price_le H.ready a.w H.valid.cover (cash_test jf h)
  rw [factor] at t
  linarith only [t]

lemma early_mean {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in horizon, ∀ v : Tape.Local F A,
      (means c.table G.lift v.val).avg (P.tick q 1 v.val j) ≤
        k * (c.table.mean (.fin v.val)).avg (z false v) + (a.short + ε) := by
  refine eventually_all.mpr fun v => (H.early he v).mono fun j hj => ?_
  have h := (c.table.mean (.fin v.val)).mono
    ((H.award.bounded v.val j zero_le_one).comp (G.day v))
    (((H.bounded false v).const_mul k).add (.const _)) hj
  simpa only [Mean.add, Mean.const_mul, Mean.const] using! h

lemma mass_pos : 0 < c.rhythm.mass := by
  have := Tape.local_nonempty F H.hA
  exact c.rhythm.mass_pos

lemma upper₀ {ε : ℝ} (he : 0 < ε) :
    c.rhythm.mass * U -
      (k * (c.rhythm.mass * c.pool (z false)) + c.rhythm.mass * (a.short + ε)) ≤
      P.h + a.q.charge + ε := by
  let vs := Finset.univ.map (Function.Embedding.subtype (fun v : FinPlace F => v.1 ∈ A))
  obtain ⟨j,hj,ha⟩ := ((H.early_mean he).and (H.award.budget vs he)).exists
  rw [H.charge, Finset.sum_map, Finset.mul_sum] at ha
  rw [Camp.pool, mul_div_cancel₀ _ H.mass_pos.ne']
  apply le_trans _ ha
  rw [C02.Rhythm.mass, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_left_comm k, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hj v) U) (Tape.weight_pos F v.val).le

lemma upper :
    U ≤ k*c.pool (z false) + a.short + (P.h + a.q.charge)/c.rhythm.mass := by
  rw [← sub_le_iff_le_add', le_div_iff₀ H.mass_pos]
  apply le_of_forall_pos_le_add
  intro ε he
  have h := add_pos one_pos H.mass_pos
  have t := H.upper₀ (div_pos he h)
  linarith only [t, div_mul_cancel₀ ε h.ne']

lemma ceiling :
    U + (a.long + a.back + 2*a.fwd) ≤ k*(c.pool (z false) + b) + 2*r*P.e := by
  have h := H.valid.fee
  rw [Act.fee, packageFee] at h
  have u := H.upper
  rw [add_div] at u
  linarith only [h, u]

end Settle

section

lemma late_scalar (k s cost tick turn U rise target expected ε : ℝ)
    (he : 0 < ε)
    (late : k * (s * cost) + 2 * turn ≤ tick + s * rise + 4 * ε)
    (ceil : s * (U + rise) ≤ s * k * target + 2 * expected) :
    s*k * (cost - target)⁺ ≤ (tick - s*U)⁺ + 2 * |turn - expected| + 4 * ε := by
  rcases le_total (cost - target) 0 with h|h
  · rw [posPart_eq_zero.mpr h, mul_zero]
    positivity
  rw [posPart_eq_self.mpr h]
  linarith only [late,ceil,neg_le_abs (turn - expected),le_posPart (tick - s*U)]

variable {I : Type*}

lemma abs_bdd {f : I → ℝ} (h : Mean.Bounded f) : Mean.Bounded (fun i => |f i|) := by
  simpa [Mean.Bounded]

lemma pos_bdd {f : I → ℝ} (h : Mean.Bounded f) : Mean.Bounded (fun i => (f i)⁺) :=
  Mean.Bounded.sandwich (.const 0) (abs_bdd h) (fun _ => posPart_nonneg _)
    (fun _ => sup_le (le_abs_self _) (abs_nonneg _))

lemma late_avg (μ : Mean I) {cost : I → ℝ} {rise target expected : ℝ}
    {tick turn : Clock → I → ℝ} (hk : 0 < k) (hs : 0 < s)
    (cost_bdd : Mean.Bounded cost)
    (tick_bdd : ∀ j, Mean.Bounded (tick j))
    (turn_bdd : ∀ j, Mean.Bounded (turn j))
    (late : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in horizon, ∀ i,
      k * (s * cost i) + 2 * turn j i ≤ tick j i + s * rise + 4 * ε)
    (ceil : s * (U + rise) ≤ s * k * target + 2 * expected)
    (tick_lim : Tendsto (fun j => μ.avg (fun i => (tick j i - s*U)⁺)) horizon (𝓝 0))
    (turn_lim : Tendsto (fun j => μ.avg (fun i => |turn j i - expected|)) horizon (𝓝 0)) :
    μ.avg (fun i => (cost i - target)⁺) ≤ 0 := by
  apply le_of_mul_le_mul_left _ (mul_pos hs hk)
  rw [mul_zero]
  apply le_of_forall_pos_le_add
  intro ε he
  have lim := (tick_lim.add (turn_lim.const_mul 2)).add_const (4 * (ε/4))
  rw [show 0 + 2*0 + 4*(ε/4) = 0 + ε by ring] at lim
  apply ge_of_tendsto lim
  have he' : 0 < ε/4 := by positivity
  filter_upwards [late _ he'] with j hj
  have h := μ.mono ((pos_bdd (cost_bdd.sub (.const target))).const_mul (s*k))
    (((pos_bdd ((tick_bdd j).sub (.const (s*U)))).add
      ((abs_bdd ((turn_bdd j).sub (.const expected))).const_mul 2)).add (.const _))
    (fun i => late_scalar _ _ _ _ _ _ _ _ _ _ he' (hj i) ceil)
  rw [μ.const_mul, μ.add, μ.add, μ.const_mul, μ.const] at h
  exact h

end

lemma Settle.close [WardAPI] [SecantAPI] [Nonempty ξ] (H : Settle P G s r k x b z a q U)
    (v : Tape.Local F A) :
    (c.table.mean (.fin v.val)).avg (fun d => (z true v d - (c.pool (z false) + b))⁺) ≤ 0 := by
  have hr := (mul_pos H.hs H.hr).le
  have hc := mul_le_mul_of_nonneg_left H.ceiling H.hs.le
  refine late_avg _ H.hk H.hs (H.bounded true v)
    (fun j => (H.award.bounded v.val j H.hs.le).comp (G.day v))
    (fun j => (H.revenue.bounded v.val j hr).comp (G.day v))
    (fun _ he => H.late he v) ?_
    (H.award.upper v.val H.hs.le) (H.revenue.copy v.val hr)
  linarith only [hc]

public theorem economics [WardAPI] [SecantAPI] : EconomicsAPI := by
  constructor
  intro F M A _ hA c G ξ _ _ s r k b hs hr hk x win z hb hp v
  obtain ⟨P,ok,a,ha⟩ := win
  obtain ⟨q,hq,hsub⟩ := submit_sketch a.q (fun _ _ => ha.separate) P
  obtain ⟨U,hU⟩ := G.prizes.award ok q
  have H : Settle P G s r k x b z a q U :=
    ⟨hs,hr,hk,hA,ha,G.prizes.ready ok,G.prizes.revenue ok,hU,hq,hsub,hb,hp⟩
  exact H.close v

end OAI.NumberTheory.BSD.RADCOM.CT
