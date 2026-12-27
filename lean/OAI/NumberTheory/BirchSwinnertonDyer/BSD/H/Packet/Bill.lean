module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Rig

@[expose] public section
noncomputable section

/-!
Bill on a surface: infimal cost, charging excess height and
entropy deficit. At regular sides this is an unrestricted linear
price problem. At all sides we can descend with radix cost.

`a` multiplies height; `s` is a surcharge at which deficit is billed
(total price of entropy P = floor + s). Both nonnegative.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Surface

open Real

variable (S : Surface)

lemma pos : 0 < S.d := zero_lt_one.trans_le S.one_le_d

def floor (r : Request) (a : ℝ) := a * (r.stamp.mass/S.d)

def cost (r : Request) (a s : ℝ) (q : Quote) :=
  a * r.X S.d q + s * (r.D S.d q)⁺

def bill (r : Request) (a s : ℝ) :=
  ⨅ q : {q // S.feasible r q}, S.cost r a s q

variable {r : Request} {a s : ℝ} {q : Quote}

lemma floor_nonneg (ha : 0 ≤ a) : 0 ≤ S.floor r a :=
  mul_nonneg ha (div_nonneg r.stamp.mass_nonneg S.pos.le)

lemma cost_nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) :
    0 ≤ S.cost r a s q :=
  add_nonneg (mul_nonneg ha (S.X_nonneg h)) (mul_nonneg hs (posPart_nonneg _))

lemma cost_regular (h : S.feasible r q) (hr : r.Regular) (a s : ℝ) :
    S.cost r a s q = Φ a (S.floor r a + s) q + s * r.U S.d := by
  rw [cost,posPart_eq_self.mpr (S.D_nonneg h hr),Request.D,Request.X,Φ,floor]
  ring

lemma bill_le (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) :
    S.bill r a s ≤ S.cost r a s q :=
  ciInf_le (f := fun q : {q // S.feasible r q} => S.cost r a s q)
    (by use 0; rintro _ ⟨q,rfl⟩; exact S.cost_nonneg ha hs q.prop) ⟨q,h⟩

lemma le_bill {x : ℝ} (hr : 0 < r.side)
    (h : ∀ q, S.feasible r q → x ≤ S.cost r a s q) :
    x ≤ S.bill r a s := by
  have : Nonempty {q // S.feasible r q} := ⟨⟨_,S.zero _ hr⟩⟩
  exact le_ciInf fun q => h q q.prop

lemma near_bill (a s : ℝ) (hr : 0 < r.side) {ε : ℝ} (he : 0 < ε) :
    ∃ q, S.feasible r q ∧ S.cost r a s q ≤ S.bill r a s + ε := by
  by_contra! h
  exact (lt_add_of_pos_right (S.bill r a s) he).not_ge (S.le_bill hr fun q g => (h q g).le)

lemma bill_nonneg (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side) :
    0 ≤ S.bill r a s :=
  S.le_bill hr fun _ => S.cost_nonneg ha hs

lemma bill_mono (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : s ≤ t) (hr : 0 < r.side) :
    S.bill r a s ≤ S.bill r a t :=
  S.le_bill hr fun _ h => (S.bill_le ha hs h).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (posPart_nonneg _)))

lemma bill_upper (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side) :
    S.bill r a s ≤ s * (r.sector.share * (S.d*r.width)) := by
  apply (S.bill_le ha hs (S.zero _ hr)).trans
  simp only [cost,Request.D,Request.U,Request.X,mul_zero,sub_zero,zero_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) hs
  · exact mul_le_mul_of_nonneg_left (sub_le_self _ r.stamp.len_nonneg) r.sector.share_nonneg
  exact mul_nonneg r.sector.share_nonneg (mul_nonneg S.pos.le (log_nonneg (by exact_mod_cast hr)))

lemma price_le (ha : 0 ≤ a) (h : S.feasible r q) (hr : 0 < r.side)
    {P} (hp : a * P ≤ s) :
    a * r.price S.d P q ≤
      S.cost r a s q + a * (r.sector.share * r.stamp.mass * r.width) := by
  have m := mul_le_mul_of_nonneg_left (S.E_le h hr) (S.floor_nonneg (r := r) ha)
  have eq : S.floor r a * (r.sector.share * (S.d*r.width)) =
      a * (r.sector.share * r.stamp.mass * r.width) := by
    unfold floor
    field_simp [S.pos.ne']
  rw [eq,floor] at m
  rw [Request.price,cost,Request.X]
  linear_combination m + mul_le_mul_of_nonneg_right hp (posPart_nonneg (r.D S.d q))

open Filter Topology

lemma close (C : ℝ) {x y : ℝ} (h : ∀ ε > (0 : ℝ), x ≤ y + C*ε) : x ≤ y := by
  have t : Tendsto (fun z => z) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa using ge_of_tendsto ((t.const_mul C).const_add y)
    (eventually_mem_nhdsWithin.mono fun ε he => h ε he)

lemma bill_descend (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
    {b n : ℕ} (hb : 2 ≤ b) (spare : r.side ≤ (b-1)*n) :
    S.bill (r.resize n) a s ≤ S.bill r a s +
      s * (r.sector.share * (S.d * (log n + log b - r.width))) := by
  rw [← sub_le_iff_le_add]
  refine S.le_bill hr ?_
  intro q h
  let err := r.sector.share * (S.d * (log n + log b - r.width))
  have nb : r.side ≤ n*b := spare.trans (by rw [mul_comm]; gcongr; omega)
  have np : 0 < n := Nat.pos_of_mul_pos_right (hr.trans_le nb)
  have bp : 0 < b := by omega
  have err_nonneg : 0 ≤ err := by
    refine mul_nonneg r.sector.share_nonneg (mul_nonneg S.pos.le (sub_nonneg.mpr ?_))
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast nb)
  refine close (a+s) fun ε he => ?_
  obtain ⟨p,g,x,e⟩ := S.descend h hb hr spare he
  have d : (r.resize n).D S.d p ≤ r.D S.d q + err + ε := by
    unfold err
    simp only [Request.D,Request.U,Request.resize,Request.width]
    linarith only [e]
  have dp : ((r.resize n).D S.d p)⁺ ≤ (r.D S.d q)⁺ + err + ε :=
    max_le (d.trans (by gcongr; exact le_max_left ..)) (by positivity)
  change _ - s * err ≤ _
  have k := S.bill_le ha hs g
  unfold cost at k ⊢
  linear_combination k +
    mul_le_mul_of_nonneg_left x ha + mul_le_mul_of_nonneg_left dp hs

/-- Any fixed width from a wide source. -/
lemma bill_narrow (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
    {n : ℕ} (hn : 0 < n) :
    S.bill (r.resize n) a s ≤ S.bill r a s +
      s * (r.sector.share * (S.d * (2*n/r.side))) := by
  have p : (0:ℝ) < r.side := by positivity
  have np : (0:ℝ) < n := by positivity
  let b := ⌈(r.side : ℝ)/n⌉₊
  have bp : 0 < b := by unfold b; positivity
  refine (S.bill_descend ha hs hr (by omega : 2 ≤ b+1) (n := n) ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ S.pos.le) r.sector.share_nonneg) hs))
  · rw [Nat.add_sub_cancel]
    exact_mod_cast (div_le_iff₀ np).mp (Nat.le_ceil (r.side/(n:ℝ)))
  · rw [Request.width,Nat.cast_add,Nat.cast_one,← log_mul np.ne' (by positivity),
      ← log_div (by positivity) p.ne']
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have k : (b:ℝ)-1 < r.side/n :=
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity))
    apply (le_div_iff₀ p).mpr
    rw [sub_mul,div_mul_cancel₀ _ p.ne']
    linarith only [(lt_div_iff₀ np).mp k]

lemma trimmed (ha : 0 ≤ a) (hs : 0 ≤ s) (h : S.feasible r q) (hr : r.Regular)
    {b n : ℕ} (hb : 2 ≤ b) (spare : r.side ≤ (b-1)*n) :
    S.bill (r.resize n) a s ≤ Φ a (S.floor r a + s) q +
      s * (r.resize n).U S.d + s * r.sector.share * S.d * log b := by
  apply (S.bill_descend ha hs hr.1 hb spare).trans
  apply (add_le_add ((S.bill_le ha hs h).trans_eq (S.cost_regular h hr a s)) le_rfl).trans
  simp only [Request.U,Request.resize,Request.width]
  exact le_of_eq (by ring)

/-- Monotonicity in requested stamp, after adding a baseline. -/
def base (r : Request) (a s : ℝ) :=
  r.sector.share * (a * r.stamp.mass * r.width + s * r.stamp.len)

lemma baseline {t : Stamp} (ha : 0 ≤ a) (hs : 0 ≤ s) (hr : 0 < r.side)
    (sub : t.Sub r.stamp)
    (mass : t.mass ≤ r.stamp.mass) (len : t.len ≤ r.stamp.len) :
    let r' := {r with stamp := t}
    S.bill r' a s + base r' a s ≤ S.bill r a s + base r a s := by
  intro p
  rw [← sub_le_iff_le_add]
  refine S.le_bill hr fun q h => ?_
  have x := mul_le_mul_of_nonneg_left (S.E_le h hr)
    (div_nonneg (sub_nonneg.mpr mass) S.pos.le)
  rw [mul_left_comm _ r.sector.share, ← mul_assoc _ S.d, div_mul_cancel₀ _ S.pos.ne'] at x
  have d : (p.D S.d q)⁺ ≤ (r.D S.d q)⁺ + r.sector.share * (r.stamp.len - t.len) := by
    refine max_le (le_trans ?_ (add_le_add (le_max_left ..) le_rfl)) ?_
    · simp only [Request.D,Request.U,p,Request.width]
      exact le_of_eq (by ring)
    · exact add_nonneg (posPart_nonneg _) (mul_nonneg r.sector.share_nonneg (sub_nonneg.mpr len))
  have b : S.bill p a s ≤ S.cost p a s q := S.bill_le ha hs (S.restamp h sub)
  simp only [base,cost,Request.X,p,Request.width] at x d b ⊢
  linear_combination b + a * x + s * d

/-- Two adjacent bills; convenient for paying overlapping increments. -/
def pair (r : Request) (a s : ℝ) :=
  S.bill r a s + S.bill r a (s/2)

lemma pair_mono (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : s ≤ t) (hr : 0 < r.side) :
    S.pair r a s ≤ S.pair r a t :=
  add_le_add (S.bill_mono ha hs ht hr)
    (S.bill_mono ha (by positivity) (by linarith) hr)

lemma pair_diff (ha : 0 ≤ a) (hs : 0 ≤ s) {t} (ht : 2*s ≤ t)
    {σ τ} (l : s/2 ≤ σ) (h : τ ≤ t) (hτ : 0 ≤ τ)
    (hr : 0 < r.side) :
    S.bill r a τ - S.bill r a σ ≤ S.pair r a t - S.pair r a s := by
  unfold pair
  linarith only [S.bill_mono ha hs (show s ≤ t/2 by linarith) hr,
    S.bill_mono ha hτ h hr, S.bill_mono ha (by positivity) l hr]

end Surface

namespace Rig
open Real Surface

variable {S : Surface} {C : ℕ} {R : ℝ}

lemma trade (rig : Rig S C R) (w : Spin C R)
    (slot : w.slot.Regular)
    {n b : ℕ} (narrow : n ≤ w.side)
    (hb : 2 ≤ b) (spare : w.enlarged.side ≤ (b-1)*n)
    (reg : (w.target.resize n).Regular)
    (full : w.enlarged.Regular)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 2*s ≤ t)
    (p : S.floor w.target w.a + s = w.P)
    (p' : S.floor w.target w.a + t = w.P')
    (low : S.floor w.target w.a ≤ S.floor w.slot w.a)
    (gap : S.floor w.slot w.a ≤ S.floor w.target w.a + s/2) :
    let r := w.target.resize n
    S.bill r w.a t - S.bill r w.a s ≤
      w.m * (S.pair w.slot w.a t - S.pair w.slot w.a s) +
      (w.loss S.d + t * S.d * log b +
        (t-s) * (r.U S.d - w.m * w.slot.U S.d - S.d * w.n * log 2)) := by
  intro r
  let σ := w.P - S.floor w.slot w.a
  let τ := w.P' - S.floor w.slot w.a
  have hσ : s/2 ≤ σ := by unfold σ; linarith
  have hτ : 0 ≤ τ := by unfold τ; linarith
  have pair := mul_le_mul_of_nonneg_left
    (S.pair_diff w.pos.le hs ht hσ (by unfold τ; linarith) hτ slot.1)
    (Nat.cast_nonneg w.m)
  refine close (1 + w.m) fun ε he => ?_
  obtain ⟨q,hq,cheap⟩ := S.near_bill w.a τ slot.1 he
  obtain ⟨x,hx,prior⟩ := S.near_bill w.a s reg.1 he
  obtain ⟨y,z,hy,hz,trade⟩ := rig.round w hq (S.enlarge hx narrow)
  have back := S.bill_le w.pos.le (by linarith : 0 ≤ σ) hz
  rw [S.cost_regular hq slot, show _ + τ = w.P' from add_sub_cancel _ _] at cheap
  rw [S.cost_regular hz slot, show _ + σ = w.P from add_sub_cancel _ _] at back
  rw [S.cost_regular hx reg, show S.floor r _ + s = w.P from p] at prior
  have sub : w.P' - w.P = t - s := by linarith
  rw [Spin.saving,sub] at trade
  have endgame := S.trimmed w.pos.le (by linarith : 0 ≤ t) hy full hb spare
  rw [show w.enlarged.sector.share = 1 from Sector.share_full _,
      show S.floor w.enlarged _ + t = w.P' from p',show w.enlarged.resize n = r from rfl] at endgame
  have diff : t - s = τ - σ := by unfold τ σ; linarith
  have hm := Nat.cast_nonneg (α := ℝ) w.m
  linear_combination pair + endgame + trade + prior + (w.m : ℝ) * cheap +
    (w.m : ℝ) * back + (w.m : ℝ) * w.slot.U S.d * diff

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Rig
