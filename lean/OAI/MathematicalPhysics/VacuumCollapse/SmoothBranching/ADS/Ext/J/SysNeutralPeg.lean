module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTill

/-!
# Reserve pegs

Using one private leg per Reserve lock we can change its dot sum,
or multiply the product over its legs by some factor
(ADS, `janchor`).

Here we choose such pegs coherently, and give a "send" operation:
it takes lock values to wave values supported on just those pegs.
This includes a way of rounding velocities with exact zero lock
sums.

We use two choices:

* A high peg, for buying columns. We use a high leg here because we
  want its power correction cheap.
* A low peg, with its bond companion off all locks. The velocity
  adjustment must respect the lock. We'll pay for its would-be dot
  sum by changing the power of that companion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastAdd

namespace Cabin

/-! ## Choosing and sending on tables -/

variable [Zoom]

section

variable {A B : Tablet}

/-- Total choice with empty tablet allowed (tablet carriers have
nonempty raw representation type). -/
theorem choose_tab {P : A → B → Prop} (h : Lifts (Function.uncurry P))
    (hex : ∀ i, ∃ j, P i j) : ∃ f, Lifts f ∧ ∀ i, P i (f i) := by
  by_cases he : Nonempty A
  · have : Nonempty B := (hex he.some).nonempty
    obtain ⟨f,hf,hP⟩ := (h.restrict (Set.univ ×ˢ Set.univ)).skolem_tab
    exact ⟨f,hf,fun i => hP i (Set.mem_univ _) (hex i)⟩
  · refine ⟨fun i => (he ⟨i⟩).elim, ?_, fun i => (he ⟨i⟩).elim⟩
    refine ⟨fun _ => Classical.ofNonempty, ?_⟩
    intro i
    exact (he ⟨i⟩).elim

open Classical in
def route (P : A → Prop) (f : A → B) (v : A → K) (j : B) :=
  if h : ∃ i, P i ∧ f i = j then v h.choose else 0

theorem route_of_none {P : A → Prop} {f : A → B} {v : A → K} {j}
    (h : ∀ i, P i → f i ≠ j) : route P f v j = 0 :=
  dite_eq_right (fun ⟨i,hi,e⟩ => h i hi e)

theorem route_at {P : A → Prop} {f : A → B} (v : A → K)
    (hf : Set.InjOn f {i | P i}) {i} (hi : P i) :
    route P f v (f i) = v i := by
  have h : ∃ i', P i' ∧ f i' = f i := ⟨i,hi,rfl⟩
  rw [route, dite_eq_left h, hf h.choose_spec.1 hi h.choose_spec.2]

theorem lifts_route {P : A → Prop} {f : A → B} {v : A → K}
    (hf : Set.InjOn f {i | P i}) (lf : Lifts f) (lp : Lifts P) (lv : Lifts v) :
    Lifts (route P f v) := by
  classical
  by_cases he : Nonempty A
  · have hl : LiftsOn (fun x : B × A => P x.2 ∧ f x.2 = x.1)
        (Set.univ ×ˢ Set.univ) :=
      (LiftsOn.id.snd.post lp).and ((LiftsOn.id.snd.post lf).eq LiftsOn.id.fst)
    obtain ⟨g,lg,hg⟩ := hl.skolem_tab
    apply (hl.ex_tab.if_then_else (lg.post lv) (.const 0)).congr
    intro j hj
    dsimp only
    by_cases h : ∃ i, P i ∧ f i = j
    · rw [ite_eq_left h]
      obtain ⟨h₁,h₂⟩ := hg j hj h
      exact (route_at v hf h₁).symm.trans (congrArg (route P f v) h₂)
    · rw [ite_eq_right h, route, dite_eq_right h]
  · exact (LiftsOn.const 0).congr (fun _ _ => (route_of_none (fun i => (he ⟨i⟩).elim)).symm)

end

/-! ## Simple words -/

end Cabin

theorem Word.map_ink_support {A : Type} (u : Word A) (h : ∀ i, |u i| ≤ 1) :
    u.ink.map Prod.snd = u.support.val := by
  rw [Word.ink, Multiset.map_bind]
  refine Eq.trans (b := u.support.val.bind fun i => {i}) (Multiset.bind_congr ?_)
    ((Multiset.bind_singleton _ id).trans (Multiset.map_id _))
  intro i hi
  have hi' := Finsupp.mem_support_iff.mp hi
  have hm := abs_le.mp (h i)
  rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate,
    ← Multiset.replicate_add, show (u i).toNat + (-u i).toNat = 1 by omega,
    Multiset.replicate_one]

namespace Cabin
variable [Zoom]

/-! ## Pegs -/

def ReserveLock {b : Book} (h : b.Lock) := b.lockTeam h = .reserve

instance {b : Book} (h : b.Lock) : Decidable (ReserveLock h) :=
  inferInstanceAs (Decidable (b.lockTeam h = .reserve))

structure Peg (b : Book) (w : Weight) where
  index : b.Lock → b.Wave
  member {h} : ReserveLock h → index h ∈ (b.lock h).support
  weight {h} : ReserveLock h → b.weight (index h) = w
  off {h} : ReserveLock h → b.bond (index h) ∉ (b.lock h).support
  lifts : Lifts index

variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

namespace Peg

open scoped Finset

section Choice
open scoped StampCalc

variable (hb : b.Structural s)
include hb

private theorem count (h : b.Lock) (w : Weight) :
    b.count (b.lock h) w = #{i ∈ (b.lock h).support | b.weight i = w} := by
  rw [Finset.card, Finset.filter_val, ← Word.map_ink_support _ (hb.lock_simple h),
    ← Multiset.countP_eq_card_filter, Multiset.countP_map]
  exact Multiset.countP_eq_card_filter _ _

private theorem exists_high (h : b.Lock) (hh : ReserveLock h) :
    ∃ i ∈ (b.lock h).support, b.weight i = .resHi ∧
      b.bond i ∉ (b.lock h).support := by
  have hc : 0 < b.count (b.lock h) .resHi := (hb.res_count h hh).1.symm ▸ Nat.succ_pos _
  rw [count hb, Finset.card_pos] at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨hi,hwi⟩ := Finset.mem_filter.mp hi
  refine ⟨i, hi, hwi, fun hbond => ?_⟩
  obtain ⟨k,_,hk,hr⟩ := hb.res_pair h hh
  rcases (hr i hi).mp hbond with e|e
  · rw [e, hk] at hwi; contradiction
  · rw [e, hb.weight_bond, hk] at hwi; contradiction

private theorem exists_low (h : b.Lock) (hh : ReserveLock h) :
    ∃ i ∈ (b.lock h).support, b.weight i = .resLo ∧
      b.bond i ∉ (b.lock h).support := by
  classical
  have hL : 4 ≤ s.L := by
    have hh' : (4 : ℝ)*s.weight ≤ s.L*s.weight := by stamp_calc s.weight_pos []
    exact_mod_cast le_of_mul_le_mul_right hh' s.weight_pos
  have hc : 2 < b.count (b.lock h) .resLo := by
    rw [(hb.res_count h hh).2]
    omega
  rw [count hb] at hc
  obtain ⟨k,_,_,hr⟩ := hb.res_pair h hh
  by_contra! hall
  apply hc.not_ge
  have hle : #({k, b.bond k} : Finset _) ≤ 2 := (Finset.card_pair (hb.bond_ne k).symm).le
  refine le_trans (Finset.card_le_card ?_) hle
  intro i hi
  obtain ⟨hi,hwi⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_insert, Finset.mem_singleton, ← hr i hi]
  exact hall i hi hwi

theorem exists_peg (w : Weight) (hw : w = .resHi ∨ w = .resLo) :
    Nonempty (Peg b w) := by
  let P (h : b.Lock) (i : b.Wave) :=
    ReserveLock h → b.lock h i ≠ 0 ∧ b.weight i = w ∧ b.lock h (b.bond i) = 0
  have lp : Lifts (Function.uncurry P) :=
    let l := (LiftsOn.id (A := b.Lock × b.Wave) (U := Set.univ))
    let v := l.fst.post hb.lifts_lock
    ((l.fst.post hb.lifts_lockTeam).eq (.const _)).imp
      (((v.word_apply l.snd).eq (.const _)).not.and <|
        ((l.snd.post hb.lifts_weight).eq (.const _)).and
        ((v.word_apply (l.snd.post hb.lifts_bond)).eq (.const _)))
  have hex (h) : ∃ i, P h i := by
    by_cases hh : ReserveLock h
    · have h₀ : ∃ i ∈ (b.lock h).support, b.weight i = w ∧
            b.bond i ∉ (b.lock h).support := by
        rcases hw with rfl|rfl
        · exact exists_high hb h hh
        · exact exists_low hb h hh
      obtain ⟨i,hi,hwi,hbi⟩ := h₀
      exact ⟨i, fun _ => ⟨Finsupp.mem_support_iff.mp hi, hwi,
        Finsupp.notMem_support_iff.mp hbi⟩⟩
    · have ht := (hb.lock_team h).resolve_left hh
      have hn : 0 < b.count (b.lock h) .tanNode := by
        rw [(hb.tan_count h ht).1]
        have hm : 0 < (s.v 230.1)*s.weight := by stamp_calc s.weight_pos []
        exact Nat.mul_pos (Nat.succ_pos _)
          (Nat.cast_pos.mp (pos_of_mul_pos_left hm s.weight_pos.le))
      rw [count hb, Finset.card_pos] at hn
      exact ⟨hn.choose, fun h => (hh h).elim⟩
  obtain ⟨f,lf,hf⟩ := choose_tab lp hex
  exact ⟨⟨f, fun hh => Finsupp.mem_support_iff.mpr (hf _ hh).1,
    fun hh => (hf _ hh).2.1,
    fun hh => Finsupp.notMem_support_iff.mpr (hf _ hh).2.2, lf⟩⟩

end Choice

/-! ## Transmission -/

variable {w : Weight} (p : Peg b w)

/-- Send each lock value to just the indexed wave. -/
def send (v : b.Lock → K) := route ReserveLock p.index v

omit [Request] [Design] [Forecast] in
theorem cases_send (v : b.Lock → K) (i) :
    p.send v i = 0 ∨ ∃ h, ReserveLock h ∧ p.index h = i ∧ p.send v i = v h := by
  rw [send, route]
  split
  next he => exact Or.inr ⟨he.choose, he.choose_spec.1, he.choose_spec.2, rfl⟩
  next => exact Or.inl rfl

omit [Request] [Design] [Forecast] in
theorem send_other (v : b.Lock → K) {i} (hi : b.weight i ≠ w) :
    p.send v i = 0 := by
  apply route_of_none
  rintro h hh rfl
  exact hi (p.weight hh)

variable (hb : b.Structural s)
include hb

theorem inj : Set.InjOn p.index {h | ReserveLock h} := by
  intro h hh h' hh' e
  exact hb.res_uniq h h' _ hh (p.member hh) (e ▸ p.member hh')

theorem lifts_send {v : b.Lock → K} (hv : Lifts v) : Lifts (p.send v) :=
  lifts_route (p.inj hb) p.lifts (hb.lifts_lockTeam.eq (.const _)) hv

theorem send_index (v : b.Lock → K) {h} (hh : ReserveLock h) :
    p.send v (p.index h) = v h :=
  route_at v (p.inj hb) hh

theorem send_skip (v : b.Lock → K) {h i}
    (hi : i ∈ (b.lock h).support) (hne : i ≠ p.index h) :
    p.send v i = 0 := by
  apply route_of_none
  rintro k hk rfl
  exact hne (congrArg p.index (hb.res_uniq k h _ hk (p.member hk) hi))

theorem send_bond (v : b.Lock → K) {h i} (hi : i ∈ (b.lock h).support) :
    p.send v (b.bond i) = 0 := by
  apply route_of_none
  intro k hk e
  have hm : b.bond (p.index k) ∈ (b.lock h).support := by rwa [e, hb.bond_bond]
  have e := hb.res_bond k h _ hk (p.member hk) hm
  subst k
  exact p.off hk hm

theorem lock_dot (v : b.Lock → K) {h} (hh : ReserveLock h) :
    (b.lock h).dot (p.send v) = b.lock h (p.index h) • v h := by
  rw [Word.dot_def, Finset.sum_eq_single_of_mem (p.index h) (p.member hh),
    p.send_index hb v hh]
  intro i hi hne
  rw [p.send_skip hb v hi hne, smul_zero]

theorem lock_product (v : b.Lock → K) {h} (hh : ReserveLock h) :
    ∏ i ∈ (b.lock h).support, (1 + p.send v i) = 1 + v h := by
  rw [Finset.prod_eq_single_of_mem (p.index h) (p.member hh), p.send_index hb v hh]
  intro i hi hne
  rw [p.send_skip hb v hi hne, add_zero]

/-- Lock command sent to clear the total. -/
def order (v : b.Wave → K) (h : b.Lock) : K :=
  -(b.lock h (p.index h) : K) * (b.lock h).dot v

def ballast (v : b.Wave → K) := p.send (p.order v)

theorem lifts_ballast {v : b.Wave → K} (hv : Lifts v) : Lifts (p.ballast v) := by
  apply p.lifts_send hb
  exact (((hb.lifts_lock.word_apply p.lifts).standard (Int.cast (R := K))).neg).mul
    (hb.lifts_lock.word_dot (f := fun _ i => v i) (LiftsOn.id.snd.post hv))

theorem lock_ballast (v : b.Wave → K) {h} (hh : ReserveLock h) :
    (b.lock h).dot (v + p.ballast v) = 0 := by
  rw [Word.dot_add, ballast, p.lock_dot hb _ hh, zsmul_eq_mul, order]
  have hs := abs_le.mp (hb.lock_simple h (p.index h))
  have hn := Finsupp.mem_support_iff.mp (p.member hh)
  have : b.lock h (p.index h) = -1 ∨ b.lock h (p.index h) = 1 := by omega
  rcases this with e|e <;> simp [e]

omit [Request] [Design] [Forecast] hb in
theorem price_ballast_dot {v : b.Wave → K} {q : ℝ}
    (hv : ∀ h, ReserveLock h → Price q ((b.lock h).dot v)) :
    Price q (p.ballast v) := by
  intro i
  rcases p.cases_send (p.order v) i with z|⟨h,hh,_,e⟩
  · rw [ballast, z]; exact .zero
  · rw [ballast, e]
    exact unit_mul (Price.intCast _).neg (hv h hh)

theorem price_ballast {v : b.Wave → K} {q : ℝ}
    (hv : ∀ i, b.team i = .reserve → Price q (v i)) :
    Price q (p.ballast v) := by
  apply p.price_ballast_dot
  intro h hh
  apply Price.sum
  intro i hi
  dsimp only
  rw [zsmul_eq_mul]
  exact unit_mul (.intCast _) (hv i ((hb.lock_support h i hi).trans hh))

end Peg

/-- Sufficient to clear the Reserve locks, if all Tanner coordinates
are untouched (zero). -/
theorem annihilates (hb : b.Structural s) {v : b.Wave → K}
    (hr : ∀ h, ReserveLock h → (b.lock h).dot v = 0)
    (ht : ∀ i, b.team i = .tanner → v i = 0) :
    Pod.Annihilates b v := by
  rintro m ⟨z,hm,_⟩
  rw [hm, Book.read, Word.dot_dot]
  apply Eq.trans _ (z.dot_zero)
  congr 1
  funext idx
  rcases idx with h|p
  · rcases hb.lock_team h with hh|hh
    · exact hr h hh
    · apply Eq.trans _ ((b.lock h).dot_zero)
      exact Word.dot_congr _ (fun i hi => ht i ((hb.lock_support h i hi).trans hh))
  · apply Eq.trans _ ((b.probe p).dot_zero)
    apply Word.dot_congr
    intro i hi
    exact ht i (congrArg Weight.team (hb.probe_support p i hi))

/-! ## Rounding the velocity

The floor operation on `K` need not lift; we apply a floor to
representatives. For a single raw floor, the argument is as in
`IntK.exists_floor`. -/

open Ultra

omit [Request] [Design] [Forecast] in
private theorem read_floor {a : K} {x : Hy ℝ} (hx : Reads a x) :
    ∃ b : K, Reads b (↑⌊x⌋) ∧ Price 0 (b - a) := by
  have hm : Moderate ↑⌊x⌋ := by
    have : Moderate (x - ↑⌊x⌋) :=
      (Moderate.const 1).of_bound (.of_le
        (.of_forall (sub_nonneg.mpr (Int.floor_le _)))
        (.of_forall (sub_le_iff_le_add'.mpr (Int.lt_floor_add_one _).le)))
    simpa only [sub_sub_cancel] using hx.moderate.sub this
  obtain ⟨b,hb⟩ := hm.exists_value
  have h₁ : b ≤ a := hb.le hx (.of_forall (Int.floor_le _))
  have h₂ : a ≤ b+1 := hx.le (hb.add .one) (.of_forall (Int.lt_floor_add_one _).le)
  refine ⟨b, hb, Price.one.of_abs_le ?_⟩
  rw [abs_one, abs_sub_le_iff]
  exact ⟨(sub_nonpos.mpr h₁).trans zero_le_one, sub_le_iff_le_add'.mpr h₂⟩

omit [Request] [Design] [Forecast] in
theorem lift_round {A R : Type} [Reps A R] [DiscreteZ A] {f : A → K} (hf : Lifts f) :
    ∃ g : A → K, Lifts g ∧ Price 0 (g - f) ∧ ∀ i, IntK (g i) := by
  obtain ⟨raw,hraw⟩ := hf
  choose g r p using (fun i => read_floor (hraw.reads_univ (.rep i)))
  refine ⟨g, ⟨fun x => ↑⌊raw x⌋, ?_⟩, p, fun i => ⟨_, r i⟩⟩
  intro i _ x hx
  apply (r i).congr
  exact (((Reads.rep i).eq_iff hx).mp rfl).mono (by intro _ e; rw [e])

omit [Request] [Design] [Forecast] in
theorem Peg.ballast_int {t : Weight} (p : Peg b t)
    {v : b.Wave → K} {q : K} (hv : ∀ i, IntK (v i / q)) (i) :
    IntK (p.ballast v i / q) := by
  rw [Peg.ballast]
  rcases p.cases_send (p.order v) i with z | ⟨h,_,_,e⟩
  · rw [z, zero_div]; exact .zero
  · rw [e, Peg.order, mul_div_assoc, Word.dot_def, Finset.sum_div]
    refine (IntK.intCast _).neg.mul ?_
    refine Finset.sum_induction _ _ (fun _ _ => IntK.add) .zero (fun i _ => ?_)
    rw [zsmul_eq_mul, mul_div_assoc]
    exact (IntK.intCast _).mul (hv i)

theorem velocity_round (hs : s.Valid) (hb : b.Structural s)
    {v : b.Wave → K} (lv : Lifts v)
    (hr : ∀ h, ReserveLock h → (b.lock h).dot v = 0)
    (ht : ∀ i, b.team i = .tanner → v i = 0) :
    ∃ w : b.Wave → K, Lifts w ∧ Price (s.fy s.meshCost) (w-v) ∧
      (∀ i, IntK (w i / s.mesh)) ∧
      Pod.Annihilates b w ∧ (∀ i, b.team i = .tanner → w i = 0) := by
  obtain ⟨g,lg,pg,ig⟩ := lift_round (lv.mul (.const s.mesh⁻¹))
  let r i := if b.team i = .tanner then 0 else g i * s.mesh
  have lr : Lifts r :=
    (hb.lifts_weight.standard fun t => t.team = .tanner).if_then_else (.const _) (lg.mul (.const _))
  have hn := hs.clk.mesh_pos.ne'
  have ir (i) : IntK (r i / s.mesh) := by
    unfold r
    split
    · rw [zero_div]; exact .zero
    · rw [mul_div_cancel_right₀ _ hn]; exact ig i
  have pr (i) : Price (s.fy s.meshCost) (r i - v i) := by
    unfold r
    split
    next hi => rw [ht i hi, sub_zero]; exact .zero
    next =>
      have h := unit_mul (pg i) hs.clk.mesh_price
      dsimp only [Pi.sub_apply] at h
      rwa [sub_mul, inv_mul_cancel_right₀ hn] at h
  obtain ⟨p⟩ := Peg.exists_peg hb _ (.inl rfl)
  have z (i) (hi : b.team i = .tanner) : (r + p.ballast r) i = 0 := by
    have e : b.weight i ≠ .resHi := by intro h; rw [Book.team, h] at hi; contradiction
    rw [Pi.add_apply, Peg.ballast, p.send_other _ e, add_zero]
    exact ite_eq_left hi
  refine ⟨r + p.ballast r, lr.add (p.lifts_ballast hb lr), ?_, ?_,
    annihilates hb (fun _ => p.lock_ballast hb r) z, z⟩
  · rw [add_sub_right_comm]
    refine Price.add (show Price (s.fy s.meshCost) (r-v) from pr) (p.price_ballast_dot ?_)
    intro h hh
    rw [← sub_zero ((b.lock h).dot r), ← hr h hh, ← Word.dot_sub]
    apply Price.sum
    intro i _
    dsimp only
    rw [zsmul_eq_mul]
    exact unit_mul (.intCast _) (pr i)
  · intro i
    rw [Pi.add_apply, add_div]
    exact (ir i).add (p.ballast_int ir i)

end Cabin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
