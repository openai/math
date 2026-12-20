module
public import OAI.NumberTheory.BSD.C02.Angle.Comparison
public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Packet.API
public import OAI.NumberTheory.BSD.C02.Chime.API

import OAI.NumberTheory.BSD.C02.Angle.Trial
import OAI.NumberTheory.BSD.C02.Angle.Asymptote
import OAI.NumberTheory.BSD.C02.Courier.Ledger
import OAI.NumberTheory.BSD.C02.Courier.Shell
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Aggregate comparison

Apply the trial inequality to the middle patterns. Pass to endpoints
via the courier comparison and the invariance of the middle-pattern
bill.
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Angle

open Packet Mill Filter
open scoped NumberField FastToll

variable {K : NF} {s : Scale} {ι : Type} [Fintype ι] {P : ι → Stamp K s}
variable {g : Grid} {n : ℕ+} {α : Type} [Finite α] [Nonempty α]
variable {v : K.Pl}

private abbrev Index (P : ι → Stamp K s) (g : Grid) (n : ℕ+) :=
  Σ i, (P i).Occ g n

namespace Context

variable (A : Context P g n α)

private def atCart (v : K.Pl) (i : Index P g n) (p : Mail) :=
  p.cart ((P i.1).color v) (A.x i.1 i.2) ((P i.1).order n)

private def ring [Timbre] (p : Index P g n → Mail)
    (d : ℝ) (v : K.Pl) : Toll v.1 α :=
  enc v.2 (Config.scale d A.cfg) * ∏ i, (A.atCart v i (p i)).run

section
variable [Timbre] [Chime.API] [RunFacts] [Charge]

omit [Nonempty α] in
private lemma mail_record (i : Index P g n) (p : Mail) (z : Site) :
    (A.atCart v i p).run.Pays (Bell.record v.1 (A.x i.1 i.2) z) := by
  induction p with
  | hold x =>
    rw [atCart, Mail.cart, Cart.run_hold]
    exact Bell.record_pays ..
  | mark x u =>
    rw [atCart, Mail.cart]
    have hold := (Charge.branch_hold x ((P i.1).color v) 0 (A.x i.1 i.2)
      ((P i.1).order n) u).le
    rw [Cart.run_hold] at hold
    exact .trans (.of_le hold) (Bell.record_pays ..)
  | join x y hx _ =>
    rw [atCart, Mail.cart]
    exact .trans (.of_le Cart.Gives.left.le) hx

variable [CourierAPI]

private lemma ring_safe (p : Index P g n → Mail) {d : ℝ} (hd : 0 < d) :
    (A.ring p d v).Safe := by
  constructor
  · apply (enc_safe v.2 (A.valid.scale hd.le)).lower.of_pays
    rw [map_add, enc_add]
    simp only [map_sum, Config.scale_record, enc_sum, enc_record]
    rw [ring, Fintype.prod_sigma]
    exact .mul (.refl _) (.prod (fun i _ => .prod
      (fun j _ => A.mail_record ⟨i,j⟩ _ _)))
  · exact (enc_upper _ (A.final.good.scale hd.le)).mul
      (.prod fun _ _ => CourierAPI.upper _)

private lemma ring_bound (p q : Index P g n → Mail)
    (e f : Index P g n → ℝ) (M : Bell.Market v.1)
    {d : ℝ} (hd : 0 < d)
    (h : ∀ i, (A.atCart v i (p i)).Pays (A.atCart v i (q i)) (f i - e i)) :
    M.cost (A.ring q d v) - ∑ i, f i ≤ M.cost (A.ring p d v) - ∑ i, e i := by
  suffices M.cost (A.ring q d v) ≤ M.cost (A.ring p d v) + ∑ i, (f i - e i) by
    rw [Finset.sum_sub_distrib] at this
    cash
  apply M.cost_bound (A.ring_safe q hd) (A.ring_safe p hd)
  rw [ring, ring, mul_assoc, Bell.cash_sum, ← Finset.prod_mul_distrib]
  exact mul_le_mul_right (Finset.prod_le_prod (fun i _ => (h i).run_le)) _

end

variable (R : Turn) (J L lam : ℝ)

private def endpoint (k : ℝ) (i : Index P g n) :=
  (P i.1).mark i.2 R J L lam k

private def endFee (k : ℝ) (p : Nat.Primes) (i : Index P g n) :=
  (P i.1).baseline i.2 R J L lam k p

private def middle (i : Index P g n) :=
  ((P i.1).midbox i.2 R J L lam).mail

private def middleFee (p : Nat.Primes) (i : Index P g n) :=
  (P i.1).midFee i.2 R J L lam p

private def Clears (P : ι → Stamp K s) (n : ℕ+) (v : K.Pl) :=
  ∀ i, (v.1 : ℕ)^(P i).order n ∣ (P i).N.val n

section
variable [Timbre]

omit [Finite α] [Nonempty α] in
private lemma bell_end (k d : ℝ) :
    A.bell R J L lam k d v = A.ring (endpoint R J L lam k) d v := by
  rw [ring, Fintype.prod_sigma]
  rfl

omit [Finite α] [Nonempty α] in
private lemma price_end (PF : Rot.PF K) (k d : ℝ) (m : PF.Stake v) :
    A.price PF R J L lam k d v m =
      (PF.market v m).cost (A.ring (endpoint R J L lam k) d v) -
      ∑ i : Index P g n, endFee R J L lam k v.1 i := by
  rw [price, bell_end, Fintype.sum_sigma]
  rfl

variable [CourierAPI]

private def fee (p : Nat.Primes) (i : Index P g n) (x : Mail) :=
  x.billAt (origin R J (D g s n J L lam)) ((P i.1).shellSet i.2 R p)
    (boxWeight p (P i.1).t.F.deg ((P i.1).N.val n) ((P i.1).order n))
    ((P i.1).order n)

private lemma between_pays (clear : Clears P n v) (i : Index P g n) {x y : Mail}
    (hx : x.On ((P i.1).shellSet i.2 R v.1))
    (hy : y.On ((P i.1).shellSet i.2 R v.1))
    (h : x.Between (origin R J (D g s n J L lam)) y ((P i.1).shellSet i.2 R v.1)) :
    (A.atCart v i x).Pays (A.atCart v i y)
      (fee R J L lam v.1 i y - fee R J L lam v.1 i x) := by
  have hs := (P i.1).shellSet_shell i.2 R v.1
  rw [fee, fee, ← h.bill hs hx hy]
  exact CourierAPI.mail_pays hs _ ((P i.1).N.pos n) (clear i.1)
    (A.fits i.1 i.2) hx hy

variable [RunFacts] [Charge] [Chime.API]

private lemma bracket (PF : Rot.PF K)
    {d : ℝ} (hd : 0 < d) (clear : Clears P n v) (hj : 2 ≤ J) (m : PF.Stake v) :
    ((PF.market v m).cost (A.ring (middle R J L lam) d v) -
      ∑ i : Index P g n, middleFee R J L lam v.1 i) ∈ Set.Icc
      (A.price PF R J L lam 1 d v m)
      (A.price PF R J L lam (kappa J) d v m) := by
  rw [price_end, price_end]
  constructor <;> refine A.ring_bound _ _ _ _ _ hd (fun i => ?_)
  · exact A.between_pays R J L lam clear i (Stamp.midbox_on ..) (Stamp.mark_on ..)
      ((P i.1).between_midbox i.2 R L lam hj _).1
  · exact A.between_pays R J L lam clear i (Stamp.mark_on ..) (Stamp.midbox_on ..)
      ((P i.1).between_midbox i.2 R L lam hj _).2

end

open MeasureTheory RankCircuits.Momentum in
open scoped RealInnerProductSpace in
private lemma shell_moment (p : Nat.Primes) {s} (h : Shell p s) (x y : Plane) :
    ∫ q in s, max ⟪x,q⟫ ⟪y,q⟫ ∂Λ Plane = dist x y * Real.log p.val := by
  have e q : max ⟪x,q⟫ ⟪y,q⟫ = ⟪x-y,q⟫⁺ + ⟪y,q⟫ := by
    rw [inner_sub_left, show ∀ z : ℝ, z⁺ = max z 0 from fun _ => rfl]
    cash
  simp_rw [e]
  have int : IntegrableOn (fun q => ⟪x-y,q⟫⁺) s (Λ Plane) :=
    (h.integrableOn_inner _).pos_part
  rw [integral_add int (h.integrableOn_inner _),
    h.integral_inner_posPart, h.integral_inner, add_zero, dist_eq_norm, mul_comm]

omit [Fintype ι] in
private lemma fee_eq (hj : 2 ≤ J) (hl : 0 < L) (ha : 0 < lam) {b : ℝ} (hb : 0 < b)
    (p p' : Nat.Primes) (i : Index P g n) :
    middleFee R J L b p i = lam/b * middleFee R J L lam p' i := by
  have pos : 0 < D g s n J L lam := by
    unfold D
    have := feed_pos g s n
    have : 0 < J := by cash
    positivity
  rw [middleFee, Stamp.midFee_dil _ _ _ _ ha hb,
    Stamp.midFee_eq _ _ _ _ _ hj pos shell_moment p p']
  rfl

/-! ### Repetition of configurations -/

private def repeatPlan (N : Slot) (B : Plan K α) : Plan K (N → α) :=
  ∑ j, Config.pull (fun z => z j) B

omit [Finite α] [Nonempty α] in
private lemma repeat_valid (N : Slot) {B : Plan K α} (h : B.Valid) :
    (repeatPlan N B).Valid := by
  constructor
  · intro x y e
    funext j
    apply h.sep
    apply (Config.same_pull (a := x) (b := y) (fun z => z j)).mp
    intro r hr
    apply e
    rw [repeatPlan, Config.records_sum, Multiset.mem_sum]
    exact ⟨j, Finset.mem_univ _, hr⟩
  · simp [repeatPlan, h.good]

omit [Nonempty α] in
private lemma repeat_enc [Chime.API] (N : Slot) (B : Plan K α) (d) :
    enc v.2 (Config.scale d (repeatPlan N B)) =
      ∏ j, Bell.pull v.1 (fun z => z j) (enc v.2 (Config.scale d B)) := by
  simp only [repeatPlan, map_sum, ← Config.pull_scale, enc_sum, enc_pull]

private def spine (i : Index P g n) (m : Midbox) : Plan K α :=
  Config.record (loc m.far) (A.x i.1 i.2) +
  Config.record (loc m.near) (A.x i.1 i.2) +
  Config.record (loc 0) (A.x i.1 i.2)

private def stage : Plan K α :=
  A.cfg + ∑ i : Index P g n, A.spine i ((P i.1).midbox i.2 R J L lam)

omit [Finite α] [Nonempty α] in
private lemma stage_final : (A.stage R J L lam).Final := by
  simp [stage, spine, A.final]

omit [Finite α] [Nonempty α] in
private lemma stage_valid : (A.stage R J L lam).Valid := by
  simp only [stage, spine, Finset.sum_add_distrib]
  rw [← add_rotate] -- cfg+(x+y) = (cfg+y)+x
  refine Config.Valid.add ?_ (by simp)
  rw [Fintype.sum_sigma, loc_zero]
  exact A.valid
where
  add_rotate (x y z : Plan K α) : x+z+y = x+(y+z) := by rw [add_assoc, add_comm z]

private def anchor (v : K.Pl) (d : ℝ) (i : Index P g n) :=
  (((P i.1).midbox i.2 R J L lam).dil d).holds v.1 (A.x i.1 i.2)

omit [Nonempty α] in
private lemma stage_enc [Timbre] [RunFacts] (d : ℝ) :
    enc v.2 (Config.scale d (A.stage R J L lam)) =
      enc v.2 (Config.scale d A.cfg) *
        ∏ i, (A.anchor R J L lam v d i).run := by
  simp only [stage, map_add, map_sum, enc_add, enc_sum]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [spine, map_add, Config.scale_record, enc_add, enc_record,
    ← loc_smul, smul_zero, anchor, Midbox.holds, Cart.run_add, Cart.run_hold]
  rfl

private structure Deal (P : ι → Stamp K s) (g : Grid) (n : ℕ+)
    (R : Turn) (J L lam : ℝ) (N : Slot) where
  s (i : Index P g n) : Sleeve (P i.1) n
  b (i) : Bundle N (s i).req
  serves (i) : ((P i.1).midbox i.2 R J L lam).Served (b i).slice (b i).t

variable {R J L lam} {N : Slot}
variable (D : Deal P g n R J L lam N)

private abbrev table : Table K (Index P g n) N where
  fresh := letI := Fintype.ofFinite (N → α); Slot.of (N → α)
  req i := (D.s i).req
  m i := (P i.1).midbox i.2 R J L lam
  b := D.b
  x i z j := A.x i.1 i.2 (z j)
  base := repeatPlan N (A.stage R J L lam)
  valid := repeat_valid _ (A.stage_valid ..)
  final := by simp [repeatPlan, stage_final]
  serves := D.serves
  fits i j k := by
    obtain ⟨c,h⟩ := A.fits i.1 i.2 k
    exact ⟨c, fun z => h (z j)⟩

private lemma table_charge :
    (A.table D).request.charge = Fintype.card N * A.charge := by
  rw [Table.request_charge]
  simp only [table, repeatPlan, stage, spine, charge, map_sum,
    Config.charge_pull, map_add, Config.charge_record, add_zero, Finset.sum_const_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

variable [Timbre] [Chime.API] [RunFacts]

private lemma table_blank (d) :
    (A.table D).blank v d =
      ∏ j, Bell.pull v.1 (fun z => z j)
        (enc v.2 (Config.scale d A.cfg) *
         ∏ i, (A.anchor R J L lam v d i).run) := by
  rw [← stage_enc]
  exact repeat_enc ..

private lemma table_holds (d) : (A.table D).Holds v d := by
  intro i j
  have e :
      ((A.table D).anchors v d i j).run =
        Bell.pull v.1 (fun z => z j) (A.anchor R J L lam v d i).run := by
    rw [← Cart.run_pull, anchor, Midbox.holds,
      Cart.pull_add, Cart.pull_add, Cart.pull_hold, Cart.pull_hold, Cart.pull_hold]
    rfl
  rw [e, table_blank]
  exact absorbs_factor j (absorbs_pull
    ((absorbs_factor i (Cart.stock _).absorbs).mul_left _) _)

private def probe (v : K.Pl) (d : ℝ) (i : Index P g n) :=
  (((A.table D).m i).dil d).test (D.s i).req v (A.x i.1 i.2)

omit [Chime.API] in
set_option backward.isDefEq.respectTransparency false in
private lemma probe_pull (d : ℝ) (i) (j) :
    ((A.table D).testCart v d i j).run =
      Bell.pull v.1 (fun z => z j) (A.probe D v d i).run := by
  rw [← Cart.run_pull, probe, Midbox.test, Cart.pull_branch]
  rfl

variable [Charge]

private def matched (_D : Deal P g n R J L lam N) (d a : ℝ) :=
  ∀ i : Index P g n, (P i.1).midbox i.2 R J L a = ((P i.1).midbox i.2 R J L lam).dil d

omit [Chime.API] in
private lemma letters {d a} (h : matched D d a) (i) :
    (A.atCart v i (middle R J L a i)).run =
      (A.anchor R J L lam v d i).run * (A.probe D v d i).run := by
  rw [middle, h i, atCart, Midbox.mail, Mail.cart]
  simp only [Mail.cart]
  rw [anchor, Midbox.holds]
  conv_rhs => rw [Cart.run_add, mul_assoc]
  rw [Cart.run_add]
  congr 1
  rw [mul_comm]
  have hold : (A.probe D v d i).Gives (hold v.1 0 (A.x i.1 i.2)) :=
    Charge.branch_hold _ ((P i.1).color v) 0 _ _ _
  rw [hold.absorbs.eq (Cart.one_le_run _)]
  rfl

variable [CourierAPI]

private lemma marked_cost (M : Bell.Market v.1) {d a} (hd : 0 < d)
    (h : matched D d a) :
    M.cost ((A.table D).marked v d) =
      Fintype.card N * M.cost (A.ring (middle R J L a) d v) := by
  have e : (A.table D).marked v d =
      ∏ j, Bell.pull v.1 (fun z => z j) (A.ring (middle R J L a) d v) := by
    rw [Table.marked, table_blank, Table.book, Finset.prod_comm,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => A.probe_pull (v := v) D d i j),
      ← map_prod, ← map_mul]
    simp only [ring, letters A D h,
      Finset.prod_mul_distrib, mul_assoc]
  rw [e, M.cost_pi _ (fun _ => A.ring_safe _ hd),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [Chime.Result] {c : Constants} (PF : Rot.PF K)
variable (lib : Library c PF.cold.offer PF.finQuote cartFree)
variable (S : Finset K.Pl)

private lemma finish_deal (ready : ∀ i, (D.b i).Ready cartFree lib.Cap)
    (clear : ∀ v ∈ S, Clears P n v)
    (hj : 2 ≤ J) (hl : 0 < L) (hlam : 0 < lam)
    {a} (ha : 0 < a) (hv : v ∈ S)
    {p : PF.Stake v} (hp : PF.Part v p) :
    let d := lam/a
    ∑ w ∈ S, K.wt w *
      (A.price PF R J L a 1 d v p / d -
        A.price PF R J L lam (kappa J) 1 w (PF.whole w))
      ≤ A.charge + ∑ i, (D.b i).expense (∑ w ∈ S, K.wt w) := by
  intro d
  have hd := div_pos hlam ha
  have ar := (A.table D).arithmetic PF lib S hd hv hp ready
    (fun _ _ _ => A.table_holds D _) (fun w hw i => clear w hw i.1)
  rw [A.table_charge D, ← mul_add] at ar
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card N : ℝ) by positivity)
  apply le_trans _ ar
  rw [Finset.mul_sum]
  have e : matched D d a := fun i => Stamp.midbox_rescale _ _ _ _ _ hlam
  have one : matched D 1 lam := fun i => by
    simpa only [div_self hlam.ne'] using
      (P i.1).midbox_rescale (J := J) i.2 R L lam hlam
  refine Finset.sum_le_sum fun w hw => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (K.wt_pos w).le
  rw [A.marked_cost D _ hd e, A.marked_cost D _ zero_lt_one one,
    mul_div_assoc, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have peak := (A.bracket R J L a PF hd (clear v hv) hj p).1
  simp only [fee_eq R J L lam hj hl hlam ha v.1 w.1, ← Finset.mul_sum] at peak
  have bottom := (A.bracket R J L lam PF zero_lt_one (clear w hw) hj (PF.whole w)).2
  cash only [peak, bottom, hd]

end Context

private lemma clears_eventually (S : Finset K.Pl) (h : ∀ i, (P i).Good S) :
    ∀ᶠ n in divF, ∀ v ∈ S, Context.Clears P n v := by
  filter_upwards [eventually_all.mpr (fun v : S => eventually_all.mpr
    (fun i => (h i).dvd v.val v.property))] with n hn
  exact fun v hv => hn ⟨v,hv⟩

public theorem proof [Timbre] [Charge] [RunFacts] [CourierAPI]
    [Chime.API] [Chime.Result] [Packet.Supply] : Comparison where
  safe A R J L lam k _ h v := by
    rw [Context.bell_end]
    exact A.ring_safe _ h
  comparison := by
    obtain ⟨c,get⟩ := Supply.get
    refine ⟨finalC c, by cash only [c.large] unfold [finalC],
      grid, ?_⟩
    intro K PF S ne s ι inst P good J hj L hl lam hlam δ hδ
    obtain ⟨lib⟩ := get K PF
    obtain ⟨v,hv⟩ := ne
    have hw : 0 ≤ ∑ w ∈ S, K.wt w := Finset.sum_nonneg fun w _ => (K.wt_pos w).le
    filter_upwards [clears_eventually S good,
      Asymptote.eventual c P good hw hj hl hlam hδ]
      with n clear h
    obtain ⟨bill,prep,bd⟩ := h
    obtain ⟨R,N,u,b,ready,total⟩ := select lib (rate_bound PF lib) P bill hw prep v
      (fun i _ => clear v hv i)
    let D : Context.Deal P grid n R J L lam N :=
      ⟨fun i => u i.1 i.2, fun i => b i.1 i.2, fun i => (ready _ _).2⟩
    refine ⟨R, ?_⟩
    intro α _ _ A a ha w hw p hp
    refine (A.finish_deal D PF lib S (fun i => (ready i.1 i.2).1)
      clear hj hl hlam ha hw hp).trans (add_le_add le_rfl ?_)
    rw [Fintype.sum_sigma]
    exact total.trans bd

end OAI.NumberTheory.BSD.C02.Angle
