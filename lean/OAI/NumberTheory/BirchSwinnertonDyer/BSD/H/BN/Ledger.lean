module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.BN.Compile
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice

/-!
# Normalized factor bookkeeping and the probing criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory
open scoped RealInnerProductSpace Topology

namespace BSD.H.BN

open World

variable {ι K : Type} [NontriviallyNormedField K] {z : Zoom ι} {v : View K z} {L D : Type}

structure Ledger (v : View K z) where
  f (i : ι) : Factor Point K (v.s i).L

def bg (v : View K z) : Ledger v := ⟨fun i => (v.s i).bg⟩
def account (w : World v) : Ledger v := ⟨w.joint⟩
def pull (r : Feed v D) (A : Reel ι K D) : Ledger v :=
  ⟨fun i => Factor.pull (r i) (A i)⟩

namespace Ledger

instance : Mul (Ledger v) where mul A B := ⟨A.f * B.f⟩

@[simp] lemma f_mul (A B : Ledger v) (i) : (A*B).f i = A.f i * B.f i := rfl

def cost (A : Ledger v) (i : ι) : EReal := (A.f i).price (v.s i).p

def Clears (A : Ledger v) : Prop := ∀ᶠ i in z.ul, (A.f i).Bdd (v.s i).p

def Logs (A B : Ledger v) (c : ι → ℝ) : Prop :=
  ∀ᶠ i in z.ul, A.f i = B.f i * Factor.cash (c i)

def Upper (A B : Ledger v) (d : ℝ) : Prop := Cap z (A*B).cost A.cost 0 d
def Lower (A B : Ledger v) : Prop := Cap z A.cost (A*B).cost 0 0

variable {A B C : Ledger v} {b : ι → ℝ} {d : ℝ}

lemma Logs.mul_right (h : Logs A B b) (C : Ledger v) : Logs (A*C) (B*C) b := by
  filter_upwards [h] with i h
  rw [f_mul,h,f_mul,mul_right_comm]

lemma Logs.symm (h : Logs A B b) : Logs B A (-b) := by
  filter_upwards [h] with i h
  rw [h,mul_assoc,← Factor.cash_add,Pi.neg_apply,add_neg_cancel,Factor.cash_zero,mul_one]

lemma Logs.clears (h : Logs A B b) (k : B.Clears) : A.Clears := by
  filter_upwards [h,k] with i h k
  rw [h]
  constructor
  · rw [Factor.price_mul_cash]
    simp [k.ne_bot]
  · rw [Factor.price_mul_cash]
    exact EReal.add_ne_top k.ne_top (EReal.coe_ne_top _)

lemma Logs.cap (h : Logs A B b) : Cap z A.cost B.cost b 0 := by
  apply Cap.of_le_base
  filter_upwards [h] with i h
  rw [cost,h,Factor.price_mul_cash,cost]

lemma Upper.transfer (k : Upper A C d) (h : Logs A B b) : Upper B C d := by
  unfold Upper at *
  simpa using ((h.symm.mul_right C).cap.trans k).trans h.cap

variable {w s : World v}

lemma Logs.toll (h : (account (s ++ w)).Logs (account w * A) b) :
    Toll w s b d ↔ (account w).Upper A d := by
  change Cap z (account (s ++ w)).cost (account w).cost _ _ ↔ Cap z _ _ _ _
  constructor
  · intro k; simpa using h.symm.cap.trans k
  · intro k; simpa using h.cap.trans k

lemma Logs.lower (h : (account (s ++ w)).Logs (account w * A) b) (k : Bill w s b) :
    (account w).Lower A := by
  change Cap z (account w).cost _ _ _ at k
  simpa [Lower] using k.trans h.cap

end Ledger

@[simp] lemma account_bot : account (⊥ : World v) = bg v :=
  congrArg Ledger.mk (funext fun _ => bot_joint _)

/-- Raw centered observable. -/
def showAt (c : ι → Base) (a : Archive K D) (z : Zoom ι) : Reel ι K D :=
  Reel.shift c (fun i => a.factor (z.t i))

lemma centered_log (a : Archive K D) (c) (r : Feed v D)
    {off} {w : World v} (tr : Trim off w) :
    (account (a.mount (.center c r off) ++ w)).Logs
      (account w * pull r (showAt c a z)) (a.base z) := by
  refine .of_forall fun i => (a.joint_mount (.center c r off) tr i).trans ?_
  simp [showAt,pull,Factor.pull_map,account,Plug.center,shift]

variable {c : ι → Base} {r : Feed v D} {w : World v} {b : ℝ} {t : TestWord K D}

def ping (z : Zoom ι) (c : ι → Base) (t : TestWord K D) (b : ℝ) :=
  showAt c ((device t).probe b) z

lemma Pin.upper (h : Pin w c r t b) (ok : OnAir w c r) {a} (l : a < b) :
    (account w).Upper (pull r (ping z c t a)) 0 := by
  obtain ⟨_,tr⟩ := Colors.exists_colors w.finite
  exact (centered_log _ c r tr).toll.mp ((device t).toll_pin ok tr h l)

lemma Pin.of_upper (ok : OnAir w c r)
    (h : ∀ a < b, ∀ s, w ≤ s → (account s).Upper (pull r (ping z c t a)) 0) :
    Pin w c r t b :=
  (device t).pin_of_toll ok fun a l s e _ tr =>
    (centered_log _ c r tr).toll.mpr (h a l s e)

open Factor (price_of)
open Flat

lemma bot_mul [Finite L] {A : Factor Point K L} (B : Factor Point K D)
    {p : TF Point K} {x} {s : L → D} (h : A.Holds x s)
    (k : A.price p = ⊥) :
    (A * Factor.pull s B).price p = ⊥ := by
  induction A; rename_i _ M a
  induction B; rename_i _ _ b
  rw [Factor.holds_of] at h
  rw [price_of,TF.price_eq_bot] at k
  rw [Factor.pull_of,Factor.of_mul,price_of,TF.price_eq_bot]
  funext ⟨i,j⟩
  obtain ⟨c,hc⟩ : ∃ c, ∀ l, a l i ≠ 0 → b (s l) j = c := by
    by_cases e : ∃ l, a l i ≠ 0
    · obtain ⟨m,hm⟩ := e
      refine ⟨b (s m) j, fun l hl => ?_⟩
      rw [h hl hm ((M.fmt.equivalence x).refl _)]
    · exact ⟨0,fun l hl => False.elim (e ⟨l,hl⟩)⟩
  let := Fintype.ofFinite L
  have z : ∑ l, a l i = 0 := by simpa [finsum_eq_sum_of_fintype] using congrFun k i
  simp only [finsum_eq_sum_of_fintype, Pi.zero_apply]
  rw [← zero_mul c, ← z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases e : a l i = 0
  · simp [e]
  · rw [hc l e]

lemma Ledger.Upper.of_clears {A : Ledger v} {B} {p : ι → Point}
    (h : ∀ᶠ i in z.ul, (A.f i).Holds (p i) (r i))
    (k : A.Clears → A.Upper (pull r B) 0) :
    A.Upper (pull r B) 0 := by
  by_cases e : A.Clears
  · exact k e
  apply Cap.of_le
  filter_upwards [h, Ultrafilter.eventually_not.mpr e] with i hi n
  by_cases top : A.cost i = ⊤
  · exact le_top.trans_eq top.symm
  have bot : A.cost i = ⊥ := by by_contra ne; exact n ⟨ne,top⟩
  exact (bot_mul (B i) hi bot).trans_le bot_le

/-- Rebackgrounding. Price expressions move definitionally. -/
def relight (A : Ledger v) : View K z :=
  ⟨fun i => {v.s i with bg := A.f i},v.ok⟩

def offer (r : Feed v L) (s : L → D) : Feed v D := fun i l => s (r i l)

lemma pull_offer (r : Feed v L) (s : L → D) (F) :
    pull r (Reel.pull s F) = pull (offer (v := v) r s) F :=
  congrArg Ledger.mk (funext fun _ => Factor.pull_pull ..)

namespace Trial

variable {F : Reel ι K L} (τ : Trial z F)

abbrev feed (s : L → D) : Feed τ.v D := offer τ.r s

def rebase (w : World τ.v) : Trial z F :=
  ⟨relight (account w), τ.r,
    τ.dvd.mono fun _ d => d.trans (dvd_mul_right _ _)⟩

lemma feed_beam (s : L → D) (x : D → K) :
    beam (v := τ.v) (τ.feed s) x = τ.lamp (x ∘ s) := by
  funext i
  rw [lamp,beam_apply,beam_apply]; rfl

lemma air [Finite L] {s : L → D} {w : World τ.v}
    (held : z.Holds F (locs c) s) : OnAir w c (τ.feed s) := by
  intro x
  rw [τ.feed_beam]
  exact τ.bounded (held.comp x)

end Trial

namespace Port

variable [Finite L] {F : Reel ι K L} {s : L → D} (M : Port z F)

lemma pins (live : z.Live F) (held : z.Holds F (locs c) s) :
    Deep b (((M.eval c).comp s).hear t) ↔
      ∀ τ : Trial z F, Pin ⊥ c (τ.feed s) t b := by
  rw [M.word live held]
  have e (τ : Trial z F) :
      (beam (v := τ.v) (τ.feed s) : (D → K) → _) = fun x => τ.lamp (x ∘ s) :=
    funext (τ.feed_beam s)
  simp only [Pin,e,bot_le,true_implies]

/-- Semantic probing criterion at any sound trial. -/
lemma criterion (live : z.Live F) (held : z.Holds F (locs c) s) :
    Deep b (((M.eval c).comp s).hear t) ↔
      ∀ (τ : Trial z F), (bg τ.v).Clears → ∀ a < b,
        (bg τ.v).Upper (pull (τ.feed s) (ping z c t a)) 0 := by
  rw [M.pins live held]
  constructor
  · intro h τ _ a l
    simpa using (h τ).upper (τ.air held) l
  · intro h τ
    refine Pin.of_upper (τ.air held) ?_
    intro a l w _
    let σ := τ.rebase w
    have eh : (bg σ.v).Upper (pull (σ.feed s) (ping z c t a)) 0 :=
      .of_clears (σ.holds held) (fun k => h σ k a l)
    exact eh

end Port

lemma each_trial {F : Reel ι K L}
    (R : ι → (s : Shot K) → (s.L → L) → Prop) :
    (∀ᶠ i in z.ul, ∀ (s : Shot K) (r : s.L → L), LocalTF (z.t i) s.p →
      Factor.pull r (F i) ∣ s.bg → s.bg.Bdd s.p → R i s r) ↔
    (∀ τ : Trial z F, (bg τ.v).Clears → ∀ᶠ i in z.ul, R i (τ.v.s i) (τ.r i)) := by
  constructor
  · intro h τ c
    filter_upwards [h,τ.v.ok,τ.dvd,c] with i h k d c using h _ _ k d c
  · intro h
    by_contra n
    have e := Ultrafilter.eventually_not.mpr n
    push Not at e
    have eq : ∀ᶠ i in z.ul, ∃ q : Σ s : Shot K, (s.L → L),
        LocalTF (z.t i) q.1.p ∧ Factor.pull q.2 (F i) ∣ q.1.bg ∧
          q.1.bg.Bdd q.1.p ∧ ¬ R i q.1 q.2 := by simpa using e
    obtain ⟨q,k⟩ := ev_choose eq
    simp only [eventually_and] at k
    let τ : Trial z F := ⟨⟨fun i => (q i).1,k.1⟩,fun i => (q i).2,k.2.1⟩
    exact Ultrafilter.eventually_not.mp k.2.2.2 (h τ k.2.2.1)

lemma range_trials [Finite L] {F G : Reel ι K L} {l : Lens ι K} {d : ℝ}
    (good : l.Good F)
    (h : ∀ τ : Trial l.toZoom F, (bg τ.v).Clears →
      (bg τ.v).Lower (pull τ.r G) ∧ (bg τ.v).Upper (pull τ.r G) d) :
    l.Range F G 0 d := by
  have approx (a b : ℝ) (ha : a < 0) (hb : d < b) : l.Range F G a b := by
    let R i (s : Shot K) (r : s.L → L) :=
      (s.bg * Factor.pull r (G i)).price s.p ∈
        Set.Icc (s.bg.price s.p + a) (s.bg.price s.p + b)
    have all (τ : Trial l.toZoom F) (k : (bg τ.v).Clears) :
        ∀ᶠ i in l.ul, R i (τ.v.s i) (τ.r i) := by
      obtain ⟨lo,hi⟩ := h τ k
      filter_upwards [lo _ (neg_pos.mpr ha),hi b hb] with i u v
      rw [Pi.zero_apply,zero_add] at u v
      have low := add_le_add_left u (a : EReal)
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel,EReal.coe_zero,add_zero] at low
      exact ⟨low,v⟩
    apply good.range tendsto_const_nhds tendsto_const_nhds
    filter_upwards [(each_trial R).mpr all,l.each_tf,good.bdd] with i e t k j
    let s : Shot K := { L := L, p := (l.atStep i).p j, bg := F i }
    have p := e s id (t j) (by rw [Factor.pull_id]) (k j)
    unfold R at p
    rw [Factor.pull_id] at p
    exact p
  obtain ⟨a,ha⟩ := exists_lt (0:ℝ)
  obtain ⟨b,hb⟩ := exists_gt d
  exact ⟨(approx _ _ ha hb).good, le_of_forall_lt_imp_le_of_dense
    (fun _ x => (approx _ _ x hb).lo),
    le_of_forall_gt_imp_ge_of_dense (fun _ x => (approx _ _ ha x).hi)⟩

lemma range_offer [Finite L] {F : Reel ι K L} {G : Reel ι K D}
    {s : L → D} {l : Lens ι K} {d : ℝ}
    (good : l.Good F)
    (h : ∀ τ : Trial l.toZoom F, (⊥ : World τ.v).Sound →
      ∃ w : World τ.v, ∃ b,
        (account w).Logs (bg τ.v * pull (τ.feed s) G) b ∧
        Bill ⊥ w b ∧ Toll ⊥ w b d) :
    l.Range F (Reel.pull s G) 0 d := by
  refine range_trials good ?_
  intro τ k
  have sound : (account (⊥ : World τ.v)).Clears := by simpa
  obtain ⟨w,b,e,u,t⟩ := h τ sound
  rw [← account_bot,← append_bot w] at e
  rw [pull_offer,← account_bot]
  exact ⟨e.lower u,e.toll.mp t⟩

end BSD.H.BN

end OAI.NumberTheory.BirchSwinnertonDyer
