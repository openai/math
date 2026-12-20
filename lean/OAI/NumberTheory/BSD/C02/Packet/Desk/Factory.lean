module

public import OAI.NumberTheory.BSD.C02.Packet.Desk.Pi

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mill.BuildDesk

open RankCircuits hiding Config
open DeskTheory
open DeskTheory.Proof

variable {O : Objects}

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config O S K α}

lemma Roll.left_price (hx : x.Roll) (hy : y.Roll) (v : Flavor K) (hT : T.Good) :
    (x.prod y).price v (pull Prod.fst T) = x.price v T + y.price v 0 := by
  simpa [Mill.Config.prod] using hx.price_prod hy v hT good_zero

lemma Roll.H_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).H (f ∘ Prod.fst) = x.H f := by
  unfold H
  rw [← pull_send, hx.left_price hy _ good_send, hy.cold_zero, add_zero]

lemma Roll.residual_left (hx : x.Roll) (hy : y.Roll) {A : Type} (f : α → A) :
    (x.prod y).residual (f ∘ Prod.fst) = (x.residual f).prod (y.attach 0) := by
  ext1
  · funext s; ext1
    · simp only [residual, attach_cfg, prod_shot, Shot.cfg_prod, prod_port, Mill.Config.prod,
        map_zero, add_zero, map_add]
      rw [← pull_send, ← pull_scale, pull_pull, pull_pull, add_right_comm]
      rfl
    · rw [residual_q, prod_shot, Shot.q_prod, hx.H_left hy, prod_shot, Shot.q_prod,
        residual_q, attach_q, hy.cold_zero, mul_zero, add_zero, add_right_comm]
  · rfl

lemma Roll.attaching_zero (hx : x.Roll) (s) : ((x.attach 0).shot s) = x.shot s.rest := by
  ext1 <;> simp [hx.cold_zero]

lemma price_lag (hx : x.Roll) (hy : y.Stock)
    (v : Flavor K) {T : Config O S K (α × β)} (hT : T.Good) :
    (x.prod (y.attach 0)).price v T = (x.prod y).price v T := by
  have hz := (hy.attach good_zero).roll
  have d (s t) : x.duet (y.attach 0) T s t = x.duet y T s t.rest := by
    unfold duet
    rw [hy.roll.attaching_zero]
    rfl
  apply le_antisymm
  · apply ge_of_tendsto ((hx.prod hy.roll).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    have h := hx.price_duet hz v hT hs (cons_nonneg le_rfl hs)
    rw [d] at h
    exact h
  · apply ge_of_tendsto ((hx.prod hz).tendsto v hT)
    filter_upwards [Clock.eventually_ge 0] with s hs
    rw [← duet_diag, d]
    exact hx.price_duet hy.roll v hT hs ((parts_nonneg _).mp hs).2

lemma Stock.price_residual_left (hx : x.Stock) (hy : y.Stock) {A : Type} (f : α → A)
    (v : Flavor K) {T : Config O S K (α × β)} (hT : T.Good) :
    ((x.prod y).residual (f ∘ Prod.fst)).price v T =
      ((x.residual f).prod y).price v T := by
  rw [hx.roll.residual_left hy.roll, price_lag (hx.residual f).roll hy v hT]

lemma Roll.H_ignore (hx : x.Roll) (hy : y.Roll)
    {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ} (hz : z.Roll)
    {A : Type} (f : α × γ → A) :
    ((x.prod y).prod z).H (fun a => f (a.1.1,a.2)) = (x.prod z).H f := by
  have i := ((prod_assoc_iso x y z).trans
    ((Iso.refl x).prod (prod_comm_iso y z))).trans (prod_assoc_iso x z y).symm
  exact (i.H ((hx.prod hz).prod hy) (f ∘ Prod.fst)).trans ((hx.prod hz).H_left hy f)

variable {A : Type} {n : ℕ}

abbrev copies (x : Reel C Ω α) (n : ℕ) := pi (fun _ : Fin n => x)
abbrev batch (n : ℕ) (f : α → A) (a : Fin n → α) (i : Fin n) := f (a i)
abbrev senders (n : ℕ) (f : α → A) : (Fin n → α) × β → Fin n → A :=
  batch n f ∘ Prod.fst

lemma Ready.copies (hx : x.Ready) (n : ℕ) : (x.copies n).Ready := Ready.pi (fun _ => hx)

lemma Ready.cls_copies (hx : x.Ready) (n : ℕ) : (hx.copies n).cls = n • hx.cls := by
  simpa using cls_pi (fun _ : Fin n => hx)

lemma Ready.cap_copies (hx : x.Ready) (n : ℕ) : n * hx.cap ≤ (hx.copies n).cap := by
  unfold Ready.cap
  rw [hx.cls_copies]
  exact Classes.credit.nsmul _ _

variable {f : α → A}

lemma batch_onto (hf : Function.Surjective f) : Function.Surjective (batch n f) := by
  intro a
  choose u hu using fun i => hf (a i)
  exact ⟨u,funext hu⟩

lemma Ready.senders_onto (_hy : y.Ready) (hf : Function.Surjective f) :
    Function.Surjective (senders (β := β) n f) := by
  intro a
  obtain ⟨w,h⟩ := batch_onto hf a
  obtain ⟨i⟩ := (inferInstance : Nonempty Ω')
  exact ⟨(w,y.port i),h⟩

lemma price_machine (hx : x.Ready) (hy : y.Ready) (v : Flavor K)
    {T : Config O S K ((Fin n → α) × β)} (hT : T.Good) :
    (((x.copies n).prod y).residual (senders n f)).price v T =
      (((x.residual f).copies n).prod y).price v T := by
  rw [senders, (hx.copies n).price_residual_left hy.toStock _ v hT]
  have p : Chase (((x.residual f).copies n).prod y)
      (((x.copies n).residual (batch n f)).prod y) 0 0 := by
    simpa [Mill.Config.prod] using
      (chase_residual_pi (fun _ : Fin n => hx.roll) (fun _ => f)).prod (Chase.refl y)
  have q := p.price (((hx.residual f).copies n).roll.prod hy.roll)
    (((hx.copies n).residual _).roll.prod hy.roll) v good_zero hT
  rw [zero_add,add_zero] at q
  exact q.symm

def output (x : Reel C Ω α) (f : α → A) (n : ℕ) (y : Reel C Ω' β)
    (T : Config O S K ((Fin n → α) × β)) :=
  ((x.copies n).prod y).flight (senders n f) T

namespace Ready

/-- The packet rate. -/
def rate (hx : x.Ready) (f : α → A) := (hx.residual f).cap - hx.cap

lemma rate_nonneg (hx : x.Ready) (f : α → A) : 0 ≤ hx.rate f :=
  sub_nonneg.mpr ((hx.residual_ext f).cap hx _)

section
variable (hx : x.Ready) (hf : Function.Surjective f) (hy : y.Ready)
variable {T : Config O S K ((Fin n → α) × β)} (hT : T.Good)
include hx hf hy hT

lemma output_ext :
    Extension ((x.copies n).prod y) (x.output f n y T) (senders n f) :=
  ((hx.copies n).prod hy).flight_ext (hy.senders_onto hf) hT

lemma output_ready : (x.output f n y T).Ready :=
  ((hx.copies n).prod hy).flight (hy.senders_onto hf) hT

lemma output_e : (x.output f n y T).e = n * x.H f := by
  rw [output, (((hx.copies n).prod hy).flight_result (hy.senders_onto hf) hT).2,
    senders, (hx.copies n).roll.H_left hy.roll]
  simpa using H_tuple (fun _ : Fin n => hx.roll) (fun _ => f)

lemma output_dom {Ω'' γ : Type} [Finite Ω''] [Nonempty Ω''] {z : Reel C Ω'' γ}
    (hz : z.Ready) {B : Type} (g : (Fin n → A) × γ → B) :
    ((x.output f n y T).prod z).H g ≤
      ((x.copies n).prod z).H (g ∘ Prod.map (batch n f) id) :=
  ((hx.output_ext hf hy hT).dom hz g).trans
    ((hx.copies n).roll.H_ignore hy.roll hz.roll (g ∘ Prod.map (batch n f) id)).le

lemma output_cap :
    n * hx.cap + hy.cap ≤ (hx.output_ready hf hy hT).cap :=
  (add_le_add (hx.cap_copies n) le_rfl).trans
    (((hx.copies n).cap_prod hy).trans ((hx.output_ext hf hy hT).cap _ _))

lemma output_pot :
    (x.output f n y T).pot 0 ≤ (((x.residual f).copies n).prod y).pot T :=
  (((hx.copies n).prod hy).flight_pot (hy.senders_onto hf) hT).trans
    (pot_congr (fun v => price_machine hx hy v hT)).le

lemma output_ht (ε : ℝ)
    (h : (((x.residual f).copies n).prod y).pot T ≤
      n * ((hx.residual f).cap + ε) + hy.cap) :
    (hx.output_ready hf hy hT).ht ≤ n * (hx.rate f + ε) := by
  unfold ht
  apply (sub_le_sub ((hx.output_pot hf hy hT).trans h) (hx.output_cap hf hy hT)).trans
  unfold rate
  exact le_of_eq (by ring)

end

lemma factory (hx : x.Ready) (hf : Function.Surjective f) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (y : Bundle C) (T : Config O S K ((Fin n → α) × y.α)) (hT : T.Good),
      0 < n ∧ (hx.output_ready hf y.st.ready hT).ht ≤ n * (hx.rate f + ε) := by
  obtain ⟨n,y,hn,h⟩ := (hx.residual f).tight ε hε
  rw [← cls_copies, ← prod_cls, cls_budget] at h
  obtain ⟨T,hT,h'⟩ : ∃ T : Config O S K ((Fin n → α) × y.α), T.Good ∧
      (((x.residual f).copies n).prod y.st.reel).pot T <
        n * ((hx.residual f).cap + ε) + y.st.ready.cap := by
    by_contra! h'
    exact h.not_ge (le_budget h')
  exact ⟨n,y,T,hT,hn,hx.output_ht hf _ hT ε h'.le⟩

end Ready

omit [NumberField K] in
lemma send_range (f : α → A) (d : ℝ) :
    send d (Set.rangeFactorization f) = (send d f : Config O S K α) := by
  exact record_congr _ (fun _ _ => Subtype.ext_iff)

lemma H_range (f : α → A) : x.H (Set.rangeFactorization f) = x.H f := by
  unfold H
  rw [send_range]

lemma residual_range (f : α → A) :
    x.residual (Set.rangeFactorization f) = x.residual f := by
  unfold residual
  rw [send_range]

lemma Ready.cap_congr {y : Reel C Ω α} (h : x = y) (hx : x.Ready) (hy : y.Ready) :
    hx.cap = hy.cap := by cases h; rfl

lemma Ready.rate_range (hx : x.Ready) (f : α → A) :
    hx.rate (Set.rangeFactorization f) = hx.rate f :=
  congrArg (· - hx.cap) (cap_congr (residual_range f) _ _)

end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x : Reel C Ω α} {y : Reel C Ω' β}
variable {T U : Config O S K α}


def up (x : Reel C Ω α) (v : Flavor K) (T : Config O S K α) :=
  x.price v T - x.price v 0

@[simp] lemma up_zero (v : Flavor K) : x.up v 0 = 0 := sub_self _

lemma Roll.up_cold (hx : x.Roll) (T : Config O S K α) : x.up .cold T = x.price .cold T := by
  rw [up,hx.cold_zero,sub_zero]

lemma Iso.up {e E} (i : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : Config O S K β} (hT : T.Good) : x.up v (pull e T) = y.up v T := by
  have h := i.price hy v good_zero
  rw [map_zero] at h
  unfold Reel.up; rw [h,i.price hy v hT]

/-- Negative offset from finite places. -/
def localSum (x : Reel C Ω α) :=
  x.pot 0 - wt K * (∑ w, x.price (.arch w) 0)

lemma Roll.local_tendsto (hx : x.Roll) :
    Tendsto (fun s => wt K * ∑ v ∈ s, x.price (.fin v) 0) atTop (𝓝 x.localSum) := by
  refine ((hx.tendsto_pot good_zero).sub_const _).congr ?_
  intro s
  simp [flux, profile, hx.cold_zero, mul_add]

lemma Roll.local_nonpos (hx : x.Roll) : x.localSum ≤ 0 := by
  refine le_of_tendsto hx.local_tendsto (Eventually.of_forall fun _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos weight_nonneg (Finset.sum_nonpos
    (fun v _ => (hx.fin_le v good_zero).trans hx.cold_zero.le))

lemma Roll.local_rebate (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0) :
    y.localSum + wt K * (∑ v ∈ s, r v) ≤ x.localSum := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply ge_of_tendsto (hx.local_tendsto.sub hy.local_tendsto)
  filter_upwards [eventually_ge_atTop s] with t ht
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ weight_nonneg
  exact (Finset.sum_le_sum (fun v hv => le_sub_iff_add_le'.mpr (hr v hv))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun v _ _ => sub_nonneg.mpr (h v)))

lemma Roll.local_mono (hx : x.Roll) (hy : y.Roll)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0) : y.localSum ≤ x.localSum := by
  simpa using hx.local_rebate hy h ∅ 0 (by simp)

namespace Ready

variable {t u : Arch K → Config O S K α}

def liquid (hx : x.Ready) (t : Arch K → Config O S K α) :=
  hx.ht + wt K * ∑ w, x.up (.arch w) (t w)

lemma liquid_eq (hx : x.Ready) (t : Arch K → Config O S K α) :
    hx.liquid t = x.localSum - hx.cap + wt K * ∑ w, x.price (.arch w) (t w) := by
  unfold liquid ht localSum up
  rw [Finset.sum_sub_distrib]; ring

lemma liquid_zero (hx : x.Ready) : hx.liquid 0 = hx.ht := by simp [liquid]

lemma liquid_bound (hx : x.Ready) (b : Arch K → ℝ)
    (h : ∀ w, x.price (.arch w) (t w) ≤ b w) :
    hx.liquid t ≤ wt K * ∑ w, b w := by
  rw [liquid_eq]
  exact (add_le_of_nonpos_left (sub_nonpos.mpr (hx.roll.local_nonpos.trans hx.cap_nonneg))).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => h w)) weight_nonneg)

lemma liquid_compare (hx : x.Ready) (hy : y.Ready)
    {u : Arch K → Config O S K β}
    (hc : hx.cap ≤ hy.cap)
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (a : ∀ w, y.price (.arch w) (u w) ≤ x.price (.arch w) (t w)) :
    hy.liquid u ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  exact add_le_add (sub_le_sub (hx.roll.local_mono hy.roll h) hc)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => a w)) weight_nonneg)

lemma liquid_mono (hx : x.Ready)
    (h : ∀ w, x.price (.arch w) (t w) ≤ x.price (.arch w) (u w)) :
    hx.liquid t ≤ hx.liquid u :=
  hx.liquid_compare hx le_rfl (fun _ => le_rfl) h

lemma liquid_iso (hx : x.Ready) (hy : y.Ready) {e E} (i : x.Iso y e E)
    {t : Arch K → Config O S K β} (ht : ∀ w, (t w).Good) :
    hx.liquid (fun w => pull e (t w)) = hy.liquid t := by
  unfold liquid
  simp only [hx.ht_iso hy i, i.up hy.roll _ (ht _)]

lemma liquid_pi {I : Type} [Fintype I] {Ω α : I → Type}
    [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    {x : ∀ i, Reel C (Ω i) (α i)} (hx : ∀ i, (x i).Ready)
    {t : ∀ i, Arch K → Config O S K (α i)} (ht : ∀ i w, (t i w).Good) :
    (Ready.pi hx).liquid (fun w => ∑ i, pull (proj i) (t i w)) ≤
      ∑ i, (hx i).liquid (t i) := by
  unfold liquid
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset I))]
  refine add_le_add (ht_pi hx) ?_
  apply le_of_eq
  congr 1
  refine Finset.sum_congr rfl (fun w _ => ?_)
  unfold up
  rw [price_pi (fun i => (hx i).roll) _ (fun i => ht i w),
      base_pi (fun i => (hx i).roll), Finset.sum_sub_distrib]

lemma liquid_rebate (hx : x.Ready) (hy : y.Ready) {u : Arch K → Config O S K β}
    (h : ∀ v, y.price (.fin v) 0 ≤ x.price (.fin v) 0)
    (s : Finset (FinPlace K)) (r : FinPlace K → ℝ) (d : Arch K → ℝ)
    (hr : ∀ v ∈ s, y.price (.fin v) 0 + r v ≤ x.price (.fin v) 0)
    (hd : ∀ w, y.price (.arch w) (u w) + d w ≤ x.price (.arch w) (t w)) :
    hy.liquid u + (hy.cap - hx.cap) +
      wt K * (∑ v ∈ s, r v) + wt K * ∑ w, d w ≤ hx.liquid t := by
  rw [liquid_eq, liquid_eq]
  calc
    _ = (y.localSum + wt K * ∑ v ∈ s, r v) - hx.cap +
        wt K * ∑ w, (y.price (.arch w) (u w) + d w) := by
      rw [Finset.sum_add_distrib]; ring
    _ ≤ _ :=
      add_le_add (sub_le_sub (hx.roll.local_rebate hy.roll h s r hr) le_rfl)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun w _ => hd w)) weight_nonneg)

lemma kernel_rebate (hx : x.Ready) (f : α → β) (ht : ∀ w, (t w).Good)
    (d : Arch K → ℝ) (hd : ∀ w, 0 ≤ d w)
    (s : Finset (FinPlace K)) (a : FinPlace K → ℝ) (ha : ∀ v ∈ s, 0 ≤ a v) :
    (hx.residual f).liquid t + hx.rate f +
      (∑ v ∈ s, wt K * (a v * x.H f - x.up (.fin v) (send (a v) f))) +
      wt K * (∑ w, d w * x.H f) ≤ hx.liquid (fun w => t w + send (d w) f) := by
  rw [← Finset.mul_sum]
  apply hx.liquid_rebate (hx.residual f)
    (fun v => hx.residual_price (.fin v) f good_zero)
  · intro v hv
    have h := hx.residual_bound (.fin v) f good_zero (ha v hv)
    rw [add_zero] at h
    unfold up
    linarith only [h]
  · intro w
    rw [add_comm (t w)]
    exact le_sub_iff_add_le.mp (hx.residual_bound _ f (ht w) (hd w))

end Ready
end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {T U : Config O S K α}

lemma Stock.collapse_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (T : Config O S K α) (hU : U.Good) :
    x.price v (Mill.Config.scale 0 T + U) = x.price v U := by
  apply hx.roll.eq_raw v ((good_collapse T).add hU) hU
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [trial_cfg, map_add, add_comm (pull _ (Mill.Config.scale 0 T)), ← add_assoc]
  exact cost_collapse C hv (hx.trial_valid hU hs) (hx.ported hs).add T

lemma Stock.inc_push (hx : x.Stock) (v : Flavor K)
    {V W : Config O S K α} (p : Push T V W) (hT : T.Good) (hV : V.Good) (hU : U.Good) :
    x.price v (W + U) ≤ x.price v (T + U) + x.price .cold V := by
  have h := hx.price_push v (hT.add hU) (hV.add (good_collapse U))
    (p.add (Push.stationary U))
  rwa [hx.roll.collapse hx.ported hV] at h

lemma Stock.inc_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) :
    x.price v (T + U) ≤ x.price v U + x.price .cold T := by
  have p := Push.along T le_rfl zero_le_one
  rw [zero_add,scale_one] at p
  have h := hx.inc_push v p (good_collapse T) hT hU
  rwa [hx.collapse_na hv T hU] at h

lemma Stock.up_na (hx : x.Stock) {v : Flavor K} (hv : v.NA) (hT : T.Good) :
    x.up v T ≤ x.price .cold T :=
  sub_le_iff_le_add'.mpr (by simpa using hx.inc_na hv hT good_zero)

/-- Upgrade by the test T, promoting after installation. -/
def upgrade (x : Reel C Ω α) (T : Config O S K α) := (x.attach T).promote

def loss (x : Reel C Ω α) (T : Config O S K α) := x.e - (x.upgrade T).e

@[simp] lemma upgrade_port : (x.upgrade T).port = x.port := rfl

lemma Stock.upgrade (hx : x.Stock) (hT : T.Good) : (x.upgrade T).Ready :=
  (hx.attach hT).promote

lemma Stock.upgrade_ext (hx : x.Stock) (hT : T.Good) : Extension x (x.upgrade T) id :=
  (hx.attach_ext hT).trans (hx.attach hT).promote_ext

lemma Stock.loss_nonneg (hx : x.Stock) (hT : T.Good) : 0 ≤ x.loss T :=
  sub_nonneg.mpr ((hx.upgrade_ext hT).H hx.roll (hx.upgrade hT).roll id)

lemma Stock.upgrade_e (hx : x.Stock) (hT : T.Good) :
    (x.upgrade T).e = (x.attach T).e :=
  (hx.attach hT).promote_e

lemma Stock.upgrade_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (x.upgrade T).price v U ≤ x.price v (Mill.Config.scale s T + U) - s * x.price .cold T :=
  ((hx.attach hT).promote_price v hU).trans (hx.attach_upper v hT hU hs)

lemma Stock.upgrade_na (hx : x.Stock) {v : Flavor K} (hv : v.NA)
    (hT : T.Good) (hU : U.Good) : (x.upgrade T).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v hT hU le_rfl).trans
  rw [hx.collapse_na hv T hU, zero_mul, sub_zero]

namespace Ready

variable (hx : x.Ready)
include hx

lemma upgrade_cap (hT : T.Good) : hx.cap ≤ (hx.upgrade hT).cap :=
  (hx.upgrade_ext hT).cap _ _

lemma moved (v : Flavor K) (hT : T.Good) {d : ℝ} (hd : 0 ≤ d) :
    x.price v (T + send d id) = x.price v (shift (-d) T) + d * x.e := by
  rw [add_comm, ← hx.move hd v ((good_shift (-d)).mpr hT), shift_shift,
    neg_add_cancel, shift_zero]

private lemma neg_limit (hT : T.Good) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun t => x.price .cold (shift (-u) (scale t T)) - t * x.price .cold T)
      atTop (𝓝 (-(u * x.loss T))) := by
  have h := (hx.attach_tendsto .cold hT (good_send (f := id) (d := u))).sub_const (u*x.e)
  rw [(hx.attach hT).send_price id hu] at h
  rw [loss,hx.upgrade_e hT,mul_sub,neg_sub]
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [hx.moved .cold (hT.scale ht) hu]
  ring

/-- Support price inequality. The upgrade loss behaves like a subgradient
for the shift cost of T. -/
lemma support (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    (x.upgrade T).price v U ≤
      x.price v (shift u (scale s T) + U) - s * x.price .cold T - u * x.loss T := by
  rcases le_total 0 u with hu | hu
  · rw [sub_eq_add_neg _ (u*_)]
    apply ge_of_tendsto ((hx.neg_limit hT hu).const_add _)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have p := (Push.along T hs ht).shift u (-u)
    rw [add_neg_cancel, shift_zero] at p
    have q := hx.inc_push v p ((good_shift _).mpr (hT.scale hs))
      ((good_shift _).mpr (hT.scale ht)) hU
    exact (hx.upgrade_base v hT hU (add_nonneg hs ht)).trans
      ((sub_le_sub q le_rfl).trans (by apply le_of_eq; ring))
  · have hd := neg_nonneg.mpr hu
    apply ((hx.attach hT).promote_bound v hU hd).trans
    apply (sub_le_sub (hx.attach_upper v hT
      (good_send.add ((good_shift _).mpr hU)) hs) le_rfl).trans
    apply le_of_eq
    rw [add_comm (send (-u) id), ← add_assoc, hx.moved v
      ((hT.scale hs).add ((good_shift _).mpr hU)) hd, neg_neg, map_add,
      shift_shift, neg_add_cancel, shift_zero, loss, hx.upgrade_e hT]
    ring

lemma slope (hT : T.Good) (u : ℝ) :
    x.price .cold T + u * x.loss T ≤ x.price .cold (shift u T) := by
  have h := hx.support .cold hT good_zero zero_le_one u
  rw [(hx.upgrade hT).roll.cold_zero, add_zero, scale_one, one_mul] at h
  linarith only [h]

lemma upgrade_record (v : Flavor K) (p : S.Site) (f : α → β) (hU : U.Good) :
    (x.upgrade (record p f)).price v U ≤ x.price v U := by
  apply (hx.upgrade_base v good_record hU le_rfl).trans
  rw [scale_record, Scene.zero_smul_site, ← Scene.core_zero, hx.send_zero v hU,
    zero_mul, sub_zero]

lemma flank_liquid (p : S.Site) (f : α → β) {t : Arch K → Config O S K α}
    (ht : ∀ w, (t w).Good) :
    (hx.upgrade (good_record (p := p) (f := f))).liquid t ≤ hx.liquid t :=
  hx.liquid_compare _ (hx.upgrade_cap good_record)
    (fun _ => hx.upgrade_record _ _ _ good_zero)
    (fun w => hx.upgrade_record _ _ _ (ht w))

end Ready
end Reel


end

section


open BSD.C02.Mill.Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs O S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Fresh raw stock. -/
def germ (C : Costs O S K) (α : Type) : Reel C α α :=
  ⟨fun _ => ⟨send 0 id, 0⟩, id⟩

@[simp] lemma germ_cfg (s) : ((germ C α).shot s).cfg = send 0 id := rfl
@[simp] lemma germ_q (s) : ((germ C α).shot s).q = 0 := rfl
@[simp] lemma germ_port : (germ C α).port = id := rfl

variable [Finite α] [Nonempty α]

lemma cost_full (C : Costs O S K) (v : Flavor K) (p : S.Site) :
    C.cost v (record p (@id α)) = 0 := by
  have h := C.pair v α (Scene.Step.refl p)
  rwa [C.free v valid_id holds_record, zero_mul] at h

lemma germ_bill (s) (v : Flavor K) : ((germ C α).shot s).bill v = 0 := by
  rw [Shot.bill, germ_cfg, germ_q, sub_zero]
  exact cost_full ..

lemma germ_stock : (germ C α).Stock where
  light := Light.const _
  valid _ := valid_id
  capture _ := by simp [germ_bill]
  onto := Function.surjective_id
  ported := fun _ _ => holds_record
  joined := ⟨rfl,rfl,fun _ _ => ⟨by
    simp only [germ_cfg]
    simpa only [add_zero] using Push.core (S := S) (K := K) (@id α) 0 0, by simp⟩⟩
  hom := by
    intro r hr s hs
    ext1
    · rw [germ_cfg, Shot.cfg_scale, germ_cfg, scale_send hr, mul_zero]
    · simp

lemma germ_price (v : Flavor K) {T : Config O S K α} (hT : T.Good) :
    (germ C α).price v T = C.cost v (send 0 id + T) := by
  refine tendsto_nhds_unique (germ_stock.roll.tendsto v hT) ?_
  simp [Shot.bill]

lemma germ_base (v : Flavor K) : (germ C α).price v 0 = 0 := by
  rw [germ_price v good_zero,add_zero]
  exact cost_full ..

lemma germ_e : (germ C α).e = Real.log (Nat.card α) := by
  have step : Scene.Step (S.core 0) (S.core 1) 1 := by
    simpa using Scene.Step.core (S := S) 0 1
  rw [e,H,germ_price _ good_send,C.pair _ α step,one_mul]

def fresh (C : Costs O S K) (α : Type) [Finite α] [Nonempty α] := (germ C α).promote

lemma fresh_ready : (fresh C α).Ready := germ_stock.promote

lemma fresh_e : (fresh C α).e = Real.log (Nat.card α) :=
  germ_stock.promote_e.trans germ_e

lemma fresh_ht : (fresh_ready (C := C) (α := α)).ht = 0 := by
  refine le_antisymm (sub_nonpos.mpr ?_) fresh_ready.ht_nonneg
  apply germ_stock.promote_pot.trans
  apply le_trans _ fresh_ready.cap_nonneg
  simp [pot,flux,profile,germ_base]

lemma fresh_bound (v : Flavor K) {T : Config O S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (fresh C α).price v T ≤ C.cost v (send 0 id + send (-s) id + T)
      - s * Real.log (Nat.card α) := by
  apply (germ_stock.promote_bound v hT hs).trans
  rw [germ_price v (good_send.add ((good_shift s).mpr hT)), germ_e]
  have g : (send 0 id + send (-s) id + T).Valid :=
    (valid_id.add good_send).add hT
  rw [← C.shift v g s, map_add, map_add, shift_send, shift_send, neg_add_cancel,
    zero_add, add_comm (send s id) (send 0 id), add_assoc]

variable {I : Type} [Fintype I]

def array (S : Scene) (b : I → Band) (f : I → α → 𝓞 K) : Config O S K α :=
  ∑ i, mask (b i) (f i) 0 1

variable {b : I → Band} {f : I → α → 𝓞 K}

omit [NumberField K] [Finite α] [Nonempty α] in
lemma good_array : (array (O := O) S b f).Good := by simp [array]

def mark (C : Costs O S K) (b : I → Band) (f : I → α → 𝓞 K) :=
  (fresh C α).upgrade (array S b f)

lemma mark_ready : (mark C b f).Ready := fresh_ready.upgrade good_array

lemma mark_bound (v : Flavor K) {T : Config O S K α} (hT : T.Good)
    {s : ℝ} (hs : 0 ≤ s) :
    (mark C b f).price v T ≤ C.cost v (cluster S b f s + T)
      - s * (Real.log (Nat.card α) + (fresh C α).price .cold (array S b f)) := by
  apply (fresh_ready.upgrade_base v good_array hT hs).trans
  rw [mul_add, sub_add_eq_sub_sub]
  apply sub_le_sub _ le_rfl
  apply (fresh_bound v ((good_array.scale hs).add hT) hs).trans
  simp [array, cluster, send, add_assoc]

lemma mark_cert
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {w : Arch K} {d : ℝ} (hd : 0 < d) {g : α → β} (c : Cert b f g w d) :
    (mark C b f).price (.arch w) (send d g) ≤ d * rangeLog g + c.bound := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s,h,hs⟩ := ((C.cert hd c hε).and (eventually_ge_atTop 0)).exists
  apply (mark_bound _ good_send hs).trans
  rw [sub_le_iff_le_add, add_comm _ (s*_)]
  apply h.trans
  rw [add_assoc, add_assoc, add_assoc (d*_)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl rate) hs) le_rfl

lemma mark_ticket
    (rate : (∑ i, (b i).rate) ≤ (fresh C α).price .cold (array S b f))
    {U : Arch K → Type} (r : ∀ w, α → U w) (d : Arch K → ℝ) (hd : ∀ w, 0 < d w)
    (c : ∀ w, Cert b f (r w) w (d w)) :
    (mark_ready (C := C) (b := b) (f := f)).liquid (fun w => send (d w) (r w)) ≤
      wt K * ∑ w, (d w * rangeLog (r w) + (c w).bound) :=
  mark_ready.liquid_bound _ (fun w => mark_cert rate (hd w) (c w))

end Reel

lemma rangeLog_comp (f : α → β) {g : Ω → α} (hg : Function.Surjective g) :
    rangeLog (f ∘ g) = rangeLog f := by
  unfold rangeLog
  rw [Set.range_comp,hg.range_eq,Set.image_univ]

lemma Reel.Stock.size [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} (hx : x.Stock) (f : α → β) :
    x.H f ≤ rangeLog f := by
  rw [H, ← zero_add (rangeLog f), ← hx.roll.cold_zero]
  apply le_of_tendsto_of_tendsto (hx.roll.tendsto _ good_send)
    ((hx.roll.tendsto_base _).add_const _)
  filter_upwards [Clock.eventually_ge 0] with s hs
  have p := C.move .cold (Scene.Step.core 0 1)
    ((hx.valid hs).record (f := f ∘ x.port))
  rw [rangeLog_comp f hx.onto, Scene.core_zero, C.free _ (hx.valid hs) ((hx.ported hs).comp f)] at p
  rw [Shot.bill, trial_cfg, pull_send, trial_q, Shot.bill, sub_add_eq_add_sub]
  exact sub_le_sub (by simpa using p) le_rfl


end

end OAI.NumberTheory.BSD.C02.Mill.BuildDesk
