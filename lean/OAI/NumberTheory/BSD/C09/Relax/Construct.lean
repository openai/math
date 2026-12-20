module

public import OAI.NumberTheory.BSD.C09.Relax.Upper
public import OAI.NumberTheory.BSD.Prob.Degree.Limits
import Mathlib.Topology.Sequences
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Existence of relaxed degrees

Under the two-tail condition, with countably incomplete ultrafilter.
Constructed via diagonalization applied directly to hypographs.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open Filter HeckeWeil.AR
open scoped Topology

variable {I : Type*} {U : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type*} {M : Type*} [∀ i, RankLat (L i)] [RankLat M]
  {D : ∀ i, Degree (L i)} {E : Degree M}
  {q : (∀ i, L i) → M} {x y : ∀ i, L i} {s t : ℝ}

namespace Degree

lemma pays_bot (U : Ultrafilter I) (k : I → ℝ) (D : ∀ i, Degree (L i)) :
    Pays U k D (fun _ => ⊥) 0 := by
  intro s hs
  exact .of_forall fun i => ⟨(D i).reg_bot, by simpa using hs.le⟩

lemma Pays.le_of_bound (hp : Pays U k D x t) {f : I → ℝ} (hf : Tendsto f U (𝓝 s))
    (hb : ∀ᶠ i in (U : Filter I), (D i).reg (x i) → k i * (D i).d (x i) ≤ f i) : t ≤ s := by
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ge_of_tendsto hf ?_
  filter_upwards [hb, hp a ha] with i hi hp
  exact hp.2.trans (hi hp.1)

lemma Pays.lift_sub (hp : Pays U k D x t) {f : I → ℝ} (hf : Tendsto f U (𝓝 s))
    (hb : ∀ᶠ i in (U : Filter I), (D i).reg (x i) → (D i).reg (y i) ∧
      k i * (D i).d (x i) ≤ k i * (D i).d (y i) + f i) :
    Pays U k D y (t - s) := by
  intro a ha
  obtain ⟨b, hb₁, hb₂⟩ := exists_between (lt_sub_iff_add_lt.mp ha)
  have hs : s < b - a := by cash
  filter_upwards [hb, hp _ hb₂, hf.eventually (gt_mem_nhds hs)] with i hi h₁ h₂
  change f i < _ at h₂
  exact ⟨(hi h₁.1).1, by cash [h₁.2, (hi h₁.1).2]⟩

namespace Tails

variable (h : Tails U k D)
include h

lemma bounds (hk : ∀ᶠ i in (U : Filter I), 0 ≤ k i) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ i in (U : Filter I), ∀ x, (D i).reg x →
      k i * (D i).d x ≤ ε + T * (k i * len x) ∧
      k i * (D i).d x ≤ k i * (D i).d ⊤ + (ε + T * (k i * total (L i) - k i * len x)) := by
  obtain ⟨T, ht⟩ := (tails_iff ..).mp h ε hε
  refine ⟨|T|, abs_nonneg _, ?_⟩
  filter_upwards [hk, ht] with i hi ht' x hx
  constructor
  · cash [(D i).le_call hx T, (D i).put_nonneg (-T), le_abs_self T, len_nonneg x]
  · cash [(D i).le_put hx (-T), (D i).call_nonneg T, le_abs_self T, len_le_total x]

lemma pays_bounds (r : RankCompat U k q) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ {x t}, Pays U k D x t →
      t ≤ ε + T * len (q x) ∧
      Pays U k D (fun _ => ⊤) (t - (ε + T * (total M - len (q x)))) := by
  obtain ⟨T, hT, hb⟩ := h.bounds r.nonneg hε
  refine ⟨T, hT, fun {x t} hp => ⟨?_, ?_⟩⟩
  · exact hp.le_of_bound (tendsto_const_nhds.add ((r.tendsto_len x).const_mul T))
      (hb.mono fun _ hi hx => (hi _ hx).1)
  · exact hp.lift_sub
      (tendsto_const_nhds.add ((r.tendsto_total.sub (r.tendsto_len x)).const_mul T))
      (hb.mono fun i hi hx => ⟨(D i).reg_top, (hi _ hx).2⟩)

lemma bdd_pays (r : RankCompat U k q) : ∃ C : ℝ, ∀ {x t}, Pays U k D x t → t ≤ C := by
  obtain ⟨T, hT, hb⟩ := h.pays_bounds r zero_lt_one
  exact ⟨1 + T * total M, fun {x _} hp => by cash [(hb hp).1, len_le_total (q x)]⟩

lemma le_zero_of_pays (r : RankCompat U k q) (hp : Pays U k D x t) (he : q x = ⊥) : t ≤ 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  obtain ⟨_, _, hb⟩ := h.pays_bounds r hε
  simpa [he] using (hb hp).1

lemma exists_pays_top (r : RankCompat U k q) : ∃ t, Pays U k D (fun _ => ⊤) t := by
  obtain ⟨_, _, hb⟩ := h.pays_bounds r zero_lt_one
  exact ⟨_, (hb (pays_bot U k D)).2⟩

lemma pays_top (r : RankCompat U k q) (hp : Pays U k D x t) (he : q x = ⊤) :
    Pays U k D (fun _ => ⊤) t := by
  intro s hs
  obtain ⟨_, _, hb⟩ := h.pays_bounds r (show 0 < (t - s) / 2 by cash)
  apply (hb hp).2
  rw [he, show len (⊤ : M) = total M from rfl]
  cash

end Tails
end Degree

namespace RLim

variable (r : RLim U k L M) (D : ∀ i, Degree (L i)) {a b : M}

def payouts (a : M) : Set ℝ := {t | ∃ x, r.lim x = a ∧ Degree.Pays U k D x t}

lemma isClosed_payouts_graph [UFree U] :
    IsClosed {p : M × ℝ | p.2 ∈ r.payouts D p.1} := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_seq_limit.mp hp
  choose x hx hp using hz
  rw [nhds_prod_eq] at hz'
  obtain ⟨f, _, hf, ht⟩ := exists_seq_strictMono_tendsto p.2
  have h (n) : ∀ᶠ m in atTop, ∀ᶠ i in (U : Filter I),
      (D i).reg (x m i) ∧ f n ≤ k i * (D i).d (x m i) :=
    (hz'.snd.eventually (lt_mem_nhds (hf n))).mono fun m hm => hp m _ hm
  have ht' : Tendsto (fun m => r.lim (x m)) atTop (𝓝 p.1) := by
    simp only [hx]
    exact hz'.fst
  obtain ⟨d,_,hd,hp⟩ := r.diag x ht' h
  refine ⟨_,hd,fun s hs => ?_⟩
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hs)).exists
  exact (hp n).mono fun _ hi => ⟨hi.1, (show s < f n from hn).le.trans hi.2⟩

lemma isClosed_payouts [UFree U] (a : M) : IsClosed (r.payouts D a) :=
  (r.isClosed_payouts_graph D).preimage (continuous_const.prodMk continuous_id)

variable {D} (h : Degree.Tails U k D)
include h

lemma bddAbove_payouts (a : M) : BddAbove (r.payouts D a) := by
  obtain ⟨C,hC⟩ := h.bdd_pays r.rankCompat
  refine ⟨C,?_⟩
  rintro _ ⟨_,_,hp⟩
  exact hC hp

private lemma pay_up (hp : Degree.Pays U k D x t) : t ≤ sSup (r.payouts D (r.lim x)) :=
  le_csSup (r.bddAbove_payouts h _) ⟨x,rfl,hp⟩

private lemma pay_diff (hp : Degree.PaysPair U k D x k D y t) :
    Degree.Pays U k D x (t - sSup (r.payouts D (r.lim y))) := by
  intro a ha
  obtain ⟨b,hb,hbt⟩ := exists_between (lt_sub_iff_add_lt.mp ha)
  have hb' : ∀ᶠ i in (U : Filter I), (D i).reg (y i) → k i * (D i).d (y i) < b - a := by
    by_contra! he
    have hp' : Degree.Pays U k D y (b - a) :=
      fun _ hs => he.mono fun _ hi => ⟨hi.1, hs.le.trans hi.2⟩
    cash [r.pay_up h hp']
  filter_upwards [hp b hbt, hb'] with i hi hj
  exact ⟨hi.1, by cash [hj hi.2.1, hi.2.2]⟩

variable [UFree U]

lemma sup_payout (ha : (r.payouts D a).Nonempty) :
    sSup (r.payouts D a) ∈ r.payouts D a :=
  (r.isClosed_payouts D a).csSup_mem ha (r.bddAbove_payouts h _)

private lemma pay_supermod (ha : (r.payouts D a).Nonempty) (hb : (r.payouts D b).Nonempty) :
    (r.payouts D (a ⊓ b)).Nonempty ∧ (r.payouts D (a ⊔ b)).Nonempty ∧
    sSup (r.payouts D a) + sSup (r.payouts D b) ≤
      sSup (r.payouts D (a ⊓ b)) + sSup (r.payouts D (a ⊔ b)) := by
  obtain ⟨x,rfl,hx⟩ := r.sup_payout h ha
  obtain ⟨y,rfl,hy⟩ := r.sup_payout h hb
  have hp := (hx.add hy).inf_sup r.nonneg
  have hp₁ := r.pay_diff h hp
  have hp₂ := r.pay_diff h hp.swap
  rw [← r.lim_inf, ← r.lim_sup]
  exact ⟨⟨_,_,rfl,hp₁⟩, ⟨_,_,rfl,hp₂⟩, sub_le_iff_le_add.mp (r.pay_up h hp₁)⟩

-- Data definition, so `include h` doesn't suffice.
private def relaxAux (ht : Degree.Tails U k D) : Degree M where
  reg a := (r.payouts D a).Nonempty
  d a := sSup (r.payouts D a)
  reg_inf ha hb := (r.pay_supermod ht ha hb).1
  reg_sup ha hb := (r.pay_supermod ht ha hb).2.1
  supermod ha hb := (r.pay_supermod ht ha hb).2.2
  reg_bot := ⟨0,_,r.lim_bot,Degree.pays_bot U k D⟩
  d_bot := by
    refine IsGreatest.csSup_eq ⟨⟨_,r.lim_bot,Degree.pays_bot U k D⟩,?_⟩
    rintro _ ⟨_,he,hp⟩
    exact ht.le_zero_of_pays r.rankCompat hp he
  reg_top := by
    obtain ⟨t,hp⟩ := ht.exists_pays_top r.rankCompat
    exact ⟨_,_,r.lim_top,hp⟩
  bdd := by
    obtain ⟨C,hC⟩ := ht.bdd_pays r.rankCompat
    exact ⟨C, fun _ ha => by obtain ⟨_,_,hp⟩ := r.sup_payout ht ha; exact hC hp⟩
  d_eq_zero ha := by simp [Set.not_nonempty_iff_eq_empty.mp ha]

lemma relax_spec : r.Relax D (r.relax D) := by
  let e := r.relaxAux h
  have hr : Degree.UpperLim U k D e r.lim :=
    ⟨r.rankCompat, fun {x _} hp => e.coe_le_extd.mpr ⟨⟨_,x,rfl,hp⟩, r.pay_up h hp⟩⟩
  suffices g : r.Relax D e by rw [← g.eq_relax]; exact g
  refine ⟨?_, ?_, hr.upper, ?_⟩
  · show IsClosed e.hypograph
    have he : e.hypograph = {p : M × ℝ | p.2 ∈ r.payouts D p.1} := by
      ext ⟨a,t⟩
      change e.reg a ∧ t ≤ e.d a ↔ _
      constructor
      · rintro ⟨ha,ht⟩
        obtain ⟨x,hx,hp⟩ := r.sup_payout h ha
        exact ⟨x,hx,hp.weaken ht⟩
      · rintro ⟨x,rfl,hp⟩
        exact ⟨hr.reg hp, hr.le_d hp⟩
    rw [he]
    exact r.isClosed_payouts_graph D
  · obtain ⟨x,hx,hp⟩ := r.sup_payout h e.reg_top
    apply hr.rec_of_pays
    rw [r.lim_top]
    exact h.pays_top r.rankCompat hp hx
  · intro a ha
    obtain ⟨x,rfl,hp⟩ := r.sup_payout h ha
    exact ⟨x,rfl,hr.rec_of_pays hp⟩

end RLim

namespace Degree

lemma tails_of_tendsto (he : E.Closed)
    (hc : ∀ t, Tendsto (fun i => k i * (D i).call t) U (𝓝 (E.call t)))
    (hp : ∀ t, Tendsto (fun i => k i * (D i).put t) U (𝓝 (E.put t))) :
    Tails U k D := by
  rw [tails_iff]
  intro ε hε
  have h : Tendsto (fun t => E.call t + E.put (-t)) atTop (𝓝 0) := by
    simpa using he.tendsto_call.add (he.tendsto_put.comp tendsto_neg_atTop_atBot)
  obtain ⟨t,ht⟩ := (h.eventually (gt_mem_nhds hε)).exists
  refine ⟨t,?_⟩
  simp only [mul_add]
  exact ((hc t).add (hp (-t))).eventually (ge_mem_nhds ht)

lemma Closed.tails_const (he : E.Closed) (U : Ultrafilter I) :
    Tails U (fun _ => 1) (fun _ => E) :=
  tails_of_tendsto he (by simp) (by simp)

end Degree
end OAI.NumberTheory.BSD
