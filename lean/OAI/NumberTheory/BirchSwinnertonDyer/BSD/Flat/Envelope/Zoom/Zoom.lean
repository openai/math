module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope.Rich
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Height

/-!
# Localize a rich rate with a catalyst, then zoom in

The height contribution of an auxiliary catalyst need not be small.
Zoom the demand instead, staying close to extremal by monotonicity
of every exposed functional along the zoom sequence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
open BSD.H
open Equiv

open Real _root_.Filter Filter Topology

variable {P K : Type} [Field K]

namespace Zoom

variable (shrink : ℕ → P → P)

def focus (F : TF P K) (n : ℕ) : TF P K :=
  (F.pull (shrink n)).scale (n+1) (by positivity)

lemma focus_real (F : TF P K) (n t) :
    (focus shrink F n).real t = (n+1)*F.real (t.push (shrink n)) := by
  simp [focus]

lemma focus_triv {F : TF P K} (hF : F.Triv) (n : ℕ) :
    (focus shrink F n).Triv :=
  ((F.pull_triv _).mpr hF).scale ..

abbrev packet (n : ℕ) (t : Ten P K) := t.push (shrink n) ^ (n+1)

lemma packet_real (n : ℕ) (t : Ten P K) (F : TF P K) :
    F.real (packet shrink n t) = (focus shrink F n).real t := by
  simp [packet,F.real_pow,focus_real]

lemma packet_nz (n : ℕ) {t : Ten P K} (ht : t.NZ) :
    (packet shrink n t).NZ :=
  (Ten.NZ.pow (t := t.push _) ht _)

def Decreasing (F : TF P K) : Prop :=
  ∀ t, Antitone fun n => (focus shrink F n).real t

lemma limit_exists {I : Type*} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (f : I → TF P K) (hf : ∀ i, (f i).Triv)
    (h : ∀ t, Antitone fun i => (f i).real t) :
    ∃ F, Tendsto f atTop (𝓝 F) := by
  let i : I := Classical.ofNonempty
  obtain ⟨F,hF⟩ := TF.ultralimit (Ultrafilter.of atTop) f
    (fun x => ⟨LogVal.trivial K x,Eventually.of_forall fun j => by rw [hf j]⟩)
    (fun p q => ⟨(f i).dist p q, Ultrafilter.of_le _
      ((eventually_ge_atTop i).mono fun _ hj =>
        div_le_div_of_nonneg_right (h _ hj) log_two_pos.le)⟩)
  refine ⟨F,TF.tendsto_real_iff.mpr fun t => ?_⟩
  have ht := TF.tendsto_real_iff.mp hF t
  rw [tendsto_order]
  constructor
  · intro _ he
    refine Eventually.of_forall fun j => he.trans_le (le_of_tendsto ht ?_)
    exact Ultrafilter.of_le _ ((eventually_ge_atTop j).mono fun _ e => h t e)
  · intro _ he
    obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
    exact (eventually_ge_atTop j).mono fun _ h' => (h t h').trans_lt hj

variable [NumberField K] [Places K]

lemma packet_basic (n : ℕ) {t : Ten P K} {v} (ht : t.BasicAt v) :
    (packet shrink n t).BasicAt v :=
  Ten.BasicAt.pow (t := t.push _) ht _

lemma packet_height (n : ℕ) {t : Ten P K} (ht : t.NZ) :
    (packet shrink n t).logHeight = (n+1)*t.logHeight := by
  simpa only [packet,Nat.cast_add,Nat.cast_one] using!
    Ten.logHeight_pow (t := t.push (shrink n)) ht (n+1)

variable {shrink} {C : Finset P → ℝ} {R : Rate (LogVal.trivial K) C}
variable {F G : TF P K} (hr : R.Root) (hf : R.Exposed F)
variable (hdec : ∀ F, R.Exposed F → Decreasing shrink F)
variable (hl : Tendsto (focus shrink F) atTop (𝓝 G))

omit [NumberField K] [Places K] in
lemma scalar_shift (g : TF P K) (hg : g.Triv) {x : K} (hx : x ≠ 0)
    {t : Ten P K} (ht : t.NZ) :
    g.real (Ten.scalar x * t) = g.real t := by
  rw [← WithBot.coe_eq_coe,g.coe_real (((Ten.scalar_nz x).mpr hx).mul ht),
    g.coe_real ht,g.mul,g.scalar,hg,LogVal.trivial_of_ne hx,zero_add]

include hf hdec hl

omit [NumberField K] [Places K] in
lemma packet_low (n : ℕ) {a t : Ten P K} (ha : a.NZ) (ht : t.NZ) :
    F.real a + G.real t ≤ R.real (a * packet shrink n t) := by
  refine le_trans ?_ (hf.le_real _)
  rw [F.real_mul ha (packet_nz shrink n ht), packet_real]
  exact add_le_add le_rfl (le_of_tendsto (TF.tendsto_real_iff.mp hl t)
    ((eventually_ge_atTop n).mono fun _ e => hdec F hf t e))

include hr

lemma packet_high (s : Finset (Ten P K)) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Ten P K, Test a ∧ ∀ᶠ n : ℕ in atTop, ∀ t ∈ s, t.NZ →
      R.real (a * packet shrink n t) ≤ F.real a + G.real t + ε := by
  classical
  have h : ∀ᶠ n : ℕ in atTop, ∀ t ∈ s,
      (focus shrink F n).real t ≤ G.real t + ε/2 :=
    s.eventually_all.mpr fun t _ => (TF.tendsto_real_iff.mp hl t).eventually
      (ge_mem_nhds (by linarith))
  obtain ⟨m,hm⟩ := h.exists
  obtain ⟨b,hb,hc⟩ := hf.catalyst (s.image (packet shrink m)) (half_pos he)
  obtain ⟨x,hx,ha⟩ := clear_test hb
  let a := Ten.scalar x * b
  refine ⟨a,ha,(eventually_ge_atTop m).mono fun n hn t ht ht' => ?_⟩
  obtain ⟨g,hg,heq⟩ := R.attain_real hr (a * packet shrink n t)
  rw [← heq,g.real_mul ha.nz (packet_nz _ _ ht'),packet_real,
    scalar_shift g hg.logVal hx hb,scalar_shift F hf.logVal hx hb]
  have hw := packet_nz shrink m ht'
  have := (hg.le _).trans (hc _ (Finset.mem_image_of_mem (packet shrink m) ht))
  rw [g.mul,← g.coe_real hb, ← g.coe_real hw, ← F.coe_real hb, ← F.coe_real hw] at this
  simp only [← WithBot.coe_add,WithBot.coe_le_coe,packet_real] at this
  linarith only [this, hdec g hg t hn, hm t ht]

lemma approximate (hR : R.Rich) (d : Demand P K) (s : Finset (Ten P K))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ p : FPlace K → TF P K,
      (∀ v, (p v).logVal = placeVal v d.r d.pos) ∧
      (∀ v ∈ d.s, ∀ t ∈ s, t.NZ → t.BasicAt v →
        (p v).real t ≤ G.real t + (2 * ((d.r*d.t.logHeight + 1)/wf v) + 2)) ∧
      ∑ v ∈ d.s, wf v * loss G (p v) d.t ≤
        d.r*d.t.logHeight + ε * (1 + ∑ v ∈ d.s, wf v) := by
  classical
  let X := d.t ^ (2:ℕ)
  obtain ⟨a,ha,h⟩ := packet_high hr hf hdec hl (insert 1 (insert X s)) he
  have hd : Tendsto (fun n : ℕ => d.r / (n+1) * a.logHeight) atTop (𝓝 0) := by
    have hq : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by simp) tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := d.r)).div_atTop hq).mul_const a.logHeight
  obtain ⟨n,hn,hn'⟩ := (h.and (hd.eventually (ge_mem_nhds he))).exists
  let r := d.r / (n+1)
  have hr' : 0 < r := div_pos d.pos (by positivity)
  have hdil : ((n:ℝ)+1)*r = d.r := mul_div_cancel₀ _ (by positivity)
  let z := a * packet shrink n d.t
  have hz : Test z := ha.mul ((d.test.push _).pow _)
  obtain ⟨g,hg₀,hg,hg'⟩ := hR ⟨z,hz,d.s,r,hr'⟩
  let p v := focus shrink (g v) n
  have hp (v) : (p v).logVal = placeVal v d.r d.pos := by
    have e : (g v).logVal = placeVal v r hr' := hg₀ v
    dsimp only [p,focus]
    rw [TF.scale_logVal,TF.pull_logVal,e]
    rw [placeVal, scale_absScaled]
    simp only [placeVal,hdil]
  let D v := R.real z - (g v).real z
  let B v := F.real a - (g v).real a
  have hD0 (v) : 0 ≤ D v := sub_nonneg.mpr (hg v _ (hz.basic v))
  have ht := d.test.nz
  have hD : ∑ v ∈ d.s, wf v * D v ≤ d.r*d.t.logHeight + ε := by
    refine hg'.trans ?_
    change r * z.logHeight ≤ _
    unfold z
    rw [Ten.logHeight_mul ha.nz (packet_nz _ _ ht), packet_height _ _ ht,
      mul_add, ← mul_assoc, mul_comm r ((n:ℝ)+1), hdil]
    exact (add_comm _ _).le.trans (add_le_add le_rfl hn')
  have lo v : loss G (p v) d.t ≤ D v - B v := by
    have := packet_low hf hdec hl n ha.nz ht
    unfold loss p B D z
    rw [(g v).real_mul ha.nz (packet_nz _ _ ht),packet_real]
    linarith only [this]
  have hi v (t : Ten P K) (h : t ∈ insert 1 (insert X s)) (ht : t.NZ)
      (hb : t.BasicAt v) : (p v).real t ≤ G.real t + B v + ε := by
    have := (hg v _ ((ha.basic v).mul (packet_basic shrink n hb))).trans (hn t h ht)
    rw [(g v).real_mul ha.nz (packet_nz _ _ ht), packet_real] at this
    unfold p B; linarith only [this]
  refine ⟨p, hp, fun v hv t ht' ht'' hb => ?_, ?_⟩
  · refine (hi v t (by simp [ht']) ht'' hb).trans ?_
    have hu := hi v X (by simp) (ht.pow 2) ((d.test.basic v).pow 2)
    unfold X at hu
    rw [TF.real_pow, TF.real_pow, Nat.cast_ofNat] at hu
    have hdiv : D v ≤ (d.r*d.t.logHeight + 1)/wf v := by
      rw [le_div_iff₀' (wf_pos v)]
      exact le_trans (Finset.single_le_sum (f := fun v => wf v * D v)
        (fun _ _ => mul_nonneg (wf_pos _).le (hD0 _)) hv)
        (hD.trans (add_le_add le_rfl he'))
    have := lo v; unfold loss at this
    linarith only [hu,hdiv,this,he']
  · trans ∑ v ∈ d.s, (wf v*D v + wf v*ε)
    · refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ((lo v).trans ?_) (wf_pos _).le
      have := hi v 1 (by simp) Test.one.nz (Test.one.basic v)
      rw [TF.real_one, TF.real_one] at this
      linarith only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    linarith only [hD]

/-- Zoom balance lemma. Decreasing refers only to the global exposed
functionals. No local metric control is needed here. -/
theorem balance (hR : R.Rich) : HasBalance False G := by
  classical
  refine ⟨TF.isClosed_triv.mem_of_tendsto hl
    (Eventually.of_forall (focus_triv shrink hf.logVal)), fun d => ?_⟩
  choose p hp hb hu using (fun i : ℕ × Finset (Ten P K) =>
    approximate hr hf hdec hl hR d i.2 (ε := 1/(i.1+1)) (by positivity)
      (one_div_le_one_div_of_le zero_lt_one (by simp) |>.trans (by simp)))
  let c (v : FPlace K) := 2 * ((d.r*d.t.logHeight + 1)/wf v) + 2
  refine answer_limit (Ultrafilter.of atTop) d p tendsto_const_nhds
    (fun v _ => Eventually.of_forall fun i => hp i v)
    (fun v hv => ⟨max (c v) 0, fun t ht => Ultrafilter.of_le _ ?_⟩)
    (fun ε he => Ultrafilter.of_le _ ?_)
    False.elim
  · refine (eventually_ge_atTop (0,{t})).mono fun i h => ?_
    by_cases hn : t.NZ
    · exact (hb i v hv t (h.2 (Finset.mem_singleton_self _)) hn ht).trans
        (add_le_add le_rfl (le_max_left ..))
    · rw [TF.real_eq_zero _ hn, TF.real_eq_zero _ hn, zero_add]
      exact le_max_right _ _
  · obtain ⟨n,hn⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        (1 + ∑ v ∈ d.s, wf v)).eventually (ge_mem_nhds (by simpa using he)))
    exact (eventually_ge_atTop (n,∅)).mono fun i hi =>
      (hu i).trans (add_le_add le_rfl (hn i.1 hi.1))

end Zoom
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Envelope
