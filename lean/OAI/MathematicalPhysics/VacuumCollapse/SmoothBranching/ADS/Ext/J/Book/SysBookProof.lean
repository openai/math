module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Catalog proofs: geography, slot calculus, and extending the book

Assembly of the theory for the catalog in the junction.
See `Scope` for other components of this proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book

set_option autoImplicit false

noncomputable section

/-!
# Geography of a junction catalog

We treat shifts of pitches and spectral values; basic bounds; hard
sectors.
-/

section
namespace Formatting
open scoped DPrice
open ZoomCalc

variable [Zoom] [Request] [Design] [Forecast] {s : Stage}

theorem price_cross_shift (hs : s.Valid) {δ : K} (pd : Price (s.fy (-0.1)) δ) :
    Price (s.fy 0.3) (s.frame.α * s.frame.ct * δ) := by
  have pa : Price (s.fy ((1-s.β)/2)) s.frame.α := .mon _
  dprice s.weight_pos [pd, pa, hs.frame.drift.ct_price]

theorem shift_q (f : Freq) (δ : K) :
    (s.frame.lab (f + (δ,0))).q = (s.frame.lab f).q := by
  simp [Frame.lab, Label.q]

theorem pitch_shift (hs : s.Valid) {f : Freq} {δ : K}
    (hl : Low 0 (s.frame.lab f).q) (pd : Price (s.fy (-0.1)) δ) :
    Price (s.fy 0.2) ((s.frame.lab (f + (δ,0))).pitch - (s.frame.lab f).pitch) := by
  unfold Label.pitch
  rw [shift_q, ← sub_div, show (s.frame.lab (f+(δ,0))).b - (s.frame.lab f).b =
    s.frame.α * s.frame.ct * δ by
      rw [Frame.lab_add]; simp [Label.b, Frame.lab, ← mul_assoc]]
  dprice s.weight_pos [hl, price_cross_shift hs pd]

theorem audible_shift (hs : s.Valid) {f : Freq} {δ : K}
    (ha : s.Audible (s.frame.lab f)) (pd : Price (s.fy (-0.1)) δ) :
    s.Audible (s.frame.lab (f + (δ,0))) := by
  refine ⟨by rw [shift_q]; exact ha.top, by rw [shift_q]; exact ha.low, ?_⟩
  dprice s.weight_pos [ha.pitch, pitch_shift hs ha.low pd]

public theorem lambda_linear [PlaneTheory] (hs : s.Valid) {δ : K} {n : Note}
    (ha : s.Audible n.lab) (pd : Price (s.fy 0.2) δ) :
    Price (s.fy 0.25) (s.Λ (s.frame.slide δ n) - s.Λ n - s.frame.τ * δ) := by
  let d := s.frame.α * s.frame.ct * δ
  rw [show s.Λ (s.frame.slide δ n) - s.Λ n =
        s.frame.τ * δ + s.c * d * (2*n.lab.pitch + d/n.lab.q) by
    unfold Plane.Λ Plane.baseKey
    change (n.key + s.frame.τ*δ - -(s.c * (n.b+d)^2/n.q + n.spin * s.Ω +
        |n.q| / n.q * s.Φ * (n.level + 1 / 2))) -
      (n.key - -(s.c * n.b^2/n.q + n.spin * s.Ω + |n.q| / n.q * s.Φ * (n.level + 1 / 2))) =
      _ + _ * (2*(n.b/n.q) + d/n.q)
    ring]
  have ph : Price (s.fy 0.3) d := price_cross_shift hs (pd.mono (by eprice [s.weight_pos]))
  have pc : Price 0 s.c := hs.frame.plane.bounds.c.price
  rw [add_sub_cancel_left]
  dprice s.weight_pos [pc, ph, ha.pitch, ha.low]

theorem lambda_shift [PlaneTheory] (hs : s.Valid) {δ : K} {n : Note}
    (ha : s.Audible n.lab) (pd : Price (s.fy 0.2) δ) :
    High (s.fy 0.1) (s.Λ (s.frame.slide δ n) - s.Λ n) := by
  rw [← sub_add_cancel (s.Λ _ - s.Λ n) (s.frame.τ * δ)]
  dprice s.weight_pos [lambda_linear hs ha pd, pd, hs.frame.drift.τ_price]

theorem shift_voice {f : Freq} {i : Voice}
    (hi : i.Valid (s.frame.lab f)) (δ : K) :
    let n := s.frame.slide δ ((s.frame.lab f).note i)
    let l := s.frame.lab (f + (δ,0))
    Voice.Valid l n.2 ∧ n = l.note n.2 := by
  rw [Frame.lab_add]
  dsimp only
  constructor

  · refine ⟨hi.spin, hi.int, hi.nonneg, ?_⟩
    change IntK ((i.key + s.frame.τ * δ) - ((s.frame.lab f).2 +
      (s.frame.τ * δ + s.frame.dz*0)))
    simpa using hi.twist
  · refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change (s.frame.lab f).b + _ = (s.frame.lab f).b + s.frame.α *
        (s.frame.ct * δ + s.frame.cz*0)
      simp [← mul_assoc]
    · change (s.frame.lab f).q = (s.frame.lab f).q + _ * 0
      simp

theorem gap_shift [PlaneTheory] (hs : s.Valid) {f : Freq} {δ : K} {g : ℝ}
    (ha : s.Audible (s.frame.lab f)) (pd : Price (s.fy 0.2) δ) (gg : g ≤ s.fy 0.1)
    (hg : s.Gap (s.frame.lab f) g) :
    s.Gap (s.frame.lab (f + (δ,0))) g := by
  intro i hi pi
  obtain ⟨hv,he⟩ := shift_voice hi (-δ)
  rw [show f + (δ,0) + (-δ,0) = f by ext <;> simp] at hv he
  let n := (s.frame.lab (f + (δ,0))).note i
  have low : Low g (s.Λ (s.frame.slide (-δ) n)) := by
    unfold n; rw [he]
    exact hg _ hv pi
  have an : s.Audible n.lab :=
    let af := audible_shift hs ha (pd.mono (by eprice [s.weight_pos]))
    ⟨af.top,af.low,af.pitch⟩
  simpa using low.sub ((lambda_shift hs an pd.neg).mono gg)

theorem tuned_shift [PlaneTheory] (hs : s.Valid) {f : Freq} {δ : K} {i : Voice}
    (hi : i.Valid (s.frame.lab f))
    (ht : s.Tuned ((s.frame.lab f).note i)) (pd : Price (s.fy 0.2) δ) :
    s.Tuned (s.frame.slide δ ((s.frame.lab f).note i)) := by
  refine ⟨(s.frame.slide_valid_iff _ _).mpr ht.valid, ?_, ht.level, ?_⟩
  · have ha : s.Audible (s.frame.lab f) :=
      ⟨ht.audible.top, ht.audible.low, ht.audible.pitch⟩

    rw [(shift_voice hi δ).2]
    have h' := audible_shift hs ha (pd.mono (by eprice [s.weight_pos]))
    exact ⟨h'.top, h'.low, h'.pitch⟩
  dprice s.weight_pos [lambda_shift hs ht.audible pd, ht.near]

/-! ## Lab bounds -/

theorem price_freq (hs : s.Valid) {f : Freq}
    (pb : Price (-s.belt - s.bandN) (s.frame.lab f).b)
    (pq : Price (-s.bandN) (s.frame.lab f).q) : Price (s.fy (-2)) f := by
  change Price _ (s.frame.α * (s.frame.ct * f.1 + s.frame.cz * f.2)) at pb
  change Price _ (s.frame.α ^ 2 * s.frame.cu * f.2) at pq
  have pa : ExactPrice (s.fy ((1-s.β)/2)) s.frame.α := .mon _
  change Price _ (f.1, f.2)
  have sec : f.2 = (s.frame.α ^ 2 * s.frame.cu * f.2) *
      (s.frame.cu⁻¹ / s.frame.α^2) := by
    field_simp [hs.frame.drift.cu_ne,hs.frame.α_pos.ne']
  have fst : f.1 = ((s.frame.α * (s.frame.ct * f.1 + s.frame.cz * f.2)) / s.frame.α -
      s.frame.cz * f.2) * s.frame.ct⁻¹ := by
    field_simp [hs.frame.drift.ct_ne,hs.frame.α_pos.ne']
    ring
  dprice s.weight_pos [sec,fst,pa,pb,pq,hs.frame.drift.cz_price,hs.frame.drift.cu_ne,
    hs.frame.drift.ct_ne,hs.frame.drift.ct_inv_price,hs.frame.drift.cu_inv_price]

omit [Request] [Design] [Forecast] in
theorem middle_bounds (t : Team) :
    (0.5 : K) ≤ |t.middle| ∧ |t.middle| ≤ 0.9 := by
  cases t <;> norm_num [Team.middle, abs_of_nonneg]

omit [Request] [Design] [Forecast] in
theorem middle_gap {t u : Team} (h : t ≠ u) :
    (0.3 : K) ≤ |t.middle - u.middle| := by
  cases t <;> cases u <;> try contradiction
  all_goals norm_num [Team.middle]

theorem exact_of_location {x : K} {t : Team}
    (h : |x / mon (-s.belt) - t.middle| ≤ 0.05) : ExactPrice (-s.belt) x := by
  have h' := abs_abs_sub_abs_le_abs_sub (x / mon (-s.belt)) t.middle
  rw [abs_le] at h'
  obtain ⟨hl,hu⟩ := middle_bounds t
  have he : ExactPrice 0 (x / mon (-s.belt)) :=
    ⟨(show Price 0 (1 : K) by dprice []).of_abs_le (by rw [abs_one]; linarith),
     (show Low 0 (1/5 : K) by dprice []).of_abs_le (by rw [abs_of_pos (by norm_num : (0:K)<1/5)]; linarith)⟩
  simpa only [zero_add, div_mul_cancel₀ _ (show mon (-s.belt) ≠ 0 by dprice s.weight_pos [])] using he.mul (.mon (-s.belt))

/-- Separation for any locations, also across different catalogs. -/
theorem same_location {x y : K} {t u : Team}
    (h : |x / mon (-s.belt) - t.middle| ≤ 0.05)
    (g : |y / mon (-s.belt) - u.middle| ≤ 0.05)
    (hxy : High (-s.belt) (x - y)) : t = u := by
  by_contra hne
  have hp := hxy.div (ExactPrice.mon (-s.belt)).low
  rw [sub_self,sub_div] at hp
  have le : |(1/10 : K)| ≤ |x / mon (-s.belt) - y / mon (-s.belt)| := by
    rw [abs_le] at h g
    rw [abs_of_pos (by norm_num : (0:K)<1/10)]
    obtain hh|hh := le_abs.mp (middle_gap hne)
    · exact le_abs.mpr (.inl (by linarith))
    · exact le_abs.mpr (.inr (by linarith))
  exact (show Low 0 (1/10 : K) by dprice []).of_abs_le le hp

def Bounded (s : Stage) (f : Freq) : Prop :=
  s.OnMesh f ∧ Price (-s.belt - s.bandN) (s.frame.lab f).b ∧
    Price (-s.bandN) (s.frame.lab f).q

theorem mesh_add {f g : Freq} (hf : s.OnMesh f) (hg : s.OnMesh g) : s.OnMesh (f+g) := by
  constructor
  · simpa [add_div] using hf.1.add hg.1
  · simpa [add_div] using hf.2.add hg.2

theorem Bounded.add {f g} (hf : Bounded s f) (hg : Bounded s g) : Bounded s (f+g) := by
  unfold Bounded
  rw [Frame.lab_add]
  exact ⟨mesh_add hf.1 hg.1, hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

theorem Bounded.neg {f} (hf : Bounded s f) : Bounded s (-f) := by
  unfold Bounded
  rw [Frame.lab_neg]
  refine ⟨⟨?_,?_⟩, hf.2.1.neg, hf.2.2.neg⟩
  · simpa [neg_div] using hf.1.1.neg
  · simpa [neg_div] using hf.1.2.neg

variable {b : Book}

theorem bounded_charge (h : ∀ i, Bounded s (b.freq i)) (w : Word b.Wave) :
    Bounded s (b.charge w) := by
  rw [← w.word_ink]
  generalize w.ink = m
  induction m using Multiset.induction with
  | empty =>
    simp [Bounded, charge_zero, Clk.OnMesh, IntK.zero, Frame.lab, Label.b, Label.q]
  | @cons i m ih =>
    rw [← Multiset.singleton_add,Ink.word_add,charge_add,charge_singleton]
    refine Bounded.add ?_ ih
    obtain ⟨u,i⟩ := i
    rcases Int.units_eq_one_or u with rfl|rfl
    · simpa [letterFreq] using h i
    · simpa [letterFreq] using (h i).neg

omit [Request] [Design] [Forecast] in
theorem pitch_neg (l : Label) : (-l).pitch = l.pitch :=
  neg_div_neg_eq _ _

theorem tuned_opp {n : Note} (h : s.Tuned n) : s.Tuned n.opp := by
  refine ⟨h.valid.opp,⟨h.audible.top.neg, h.audible.low.neg,?_⟩,h.level,?_⟩
  · rw [Note.lab_opp,pitch_neg]; exact h.audible.pitch
  · rw [Plane.Λ_opp]; exact h.near.neg

theorem lifts_lab {A R : Type} [Reps A R] {f : A → Freq} (hf : Lifts f) :
    Lifts (fun x => s.frame.lab (f x)) :=
  .pair (.pair (.mul (.const _) (.add (.mul (.const _) hf.fst) (.mul (.const _) hf.snd)))
    (.mul (.const _) hf.snd)) (.add (.mul (.const _) hf.fst) (.mul (.const _) hf.snd))

theorem atlas [PlaneTheory] (h : b.Geography s) (hs : s.Valid) : b.Atlas s := by
  have ex (i) := exact_of_location (h.location i)
  have ax (i) : (b.freq i).2 ≠ 0 := by
    intro hz
    apply (h.q_pos i).ne'
    simp [lab, Frame.lab, Label.q, hz]
  have bd (i) : Bounded s (b.freq i) := by
    refine ⟨h.onMesh i, ?_, (h.tuned i).audible.top⟩
    change Price _ (b.lab s i).b
    have eq : (b.lab s i).b = b.pitch s i * (b.lab s i).q :=
      (div_mul_cancel₀ _ (h.q_pos i).ne').symm

    rw [eq,sub_eq_add_neg]
    exact (ex i).price.mul (h.tuned i).audible.top
  have bc := bounded_charge bd
  have single (a) : Voice.Valid (s.frame.lab (b.letterFreq a)) (b.letterVoice a) ∧
      s.Tuned (b.letterNote s a) ∧ (s.frame.lab (b.letterFreq a)).pitch = b.pitch s a.2 ∧
      (b.letterFreq a).2 ≠ 0 := by
    obtain ⟨u,i⟩ := a
    rcases Int.units_eq_one_or u with rfl|rfl
    · simp only [letterNote,letterFreq,letterVoice, ite_true, Units.val_one,one_smul]
      exact ⟨h.voice_valid i,h.tuned i,rfl,ax i⟩
    · simp only [letterNote,letterFreq,letterVoice, ite_eq_right (by decide : (-1:ℤˣ) ≠ 1),
        Units.val_neg,Units.val_one,neg_smul,one_smul,Frame.lab_neg,pitch_neg]
      exact ⟨(h.voice_valid i).opp,tuned_opp (h.tuned i),rfl,neg_ne_zero.mpr (ax i)⟩

  have c : Lifts (fun a : b.Letter => a.1 = 1) := .eq (.fst .id) (.const _)
  have freq : Lifts b.letterFreq := by
    have x : Lifts (fun a : b.Letter => b.freq a.2) :=
      h.lifts_freq.comp (.snd .id) (by simp)
    refine (c.if_then_else x x.neg).congr ?_
    rintro ⟨u,i⟩ -
    rcases Int.units_eq_one_or u with rfl|rfl <;>
      simp [letterFreq, show (-1 : ℤˣ) ≠ 1 by decide]

  have voice : Lifts b.letterVoice :=
    let x : Lifts (fun a : b.Letter => b.voice a.2) :=
      h.lifts_voice.comp (.snd .id) (by simp)
    c.if_then_else x (.pair x.fst.neg (.pair x.snd.fst x.snd.snd.neg))
  have l : Lifts (b.lab s) := lifts_lab h.lifts_freq
  have n : Lifts (b.note s) := l.fst.pair h.lifts_voice

  exact {
    exact_pitch := ex
    price_b i := (bd i).2.1
    price_q i := (bd i).2.2
    low_q i := (h.tuned i).audible.low
    freq_axial := ax
    team_eq := same_location (h.location _) (h.location _)
    charge_mesh w := (bc w).1
    charge_sound_mesh w i :=
      mesh_add (bc w).1 ⟨hs.sound_mesh i, by simp⟩
    price_freq i := price_freq hs (bd i).2.1 (bd i).2.2
    price_charge w := price_freq hs (bc w).2.1 (bc w).2.2
    price_charge_b w := (bc w).2.1
    price_charge_q w := (bc w).2.2
    lifts_lab := l
    lifts_pitch := l.fst.fst.div l.fst.snd fun i _ => (h.q_pos i).ne'
    lifts_note := n
    lifts_reed := .pair (.pair (n.fst.fst.sub (.mul (.const _) n.snd.snd.snd)) n.fst.snd)
      (.pair n.snd.fst n.snd.snd.fst)
    lifts_letterFreq := freq
    lifts_letterVoice := voice
    lifts_letterNote := (lifts_lab (s:=s) freq).fst.pair voice

    valid_letterVoice a := (single a).1
    tuned_letterNote a := (single a).2.1
    pitch_letter a := (single a).2.2.1
    axial_letter a := (single a).2.2.2
    tuned_shift a _ pd := ⟨tuned_shift hs (single a).1 (single a).2.1 pd,
      shift_voice (single a).1 _⟩
  }

/-! ## Regions -/

variable {m n : Ink b.Wave}

theorem qlow {q} (hq : qBand s q) : Low 0 q :=
  hq.elim (fun h => h.low.mono (by eprice [s.weight_pos])) ExactPrice.low

theorem hub_flip : b.hub s m.flip = b.hub s m := by
  rw [hub,Ink.word_flip,charge_neg,Frame.lab_neg,pitch_neg]; rfl

variable (hb : b.Valid s) (hs : s.Valid) (ha : b.Atlas s)
include hb hs ha

theorem split_off (cm : m.card ≤ s.storeCap) (hm : b.Sector s m) (hq : (b.charge m.word).2 ≠ 0) :
    qBand s (s.frame.lab (b.charge m.word)).q ∧
    (∃ i, b.Origin s m i) ∧
    ∃ n r, m = n+r ∧ b.Local s n ∧ b.Clear r ∧
      ∀ i ∈ n, Price 0 (b.hub s m - b.pitch s i.2) := by
  obtain ⟨n,r,e,ln,hr⟩ := hm
  have cn : n.card ≤ s.storeCap := by rw [e,Multiset.card_add] at cm; omega
  have ch : b.charge m.word = b.charge n.word + (s.sound (b.cue r),0) := by
    rw [e,Ink.word_add,charge_add,hb.charge_of_clear hr]
  rw [ch,Prod.snd_add,add_zero] at hq
  have q := hb.q_band cn ln hq
  have near (i) (hi : i ∈ n) : Price 0 (b.hub s m - b.pitch s i.2) := by
    rw [hub,ch]

    have ps := hs.price_sound (hb.allows_cue r).2
    exact ((pitch_shift hs (qlow q.1) (ps.mono (by eprice [s.weight_pos]))).mono
      (by eprice [s.weight_pos])).sub_trans (hb.near cn ln hq i hi)
  rw [ch,shift_q]
  refine ⟨q.1,?_,n,r,e,ln,hr,near⟩
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero
    (show n ≠ 0 from fun h => hq (by rw [h,Ink.word_zero,charge_zero]; rfl))
  refine ⟨i,⟨by rw [e]; exact Multiset.mem_add.mpr (.inl hi),near i hi,?_⟩⟩
  rw [ch,shift_q]
  intro tan
  exact q.2 fun j hj =>
    (ha.team_eq ((ln j hj i hi).high (by eprice [s.weight_pos]))).trans tan

theorem combine (cm : m.card ≤ s.storeCap) (cn : n.card ≤ s.storeCap)
    (hm : b.Sector s m) (hn : b.Sector s n)
    (h : (b.charge m.word).2 ≠ 0 → (b.charge n.word).2 ≠ 0 →
      Price 0 (b.hub s m - b.hub s n)) : b.Sector s (m+n) := by
  by_cases qm : (b.charge m.word).2 = 0
  · rw [add_comm]
    exact hn.add_clear (hb.clear_of_sector hm cm qm)
  by_cases qn : (b.charge n.word).2 = 0
  · exact hm.add_clear (hb.clear_of_sector hn cn qn)

  obtain ⟨a,r,e,la,cr,near⟩ := (split_off hb hs ha cm hm qm).2.2
  obtain ⟨c,r',e',lc,cr',near'⟩ := (split_off hb hs ha cn hn qn).2.2
  exact ⟨a+c,r+r',by rw [e,e',add_add_add_comm], la.add lc fun i hi j hj =>
    (near i hi).sub_symm.sub_trans ((h qm qn).sub_trans (near' j hj)), cr.add cr'⟩

theorem exact_hub (cm : m.card ≤ s.storeCap) (hm : b.Sector s m)
    (hq : (b.charge m.word).2 ≠ 0) : ExactPrice (-s.belt) (b.hub s m) := by
  obtain ⟨i,hi⟩ := (split_off hb hs ha cm hm hq).2.1
  dprice s.weight_pos [ha.exact_pitch i.2, hi.near]

theorem audible (cm : m.card ≤ s.storeCap) (hm : b.Sector s m)
    (hq : (b.charge m.word).2 ≠ 0) : s.Audible (s.frame.lab (b.charge m.word)) :=
  ⟨ha.price_charge_q _, qlow (split_off hb hs ha cm hm hq).1,
   (exact_hub hb hs ha cm hm hq).price.mono (by eprice [s.weight_pos])⟩

theorem pitch_near_shift (cm : m.card ≤ s.storeCap) (hm : b.Sector s m)
    (hq : (b.charge m.word).2 ≠ 0) {f : Freq}
    (he : f.2 = (b.charge m.word).2) (hn : Price (s.fy (-0.1)) (f.1 - (b.charge m.word).1)) :
    Price 0 ((s.frame.lab f).pitch - b.hub s m) := by

  rw [show f = b.charge m.word + (f.1 - (b.charge m.word).1,0) by ext <;> simp [he]]
  exact (pitch_shift hs (audible hb hs ha cm hm hq).low hn).mono (by eprice [s.weight_pos])

theorem regions : b.Regions s where
  band c h q := (split_off hb hs ha c h q).1
  origin c h q := (split_off hb hs ha c h q).2.1
  exact_hub := exact_hub hb hs ha
  audible := audible hb hs ha
  shift c h q pd :=
    let a := audible hb hs ha c h q
    ⟨audible_shift hs a pd, pitch_shift hs a.low pd⟩
  combine := combine hb hs ha
  clash {m n} c hm hn e p := by
    refine hb.clear_of_sector ?_ (by simpa) ?_
    · have cn : n.card ≤ s.storeCap := by omega
      refine combine hb hs ha (by omega) (by simpa) hm hn.flip ?_
      intro q _
      rw [hub_flip]
      exact pitch_near_shift hb hs ha cn hn (e ▸ q) e p
    · rw [Ink.word_add,Ink.word_flip,charge_add,charge_neg,Prod.snd_add,Prod.snd_neg,e,add_neg_cancel]

end Formatting
end

/-!
# Slots in a junction catalog

If a sector shifted by a beat meets a slot, the beat index there is
the incoming one plus the cue of the clash return. This formula
is also needed on the fringes of the search range; it keeps slots
consistent on slightly tighter ranges. Handling the slot-free gaps
also uses this argument, since the exception in the gap rule can
initially give a slot candidate outside the slot search itself!
-/

section
namespace Formatting
open ZoomCalc
open scoped ZoomCalc.Tablet

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}
variable {m : Ink b.Wave} {a a' : b.Letter} {i j : Beat} {f : Freq}

omit [Request] [Design] [Forecast] in
theorem flip_single : Ink.flip ({a} : Ink b.Wave) = {b.twin a} := by
  simp [Ink.flip,twin]

theorem widen (hi : s.Allows s.fullWidth i) : s.Allows s.gapWidth i :=
  hi.mono (by eprice [s.weight_pos])

theorem roomy (h : b.Hits s f a i) : s.Allows s.gapWidth i :=
  ⟨h.2.1,(Stage.price_mem_beats h.2.2.1).mono (by eprice [s.weight_pos])⟩

theorem sound_price (hs : s.Valid) (hi : s.Allows s.gapWidth i) :
    Price (s.fy (-0.1)) (s.sound i) :=
  (hs.price_sound hi.2).mono (by eprice [s.weight_pos])

structure Ready (b : Book) (s : Stage) : Prop
    extends b.Valid s, b.Decoding s, b.Atlas s, b.Regions s where
  stage : s.Valid

variable (r : Ready b s)
include r

theorem cue_narrow (m) : s.Allows s.fullWidth (b.cue m) :=
  (r.allows_cue m).mono (by eprice [s.weight_pos])

theorem resonant (cm : m.card < s.storeCap) (hm : b.Sector s m)
    (hi : s.Allows s.gapWidth i) (hj : s.Allows s.gapWidth j)
    (e : b.charge m.word + (s.sound i,0) = b.letterFreq a + (s.sound j,0)) :
    b.Clear (m + {b.twin a}) ∧ j = i + b.cue (m + {b.twin a}) ∧
      Price 0 (b.hub s m - b.pitch s a.2) := by
  have eq : (b.charge m.word).2 = (b.letterFreq a).2 := by simpa using congrArg Prod.snd e
  have nz : (b.charge m.word).2 ≠ 0 := eq ▸ r.axial_letter a
  have fst : (b.charge m.word).1 + s.sound i = (b.letterFreq a).1 + s.sound j :=
    congrArg Prod.fst e

  have p : Price (s.fy (-0.1)) ((b.charge m.word).1 - (b.letterFreq a).1) := by
    rw [show (b.charge m.word).1 - (b.letterFreq a).1 = s.sound j - s.sound i by
      linear_combination fst]
    exact (sound_price r.stage hj).sub (sound_price r.stage hi)
  rw [← flip_single,← r.pitch_letter]
  have cl := r.clash (by simpa using cm) hm (.singleton a)
    (by rw [charge_singleton]; exact eq) (by rw [charge_singleton]; exact p)
  refine ⟨cl,?_,(pitch_near_shift r.toValid r.stage r.toAtlas cm.le hm nz
    eq.symm p.sub_symm).sub_symm⟩
  have ret := congrArg Prod.fst (r.charge_of_clear cl)
  rw [Ink.word_add,charge_add,Ink.word_flip,charge_neg,charge_singleton,
    Prod.fst_add,Prod.fst_neg] at ret
  dsimp only at ret
  have width : s.gapWidth ≤ s.fy (100*s.b') := by eprice [s.weight_pos]
  apply r.stage.eq_of_sound (hj.mono width)
    ((hi.add (widen (cue_narrow r _))).mono width)
  rw [Stage.sound_add]
  linear_combination ret - fst

theorem hits_unique (h : b.Hits s f a i) (h' : b.Hits s f a' j) :
    a = a' ∧ i = j := by
  have cm : ({a} : Ink b.Wave).card < s.storeCap := by
    rw [Multiset.card_singleton]
    eprice []
  obtain ⟨cl,eq,-⟩ := resonant r cm (.singleton a) (roomy h) (a:=a') (roomy h')
    (by rw [charge_singleton,← h.2.2.2,← h'.2.2.2])

  have zz := r.no_clear (by rw [Multiset.card_add,Multiset.card_singleton (b.twin a')]; exact cm)
    cl ((Multiset.countP_le_card ..).trans (by simp))
  rw [r.cue_of_word_zero r.stage zz,add_zero] at eq
  refine ⟨?_,eq.symm⟩
  rw [Ink.word_add,← flip_single,Ink.word_flip,← sub_eq_add_neg,sub_eq_zero,
    Ink.word_singleton,Ink.word_singleton] at zz
  have ee := DFunLike.congr_fun zz a.2
  rw [Finsupp.single_eq_same] at ee
  by_cases e : a'.2 = a.2
  · rw [e, Finsupp.single_eq_same] at ee
    exact Prod.ext (Units.ext ee) e.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)] at ee
    exact (a.1.ne_zero ee).elim

theorem slot_eq : b.slot s f = some (a,i) ↔ b.Hits s f a i := by
  unfold slot
  split
  next h =>
    rw [Option.some.injEq]
    have hv := h.choose_spec
    constructor
    · intro eq
      rw [eq] at hv
      exact hv
    · intro g
      exact (hits_unique r hv g).elim Prod.ext
  next h =>
    exact iff_of_false (by simp) (fun g => h ⟨(a,i),g⟩)

omit [Zoom] [Request] [Design] [Forecast] r in
theorem map_hit {T : Type} {u v : Option T} {g : T → T}
    (forward : ∀ a, u = some a → v = some (g a))
    (back : ∀ b, v = some b → ∃ a, u = some a) : v = u.map g := by
  cases u
  · cases v
    · rfl
    · obtain ⟨_,h⟩ := back _ rfl; contradiction
  · exact forward _ rfl

theorem hit_neg (h : b.slot s f = some (a,i)) :
    b.slot s (-f) = some (b.twin a, -i) := by
  rw [slot_eq r] at h ⊢
  obtain ⟨hi,hz,hm,rfl⟩ := h
  refine ⟨neg_eq_zero.mpr hi, fun e => neg_eq_zero.mpr (hz e), by simpa, ?_⟩
  simp [twin,letterFreq,Stage.sound_neg]
  exact add_comm ..

theorem slot_cue (cm : m.card < s.storeCap) (hm : b.Sector s m)
    (hi : s.Allows s.fullWidth i)
    (h : b.slot s (b.charge m.word + (s.sound i,0)) = some (a,j)) :
    b.Clear (m + {b.twin a}) ∧ j = i + b.cue (m + {b.twin a}) ∧
      Price 0 (b.hub s m - b.pitch s a.2) := by
  rw [slot_eq r] at h
  exact resonant r cm hm (widen hi) (roomy h) h.2.2.2

theorem hit_slow (cm : m.card < s.storeCap) (hm : b.Sector s m)
    (hi : s.Allows s.fullWidth i) (hj : s.Allows s.fullWidth j) (e : i.1 = j.1) {k}
    (h : b.slot s (b.charge m.word + (s.sound i,0)) = some (a,k)) :
    b.slot s (b.charge m.word + (s.sound j,0)) = some (a,k+(j-i)) := by
  have allow : s.Allows s.fullWidth (k+(j-i)) := by
    rw [(slot_cue r cm hm hi h).2.1]
    exact (hi.add (cue_narrow r _)).add (hj.sub hi)
  rw [slot_eq r] at h ⊢
  refine ⟨by simp [h.1,e],allow.1,allow.mem_beats le_rfl,?_⟩
  rw [Stage.sound_add,Stage.sound_sub]
  exact (show _ = (b.charge m.word + (s.sound i,0)) + (s.sound j-s.sound i,0) by
    ext <;> simp).trans (by rw [h.2.2.2,add_assoc]; simp)

theorem vacant_gap (cm : m.card < s.storeCap) (hm : b.Sector s m)
    (hi : s.Allows s.fullWidth i) (q : (b.charge m.word).2 ≠ 0)
    (h : b.slot s (b.charge m.word + (s.sound i,0)) = none) :
    s.Gap (s.frame.lab (b.charge m.word + (s.sound i,0))) s.rawGap := by
  obtain ⟨n,w,e,ln,cw⟩ := hm
  have cn : n.card ≤ s.storeCap := by rw [e,Multiset.card_add] at cm; omega

  have eq : b.charge m.word = b.charge n.word + (s.sound (b.cue w),0) := by
    rw [e,Ink.word_add,charge_add,r.charge_of_clear cw]
  rw [eq,Prod.snd_add,add_zero] at q
  have g := r.gap n _ cn ln q (widen ((cue_narrow r w).add hi))
  rw [show b.charge n.word + (s.sound (b.cue w + i),0) =
        b.charge m.word + (s.sound i,0) by rw [eq, Stage.sound_add,add_assoc]; simp] at g
  rcases g with g|⟨a,j,z,hj,f⟩
  · exact g
  have allow : s.Allows s.fullWidth j := by
    rw [(resonant r cm ⟨n,w,e,ln,cw⟩ (widen hi) hj f).2.1]
    exact hi.add (cue_narrow r _)
  have hit : b.Hits s (b.charge m.word + (s.sound i,0)) a j :=
    ⟨z,allow.1,allow.mem_beats le_rfl,f⟩
  rw [(slot_eq r).mpr hit] at h
  contradiction

/-! ## Liftability on the mesh -/

variable {A R : Type} [Reps A R] {U : Set A}

omit [Request] [Design] [Forecast] r in
theorem eq_grid {x y : A → K} (hx : LiftsOn x U) (hy : LiftsOn y U) {d : K}
    (hd : d ≠ 0) (ix : ∀ t ∈ U, IntK (x t / d)) (iy : ∀ t ∈ U, IntK (y t / d)) :
    LiftsOn (fun t => x t = y t) U := by
  classical
  let z (u : K) : Zed := if h : IntK (u/d) then ⟨u/d,h⟩ else 0
  have ez {u} (h : IntK (u/d)) : (z u).val = u/d := by dsimp [z]; rw [dite_eq_left h]
  have L {w : A → K} (hw : LiftsOn w U) (iw : ∀ t ∈ U, IntK (w t / d)) :
      LiftsOn (fun t => z (w t)) U :=
    Zed.lifts_val_iff.mp ((hw.div (.const d) (fun _ _ => hd)).congr fun t ht => (ez (iw t ht)).symm)
  refine ((L hx ix).eq (L hy iy)).congr fun t ht => propext ⟨fun e => ?_, congrArg z⟩
  apply div_left_inj' hd |>.mp
  rw [← ez (ix t ht),← ez (iy t ht),e]

theorem lifts_hits {x : A → Freq} {a : A → b.Letter} {i : A → Beat}
    (hx : LiftsOn x U) (ha : LiftsOn a U) (hi : LiftsOn i U)
    (hm : ∀ t ∈ U, s.OnMesh (x t)) :
    LiftsOn (fun t => b.Hits s (x t) (a t) (i t)) U := by
  have hf (t) : s.OnMesh (b.letterFreq (a t) + (s.sound (i t),0)) := by
    rw [← charge_singleton]; exact r.charge_sound_mesh ..
  have g := (ha.post r.lifts_letterFreq).add ((s.lifts_sound hi).pair (.const 0))
  refine .and (hi.fst.eq (.const _)) (.and ?_ (.and (Beat.lifts_box hi (.const _)) ?_))
  · exact .imp (.const _) (hi.snd.eq (.const _))
  · exact ((eq_grid hx.fst g.fst r.stage.clk.mesh_pos.ne' (fun t ht => (hm t ht).1)
        (fun t _ => (hf t).1)).and
      (eq_grid hx.snd g.snd r.stage.clk.axial_pos.ne' (fun t ht => (hm t ht).2)
        (fun t _ => (hf t).2))).congr fun _ _ => propext Prod.ext_iff.symm

theorem lifts_slot : LiftsOn (b.slot s) {f | s.OnMesh f} := by
  classical
  let X := b.Letter × s.topBeat.set × s.topBeat.set
  let val (x : X) : Beat := (x.2.1,x.2.2)
  have lift : Lifts val := .pair (.val (.fst (.snd .id))) (.val (.snd (.snd .id)))

  have witness {f} (h : b.slot s f ≠ none) : ∃ x : X, b.Hits s f x.1 (val x) := by
    cases e : b.slot s f with
    | none => contradiction
    | some p =>
      obtain ⟨a,i⟩ := p
      rw [slot_eq r] at e
      exact ⟨(a,⟨_,e.2.2.1.1⟩,⟨_,e.2.2.1.2⟩),e⟩
  rcases isEmpty_or_nonempty X with he | h
  · exact (LiftsOn.const none).congr fun f _ => (not_ne_iff.mp (fun hn =>
      (witness hn).elim (fun x _ => isEmptyElim x))).symm
  have ll : LiftsOn (fun p : Freq × X => b.Hits s p.1 p.2.1 (val p.2))
      ({f | s.OnMesh f} ×ˢ Set.univ) :=
    lifts_hits r (.fst .id) (.fst (.snd .id)) (.post (.snd .id) lift) (fun _ h => h.1)
  obtain ⟨g,hg,ok⟩ := ll.skolem_tab
  refine ((lifts_hits r .id hg.fst (hg.post lift) (fun _ h => h)).if_then_else
    (hg.fst.pair (hg.post lift)).opt_some (.const none)).congr fun f hf => ?_
  dsimp only
  split
  · exact ((slot_eq r).mpr ‹_›).symm
  · rename_i nh
    symm
    by_contra hn
    exact nh (ok f hf (witness hn))

/-! ## Assembly -/

theorem indented [PlaneTheory] : b.Slots s where
  slot_eq_some := slot_eq r
  slot_neg f := by
    apply map_hit
    · rintro ⟨a,i⟩ h; exact hit_neg r h
    · rintro ⟨a,i⟩ h
      have v := hit_neg r h
      rw [neg_neg] at v
      exact ⟨_,v⟩
  lifts_slot := lifts_slot r
  slot_letter a :=
    (slot_eq r).mpr ⟨rfl,fun _ => rfl,Stage.Allows.zero.mem_beats le_rfl,
      by rw [Stage.sound_zero]; exact (add_zero _).symm⟩
  slot_axial {f} h := by
    cases e : b.slot s f with
    | none => rfl
    | some p =>
      obtain ⟨a,i⟩ := p
      rw [slot_eq r] at e
      rw [e.2.2.2,Prod.snd_add,add_zero] at h
      exact (r.axial_letter _ h).elim

  slot_tuned {f a j} h δ pd := by
    rw [slot_eq r] at h
    rw [h.2.2.2,add_assoc,show (s.sound j,(0:K)) + (δ,0) = (δ+s.sound j,0) by
      simp [add_comm]]
    exact r.tuned_shift a (pd.add ((r.stage.price_sound_slow h.1 (roomy h).2).mono
      (by eprice [s.weight_pos])))


  slot_cue := slot_cue r
  slot_slow cm hm hi hj e := by
    apply map_hit
    · rintro ⟨a,k⟩; exact hit_slow r cm hm hi hj e
    · rintro ⟨a,k⟩ h; exact ⟨_,hit_slow r cm hm hj hi e.symm h⟩

  gap {m i} cm hm hi q h δ pd := by
    rw [show (δ+s.sound i,(0:K)) = (s.sound i,(0:K)) + (δ,0) by simp [add_comm],
      ← add_assoc]
    exact gap_shift r.stage (r.shift cm.le hm q (sound_price r.stage (widen hi))).1
      pd (by eprice [s.weight_pos]) (vacant_gap r cm hm hi q h)

  gap_slide cm hm q gg hg _ pd :=
    gap_shift r.stage (r.audible cm.le hm q) pd gg hg

  pair_gap {a a'} h p := by
    intro f q δ pd
    let m : Ink b.Wave := {a} + {a'}
    have cm : m.card ≤ s.storeCap := by
      simp only [m,Multiset.card_add,Multiset.card_singleton]
      eprice []
    have hm : b.Local s m :=
      (Local.singleton _).add (Local.singleton _) (by simpa)
    have aud := r.audible cm hm.sector
    rw [show b.charge m.word = f by
      unfold m f; rw [Ink.word_add,charge_add,charge_singleton,charge_singleton]] at aud
    exact gap_shift r.stage (aud q) pd (by eprice [s.weight_pos]) (r.gap_pair _ _ h p q)

omit r in
theorem slots [PlaneTheory] (hb : b.Valid s) (hs : s.Valid) (hd : b.Decoding s)
    (ha : b.Atlas s) (hr : b.Regions s) : b.Slots s :=
  indented {hb,hd,ha,hr with stage := hs}

end Formatting
end

/-!
# Combining catalogs

We prove the rule for appending disjoint teams. The principle is
to prove local properties by presenting the data in a smaller
catalog covering the relevant team. In the other direction we
show restriction works even for non-local clear words.
-/

section
namespace Seams
open ZoomCalc Function
open scoped ZoomCalc.Tablet

variable {A B : Type} {f : A ↪ B}

variable [Zoom] {a b : Book} {e : InBook a b} (he : e.Respects)
variable [Request] [Design] [Forecast] {s : Stage}

/-! ## Cover principle -/

def Covered (b : Book) (s : Stage) :=
  ∀ t, ∃ (a : Book) (e : InBook a b), e.Respects ∧ a.Valid s ∧ e.Full t

variable (h : Covered b s)
include h

theorem through_wave (i : b.Wave) :
    ∃ (a : Book) (e : InBook a b), e.Respects ∧ a.Valid s ∧ e.Full (b.team i) ∧
      i ∈ Set.range e.wave := by
  obtain ⟨a,e,r,v,f⟩ := h (b.team i)
  exact ⟨a,e,r,v,f,f.wave _ rfl⟩

theorem through_lock (k : b.Lock) :
    ∃ (a : Book) (e : InBook a b), e.Respects ∧ a.Valid s ∧ e.Full (b.lockTeam k) ∧
      k ∈ Set.range e.lock := by
  obtain ⟨a,e,r,v,f⟩ := h (b.lockTeam k)
  exact ⟨a,e,r,v,f,f.lock _ rfl⟩

theorem through_probe (p : b.Probe) :
    ∃ (a : Book) (e : InBook a b), e.Respects ∧ a.Valid s ∧ p ∈ Set.range e.probe := by
  obtain ⟨a,e,r,v,f⟩ := h .tanner
  exact ⟨a,e,r,v,f.probe rfl p⟩

theorem placed (i) : |b.pitch s i / mon (-s.belt) - (b.team i).middle| ≤ 0.05 := by
  obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
  rw [r.pitch,r.team]
  exact v.location i

theorem same {i j} (p : Price 0 (b.pitch s i - b.pitch s j)) : b.team i = b.team j :=
  Formatting.same_location (placed h i) (placed h j) (p.high (by eprice [s.weight_pos]))

theorem through_ink {m} (l : b.Local s m) :
    ∃ (a : Book) (e : InBook a b), e.Respects ∧ a.Valid s ∧
      ∃ n : Ink a.Wave, n.push e.wave = m := by
  by_cases hh : m = 0
  · obtain ⟨a,e,r,v,-⟩ := h .reserve
    exact ⟨a,e,r,v,0,hh.symm⟩
  obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hh
  obtain ⟨a,e,r,v,f⟩ := h (b.team i.2)
  exact ⟨a,e,r,v,unpush m (fun j hj => f.wave _ (same h (l _ hj _ hi)))⟩

theorem geography (lf : Lifts b.freq) (lv : Lifts b.voice) : b.Geography s where
  lifts_freq := lf
  lifts_voice := lv
  location := placed h
  voice_valid i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.lab,r.voice]
    exact v.voice_valid i
  onMesh i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.freq]
    exact v.onMesh i
  tuned i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.note]
    exact v.tuned i
  q_pos i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.lab]
    exact v.q_pos i
  q_price i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.weight,r.lab]
    exact v.q_price i
  bond_pitch i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.bond,r.pitch,r.pitch]
    exact v.bond_pitch i
  lock_local k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lock,Word.ink_push e.wave.injective,loc r]
    exact v.lock_local k
  probe_local k := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.probe,Word.ink_push e.wave.injective,loc r]
    exact v.probe_local k
  spacing i j hi hp := by
    have eq := Formatting.same_location (placed h i) (placed h j)
      (hp.high (by eprice [s.weight_pos]))
    obtain ⟨a,e,r,v,f,i,rfl⟩ := through_wave h i
    obtain ⟨j,rfl⟩ := f.wave _ eq.symm
    rw [r.team] at hi
    rw [r.pitch,r.pitch] at hp ⊢
    exact v.spacing i j hi hp

theorem balance : b.Balance s where
  charge_lock k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lock,r.charge,v.charge_lock]
  charge_probe k := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.probe,r.charge,v.charge_probe,r.tone]
  clear c l q := by
    obtain ⟨a,e,r,v,m,rfl⟩ := through_ink h l
    rw [Ink.card_push] at c
    rw [loc r] at l
    rw [Word.word_push,r.charge] at q
    exact r.clear (v.clear c l q)
  near c l q := by
    obtain ⟨a,e,r,v,m,rfl⟩ := through_ink h l
    rw [Ink.card_push] at c
    rw [loc r] at l
    rw [Word.word_push,r.charge] at q
    rw [Word.word_push,r.charge]
    rintro ⟨u,i⟩ hi
    obtain ⟨j,hj,rfl⟩ := (Ink.mem_push _).mp hi
    dsimp only
    rw [r.pitch]
    exact v.near c l q (u,j) hj
  q_band c l q := by
    obtain ⟨a,e,r,v,m,rfl⟩ := through_ink h l
    rw [Ink.card_push] at c
    rw [loc r] at l
    rw [Word.word_push,r.charge] at q
    rw [Word.word_push,r.charge]
    obtain ⟨p,t⟩ := v.q_band c l q
    refine ⟨p,fun ht => t ?_⟩
    rintro ⟨u,i⟩ hi
    exact (r.team i).symm.trans (ht (u,e.wave i) ((Ink.mem_push _).mpr ⟨i,hi,rfl⟩))

theorem nonres : b.Nonres s where
  gap _ i c l q hi := by
    obtain ⟨a,e,r,v,m,rfl⟩ := through_ink h l
    rw [Ink.card_push] at c
    rw [loc r] at l
    rw [Word.word_push,r.charge] at q
    rw [Word.word_push,r.charge]
    exact (v.gap _ i c l q hi).imp_right (by
      rintro ⟨j,t,tz,p,eq⟩
      exact ⟨e.letter j,t,tz,p,by rw [eq,r.letterFreq]⟩)

  gap_pair x y hn hp := by
    have eq := same h hp
    obtain ⟨u,i⟩ := x
    obtain ⟨z,j⟩ := y
    dsimp only at hn hp eq
    obtain ⟨a,e,r,v,f,i,rfl⟩ := through_wave h i
    obtain ⟨j,rfl⟩ := f.wave _ eq.symm
    rw [r.pitch,r.pitch] at hp
    rw [r.bond,ne_eq,e.wave.injective.eq_iff] at hn
    rw [show (u,e.wave i) = e.letter (u,i) from rfl,
        show (z,e.wave j) = e.letter (z,j) from rfl,r.letterFreq,r.letterFreq]
    exact v.gap_pair _ _ hn hp

theorem support (k i) (hi : i ∈ (b.lock k).support) : b.team i = b.lockTeam k := by
  obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
  rw [r.lock] at hi
  obtain ⟨i,rfl⟩ := support_back hi
  rw [r.team,r.lockTeam]
  exact v.lock_support k i ((support_iff _ _).mp hi)

theorem bw (i) : b.weight (b.bond i) = b.weight i := by
  obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
  rw [r.bond,r.weight,r.weight,v.weight_bond]

theorem structural
    (lifts_weight : Lifts b.weight)
    (lifts_bond : Lifts b.bond)
    (lifts_lock : Lifts b.lock)
    (lifts_lockTeam : Lifts b.lockTeam)
    (lifts_probe : Lifts b.probe)
    (lifts_layer : Lifts b.layer)
    (lifts_tone : Lifts b.tone)
    (wave_card : Price (-s.volume) (tabCard b.Wave))
    (lock_card : Price (-s.volume) (tabCard b.Lock))
    (probe_card : Price (-s.volume) (tabCard b.Probe)) :
    b.Structural s where
  lifts_weight := lifts_weight
  lifts_bond := lifts_bond
  lifts_lock := lifts_lock
  lifts_lockTeam := lifts_lockTeam
  lifts_probe := lifts_probe
  lifts_layer := lifts_layer
  lifts_tone := lifts_tone
  wave_card := wave_card
  lock_card := lock_card
  probe_card := probe_card

  weight_bond := bw h
  bond_bond i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.bond,r.bond,v.bond_bond]
  bond_ne i := by
    obtain ⟨a,e,r,v,-,i,rfl⟩ := through_wave h i
    rw [r.bond]
    exact e.wave.injective.ne (v.bond_ne i)
  need k := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.layer,r.tone]
    exact v.need k

  lock_team k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lockTeam]; exact v.lock_team k
  lock_support := support h
  lock_simple k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lock]
    exact simple (v.lock_simple k)

  probe_support k i hi := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.probe] at hi
    obtain ⟨i,rfl⟩ := support_back hi
    rw [r.weight]
    exact v.probe_support k i ((support_iff _ _).mp hi)
  probe_simple k := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.probe]
    exact simple (v.probe_simple k)
  probe_len k := by
    obtain ⟨a,e,r,v,k,rfl⟩ := through_probe h k
    rw [r.probe,r.layer,Word.len_push e.wave.injective,v.probe_len]
  probe_uniq p q i x y := by
    obtain ⟨a,e,r,v,f⟩ := h .tanner
    obtain ⟨p,rfl⟩ := f.probe rfl p
    obtain ⟨q,rfl⟩ := f.probe rfl q
    rw [r.probe] at x
    obtain ⟨i,rfl⟩ := support_back x
    rw [support_iff] at x
    rw [r.probe,support_iff] at y
    exact congrArg _ (v.probe_uniq p q i x y)
  tan_count k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lockTeam,r.lock,counts r,counts r]
    exact v.tan_count k
  res_count k := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lockTeam,r.lock,counts r,counts r]
    exact v.res_count k
  res_pair k hk := by
    obtain ⟨a,e,r,v,-,k,rfl⟩ := through_lock h k
    rw [r.lockTeam] at hk
    rw [r.lock]
    obtain ⟨i,x,w,id⟩ := v.res_pair k hk
    refine ⟨e.wave i,(support_iff ..).mpr x,(r.weight i).trans w,?_⟩
    intro j hj
    obtain ⟨j,rfl⟩ := support_back hj
    rw [r.bond,r.bond,support_iff,e.wave.injective.eq_iff,e.wave.injective.eq_iff]
    exact id j ((support_iff _ _).mp hj)
  res_uniq k l i hk x y := by
    obtain ⟨a,e,r,v,f,i,rfl⟩ := through_wave h i
    obtain ⟨k,rfl⟩ := f.lock _ (support h _ _ x).symm
    obtain ⟨l,rfl⟩ := f.lock _ (support h _ _ y).symm
    rw [r.lockTeam] at hk
    rw [r.lock,support_iff] at x
    rw [r.lock,support_iff] at y
    exact congrArg _ (v.res_uniq k l i hk x y)
  res_bond k l i hk x y := by
    obtain ⟨a,e,r,v,f,i,rfl⟩ := through_wave h i
    obtain ⟨k,rfl⟩ := f.lock _ (support h _ _ x).symm
    obtain ⟨l,rfl⟩ := f.lock _ ((support h _ _ y).symm.trans (congrArg Weight.team (bw h _)))
    rw [r.lockTeam] at hk
    rw [r.lock,support_iff] at x
    rw [r.bond,r.lock,support_iff] at y
    exact congrArg _ (v.res_bond k l i hk x y)
  expansion z sm tn := by
    obtain ⟨a,e,r,v,f⟩ := h .tanner
    obtain ⟨z,rfl⟩ := unpush_word (f:=e.lock) z (fun i hi => f.lock _ (tn i hi))

    rw [Word.len_push e.lock.injective] at sm ⊢
    rw [locked r,counts r,counts r]
    exact v.expansion z sm (fun i hi => (r.lockTeam i).symm.trans
      (tn _ ((support_iff ..).mpr hi)))

omit h

/-! ## Appending disjoint teams -/

theorem absent_lock {t} (v : a.Structural s) (h : ∀ i, a.team i ≠ t) (k) :
    a.lockTeam k ≠ t := by
  obtain ⟨i,e⟩ := (decoderProof v).team_witness k
  exact e ▸ h i

theorem absent_probe {t} (v : a.Structural s) (h : ∀ i, a.team i ≠ t) (k : a.Probe) :
    t ≠ .tanner := by
  obtain ⟨i,e⟩ := (decoderProof v).tanner_witness k
  exact fun eq => h i (e.trans eq.symm)

theorem left {t} (v : b.Structural s) (h : ∀ i, b.team i ≠ t) :
    (InBook.inl a b).Full t where
  wave := by
    rintro (i|i) e
    · exact ⟨i,rfl⟩
    · exact (h i e).elim
  lock := by
    rintro (i|i) e
    · exact ⟨i,rfl⟩
    · exact (absent_lock v h i e).elim
  probe := by
    rintro e (i|i)
    · exact ⟨i,rfl⟩
    · exact (absent_probe v h i e).elim

theorem right {t} (v : a.Structural s) (h : ∀ i, a.team i ≠ t) :
    (InBook.inr a b).Full t where
  wave := by
    rintro (i|i) e
    · exact (h i e).elim
    · exact ⟨i,rfl⟩
  lock := by
    rintro (i|i) e
    · exact (absent_lock v h i e).elim
    · exact ⟨i,rfl⟩
  probe := by
    rintro e (i|i)
    · exact (absent_probe v h i e).elim
    · exact ⟨i,rfl⟩

theorem appended (ha : a.Valid s) (hb : b.Valid s) (h : a.Apart b) :
    (a.append b).Valid s := by
  have c : Covered (a.append b) s := by
    intro t
    by_cases g : ∃ i, a.team i = t
    · obtain ⟨i,rfl⟩ := g
      exact ⟨a,_,.inl ..,ha,left hb.toStructural (fun j => (h i j).symm)⟩
    · exact ⟨b,_,.inr ..,hb,right ha.toStructural (fun i e => g ⟨i,e⟩)⟩
  refine {
    toBalance := balance c
    toNonres := nonres c
    toGeography := geography c (lifts_sum_elim ha.lifts_freq hb.lifts_freq)
      (lifts_sum_elim ha.lifts_voice hb.lifts_voice)
    toStructural := ?_
  }
  have lb : Lifts (a.append b).bond :=
    (lifts_sum_elim (.inl ha.lifts_bond) (.inr hb.lifts_bond)).congr (by rintro (_|_) _ <;> rfl)

  refine structural c (lifts_sum_elim ha.lifts_weight hb.lifts_weight) lb
    (lifts_sum_elim (ha.lifts_lock.word_push (B:=a.Wave ⊕ b.Wave) (.inl (.snd .id)))
      (hb.lifts_lock.word_push (B:=a.Wave ⊕ b.Wave) (.inr (.snd .id))))
    (lifts_sum_elim ha.lifts_lockTeam hb.lifts_lockTeam)
    (lifts_sum_elim (ha.lifts_probe.word_push (B:=a.Wave ⊕ b.Wave) (.inl (.snd .id)))
      (hb.lifts_probe.word_push (B:=a.Wave ⊕ b.Wave) (.inr (.snd .id))))
    (lifts_sum_elim ha.lifts_layer hb.lifts_layer)
    (lifts_sum_elim ha.lifts_tone hb.lifts_tone) ?_ ?_ ?_
  · change Price _ (tabCard (a.Wave ⊕ b.Wave))
    rw [tabCard_sum]
    exact ha.wave_card.add hb.wave_card
  · change Price _ (tabCard (a.Lock ⊕ b.Lock))
    rw [tabCard_sum]
    exact ha.lock_card.add hb.lock_card
  · change Price _ (tabCard (a.Probe ⊕ b.Probe))
    rw [tabCard_sum]
    exact ha.probe_card.add hb.probe_card

theorem album {a b : Album} (ha : a.Valid s) (hb : b.Valid s) (h : a.Apart b.toBook) :
    (a.append b).Valid s where
  toValid := appended ha.toValid hb.toValid h
  lifts_amp := lifts_sum_elim ha.lifts_amp hb.lifts_amp
  amp_pos := by
    rintro (i|i)
    · exact ha.amp_pos i
    · exact hb.amp_pos i
  amp_price := by
    rintro (i|i)
    · exact ha.amp_price i
    · exact hb.amp_price i
  port_price := by
    rintro (i|i)
    · exact ha.port_price i
    · exact hb.port_price i
  port_low := by
    rintro (i|i)
    · exact ha.port_low i
    · exact hb.port_low i
  probe_price := by
    rintro (p|p) i hi
    · let e := InAlbum.inl a b
      change i ∈ ((a.probe p).push e.wave).support at hi
      obtain ⟨i,rfl⟩ := support_back hi
      exact ha.probe_price p i ((support_iff ..).mp hi)
    · let e := InAlbum.inr a b
      change i ∈ ((b.probe p).push e.wave).support at hi
      obtain ⟨i,rfl⟩ := support_back hi
      exact hb.probe_price p i ((support_iff ..).mp hi)

/-! ## Restriction -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem split_word (f : A ↪ B) (z : Word B) :
    ∃ (x : Word A) (y : Word B), z = x.push f + y ∧ x.len ≤ z.len ∧
      ∀ j ∈ y.support, j ∉ Set.range f := by
  classical
  let p (i : ℤˣ × B) := i.2 ∈ Set.range f
  obtain ⟨m,e⟩ := unpush (f:=f) (z.ink.filter p) (fun _ h => (Multiset.mem_filter.mp h).2)
  let n : Ink B := z.ink.filter (fun i => ¬p i)
  have d : z.ink = m.push f + n := by
    rw [e]; exact (Multiset.filter_add_not ..).symm
  refine ⟨m.word,n.word,?_,?_,?_⟩
  · rw [← Word.word_push,← Ink.word_add,← d,Word.word_ink]
  · change _ ≤ z.ink.card
    rw [d,Multiset.card_add,Ink.card_push]
    exact (Multiset.card_le_card m.ink_word_le).trans (Nat.le_add_right ..)
  · intro j hj
    obtain ⟨u,h⟩ := Word.mem_support_iff.mp hj
    exact (Multiset.mem_filter.mp (Multiset.mem_of_le n.ink_word_le h)).2

variable (ew : e.Whole) (hb : b.Valid s)
include he ew hb

theorem vanishes (y : b.Code) (hy : ∀ j ∈ y.support, j ∉ Set.range e.key)
    (i : a.Wave) : b.read y (e.wave i) = 0 := by
  rw [read,Word.dot_apply]
  refine Eq.trans (y.dot_congr ?_) y.dot_zero

  rintro (k|p) h
  · by_contra nz
    have hk := hb.lock_support k (e.wave i) (Finsupp.mem_support_iff.mpr nz)
    obtain ⟨k,rfl⟩ := (ew i).lock _ (hk.symm.trans (he.team i))
    exact hy _ h ⟨.inl k,rfl⟩
  · by_contra nz
    have hp : b.team (e.wave i) = .tanner := by
      rw [team,hb.probe_support p _ (Finsupp.mem_support_iff.mpr nz)]; rfl
    obtain ⟨p,rfl⟩ := (ew i).probe ((he.team i).symm.trans hp) p
    exact hy _ h ⟨.inr p,rfl⟩

theorem clear {m} : b.Clear (m.push e.wave) ↔ a.Clear m := by
  refine ⟨?_,he.clear⟩
  rintro ⟨z,d,l⟩
  rw [Ink.card_push] at l
  obtain ⟨x,y,g,lx,vy⟩ := split_word e.key z
  rw [Word.word_push,g,read_add,he.read] at d
  refine ⟨x,?_,lx.trans l⟩
  ext i
  have eq := DFunLike.congr_fun d (e.wave i)
  rw [Finsupp.add_apply,vanishes he ew hb y vy,add_zero,
    Word.push_apply e.wave.injective,Word.push_apply e.wave.injective] at eq
  exact eq

theorem sector {m} : b.Sector s (m.push e.wave) ↔ a.Sector s m := by
  constructor
  · rintro ⟨n,r,d,l,c⟩
    have back : ∀ i ∈ n+r, i.2 ∈ Set.range e.wave := by
      rw [← d]
      rintro ⟨u,i⟩ hi
      obtain ⟨j,-,eq⟩ := (Ink.mem_push _).mp hi
      exact ⟨j,eq⟩
    obtain ⟨x,rfl⟩ := unpush n (fun i h => back i (Multiset.mem_add.mpr (.inl h)))
    obtain ⟨y,rfl⟩ := unpush r (fun i h => back i (Multiset.mem_add.mpr (.inr h)))
    rw [← Ink.push_add] at d
    exact ⟨x,y,Multiset.map_injective e.letter.injective d,(loc he).mp l,(clear he ew hb).mp c⟩
  · rintro ⟨n,r,rfl,l,c⟩
    exact ⟨_,_,Ink.push_add ..,(loc he).mpr l,he.clear c⟩

variable (B' : b.Laws s)
include B'

theorem narr {m} (cm : m.card ≤ s.storeCap) :
    b.narrator (m.push e.wave) = (a.narrator m).push e.key := by
  by_cases h : a.Clear m
  · exact B'.eq_narrator (by simpa) (he.clearVia (a.clearVia_narrator h))
  rw [narrator_of_not h,narrator_of_not ((clear he ew hb).not.mpr h),Word.push_zero]

theorem restrict (hs : s.Valid) (ha : a.Valid s) (A' : a.Laws s) : Restriction s e where
  clear := clear he ew hb
  narrator := narr he ew hb B'
  pure {m} cm := by
    rw [Pure,Pure,narr he ew hb B' cm,clear he ew hb]
    refine and_congr Iff.rfl ⟨fun h p => ?_, fun h p => ?_⟩
    · rw [← Word.push_apply e.key.injective]; exact h (e.probe p)
    · by_cases g : (.inr p) ∈ Set.range e.key
      · obtain ⟨k|k,eq⟩ := g
        · contradiction
        · rw [← eq,Word.push_apply e.key.injective]
          exact h k
      exact Word.push_out _ g
  cue m := by
    by_cases h : a.Clear m
    · have eq := hb.charge_of_clear (he.clear h)
      rw [Word.word_push,he.charge,ha.charge_of_clear h] at eq
      have wid : 1.6 * s.fy s.b' ≤ s.fy (100*s.b') := by eprice [s.weight_pos]
      exact hs.eq_of_sound ((hb.allows_cue _).mono wid) ((ha.allows_cue _).mono wid)
        (congrArg Prod.fst eq.symm)
    rw [cue_of_not h,cue_of_not ((clear he ew hb).not.mpr h)]
  sector := sector he ew hb
  slot {m i} cm hm hi := by
    intro f
    have iff (x j) : b.slot s f = some (e.letter x,j) ↔ a.slot s f = some (x,j) := by
      rw [B'.slot_eq_some,A'.slot_eq_some,Hits,Hits,he.letterFreq]

    cases ea : a.slot s f with
    | some p => exact (iff p.1 p.2).mpr ea
    | none =>
      cases eb : b.slot s f with
      | none => rfl
      | some p =>
        obtain ⟨⟨u,j⟩,t⟩ := p
        have hit : b.slot s (b.charge (m.push e.wave).word + (s.sound i,0)) =
            some ((u,j),t) := by rw [Word.word_push,he.charge]; exact eb
        have q : (b.charge (m.push e.wave).word).2 ≠ 0 := by
          intro z
          rw [B'.slot_axial (by rw [Prod.snd_add,z,add_zero])] at hit
          contradiction
        have sz : (m.push e.wave).card < s.storeCap := by simpa
        have sec := (sector he ew hb).mpr hm
        have near := (B'.slot_cue sz sec hi hit).2.2
        obtain ⟨⟨v,k⟩,hk⟩ := B'.origin sz.le sec q
        obtain ⟨w,-,rfl⟩ := (Ink.mem_push _).mp hk.mem
        have same : b.team (e.wave w) = b.team j := B'.team_eq
          ((hk.near.sub_symm.sub_trans near).high (by eprice [s.weight_pos]))
        obtain ⟨l,rfl⟩ := (ew w).wave j (same.symm.trans (he.team w))
        have := (iff (u,l) t).mp eb
        rw [ea] at this
        contradiction

end Seams
end

section
open ZoomCalc Formatting

theorem putTogether [PlaneTheory] [GenericTheory]
    [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}
    (hb : b.Valid s) (hs : s.Valid) : b.Laws s :=
  let d := decoderProof hb.toStructural
  let a := atlas hb.toGeography hs
  let r := regions hb hs a
  { d,a,r with
    toSlots := slots hb hs d a r
    markers := Marking.markers hs hb a r
    net := Net.projectionProof hb.toStructural }

public theorem makeBookTheory [PlaneTheory] [GenericTheory] : BookTheory where
  decoding := decoderProof
  atlas := Formatting.atlas
  laws := putTogether
  append ha hb h _ := Seams.appended ha hb h
  appendAlbum ha hb h _ := Seams.album ha hb h
  full_inl := Seams.left
  full_inr := Seams.right
  restrict he ew ha hb hs :=
    Seams.restrict he ew hb (putTogether hb hs) hs ha (putTogether ha hs)

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Book.makeBookTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book
