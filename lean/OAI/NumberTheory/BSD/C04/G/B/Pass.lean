module

public import OAI.NumberTheory.BSD.C04.G.B.Passage
public import OAI.NumberTheory.BSD.C04.G.B.Recovery
import OAI.NumberTheory.BSD.C04.G.B.Recognition
import OAI.NumberTheory.BSD.C04.G.B.Order
import OAI.NumberTheory.BSD.C04.RLim.Cuts
import OAI.NumberTheory.BSD.C04.RLim.Strong
import OAI.NumberTheory.BSD.C04.G.B.Shapes
import OAI.NumberTheory.BSD.C04.RLim.Build
import OAI.NumberTheory.BSD.C04.G.B.Force

/-!
# Passing the numerical inequalities and recovering specified laws

Given `RestrictionLow`, we pass to a pair of flag limits as required by
Recognition. With `RestrictionOK`, we obtain the output of PassageGap.
Conversely we give criteria for `RestrictionOK` in terms of goodness in
the limit.

Secondly, we apply this to a system of games as in RecoveryRun. For
each z we have a pair of flag limits. To recover calls, we also have
the reverse-search inequality and apply Force. Here *all* the
cuts (and games) stay fixed through the refinement.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.G

open ShaFiniteness HeckeWeil.AR Filter Topology

section Basic
variable {I : Type} {u : Ultrafilter I} {k : I → ℝ}
variable {L : I → Type 1} [∀ i, RankLat (L i)] {X : Type 1} [RankLat X]
variable (r : RLim u k L X)
variable {x y : ∀ i, F (L i)} {a b : ℝ}

lemma tail_le (h : Tendsto (fun i => k i * gap (x i) (y i)) u (𝓝 0)) (hab : a < b) :
    r.lim (fun i => cut (x i) b) ≤ r.lim (fun i => cut (y i) a) := by
  rw [← gap_eq_zero]
  apply le_antisymm _ (gap_nonneg ..)
  rw [← mul_le_mul_iff_right₀ (sub_pos.mpr hab), mul_zero]
  refine le_of_tendsto_of_tendsto ((r.tendsto_gap ..).const_mul _) h ?_
  filter_upwards [r.nonneg] with i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gap_cut_le _ _ hab.le) hi

lemma flim_of_tails (hab : a ≤ b)
    (hl : ∀ t < a, r.lim (fun i => cut (x i) t) = ⊤)
    (hu : ∀ t, b < t → r.lim (fun i => cut (x i) t) = ⊥) :
    r.FLim x (r.flim x) ∧ InCap a b (r.flim x) := by
  have h := r.FLim_capped (RLim.FCapped_clip u x a b)
  have e (t : ℝ) (ht : t ≠ a) : r.lim (fun i => cut (x i) t) =
      r.lim (fun i => cut (clip (x i) a b) t) := by
    simp_rw [cut_clip]
    rcases le_or_gt t a with l|l
    · simp only [ite_eq_left l, hl _ (lt_of_le_of_ne l ht), r.lim_top]
    simp only [ite_eq_right l.not_ge]
    rcases le_or_gt t b with k|k
    · simp only [ite_eq_left k]
    · simp only [ite_eq_right k.not_ge, hu _ k, r.lim_bot]
  have h' : r.FLim x (r.flim (fun i => clip (x i) a b)) := by
    apply RLim.FLim.of_dense (dense_compl_singleton a)
    · exact fun t ht => (h.scut_le t).trans (e t ht).ge
    · exact fun t ht => (r.monotone (fun _ => scut_le_cut ..)).trans
        ((e t ht).le.trans (h.le_cut t))
  rw [h'.flim_eq]
  exact ⟨h', h.inCap (.of_forall fun i => inCap_clip _ hab)⟩

end Basic

variable {N I : Type} {u : Ultrafilter I} {π : I → N}
variable {L : N → Type 1} {M : I → Type 1}
variable [∀ n, RankLat (L n)] [∀ i, RankLat (M i)]
variable {H : ∀ i, F (L (π i)) → F (M i)} {C : ∀ i, M i} {m : ℝ}

variable (u π H C m) in
structure PairEnv where
  low : RestrictionLow u π H C
  ht : ∀ᶠ i in u, total (L (π i)) = 1
  lift : ∀ᶠ i in u, IsLift (H i)
  pos : ∀ᶠ i in u, 0 < len (C i)
  hm : 0 < m
  X : Type 1
  [instX : RankLat X]
  Y : Type 1
  [instY : RankLat Y]
  lx : RLim u (fun _ => m) (fun i => L (π i)) X
  ly : RLim u (fun i => m / len (C i)) (fun i => Set.Iic (C i)) Y

attribute [local instance] PairEnv.instX PairEnv.instY

namespace PairEnv

variable (p : PairEnv u π H C m)
variable {f g : ∀ n, F (L n)} {a b : ℝ}

def T (f : ∀ n, F (L n)) := p.lx.flim (fun i => f (π i))

def raw (_p : PairEnv u π H C m) (f : ∀ n, F (L n)) (i : I) :=
  restr (C i) (H i (f (π i)))

def S (f : ∀ n, F (L n)) := p.ly.flim (p.raw f)

lemma Tlim (hf : IsTest u π f) : p.lx.FLim (fun i => f (π i)) (p.T f) :=
  p.lx.FLim_capped hf

lemma raw_super (hf : IsTest u π f) (hg : IsTest u π g) :
    ∀ᶠ i in u, cadd (p.raw f i) (p.raw g i) ≤ p.raw (fun n => cadd (f n) (g n)) i := by
  obtain ⟨_,_,h⟩ := hf
  obtain ⟨_,_,k⟩ := hg
  filter_upwards [h,k,p.lift] with i h k l
  unfold raw
  rw [l.map_cadd h.capped k.capped]
  exact cadd_restr_le ..

lemma scale_zero (_p : PairEnv u π H C m) {v : I → ℝ}
    (h : Tendsto (fun i => v i / len (C i)) u (𝓝 0)) :
    Tendsto (fun i => (m / len (C i)) * v i) u (𝓝 0) := by
  simpa only [div_mul_eq_mul_div, ← mul_div_assoc, mul_zero] using h.const_mul m

lemma below (hf : ∀ᶠ i in u, InCap a b (f (π i))) :
    Tendsto (fun i => (m / len (C i)) * gap (anchor a) (p.raw f i)) u (𝓝 0) :=
  p.scale_zero (p.low.below _ _ _ hf)

lemma lower (hf : ∀ᶠ i in u, InCap a b (f (π i))) (t : ℝ) (ht : t < a) :
    p.ly.lim (fun i => cut (p.raw f i) t) = ⊤ := by
  have h := tail_le p.ly (p.below hf) ht
  simp only [cut_anchor, ite_eq_left le_rfl, p.ly.lim_top] at h
  exact top_unique h

lemma upper_zero (hf : IsTest u π f) (hz : ∀ᶠ i in u, f (π i) ≤ 0)
    (t : ℝ) (ht : 0 < t) :
    p.ly.lim (fun i => cut (p.raw f i) t) = ⊥ := by
  obtain ⟨b,hf,hb⟩ := (hf.eventually.and (eventually_ge_atTop t)).exists
  have h0 := ht.trans_le hb
  have small : Tendsto (fun i => gap (p.raw f i ⊓ anchor b) 0 / len (C i)) u (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have zero n : InCap (-b) b (0 : F (L n)) := by
      rw [← anchor_zero]
      exact ⟨anchor_mono (neg_nonpos.mpr h0.le), anchor_mono h0.le⟩
    filter_upwards [p.low.two (fun _ => 0) f b h0 (.of_forall fun _ => zero _) hf _
      (half_pos hε), hz, p.lift, p.pos] with i h hz l pos
    rw [sup_eq_left.mpr hz, len_zero, l.1, restr_zero, inf_idem, len_zero, zero_add, zero_add] at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (gap_nonneg ..) pos.le)]
    exact h.trans_lt (half_lt_self hε)
  have h := tail_le p.ly (p.scale_zero small) (half_lt_self ht)
  simp only [cut_inf, cut_anchor, cut_zero, ite_eq_left hb, ite_eq_right (half_pos ht).not_ge,
    inf_top_eq, p.ly.lim_bot] at h
  exact bot_unique h

lemma upper (hf : ∀ᶠ i in u, InCap a b (f (π i))) (t : ℝ) (ht : b < t) :
    p.ly.lim (fun i => cut (p.raw f i) t) = ⊥ := by
  obtain ⟨s,hs,hs'⟩ := exists_between (neg_lt_neg ht)
  have top := p.lower (b := -b) (f := fun _ => anchor (-b)) (.of_forall
    fun _ => ⟨le_rfl,le_rfl⟩) s hs'
  have h : IsTest u π f := ⟨_,_,hf⟩
  have bot := p.upper_zero (h.shift (-b))
    (hf.mono fun _ h => by
      simpa only [shift_anchor, add_neg_cancel, anchor_zero]
        using (h.shift (-b)).2)
    (t+s) (by linarith only [hs])
  have le := p.raw_super h (test_const (-b))
  simp only [cadd_anchor] at le
  apply bot_unique
  rw [← inf_top_eq (a := p.ly.lim _), ← top, ← p.ly.lim_inf, ← bot]
  exact p.ly.lim_mono (le.mono fun i l => (inf_le_cut_cadd _ _ _ _).trans (le_iff_cut.mp l _))

lemma lim_cap (hf : ∀ᶠ i in u, InCap a b (f (π i))) :
    p.ly.FLim (p.raw f) (p.S f) ∧ InCap a b (p.S f) := by
  refine flim_of_tails _ ?_ (p.lower hf) (p.upper hf)
  obtain ⟨i,h,t⟩ := (hf.and p.ht).exists
  simpa only [len_anchor, rate_F, t, one_mul] using len_mono (h.1.trans h.2)

lemma Slim (hf : IsTest u π f) : p.ly.FLim (p.raw f) (p.S f) :=
  let ⟨_,_,h⟩ := hf
  (p.lim_cap h).1

lemma const (a : ℝ) : p.S (fun _ => anchor a) = anchor a :=
  let h := (p.lim_cap (f := fun _ => anchor a) (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)).2
  le_antisymm h.2 h.1

lemma super (hf : IsTest u π f) (hg : IsTest u π g) :
    cadd (p.S f) (p.S g) ≤ p.S (fun n => cadd (f n) (g n)) :=
  ((p.Slim hf).cadd (p.Slim hg)).le (p.Slim (hf.cadd hg)) (p.raw_super hf hg)

lemma shift_le (hf : IsTest u π f) (a : ℝ) :
    shift (p.S f) a ≤ p.S (fun n => shift (f n) a) := by
  simpa only [p.const, cadd_anchor] using p.super hf (test_const a)

lemma shift_eq (hf : IsTest u π f) (a : ℝ) :
    p.S (fun n => shift (f n) a) = shift (p.S f) a := by
  refine le_antisymm ?_ (p.shift_le hf _)
  rw [← shift_le_shift_iff (s := -a)]
  simpa only [shift_shift, add_neg_cancel, shift_zero] using p.shift_le (hf.shift a) (-a)

lemma dil_eq (hf : IsTest u π f) (a : ℝ) :
    p.S (fun n => dil a (f n)) = dil a (p.S f) := by
  refine (((p.Slim hf).dil _).congr ?_).flim_eq
  obtain ⟨_,_,h⟩ := hf
  filter_upwards [p.lift,h] with i l h
  rw [raw, raw, l.map_dil _ _ h.capped, restr_dil]

lemma massX : total p.X = m := by
  apply tendsto_nhds_unique p.lx.tendsto_top
  exact tendsto_const_nhds.congr' (p.ht.mono fun _ h => by simp only [len_top, h, mul_one])

lemma massY : total p.Y = m := by
  apply tendsto_nhds_unique p.ly.tendsto_top
  exact tendsto_const_nhds.congr' (p.pos.mono fun i h => by
    simp only [len_top, total_Iic, div_mul_cancel₀ _ h.ne'])

end PairEnv

section
variable {k : I → ℝ} {X : Type 1} [RankLat X]
variable {r : RLim u k M X}
variable {x y : ∀ i, F (M i)} {v w : F X}

/-- FLim plus negligible negative tail. -/
def Below (r : RLim u k M X) (x : ∀ i, F (M i)) (v : F X) : Prop :=
  r.FLim x v ∧ ∀ᶠ a in atBot, anchor a ≤ v ∧
    Tendsto (fun i => k i * gap (anchor a) (x i)) u (𝓝 0)

lemma below_anchor (r : RLim u k M X) (t : ℝ) :
    Below r (fun _ => anchor t) (anchor t) := by
  refine ⟨r.FLim_anchor _, ?_⟩
  filter_upwards [eventually_le_atBot t] with a ha
  exact ⟨anchor_mono ha, tendsto_const_nhds.congr fun i => by
    rw [gap_of_le (anchor_mono ha), mul_zero]⟩

lemma Below.inf (hx : Below r x v) (hy : Below r y w) :
    Below r (fun i => x i ⊓ y i) (v ⊓ w) := by
  refine ⟨hx.1.inf hy.1, ?_⟩
  filter_upwards [hx.2, hy.2] with a h k
  refine ⟨le_inf h.1 k.1, ?_⟩
  have ub := h.2.add k.2
  rw [add_zero] at ub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ub
  · exact r.nonneg.mono fun _ hi => mul_nonneg hi (gap_nonneg ..)
  · exact r.nonneg.mono fun i hi => by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hi
      simpa only [inf_idem] using gap_inf_le (anchor a) (anchor a) (x i) (y i)

lemma capped_len
    {I : Type} {u : Ultrafilter I} {k : I → ℝ}
    {L : I → Type 1} [∀ i, RankLat (L i)] {X : Type 1} [RankLat X]
    {r : RLim u k L X}
    {x : ∀ i, F (L i)} {v : F X}
    (hx : r.FLim x v) (hc : RLim.FCapped u x) :
    Tendsto (fun i => k i * len (x i)) u (𝓝 (len v)) :=
  (hx.strong hc).tendsto_len

lemma Below.tendsto_len (hx : Below r x v) (b : ℝ)
    (hb : ∀ᶠ i in u, x i ≤ anchor b) :
    Tendsto (fun i => k i * len (x i)) u (𝓝 (len v)) := by
  obtain ⟨a, ha, hab⟩ := (hx.2.and (eventually_le_atBot b)).exists
  have cut := capped_len ((r.FLim_anchor a).sup hx.1)
    ⟨a,b,hb.mono fun _ hi => ⟨le_sup_left, sup_le (anchor_mono hab) hi⟩⟩
  rw [sup_eq_right.mpr ha.1] at cut
  have h := cut.sub ha.2
  rw [sub_zero] at h
  exact h.congr fun i => by rw [gap_eq_sup, ← mul_sub, sub_sub_cancel]

lemma Below.len_inf (hx : Below r x v) (t : ℝ) :
    Tendsto (fun i => k i * len (x i ⊓ anchor t)) u (𝓝 (len (v ⊓ anchor t))) :=
  (hx.inf (below_anchor r t)).tendsto_len t (.of_forall fun _ => inf_le_right)

lemma Below.gap_inf (hx : Below r x v) (hy : Below r y w) (t : ℝ) :
    Tendsto (fun i => k i * gap (x i ⊓ anchor t) (y i)) u
      (𝓝 (gap (v ⊓ anchor t) w)) := by
  simp only [gap_eq, mul_sub]
  exact (hx.len_inf t).sub (((hx.inf (below_anchor r t)).inf hy).tendsto_len t
    (.of_forall fun _ => inf_le_left.trans inf_le_right))

end

namespace PairEnv

variable (p : PairEnv u π H C m)
variable {f g : ∀ n, F (L n)}

private lemma unscale (hm : 0 < m) {v : I → ℝ} {a : ℝ}
    (h : Tendsto (fun i => m * v i) u (𝓝 a)) :
    Tendsto v u (𝓝 0) ↔ a = 0 := by
  constructor
  · exact fun t => tendsto_nhds_unique h (by simpa using t.const_mul m)
  · rintro rfl
    simpa only [inv_mul_cancel_left₀ hm.ne', mul_zero] using h.const_mul m⁻¹

lemma raw_below (hf : IsTest u π f) : Below p.ly (p.raw f) (p.S f) := by
  refine ⟨p.Slim hf, ?_⟩
  obtain ⟨a,b,h⟩ := hf
  filter_upwards [eventually_le_atBot a] with c hc
  have k := h.mono fun _ hi => hi.mono hc le_rfl
  exact ⟨(p.lim_cap k).2.1, p.below k⟩

lemma two (hf : IsTest u π f) (hg : IsTest u π g) :
    len (p.S f ⊓ 0) + gap (p.S g) 0 ≤ len (p.T f ⊔ p.T g) := by
  obtain ⟨b, hb, hf', hg'⟩ :=
    ((eventually_gt_atTop 0).and (hf.eventually.and hg.eventually)).exists
  have lhs := ((p.raw_below hf).len_inf 0).add
    ((p.raw_below hg).gap_inf (below_anchor p.ly 0) b)
  simp only [anchor_zero, inf_eq_left.mpr (p.lim_cap hg').2.2] at lhs
  have rhs := capped_len ((p.Tlim hf).sup (p.Tlim hg)) (hf.sup hg)
  refine le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto_of_tendsto lhs (rhs.add_const ε) ?_
  filter_upwards [p.low.two f g b hb hf' hg' (ε / m) (div_pos hε p.hm)] with i hi
  rw [← mul_add, div_mul_eq_mul_div, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hi p.hm.le).trans ?_
  rw [mul_add, mul_div_cancel₀ ε p.hm.ne']

lemma comparable : ComparableTests u π p.T p.S where
  mass := p.massY.trans p.massX.symm
  T_congr hf he := ((p.Tlim hf).congr he).flim_eq.symm
  T_cap h := (p.Tlim ⟨_,_,h⟩).inCap h
  T_shift hf a := ((p.Tlim hf).shift a).flim_eq
  T_dil hf a := ((p.Tlim hf).dil a).flim_eq
  S_congr hf he := ((p.Slim hf).congr (he.mono fun _ h => by unfold raw; rw [h])).flim_eq.symm
  S_cap h := (p.lim_cap h).2
  S_shift hf a := p.shift_eq hf a
  S_dil hf a := p.dil_eq hf a
  T_sup hf hg := ((p.Tlim hf).sup (p.Tlim hg)).flim_eq
  T_cadd hf hg := ((p.Tlim hf).cadd (p.Tlim hg)).flim_eq
  super hf hg := p.super hf hg
  two hf hg := p.two hf hg

lemma law_iff (hf : IsTest u π f) (t : ℝ) :
    Tendsto (fun i => len (p.raw f i ⊓ anchor t) / len (C i)
      - len (f (π i) ⊓ anchor t)) u (𝓝 0) ↔
    len (p.S f ⊓ anchor t) = len (p.T f ⊓ anchor t) := by
  have hs := (p.raw_below hf).len_inf t
  have ht := capped_len ((p.Tlim hf).inf (p.lx.FLim_anchor t)) (hf.inf (RLim.FCapped_anchor u t))
  rw [← sub_eq_zero]
  exact unscale p.hm ((hs.sub ht).congr fun i => by rw [mul_sub, ← mul_div_assoc, div_mul_eq_mul_div])

lemma order_iff (hf : IsTest u π f) (hg : IsTest u π g) (t : ℝ) :
    Tendsto (fun i => gap (p.raw f i ⊓ anchor t) (p.raw g i) / len (C i)) u (𝓝 0) ↔
    p.S f ⊓ anchor t ≤ p.S g := by
  rw [← gap_eq_zero]
  exact unscale p.hm (((p.raw_below hf).gap_inf (p.raw_below hg) t).congr fun i => by
    rw [← mul_div_assoc, div_mul_eq_mul_div])

lemma ok_iff (Sp : (∀ n, F (L n)) → Prop) :
    RestrictionOK u π H C Sp ↔ ∀ f, IsTest u π f → Sp f → p.comparable.Good f := by
  constructor
  · intro h f hf sp
    rw [p.comparable.good_iff hf]
    constructor
    · obtain ⟨a,b,hf'⟩ := hf
      exact fun t => (p.law_iff ⟨_,_,hf'⟩ t).mp (h.law _ sp a b t hf')
    · intro g hg le
      obtain ⟨a,b,_,_,hf',hg'⟩ := hf.caps hg 0
      exact (inf_eq_left.mpr (p.lim_cap hf').2.2).ge.trans
        ((p.order_iff hf hg b).mp (h.order _ _ sp a b b hf' hg' le))
  · intro h
    refine ⟨p.low, ?_, ?_⟩
    · intro f sp a b t hf
      have htest : IsTest u π f := ⟨a,b,hf⟩
      exact (p.law_iff htest t).mpr (((p.comparable.good_iff htest).mp (h f htest sp)).1 t)
    · intro f g sp a b t hf hg le
      have htest : IsTest u π f := ⟨a,b,hf⟩
      exact (p.order_iff htest ⟨a,b,hg⟩ t).mpr
        (inf_le_left.trans ((h f htest sp).lower ⟨a,b,hg⟩ le))

lemma passage {Sp} (h : RestrictionOK u π H C Sp) :
    Nonempty (Passage u π H C Sp m p.lx p.ly) := by
  have good := (p.ok_iff Sp).mp h
  exact ⟨{
    S := p.S
    lim hf := p.Slim hf
    cap hf := (p.lim_cap hf).2
    zero := p.comparable.S_zero
    shift_eq hf a := p.shift_eq hf a
    dil_eq hf a := p.dil_eq hf a
    two hf hg := p.two hf hg
    law hf sp t := (good _ hf sp).law t
    sup_eq hf sf hg sg := (good _ hf sf).sup_eq (good _ hg sg)
  }⟩

end PairEnv

public theorem passageGap : PassageGap where
  obtain_passage h ht hl hp hm r₁ r₂ :=
    PairEnv.passage {
      low := h.toRestrictionLow
      ht := ht
      lift := hl
      pos := hp
      hm := hm
      X := _
      Y := _
      lx := r₁
      ly := r₂
    } h

section Recovery

variable {r : I → ℝ} {z : ℝ}

lemma LowData.env [UFree u] (d : LowData u π H C r z) :
    Nonempty (PairEnv u π H C 1) := by
  have px : RLim.Params u (fun _ => 1) (fun i => L (π i)) := by
    refine .rank (.of_forall fun _ => zero_le_one) ⟨1, ?_⟩
    exact d.tot.mono fun i h => (show 1 * total (L (π i)) ≤ 1 by rw [h,one_mul])
  have py : RLim.Params u (fun i => 1 / len (C i)) (fun i => Set.Iic (C i)) := by
    refine .rank (.of_forall fun i => one_div_nonneg.mpr (len_nonneg _)) ⟨1, ?_⟩
    exact d.len_pos.mono fun i h => (show 1 / len (C i) * total (Set.Iic (C i)) ≤ 1 by
      rw [total_Iic, div_mul_cancel₀ _ h.ne'])
  exact ⟨{
    low := d.low
    ht := d.tot
    lift := d.lift
    pos := d.len_pos
    hm := zero_lt_one
    X := px.target.K
    Y := py.target.K
    lx := px.target.r
    ly := py.target.r
  }⟩

def tail₀ (u : Ultrafilter I) (π : I → N)
    (H : ∀ i, F (L (π i)) → F (M i)) (C : ∀ i, M i)
    (r : I → ℝ) (f : ∀ n, F (L n)) (t : ℝ) :=
  limUnder u fun i => len (C i ⊓ cut (H i (f (π i))) t) / r i

open MeasureTheory

namespace PairEnv

variable (p : PairEnv u π H C 1)
variable {f g : ∀ n, F (L n)}

lemma tail_integral (d : LowData u π H C r z)
    (hf : ∀ᶠ i in u, InCap 0 1 (f (π i))) {a : ℝ} (ha : a ≤ 1) :
    (∫ t in Set.Ioo a 1, tail₀ u π H C r f t) =
      Real.exp (-z) * gap (p.S f) (anchor a) := by
  have e := gap_slice (p.S f) ha
  rw [inf_eq_left.mpr (p.lim_cap hf).2.2, intervalIntegral.integral_of_le ha] at e
  rw [e, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  have hc : ∀ᵐ t, ContinuousAt (cut (p.S f)) t :=
    ae_iff.mpr ((countable_cut _).measure_zero _)
  filter_upwards [hc] with t ht
  have l := p.ly.tendsto_len (fun i => cut (p.raw f i) t)
  rw [(p.lim_cap hf).1.lim_cut ht] at l
  apply Tendsto.limUnder_eq
  refine (d.ratio.mul l).congr' ?_
  filter_upwards [p.pos] with i hi
  rw [raw, len_cut_restr, ← mul_assoc, div_mul_eq_mul_div, mul_div_cancel₀ _ hi.ne',
      div_mul_eq_mul_div, one_mul]

lemma T_call (hf : IsTest u π f) {a c : ℝ}
    (h : ∀ᶠ i in u, gap (f (π i)) (anchor a) = c) :
    gap (p.T f) (anchor a) = c := by
  have l := (capped_len (p.Tlim hf) hf).sub
    (capped_len ((p.Tlim hf).inf (p.lx.FLim_anchor a)) (hf.inf (RLim.FCapped_anchor u a)))
  simp only [one_mul, ← gap_eq] at l
  exact tendsto_nhds_unique_of_eventuallyEq l tendsto_const_nhds h

lemma order_split (d : LowData u π H C r z)
    (hf : IsTest u π f) (sg : ∀ᶠ i in u, Split (f (π i)))
    (hg : IsTest u π g) (hle : ∀ᶠ i in u, f (π i) ≤ g (π i)) :
    p.S f ≤ p.S g := by
  obtain ⟨a,b,ha,hb,hf',hg'⟩ := hf.caps hg 0
  refine (inf_eq_left.mpr (p.lim_cap hf').2.2).ge.trans ((p.order_iff hf hg b).mp ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (d.order
    (ha.trans hb) (hf'.mono fun _ h => h.1) (hg'.mono fun _ h => h.2) sg hle)
    (fun _ => div_nonneg (gap_nonneg ..) (len_nonneg _))
    (fun _ => div_le_div_of_nonneg_right (gap_mono inf_le_left le_rfl) (len_nonneg _))

end PairEnv

open Set

lemma recovery [UFree u] {D : ℕ} {γ : Type*} (cuts : ℝ → ∀ i, M i)
    (low : ∀ z, LowData u π H (cuts z) r z)
    (f : γ → ∀ n, F (L n)) (w : γ → Fin D → ℝ) (price : ℝ → γ → ℝ) (loss : γ → ℝ)
    (hw : ∀ x i, 0 ≤ w x i)
    (cost : ∀ a ∈ Icc (0:ℝ) 1, ∀ x, (1 - loss x) * price a x ≤ weightedCall (w x) a)
    (cap : ∀ x, ∀ᶠ i in u, InCap 0 1 (f x (π i)))
    (split : ∀ x, ∀ᶠ i in u, Split (f x (π i)))
    (call : ∀ a ∈ Icc (0:ℝ) 1, ∀ x, ∀ᶠ i in u, gap (f x (π i)) (anchor a) = price a x)
    (finer : ∀ a ∈ Icc (0:ℝ) 1, ∀ x, 0 < loss x → ∃ y v,
      loss y ≤ loss x / 2 ∧ loss v ≤ loss x / 2 ∧
      price a x = price a y + price a v ∧
      ∀ᶠ i in u, f x (π i) = cadd (f y (π i)) (f v (π i)))
    (reverse : ∀ x, Nonempty (Reverse D (w x) (fun z => tail₀ u π H (cuts z) r (f x))))
    (z : ℝ) :
    RestrictionOK u π H (cuts z)
      (Specified (Filter.map π u) (fun n x => f x n)) := by
  let p z := (low z).env.some
  have test x : IsTest u π (f x) := ⟨_,_,cap x⟩
  have nn z x : 0 ≤ (p z).S (f x) :=
    anchor_zero.ge.trans ((p z).lim_cap (cap x)).2.1
  rw [(p z).ok_iff]
  intro g _ sp
  refine (p z).comparable.specified ?_ sp
  intro x
  refine ⟨test x, (p z).comparable.full_law (cap x) ?_, fun hg =>
    (p z).order_split (low z) (test x) (split x) hg⟩
  intro a ha
  have eqn z x := (p z).T_call (test x) (call a ha x)
  rw [eqn z x]
  refine force w loss (fun x z => tail₀ u π H (cuts z) r (f x)) reverse hw a (price a)
    (fun x z => gap ((p z).S (f x)) (anchor a))
    (cost a ha)
    (fun x z => (p z).tail_integral (low z) (cap x) ha.2)
    (fun x z => ((p z).comparable.call_le (test x) a).trans (eqn z x).le)
    ?_ x z
  intro x hx
  obtain ⟨y,v,l,k,e,h⟩ := finer a ha x hx
  exact ⟨y,v,l,k,e,fun z =>
    (p z).comparable.S_call_super ha.1 (test y) (test v) (nn z y) (nn z v) h⟩

end Recovery

section Games
open RankCircuits RankCircuits.EC
open Set

variable {E : Geo} {b : GRW} {c : ℝ}

lemma digit_call (g : Game E b c) (p : Nat.Primes) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    gap (g.probes.digit p) (anchor a) = (1-a)^2 / 2 := by
  rw [← inf_eq_left.mpr (g.law.digit_cap p).2, gap_slice _ ha.2]
  calc
    _ = ∫ t in a..(1:ℝ), (1-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ha.2] at ht
      dsimp only
      rw [g.law.digit_len, max_eq_right (sub_nonneg.mpr ht.2),
          min_eq_right (sub_le_self _ (ha.1.trans ht.1))]
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
            (continuous_id'.intervalIntegrable ..),
          intervalIntegral.integral_const, smul_eq_mul, integral_id]
      ring

end Games

public theorem recoveryGap : RecoveryGap where
  OK {E b c N I} d z := by
    let := d.free
    refine recovery d.C d.low (fun x n => (d.g n).probes.eval x) ProbeGen.w Scale.price Scale.loss
      ProbeGen.w_nonneg (fun _ ha => Scale.cost ha) ?_ ?_ ?_ ?_ d.reverse z
    · rintro (_|_)
      · exact .of_forall fun i => (d.g _).law.digit_cap _
      · rename_i hs
        exact .of_forall fun i => Shapes.cap (d.g _) _ _ _ hs
    · intro x
      cases x with
      | digit => exact .of_forall fun i t => (d.g _).law.digit_compl _ t
      | shape B c P s hm hP hs =>
        filter_upwards [d.exhaust c.F] with i h
        exact (Shapes.geometry _).split_shape hm (c := .tint c) h (Shapes.points _ h hP) hs
    · intro a ha x
      cases x with
      | digit => exact .of_forall fun i => digit_call (d.g _) _ ha
      | shape B c P s hm hP hs =>
        filter_upwards [d.exhaust c.F] with i h
        exact Shapes.call _ hm (c := .tint c) h (Shapes.points _ h hP) hs ha.1
    · intro a _ x hx
      obtain ⟨y,v,l,k,e,K,h⟩ := Shapes.finer a x hx
      exact ⟨y,v,l,k,e,(d.exhaust K).mono fun _ hi => h _ hi⟩

end OAI.NumberTheory.BSD.C04.G
