module

public import OAI.NumberTheory.BSD.C14.Compare.Wire
import Mathlib.Topology.Order.AtTopBotIxx
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Slice constraints and pulse upper bound

Fix a substring-stable family of cuts. Its last-`d` freedom (possible
suffixes when fixing everything before) decreases with ambient width;
as a function of `d` its length with fixed past width is subadditive.

Now let the family be `g H t`: satisfy `H` on all substrings of length at
most `t` (equivalently, all lengths strictly less). We define
`pulse H d t`, last-`d` freedom with past width `t`, and prove an
integrated upper bound on pulse lengths from subadditivity.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

open Set Filter
open MeasureTheory (volume)
open scoped Topology

namespace OAI.NumberTheory.BSD.C14.Wire

variable {C : Stage} (W : Wire C)

/-- Both prefix- and suffix-stable (no surjectivity). -/
structure Stable (H : W.Fam) : Prop where
  pref {w d} (h : d ≤ w) : (W.pref w d h).dmap (H w) ≤ H d
  suf {w d} (h : d ≤ w) : (W.suf w d h).dmap (H w) ≤ H d

/-- Last `d` freedom in width `b+d`. -/
def free (H : W.Fam) (b d : ℝ) : (W.tape d).DCut :=
  W.tail d (H (b + d))

lemma free_mono {H K : W.Fam} (h : H ≤ K) (b d : ℝ) :
    W.free H b d ≤ W.free K b d :=
  W.tail_mono d (h _)

variable {W} {H K : W.Fam}

lemma IsSong.stable (hH : W.IsSong H) : W.Stable H :=
  ⟨fun h => (hH.pref h).le, fun h => hH.suf h⟩

namespace Stable

lemma inf (hH : W.Stable H) (hK : W.Stable K) : W.Stable (H ⊓ K) :=
  ⟨fun h => le_inf
    ((Hom.dmap_mono _ inf_le_left).trans (hH.pref h))
    ((Hom.dmap_mono _ inf_le_right).trans (hK.pref h)),
   fun h => le_inf
    ((Hom.dmap_mono _ inf_le_left).trans (hH.suf h))
    ((Hom.dmap_mono _ inf_le_right).trans (hK.suf h))⟩

lemma clip (hH : W.Stable H) {d v w : ℝ} (h : v ≤ w) (g : d ≤ v) :
    (W.clip w v d h g).dmap (H w) ≤ H d := by
  rw [Wire.clip, Hom.comp_dmap]
  exact (Hom.dmap_mono _ (hH.pref h)).trans (hH.suf g)

variable (hH : W.Stable H) (ok : W.OK) {a b c d e : ℝ}
include hH ok

lemma tail_anti (hd : 0 ≤ d) (hda : d ≤ a) (hab : a ≤ b) :
    W.tail d (H b) ≤ W.tail d (H a) :=
  (ok.tail_le_suf hd hda hab _).trans (W.tail_mono _ (hH.suf hab))

lemma free_anti (hd : 0 ≤ d) (hb : 0 ≤ b) (hbc : b ≤ c) :
    W.free H c d ≤ W.free H b d :=
  hH.tail_anti ok hd (by cash) (by cash)

lemma len_free_add (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    len (W.free H b (d+e)) ≤ len (W.free H b d) + len (W.free H b e) := by
  let w := b+(d+e)
  have h₁ := len_mono (W.tail_mono d (hH.pref (show b+d ≤ w by cash)))
  have h₂ := len_mono (hH.tail_anti ok he (show e ≤ b+e by cash) (show b+e ≤ w by cash))
  rw [ok.len_tail (show b ≤ b+d by cash) (show d ≤ b+d by cash) rfl,
      ← Hom.comp_dmap, ok.pref_comp] at h₁
  rw [ok.len_tail (show b+d ≤ w by cash) (show e ≤ w by cash) (by cash)] at h₂
  rw [free, free, free, ok.len_tail (show b ≤ w by cash) (show d+e ≤ w by cash) rfl]
  cash

lemma len_free_mul (hb : 0 ≤ b) (hd : 0 ≤ d) (n : ℕ) :
    len (W.free H b (n*d)) ≤ n * len (W.free H b d) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, zero_mul, ok.len_zero le_rfl]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (hH.len_free_add ok hb (by positivity) hd).trans (add_le_add_left ih _)

lemma block_bound (hb : 0 ≤ b) (hd : 0 ≤ d) (n : ℕ) :
    len (H (b+n*d)) ≤ b * W.rho + n * len (W.free H b d) := by
  have h := hH.len_free_mul ok hb hd n
  have hn : 0 ≤ (n:ℝ)*d := by positivity
  have h₁ : b ≤ b+n*d := by cash
  rw [free, ok.len_tail h₁ (by cash) rfl] at h
  cash only [h, ok.len_le hb ((W.pref _ _ h₁).dmap (H _))]

end Stable

variable [C.Full] (W)

/-- Apply a song as substring constraints. Strict test index makes
left continuity immediate. -/
def g (H : W.Fam) (t : ℝ) : W.Fam :=
  fun w =>
    ⨅ (d : ℝ) (_ : 0 ≤ d) (_ : d < t)
      (e : ℝ) (he : e ≤ w) (hde : d ≤ e),
    (W.clip w e d he hde).dcomap (H d)

variable {W} {d e t u w : ℝ}

lemma le_g {U : (W.tape w).DCut} :
    U ≤ W.g H t w ↔
      ∀ ⦃d : ℝ⦄ (_ : 0 ≤ d) (_ : d < t) ⦃e : ℝ⦄ (he : e ≤ w) (hde : d ≤ e),
        (W.clip w e d he hde).dmap U ≤ H d := by
  simp only [g, le_iInf_iff, Hom.dmap_le_iff_le_dcomap]

lemma g_clip (W : Wire C) (H : W.Fam)
    (hd : 0 ≤ d) (hdt : d < t) (he : e ≤ w) (hde : d ≤ e) :
    (W.clip w e d he hde).dmap (W.g H t w) ≤ H d :=
  le_g.mp le_rfl hd hdt he hde

lemma g_anti (W : Wire C) (H : W.Fam) : Antitone (W.g H) :=
  fun _ _ h _ => le_g.mpr fun {_} hd hdt {_} => W.g_clip H hd (hdt.trans_le h)

lemma g_mono (W : Wire C) {H K : W.Fam} (h : H ≤ K) (t : ℝ) :
    W.g H t ≤ W.g K t :=
  fun _ => le_g.mpr fun {_} hd hdt {_} he hde => (W.g_clip H hd hdt he hde).trans (h _)

lemma g_top (W : Wire C) (H : W.Fam) (ht : t ≤ 0) (w : ℝ) :
    W.g H t w = ⊤ :=
  top_unique (le_g.mpr fun {_} hd hdt => False.elim (not_lt_of_ge (ht.trans hd) hdt))

lemma IsSong.self_le_g (hH : W.IsSong H) (t : ℝ) :
    H ≤ W.g H t :=
  fun _ => le_g.mpr fun {_} _ _ {_} => hH.clip

lemma OK.stable_g (ok : W.OK) (H : W.Fam) (t : ℝ) :
    W.Stable (W.g H t) := by
  constructor
  · intro w v h
    apply le_g.mpr
    intro d hd hdt e he hde
    rw [← Hom.comp_dmap, clip, ← Hom.assoc, ok.pref_comp]
    exact W.g_clip H hd hdt (he.trans h) hde
  · intro w v h
    apply le_g.mpr
    intro d hd hdt e he hde
    have ha : w-v+e ≤ w := by cash
    have hae : e ≤ w-v+e := by cash
    rw [← Hom.comp_dmap, clip, ← Hom.assoc, ← ok.comm ha h hae he (by cash),
        Hom.assoc, ok.suf_comp]
    exact W.g_clip H hd hdt ha (hde.trans hae)

namespace IsSong
variable (hH : W.IsSong H) (ok : W.OK)
include hH ok

lemma g_eq (h : w ≤ t) : W.g H t w = H w := by
  rcases le_or_gt w 0 with hw|hw
  · rw [ok.top_of_nonpos hw (W.g H t w), ok.top_of_nonpos hw (H w)]
  refine (eq_of_len (hH.self_le_g t w) ?_).symm
  have aux (v : ℝ) (hv : 0 ≤ v) (hvw : v < w) :
      len (W.g H t w) - (w-v)*W.rho ≤ len (H w) := by
    have h₁ := W.g_clip H hv (hvw.trans_le h) hvw.le le_rfl
    rw [Wire.clip, ok.suf_self, Hom.comp_id] at h₁
    exact (ok.len_pref_ge hv hvw.le _).trans ((len_mono h₁).trans (hH.monotone_len hvw.le))
  have hlim : Tendsto (fun v : ℝ => len (W.g H t w) - (w-v)*W.rho) (𝓝[<] w)
      (𝓝 (len (W.g H t w))) := by
    have hv : Tendsto (fun v : ℝ => v) (𝓝[<] w) (𝓝 w) := nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := len (W.g H t w))).sub
      ((tendsto_const_nhds (x := w)).sub hv |>.mul_const W.rho))
  exact le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsLT hw) (fun v hv => aux v hv.1.le hv.2))

lemma pref_g (h : t ≤ w) :
    (W.pref w t h).dmap (W.g H t w) = H t := by
  refine le_antisymm ((ok.stable_g H t).pref h |>.trans_eq (hH.g_eq ok le_rfl)) ?_
  rw [← hH.pref h]
  exact Hom.dmap_mono _ (hH.self_le_g t _)

lemma g_full (ht : H t = ⊤) (w : ℝ) : W.g H t w = ⊤ := by
  refine top_unique (le_g.mpr ?_)
  intro d hd hdt e he hde
  rw [← hH.pref hdt.le, ht, (W.pref t d hdt.le).dmap_top, ok.pref_drange]
  exact le_top

end IsSong

lemma tendsto_g (W : Wire C) (H : W.Fam) (t w : ℝ) :
    Tendsto (fun u => W.g H u w) (𝓝[<] t) (𝓝 (W.g H t w)) := by
  have h : (⨅ u : Iio t, W.g H u w) = W.g H t w := by
    refine le_antisymm (le_g.mpr ?_) (le_iInf fun u => W.g_anti H u.property.le w)
    intro d hd hdt e he hde
    obtain ⟨u,hdu,hut⟩ := exists_between hdt
    have hu : (⨅ u : Iio t, W.g H u w) ≤ W.g H u w :=
      iInf_le (fun u : Iio t => W.g H u w) ⟨u,hut⟩
    exact (Hom.dmap_mono _ hu).trans (W.g_clip H hd hdu he hde)
  rw [← h, ← map_coe_Iio_atTop t, tendsto_map'_iff]
  exact tendsto_atTop_iInf (f := fun u : Iio t => W.g H u w) fun _ _ huv => W.g_anti H huv w

lemma continuous_dmap {X Y : C.Obj} (f : X ⟶ₒ Y) : Continuous f.dmap := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro a b
  rw [NNReal.coe_one, one_mul, dist_eq_d1, dist_eq_d1, d1, d1,
    Hom.gap_dmap, Hom.gap_dmap]
  exact add_le_add (gap_anti_right _ (f.dgc.le_u_l _))
    (gap_anti_right _ (f.dgc.le_u_l _))

lemma continuous_tail (W : Wire C) (w d : ℝ) :
    Continuous (W.tail d (w := w)) := by
  unfold tail
  by_cases h : 0 ≤ d ∧ d ≤ w
  · simp only [dite_eq_left h]
    exact (continuous_dmap _).comp (continuous_id.inf continuous_const)
  · simp only [dite_eq_right h]
    exact continuous_const

/-- Freedom for the constraints through time `t`, with the shortest
past width considered. -/
def pulse (W : Wire C) (H : W.Fam) (d t : ℝ) : (W.tape d).DCut :=
  W.free (W.g H t) (max t 0) d

namespace OK

variable (ok : W.OK)
include ok

lemma pulse_anti (H : W.Fam) (hd : 0 ≤ d) : Antitone (W.pulse H d) :=
  fun _ _ h =>
    ((ok.stable_g H _).free_anti ok hd (le_max_right ..) (max_le_max h le_rfl)).trans
      (W.free_mono (W.g_anti H h) _ _)

lemma pulse_top (H : W.Fam) (hd : 0 ≤ d) (ht : t ≤ 0) : W.pulse H d t = ⊤ := by
  rw [pulse, free, W.g_top H ht, max_eq_right ht]
  exact ok.tail_top hd (by cash)

end OK

/-! ## Pulse area upper bound -/

open intervalIntegral

lemma integral_upper {p : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (h : ∀ t ∈ Icc a b, p t ≤ M) :
    (∫ t in a..b, p t) ≤ (b-a) * M :=
  (integral_mono_on hab hp intervalIntegrable_const h).trans_eq (integral_const _)

lemma integral_lower {p : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hp : IntervalIntegrable p volume a b) (h : ∀ t ∈ Icc a b, M ≤ p t) :
    (b-a) * M ≤ ∫ t in a..b, p t := by
  rw [← smul_eq_mul, ← integral_const]
  exact integral_mono_on hab intervalIntegrable_const hp h

private lemma integral_increment {l : ℝ → ℝ} (hl : Monotone l)
    {a b δ : ℝ} (hδ : 0 ≤ δ) :
    (∫ t in (a+δ)..b, l t - l (t-δ)) ≤ δ * (l b - l a) := by
  have hl' : Monotone fun t => l (t-δ) := fun _ _ h => hl (by cash)
  rw [integral_sub hl.intervalIntegrable hl'.intervalIntegrable,
    integral_comp_sub_right, add_sub_cancel_right]
  have add (t : ℝ) : (∫ x in a..t, l x) + (∫ x in t..b, l x) = ∫ x in a..b, l x :=
    integral_add_adjacent_intervals hl.intervalIntegrable hl.intervalIntegrable
  have ha := integral_lower (show a ≤ a+δ by cash) hl.intervalIntegrable (fun _ h => hl h.1)
  have hb := integral_upper (show b-δ ≤ b by cash) hl.intervalIntegrable (fun _ h => hl h.2)
  cash only [ha, hb, add (a+δ), add (b-δ)]

lemma of_nat_mul_le {x M : ℝ} (h : ∀ n : ℕ, 0 < n → n * x ≤ M) : x ≤ 0 := by
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_nat_gt (M / x)
  have := h (n+1) (Nat.succ_pos n)
  cash

private lemma area_bound {l p : ℝ → ℝ} (hl : Monotone l) (hp : Antitone p)
    {M d a b : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hab : a ≤ b) (hbd : ∀ t, p t ≤ M)
    (h : ∀ (n : ℕ) (δ : ℝ), 0 ≤ δ → n * δ = d →
      ∀ t, a + δ ≤ t → p t ≤ n * (l t - l (t-δ))) :
    (∫ t in a..b, p t) ≤ d * (l b - l a) := by
  rw [← sub_nonpos]
  refine of_nat_mul_le (M := d*M) ?_
  intro n hn
  let δ := d / n
  have hδ : 0 ≤ δ := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  have he : n * δ = d := by cash
  suffices (∫ t in a..b, p t) ≤ δ * M + d * (l b - l a) by
    rw [← he, mul_assoc _ δ M]
    exact mul_le_mul_of_nonneg_left (by rw [he]; cash only [this]) hn'.le
  rcases le_total b (a+δ) with hb|hb
  · refine (integral_upper hab hp.intervalIntegrable (fun t _ => hbd t)).trans ?_
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (by cash only [hb]) hM)
      (mul_nonneg hd (sub_nonneg.mpr (hl hab)))
  rw [← integral_add_adjacent_intervals (b := a+δ)
    hp.intervalIntegrable hp.intervalIntegrable]
  apply add_le_add
  · simpa using integral_upper (show a ≤ a+δ by cash) hp.intervalIntegrable
      (fun t _ => hbd t)
  calc
    _ ≤ ∫ t in (a+δ)..b, (n:ℝ) * (l t - l (t-δ)) := by
      have hl' : Monotone fun t => l (t-δ) := fun _ _ h => hl (by cash)
      exact integral_mono_on hb hp.intervalIntegrable
        ((hl.intervalIntegrable.sub hl'.intervalIntegrable).const_mul _)
        (fun t ht => h n δ hδ he t ht.1)
    _ ≤ _ := by
      rw [integral_const_mul, ← he, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_increment hl hδ) hn'.le

lemma OK.len_pulse_anti (ok : W.OK) (H : W.Fam) (hd : 0 ≤ d) :
    Antitone fun t => len (W.pulse H d t) :=
  fun _ _ h => len_mono (ok.pulse_anti H hd h)

lemma IsSong.pulse_bound (hH : W.IsSong H) (ok : W.OK) (hd : 0 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, len (W.pulse H d t)) ≤ d * (len (H b) - len (H a)) := by
  refine area_bound hH.monotone_len (ok.len_pulse_anti H hd)
    (mul_nonneg hd ok.rho_nn) hd hab (fun t => ok.len_le hd _) ?_
  intro n δ hδ he t ht
  have hdt : δ ≤ t := by cash
  have htn := hδ.trans hdt
  have h₁ := (ok.stable_g H t).len_free_mul ok htn hδ n
  have h₂ := len_mono ((ok.stable_g H t).tail_anti ok hδ hdt
    (show t ≤ t+δ by cash))
  rw [hH.g_eq ok le_rfl,
      hH.len_tail ok (sub_le_self _ hδ) hdt (sub_add_cancel ..)] at h₂
  rw [pulse, max_eq_left htn, ← he]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

end OAI.NumberTheory.BSD.C14.Wire
