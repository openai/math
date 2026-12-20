module

public import OAI.NumberTheory.BSD.C14.Compare.Slice
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Joint tests: area lower bound from the finite schedule bound

First pass from finite schedules to all substring constraints.
Then trim off an initial part and use a block rate bound.

`Sched.bound`: under the schedule hypothesis the song length at the cutoff
is at least the target value. It is not necessary to assume the song has
finite support through a given width, only the schedule bound.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

open Set Filter intervalIntegral
open MeasureTheory (volume)
open scoped Topology

namespace OAI.NumberTheory.BSD.C14.Wire

/-! ## Passage from schedules to all constraints -/

private lemma integral_limit_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {s : ι → ℝ → ℝ} {q : ℝ → ℝ} {N M F : ℝ}
    (hN : 0 ≤ N) (hs : ∀ i, Antitone (s i)) (hq : Antitone q)
    (hbd : ∀ t, q t ∈ Icc 0 M)
    (hi : ∀ i, F ≤ ∫ t in (0:ℝ)..N, s i t)
    (he : ∀ t ≤ N, ∀ ε > 0, ∀ᶠ i in l, s i t ≤ q t + ε) :
    F ≤ ∫ t in (0:ℝ)..N, q t := by
  -- For a bounded monotone target, pointwise upper bounds
  -- suffice for the integral inequality.
  rw [← sub_nonpos]
  refine of_nat_mul_le (M := M+N) ?_
  intro n hn
  have hn' : 0 < (n : ℝ) := by positivity
  let ε := 1 / (n : ℝ)
  have hε : 0 < ε := by positivity
  obtain ⟨T,hT⟩ := (isCompact_Icc (a := 0) (b := N)).elim_finite_subcover
    (fun t : Iic N => Ioo (t:ℝ) (t+ε)) (fun _ => isOpen_Ioo) (by
      intro x hx
      refine mem_iUnion.mpr ⟨⟨x-ε/2, ?_⟩, ?_⟩
      · exact show x-ε/2 ≤ N by cash only [hx.2, hε]
      · change x-ε/2 < x ∧ x < x-ε/2+ε
        constructor <;> cash only [hε])
  have hall : ∀ᶠ i in l, ∀ t ∈ T, s i t ≤ q t + ε :=
    T.eventually_all.mpr (fun t _ => he t t.property ε hε)
  obtain ⟨i, hi'⟩ := hall.exists
  have hq' : Antitone fun t => q (t-ε) := fun _ _ h => hq (by cash only [h])
  have h₁ : F ≤ (∫ t in (0:ℝ)..N, q (t-ε) + ε) :=
    (hi i).trans (integral_mono_on hN (hs i).intervalIntegrable
      (hq'.intervalIntegrable.add intervalIntegrable_const) (by
        intro x hx
        obtain ⟨t,ht,ha,hb⟩ := mem_iUnion₂.mp (hT hx)
        exact ((hs i) ha.le).trans ((hi' t ht).trans (by
          gcongr; exact hq (by cash only [hb])))))
  rw [integral_add hq'.intervalIntegrable intervalIntegrable_const,
      integral_comp_sub_right, integral_const, smul_eq_mul] at h₁
  have add (t : ℝ) : (∫ x in (0-ε)..t, q x) + (∫ x in t..N, q x) =
      ∫ x in (0-ε)..N, q x :=
    integral_add_adjacent_intervals hq.intervalIntegrable hq.intervalIntegrable
  have hL := integral_upper (show 0-ε ≤ 0 by cash) hq.intervalIntegrable (fun t _ => (hbd t).2)
  have hR := integral_lower (show N-ε ≤ N by cash) hq.intervalIntegrable (fun t _ => (hbd t).1)
  have h₂ : F - (∫ x in (0:ℝ)..N, q x) ≤ ε * (M+N) := by
    cash only [h₁, add 0, add (N-ε), hL, hR]
  calc
    _ ≤ n * (ε * (M+N)) := mul_le_mul_of_nonneg_left h₂ hn'.le
    _ = _ := by rw [← mul_assoc, show (n:ℝ)*ε = 1 by cash, one_mul]

variable {C : Stage} {W : Wire C} {N w t : ℝ}

lemma le_survivor {H : W.Fam} {A : W.Antenna} {S : Finset (Test A.m N w)}
    {U : (W.tape w).DCut} :
    U ≤ survivor H A S t ↔ ∀ i ∈ S, i.time ≤ t → U ≤ i.cond H A := by
  simp [survivor]

lemma survivor_anti {H : W.Fam} {A : W.Antenna} {S T : Finset (Test A.m N w)}
    {u : ℝ} (hS : S ⊆ T) (h : t ≤ u) :
    survivor H A T u ≤ survivor H A S t :=
  le_survivor.mpr fun i hi ht => le_survivor.mp le_rfl i (hS hi) (ht.trans h)

variable [C.Full] {H : W.Fam} {A : W.Antenna}

/-- Family satisfying both kinds of substring constraint up to time `t`. -/
def both (H : W.Fam) (A : W.Antenna) (t : ℝ) : W.Fam :=
  W.g H t ⊓ W.g (A.plus H) (t + A.m)

lemma both_anti (H : W.Fam) (A : W.Antenna) : Antitone (both H A) :=
  fun _ _ h => inf_le_inf (W.g_anti H h) (W.g_anti _ (by cash))

lemma Antenna.OK.full_of_le (hA : A.OK) (ok : W.OK) (h : w ≤ A.m) :
    (A.eval w).drange = ⊤ := by
  rw [← hA.pref_drange h, hA.full, Hom.dmap_top, ok.pref_drange]

lemma Antenna.OK.plus_full (hA : A.OK) (ok : W.OK) (H : W.Fam) (h : w ≤ A.m) :
    A.plus H w = ⊤ := by
  rw [Antenna.plus, hA.full_of_le ok h, sup_top_eq]

private lemma inf_survivor (H : W.Fam) (ok : W.OK) (hA : A.OK) (ht : t ≤ N) :
    (⨅ S : Finset (Test A.m N w), survivor H A S t) ≤ both H A t w := by
  have test (i : Test A.m N w) (h : i.time ≤ t) :
      (⨅ S : Finset (Test A.m N w), survivor H A S t) ≤ i.cond H A :=
    iInf_le_of_le {i} (le_survivor.mp le_rfl i (by simp) h)
  refine le_inf (le_g.mpr ?_) (le_g.mpr ?_)
  · intro d hd hdt e he hde
    rw [Hom.dmap_le_iff_le_dcomap]
    exact test ⟨d,false,d,e, hd,hdt.le.trans ht,rfl,hde,he⟩ hdt.le
  · intro d hd hdt e he hde
    rcases le_total d A.m with h|h
    · rw [hA.plus_full ok H h]
      exact le_top
    have h' : d-A.m ≤ t := by cash
    rw [Hom.dmap_le_iff_le_dcomap]
    exact test ⟨d-A.m,true,d,e, sub_nonneg.mpr h, h'.trans ht,(sub_add_cancel ..).symm,hde,he⟩ h'

variable {f : ℝ}

lemma Sched.integral_both (hs : Sched H A N f) (ok : W.OK) (hA : A.OK)
    (hN : 0 ≤ N) (hw : N + A.m < w) :
    w * f ≤ ∫ t in (0:ℝ)..N, len (both H A t w) := by
  refine integral_limit_bound (l := atTop) (M := (W.tape w).vol)
    hN ?_ ?_ ?_ (hs w hw) ?_
  · exact fun _ _ _ h => len_mono (survivor_anti (fun _ hx => hx) h)
  · exact fun _ _ h => len_mono (both_anti H A h w)
  · exact fun _ => ⟨len_nonneg _, DCut.len_le_vol _⟩
  · intro t ht ε hε
    exact ((tendsto_atTop_iInf (f := fun S : Finset (Test A.m N w) => survivor H A S t)
      (fun _ _ h => survivor_anti h le_rfl)).len.eventually
      (ge_mem_nhds ((len_mono (inf_survivor H ok hA ht)).trans_lt (lt_add_of_pos_right _ hε))))

lemma OK.both_stable (ok : W.OK) (H : W.Fam) (A : W.Antenna) (t : ℝ) :
    W.Stable (both H A t) :=
  (ok.stable_g _ _).inf (ok.stable_g _ _)

/-- Last-`d` freedom for joint survivors; lower bound candidate
for both pulses, for `b` sufficiently large. -/
def signal (H : W.Fam) (A : W.Antenna) (b d t : ℝ) : (W.tape d).DCut :=
  W.free (both H A t) b d

lemma signal_anti (H : W.Fam) (A : W.Antenna) (b d : ℝ) :
    Antitone (signal H A b d) :=
  fun _ _ h => W.free_mono (both_anti H A h) b d

lemma len_signal_anti (H : W.Fam) (A : W.Antenna) (b d : ℝ) :
    Antitone fun t => len (signal H A b d t) :=
  fun _ _ h => len_mono (signal_anti H A b d h)

lemma tendsto_add_leftward (t m : ℝ) :
    Tendsto (fun u => u + m) (𝓝[<] t) (𝓝[<] (t+m)) :=
  (continuous_id.add continuous_const).continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => add_lt_add_left h m)

lemma tendsto_signal (H : W.Fam) (A : W.Antenna) (b d t : ℝ) :
    Tendsto (signal H A b d) (𝓝[<] t) (𝓝 (signal H A b d t)) := by
  unfold signal free both
  simp only [Pi.inf_apply]
  have h := (W.tendsto_g H t (b+d)).inf_nhds
      ((W.tendsto_g (A.plus H) (t+A.m) (b+d)).comp (tendsto_add_leftward t A.m))
  exact ((W.continuous_tail (b+d) d).tendsto _).comp h

lemma OK.signal_zero (ok : W.OK) (hH : W.IsSong H) (hA : A.OK)
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    signal H A b d 0 = ⊤ := by
  rw [signal, free, both, Pi.inf_apply, W.g_top H le_rfl, zero_add,
      (hH.plus hA).g_full ok (hA.plus_full ok H le_rfl), top_inf_eq,
      ok.tail_top hd (by cash)]

variable {b d : ℝ}

namespace OK

variable (ok : W.OK)
include ok

lemma signal_le_pulse (H : W.Fam) (A : W.Antenna) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (ht : t ≤ b) :
    signal H A b d t ≤ W.pulse H d t :=
  (W.free_mono (show both H A t ≤ W.g H t from inf_le_left) b d).trans
    ((ok.stable_g H t).free_anti ok hd (le_max_right ..) (max_le ht hb))

lemma signal_le_plus (H : W.Fam) (A : W.Antenna) (hd : 0 ≤ d)
    (hb : 0 ≤ b) (ht : t + A.m ≤ b) :
    signal H A b d t ≤ W.pulse (A.plus H) d (t + A.m) :=
  (W.free_mono (show both H A t ≤ W.g (A.plus H) (t+A.m) from inf_le_right) b d).trans
    ((ok.stable_g ..).free_anti ok hd (le_max_right ..) (max_le ht hb))

end OK

namespace Sched

lemma signal_area (hs : Sched H A N f) (ok : W.OK) (hA : A.OK) (hN : 0 ≤ N)
    (hb : N + A.m ≤ b) (hd : 0 ≤ d) :
    d * f ≤ ∫ t in (0:ℝ)..N, len (signal H A b d t) := by
  rcases hd.eq_or_lt with h|hd
  · rw [← h, zero_mul]
    exact integral_nonneg hN fun _ _ => len_nonneg _
  have hb₀ : 0 ≤ b := (add_nonneg hN hA.m_nn).trans hb
  refine sub_nonpos.mp (of_nat_mul_le (M := N * (b*W.rho) - b*f) ?_)
  intro n hn
  have hw : N + A.m < b + n*d :=
    hb.trans_lt (lt_add_of_pos_right _ (mul_pos (by positivity) hd))
  have hl : (b + n*d) * f ≤ ∫ t in (0:ℝ)..N,
      b * W.rho + n * len (signal H A b d t) := by
    have ha : Antitone fun t => len (both H A t (b+n*d)) :=
      fun _ _ h => len_mono (both_anti H A h _)
    refine (hs.integral_both ok hA hN hw).trans
      (integral_mono_on hN ha.intervalIntegrable
        (intervalIntegrable_const.add ((len_signal_anti ..).intervalIntegrable.const_mul _)) ?_)
    exact fun t _ => (ok.both_stable H A t).block_bound ok hb₀ hd.le n
  rw [integral_add intervalIntegrable_const
      ((len_signal_anti ..).intervalIntegrable.const_mul _),
      integral_const, smul_eq_mul, integral_const_mul] at hl
  cash only [hl]

/-- Length lower bound at the cutoff. -/
lemma bound (hs : Sched H A N f) (ok : W.OK) (hH : W.IsSong H)
    (hA : A.OK) (hN : 0 ≤ N) :
    f ≤ len (H N) := by
  calc
    _ = 1 * f := by ring
    _ ≤ ∫ t in (0:ℝ)..N, len (signal H A (N+A.m) 1 t) :=
        hs.signal_area ok hA hN le_rfl zero_le_one
    _ ≤ ∫ t in (0:ℝ)..N, len (W.pulse H 1 t) :=
        integral_mono_on hN (len_signal_anti ..).intervalIntegrable
          (ok.len_pulse_anti H zero_le_one).intervalIntegrable
          (fun _ ht => len_mono (ok.signal_le_pulse _ _ zero_le_one (add_nonneg hN hA.m_nn)
            (ht.2.trans (le_add_of_nonneg_right hA.m_nn))))
    _ ≤ _ := by
      simpa only [ok.len_zero le_rfl (H 0), sub_zero, one_mul]
        using hH.pulse_bound ok zero_le_one le_rfl hN

end Sched

end OAI.NumberTheory.BSD.C14.Wire
