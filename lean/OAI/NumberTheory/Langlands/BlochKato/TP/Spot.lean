module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer.UltraStone
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Widths

/-!
# Single-row specializations of high twists

Shrink a high batch so that the new raw sections are the single-row sections
in the original batch. Thus even with many rows of large total volume,
to study a single-row section one may apply bounded-volume criteria if
only that row's volume stays bounded.
Also, a Stone criterion for finite-length transferred submodules.
Part of P9 TP IPC.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
open Filter Scale
open scoped Slices ENNReal

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {P : Packets K} {b : ℕ → ℝ}

/-- Shrink a high twist to volume supported on just the designated row. -/
structure Spot (P : Packets K) (b : ℕ → ℝ) (s : ∀ n, I n) (d e : HD I K) : Prop where
  high : (P.hbar I b).High d
  lower : (P.hbar I b).High e
  same : e.2 = d.2
  le : e ≤ d
  row : ∀ᶠ n in uf.f,
    e.rep n (s n) = d.rep n (s n) ∧
      ∀ i ≠ s n, (P.bed b).w (e.rep n i) 0 = 0

namespace Spot

private theorem vol_zero (hb : ∀ j, 0 < b j) {d} (h : (P.bed b).w d 0 = 0) :
    Raw.vol P b d = 0 := by
  refine finprod_eq_zero _ 0 (by simp [h]) ?_
  refine ((P.bed b).shift d).support.finite_toSet.subset ?_
  intro j hj
  by_contra hj'
  have hw : (P.bed b).w d j = b j := by
    simp [Bed.w, Finsupp.notMem_support_iff.mp hj']
  exact hj (by dsimp only; rw [hw, max_eq_left (hb j).le, div_self (hb j).ne'])

theorem shrink (ok : (P.hbed I b).OK) (s : ∀ n, I n) {d} (hd : (P.hbar I b).High d) :
    ∃ e, Spot P b s d e := by
  classical
  obtain ⟨p, hp, -, hw⟩ := ok.fresh 0 _ le_rfl (show 0 ≤ (P.hbed I b).w d 0 from hd.2 0)
  have hp' : ∀ᶠ n in uf.f, ∀ i, 0 ≤ reps p n i := by ultra at hp; exact hp
  let f := fun n i => if i = s n then 0 else reps p n i
  have fit : PoleFit f :=
    PoleFit.of_abs_le p.fit.width <| by
      filter_upwards [hp'] with n hn i
      unfold f
      split <;> simp [abs_of_nonneg (hn i), hn i]
  let q := HP.mk f fit
  have hq : 0 ≤ q := by
    unfold q
    ultra
    filter_upwards [hp'] with n hn i
    unfold f
    split <;> simp [hn i]
  have hqp : q ≤ p := by
    unfold q
    ultra
    filter_upwards [hp'] with n hn i
    unfold f
    split <;> simp [hn i]
  refine ⟨d - mark 0 q, hd, ⟨hd.1.sub (Bar.null_mark _ _ _), ?_⟩, ?_,
    sub_le_self _ (mark_nonneg.mpr hq), ?_⟩
  · intro j
    rw [Bed.w_sub, Bed.shift_mark]
    suffices Finsupp.single 0 ((P.hbed I b).pole q) j ≤ (P.hbed I b).w d j from sub_nonneg.mpr this
    rcases eq_or_ne 0 j with rfl|hj
    · rw [Finsupp.single_eq_same, ← hw]
      exact ok.pole_mono hqp
    · simpa [hj] using hd.2 j
  · simp
  · have dm := ((draw d).sub ((HP.draw_mk f fit).mark 0)).eventually
    rw [Packets.hbed_pole] at hw
    ultra at hw
    unfold Twist.rep
    filter_upwards [hw, dm] with n hn he
    constructor
    · simpa [f] using he (s n)
    · intro i hi
      unfold q
      rw [he, Bed.w_sub, Bed.shift_mark, Finsupp.single_eq_same, sub_eq_zero]
      simpa [f,hi] using (hn i).symm

variable {s : ∀ n, I n} {d e : HD I K}

/-- Total volume on the smaller twist is the designated-row volume. -/
theorem total (h : Spot P b s d e) (hb : ∀ j, 0 < b j) :
    ∀ᶠ n in uf.f, (∑ᶠ i, Raw.vol P b (e.rep n i)) = Raw.vol P b (d.rep n (s n)) := by
  filter_upwards [h.row] with n hn
  rw [← hn.1]
  exact finsum_eq_single _ _ (fun i hi => vol_zero hb (hn.2 i hi))

variable {E : ℕ → Point} {w : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer E uf.ultra w κ} {U : Raw P b T}

/-- Sections on the smaller twist are exactly single-row sections on the larger. -/
theorem mem_w (h : Spot P b s d e) (ok : U.OK) (x : U.ambient I) :
    x ∈ U.w e ↔ x ∈ U.w d ∧ ∀ᶠ ω in T.env, ∀ i ≠ s _, T.rep x ω i = 0 := by
  have he := ((draw e).high P b).mp h.lower
  rw [Raw.mem_w, Raw.mem_w, ← eventually_and]
  refine eventually_congr ?_
  filter_upwards [T.eventually_iff.mp h.row, T.eventually_iff.mp he] with ω hr hω
  constructor
  · intro h
    have hz (i) (hi : i ≠ s _) : T.rep x ω i = 0 := by
      simpa only [(ok.source _).zero 0 _ (hω i) (hr.2 i hi), Submodule.mem_bot] using h i
    refine ⟨?_, hz⟩
    intro i
    rcases eq_or_ne i (s _) with rfl|hi
    · simpa only [show reps e _ (s _) = reps d _ (s _) from hr.1] using h (s _)
    · rw [hz i hi]; exact zero_mem _
  · rintro ⟨h,hz⟩ i
    rcases eq_or_ne i (s _) with rfl|hi
    · simpa only [show reps e _ (s _) = reps d _ (s _) from hr.1] using h (s _)
    · rw [hz i hi]; exact zero_mem _


open scoped Topology

theorem length [∀ n, Finite (I n)]
    (h : Spot P b s d e) (ok : U.OK) (rate : ℝ≥0∞) (hr : rate ≠ ⊤)
    (hc : Tendsto (fun n => w n * ENNReal.ofReal (U.c n)) uf.f (𝓝 rate))
    {v : ℝ} (hv : Tendsto (fun n => Raw.vol P b (d.rep n (s n))) uf.f (𝓝 v)) :
    T.target.length (U.w e) = rate * ENNReal.ofReal v := by
  let : ∀ n, Fintype (I n) := fun n => Fintype.ofFinite _
  refine tendsto_nhds_unique (T.tendsto_lane_length (M := fun n (_ : I n) => U.M n)
    (fun n i => U.X n (e.rep n i))) ?_
  have eVol := ENNReal.tendsto_ofReal hv
  refine (ENNReal.Tendsto.mul hc (.inr ENNReal.ofReal_ne_top) eVol (.inr hr)).congr' ?_
  filter_upwards [((draw e).high P b).mp h.lower, h.row] with n hh hn
  rw [Finset.sum_eq_single_of_mem (s n) (Finset.mem_univ _)]
  · rw [ok.length _ _ (hh (s n)), ENNReal.ofReal_mul (ok.nonneg _),
      ← hn.1, mul_assoc]
  · intro i _ hi
    rw [(ok.source n).zero _ _ (hh i) (hn.2 i hi), Point.length_bot]

end Spot
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
open Filter
open scoped ENNReal

variable {I : Type} {E : I → Point} {u : Ultrafilter I} {w : I → ℝ≥0∞}
    {κ : I → Cardinal.{0}} (T : Transfer E u w κ)
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module (E i).R (X i)]

/-- A transferred submodule, of finite length in the target, is Stone. -/
theorem stone_sub_of_length
    (hk : ∀ᶠ i in u, Cardinal.mk (ℚ × (E i).M) ≤ κ i)
    (A : ∀ i, Submodule (E i).R (X i))
    (hf : T.target.length (T.submodule A) ≠ ⊤) : T.target.Stone (T.submodule A) := by
  let f := T.lin (fun i => (A i).subtype)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    simp [f, ← T.submodule_ker, T.submodule_bot]
  have he : f.range = T.submodule A := by simp [f, ← T.submodule_range]
  let e := (LinearEquiv.ofInjective f hi).trans (LinearEquiv.ofEq _ _ he)
  exact (T.full_of_length hk ((T.target.length_equiv e).trans_ne hf)).stone.of_bijective
    (T.target.equivar_linearMap e.symm.toLinearMap) e.symm.bijective

end OAI.NumberTheory.Langlands.BlochKato.TP.Point.Transfer
