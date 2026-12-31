module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalTransfer.Layer.SmoothRepresentatives
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Chart
import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Saturation
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing by a chart: return to representatives

We want exact support control of actual fields, yet
also want to pass smoothly and tamely between actual positions and labels.
We use exact injectivity and surjectivity on representative fibres at a
nondegenerate derivative (`SMRepOn.{inj_reps,surj_reps}`). To recognize
a smooth representative it suffices to do so after composing with the
chart (`SMRepOn.left_of_comp`). These tools let us work with a supplied
chart representative (e.g., involving an exact real flow).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

namespace HarmonicTransfer.PhysicalTransfer.Layer

noncomputable section

open Function Set Analysis.AsymptoticField Filter Topology
open scoped ContDiff FastVector

@[expose] public section

/-- A chart at every time, embedded through `slab 9.5`. -/
structure Image (Z : ℝ → R3 → R3) : Prop extends Pattern Z where
  deck : ∀ s, ∀ q ∈ slab 9.5, ∀ q' ∈ slab 9.5, Z s q = Z s q' ↔ Deck (q - q')
  det : ∀ s, ∀ q ∈ slab 9.5, (fderiv ℝ (Z s) q).det ≠ 0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth field with closed support in chart. -/
structure Print (Z : ℝ → R3 → R3) (r : ℝ) (u : ℝ → R3 → E) : Prop where
  smooth : ContDiff ℝ ∞ (uncurry u)
  support : ∀ s x, (s, x) ∈ tsupport (uncurry u) →
    ∃ q, |q 2| ≤ r ∧ (∀ j, |q j| ≤ 10) ∧ Z s q = x

/-- Push of a two-form (e.g. vorticity), closed. -/
structure VecPrint (Z : ℝ → R3 → R3) (r : ℝ) (f u : ℝ → R3 → R3) : Prop
    extends Print Z r u where
  formula : ∀ s, ∀ q ∈ slab 9.5, u s (Z s q) =
    (fderiv ℝ (Z s) q).det⁻¹ • (fderiv ℝ (Z s) q) (f s q)
  div : ∀ s x, coordDivergence (u s) x = 0

/-- Push of a scalar. -/
structure ScalPrint (Z : ℝ → R3 → R3) (r : ℝ) (f u : ℝ → R3 → ℝ) : Prop
    extends Print Z r u where
  formula : ∀ s, ∀ q ∈ slab 9.5, u s (Z s q) = f s q

section
variable [Scale]

/-- Suitable representatives of a Col chart. -/
structure ImageRep (a b : 𝓡) (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (Z : ℕ → ℝ → R3 → R3) : Prop where
  gap : a < b
  portal : Portal (Icc a b) Y
  rep : SV Z Y (Icc a b ×ˢ cslab 9.5)
  image : Ev i, Image (Z i)

/-- The smaller tube (in Col). -/
def tube (a b : 𝓡) (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Set (𝓡 × AsymptoticVector3) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Y p.1 '' cslab 8.5}

end

end

/-! ### Real fields, with closed support controlled

Push by composing with local chart inverses and extending by zero;
then Piola's identity proves exact divergence control.
-/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

public theorem Per.derivative {f : R3 → E} (h : Per f) : Per (fderiv ℝ f) := by
  intro q q' d
  have hp : Periodic f (q - q') := fun x => h _ _ (by rwa [add_sub_cancel_left])
  rw [← add_sub_cancel q' q, ← fderiv_comp_add_right, funext hp]

namespace Image

variable {Z : ℝ → R3 → R3} {r : ℝ}

private theorem descend (h : Image Z) (hr : r ≤ 9)
    {v : ℝ → R3 → E} (hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ slab 9.5))
    (hp : ∀ s, Per (v s))
    (hs : ∀ s q, v s q ≠ 0 → |q 2| ≤ r) :
    ∃ u, Print Z r u ∧ ∀ s, ∀ q ∈ slab 9.5, u s (Z s q) = v s q := by
  have hk : IsCompact {q : R3 | |q 2| ≤ r ∧ ∀ j, |q j| ≤ 10} :=
    compact_box.inter_left (s := {q : R3 | |q 2| ≤ r})
      (isClosed_le (by fun_prop) continuous_const)
  refine (exists_contDiff_extend_family isOpen_slab (by simp) h.smooth.contDiffOn (fun s q hq =>
      (mat_isInvertible.mpr (h.det s q hq)).injective)
    hv (fun s q hq q' hq' e => hp s q q' ((h.deck _ _ hq _ hq').mp e))
    hk (fun _ hq => (hq.1.trans hr).trans_lt (by norm_num)) ?_).imp ?_
  · intro s q _ ne
    have hrq := hs s q ne
    obtain ⟨q', d, b⟩ := Deck.reduce_ten (hrq.trans (hr.trans (by norm_num)))
    rw [d.level] at hrq
    exact ⟨q', ⟨hrq, b⟩, (h.per _ _ _ d).symm⟩
  · rintro u ⟨hu, eq, sup⟩
    refine ⟨⟨hu, fun s x hx => ?_⟩, eq⟩
    obtain ⟨q, ⟨hq, b⟩, e⟩ := sup hx
    exact ⟨q, hq, b, e⟩

/-- Print periodic ink (scalar). -/
public theorem scalar (h : Image Z) (hr : r ≤ 9)
    {f : ℝ → R3 → ℝ} (hf : Ink r f) :
    ∃ u, ScalPrint Z r f u := by
  obtain ⟨u, hu, eq⟩ := h.descend hr hf.smooth.contDiffOn hf.per hf.support
  exact ⟨u, hu, eq⟩

/-- Print periodic ink (divergence-free). -/
public theorem vector (h : Image Z) (hr : r ≤ 9)
    {f : ℝ → R3 → R3} (hf : Ink r f)
    (hd : ∀ s q, coordDivergence (f s) q = 0) : ∃ u, VecPrint Z r f u := by
  let J s := fderiv ℝ (Z s)
  let v s q := (J s q).det⁻¹ • J s q (f s q)
  have hj : ContDiff ℝ ∞ (uncurry J) :=
    ContDiff.fderiv (f := fun p => Z p.1)
      (h.smooth.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)
  have hv : ContDiffOn ℝ ∞ (uncurry v) (univ ×ˢ slab 9.5) :=
    ((contDiff_det.comp hj).contDiffOn.inv (fun _ hp => h.det _ _ hp.2)).smul
      (hj.clm_apply hf.smooth).contDiffOn
  have hp (s) : Per (v s) := by
    intro q q' d
    have hJ : J s q = J s q' := (h.per s).derivative _ _ d
    simp only [v, hJ, hf.per _ _ _ d]
  have hs (s q) (ne : v s q ≠ 0) : |q 2| ≤ r :=
    hf.support s q fun e => ne (by simp [v, e])
  obtain ⟨u, hu, eq⟩ := h.descend hr hv hp hs
  refine ⟨u, hu, eq, fun s x => ?_⟩
  have hZ : ContDiff ℝ 2 (Z s) :=
    (h.smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu' : Differentiable ℝ (u s) :=
    (hu.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine congrFun (coordDivergence_of_push isOpen_slab hZ (h.det s) hu' ?_ (eq s) (funext (hd s))) x
  intro z hz
  have hs : (s, z) ∈ tsupport (uncurry u) :=
    tsupport_comp_subset_preimage (f := Prod.mk s) (uncurry u) (by fun_prop) hz
  obtain ⟨q, bq, _, e⟩ := hu.support _ _ hs
  exact ⟨q, (bq.trans hr).trans_lt (by norm_num), e⟩

end Image

end

variable [Scale] {I : Set 𝓡} {Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {Z : ℕ → ℝ → R3 → R3}
variable {t a b : 𝓡}

/-! ### Slices -/

private abbrev yc (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) (x : CEu 3) : CEu 3 :=
  CEu.ofVc (Y t x.toVc)

private abbrev strip (c : 𝓡) : Set (CEu 3) := cslab c

variable {c : 𝓡} {q : CEu 3}

private theorem open_strip : IsOpen (strip c) := isOpen_cslab

private theorem Portal.vertical (h : Portal I Y) (ht : t ∈ I) (hq : q ∈ strip 10) :
    Bijective (fderiv 𝓡 (yc Y t) q) :=
  bijective_fderiv_of_det (h.det t ht q.toVc hq)

private theorem Portal.verticalWithin (h : Portal I Y) (ht : t ∈ I)
    (hq : q ∈ strip c) (hc : c ≤ 10) :
    Bijective (fderivWithin 𝓡 (yc Y t) (strip c) q) := by
  rw [fderivWithin_of_isOpen open_strip hq]
  exact h.vertical ht (cslab_mono hc hq)

private theorem slice (h : SV Z Y (I ×ˢ cslab c)) {s : ℕ → ℝ} (hs : Represents s t) (ht : t ∈ I) :
    SMRepOn (fun i => Z i (s i)) (yc Y t) (strip c) :=
  (SMRepOn.slice_snd (f := yc Y) h hs).mono fun _ hx => ⟨ht, hx⟩

/-! ### Obtaining good actual charts on every slice

Reduce inputs by periodicity to a fixed box. Their represented points belong
to the larger Col slab. This proves nonsingularity right away. To recognize
a collision, the two Col points must be related by a deck translation.
Choose *exact* real deck translations representing this difference, then
compare again using exact injectivity on representative fibres.
-/

public lemma capture_box {r : ℝ} {b d : 𝓡}
    (hr : Represents (fun _ => r) b) (hd : b < d) {q : ℕ → R3}
    (hq : Ev i, |q i 2| ≤ r ∧ (∀ j, |q i j| ≤ 10)) :
    ∃ p : CEu 3, p ∈ cslab d ∧ Represents q p := by
  obtain ⟨p, e⟩ := box_represents (hq.mono fun _ hi => hi.2)
  exact ⟨p, lt_of_le_of_lt ((Rep.ofEuclid e 2).abs.le hr (hq.mono fun _ hi => hi.1)) hd, e⟩

/-- For a periodic property to hold eventually on a whole slab,
it suffices to test on points representing Col points in a wider slab. -/
public lemma test_slab {r : ℝ} {b d : 𝓡}
    (hr : r ≤ 10) (hb : Represents (fun _ => r) b) (hd : b < d)
    {P : ℕ → R3 → Prop}
    (h : ∀ (q : ℕ → R3) (p : CEu 3), Represents q p → p ∈ cslab d → Ev i, P i (q i))
    (e : Ev i, ∀ q z, Deck (q - z) → P i z → P i q) :
    Ev i, ∀ q ∈ slab r, P i q := by
  have g : Ev i, ∀ q ∈ slab r, (∀ j, |q j| ≤ 10) → P i q := by
    refine holds_all.mpr fun q => holds_imp.mpr fun hq => holds_imp.mpr fun bq => ?_
    obtain ⟨p, hp, rp⟩ := capture_box hb hd ((hq.and bq).mono fun _ hi => ⟨le_of_lt hi.1, hi.2⟩)
    exact h q p rp hp
  filter_upwards [g, e] with i hi he q hq
  change |q 2| < r at hq
  obtain ⟨z, d, b⟩ := Deck.reduce_ten (hq.le.trans hr)
  rw [d.level] at hq
  exact he q z d (hi z hq b)

omit [Scale] in
private theorem Deck.trans {x y z : R3} (h : Deck (x - y)) (k : Deck (y - z)) :
    Deck (x - z) :=
  sub_add_sub_cancel x y z ▸ h.add k

omit [Scale] in
private theorem Deck.symm {x y : R3} (h : Deck (x - y)) : Deck (y - x) :=
  neg_sub x y ▸ h.neg

private theorem collision (hY : Portal I Y) (h : SV Z Y (I ×ˢ cslab 10))
    (hp : Ev i, Pattern (Z i)) {s : ℕ → ℝ} (hs : Represents s t) (ht : t ∈ I)
    {q' : CEu 3} {p p' : ℕ → R3}
    (rp : Represents p q) (rp' : Represents p' q') (hq : q ∈ strip 10) (hq' : q' ∈ strip 10)
    (e : Ev i, Z i (s i) (p i) = Z i (s i) (p' i)) :
    Ev i, Deck (p i - p' i) := by
  have hZ := slice h hs ht
  have he := (hZ.repOn hq rp).eq_of_eq (hZ.repOn hq' rp') e
  obtain ⟨d, rd, dd⟩ := ((hY.deck _ ht _ hq _ hq').mp he).rep
  have ru : Represents (d + p') q := by
    rw [← sub_add_cancel q q']
    exact rd.add rp'
  have eq := hZ.inj_reps hq (open_strip.uniqueDiffOn _ hq)
    (hY.verticalWithin ht hq le_rfl).injective rp ru (by
      internal i
      rw [e]
      exact (hp.per _ _ _ (by simpa using dd i)).symm)
  internal i
  rw [eq, Pi.add_apply, add_sub_cancel_right]
  exact dd i

private def Good (f : R3 → R3) (C : ℝ) : Prop :=
  ∀ p ∈ slab 9.5, ‖f p‖ ≤ C ∧ (fderiv ℝ f p).det ≠ 0 ∧
    ∀ p' ∈ slab 9.5, f p = f p' → Deck (p - p')

private theorem good_big (hY : Portal I Y) (h : SV Z Y (I ×ˢ cslab 10))
    (hp : Ev i, Pattern (Z i)) {s : ℕ → ℝ} (hs : Represents s t) (ht : t ∈ I)
    {k : ℕ → ℕ} (hk : ∀ n, Ev i, n ≤ k i) :
    Ev i, Good (Z i (s i)) (scalePower (k i) i) := by
  unfold Good
  apply test_slab (by norm_num) (Represents.ofScientific ..) (show (9.5 : 𝓡) < 10 by norm_num)
  · intro p q rp hq
    have hZ := slice h hs ht
    refine holds_and.mpr ⟨?_, holds_and.mpr ⟨?_, ?_⟩⟩
    · obtain ⟨a, ha⟩ := polyGrowth_iff_le_scalePower.mp (hZ.repOn hq rp).poly
      obtain ⟨n, hn⟩ := exists_nat_ge a
      have hkn := hk n
      internal i [ha, hkn]
      exact ha.trans (scalePower_mono (hn.trans (by exact_mod_cast hkn)) i)
    · exact (hZ.inj_fderiv hq (open_strip.uniqueDiffOn _ hq)
        (hY.verticalWithin ht hq le_rfl).injective rp).mono
          fun _ hi => mat_isInvertible.mp (clm_isInvertible hi)
    · apply test_slab (by norm_num) (Represents.ofScientific ..) (show (9.5 : 𝓡) < 10 by norm_num)
      · intro p' q' rp' hq'
        exact holds_imp.mpr (collision hY h hp hs ht rp rp' hq hq')
      · exact hp.mono fun _ hi _ _ d old e =>
          (old (e.trans (hi.per _ _ _ d))).trans d.symm
  · internal i [hp]
    intro x y d
    rw [hp.per _ _ _ d, (hp.per _).derivative _ _ d]
    exact fun ⟨hb, hd, old⟩ => ⟨hb, hd, fun _ hp e => d.trans (old _ hp e)⟩

/-- Descend the cost from arbitrary unbounded exponents by underspill. -/
private theorem good (hY : Portal I Y) (h : SV Z Y (I ×ˢ cslab 10))
    (hp : Ev i, Pattern (Z i)) {A B : ℕ → ℝ}
    (ha : Represents A a) (hb : Represents B b) (hab : Icc a b ⊆ I) :
    ∃ d : ℝ, Ev i, ∀ s ∈ Icc (A i) (B i), Good (Z i s) (scalePower d i) := by
  let P (i k : ℕ) := ∀ s ∈ Icc (A i) (B i), Good (Z i s) (scalePower k i)
  by_contra hn
  obtain ⟨k, hk, bad⟩ := overspill (NClosed.ev fun i k => ¬ P i k)
    (fun n => holds_not.mpr (not_exists.mp hn _))
  exact holds_not.mp bad (test_Icc ha hb fun _ _ hs ht _ => good_big hY h hp hs (hab ht) hk)

/-! ### Globalization: smoothly clip time -/

omit [Scale] in
private theorem clip {l a b r : ℝ} (hl : l < a) (hab : a < b) (hr : b < r) :
    ∃ f, ContDiff ℝ ∞ f ∧ EqOn f id (Ioo a b) ∧ ∀ x, f x ∈ Icc l r := by
  let m := (a + b) / 2
  let p : ContDiffBump m := ⟨(b - a) / 2, min (m - l) (r - m), half_pos (sub_pos.mpr hab), by
    dsimp [m]; exact lt_min (by linarith) (by linarith)⟩
  refine ⟨fun x => p x • x + (1 - p x) • a,
    (p.contDiff.smul contDiff_id).add ((contDiff_const.sub p.contDiff).smul contDiff_const),
    ?_, fun x => ?_⟩
  · intro x hx
    replace hx := Ioo_subset_Icc_self hx
    rw [Real.Icc_eq_closedBall] at hx
    simp [p.one_of_mem_closedBall hx]
  · have ha : a ∈ Icc l r := ⟨hl.le, (hab.trans hr).le⟩
    by_cases h : p x = 0
    · simpa [h] using ha
    · refine convex_Icc l r ?_ ha p.nonneg (sub_nonneg.mpr p.le_one) (add_sub_cancel _ _)
      replace h : x ∈ support (p : ℝ → ℝ) := h
      rw [p.support_eq, Real.ball_eq_Ioo] at h
      refine Icc_subset_Icc ?_ ?_ (Ioo_subset_Icc_self h)
      · exact le_sub_comm.mp (min_le_left ..)
      · exact le_sub_iff_add_le'.mp (min_le_right ..)

/-- Shrink both time and slab a little; obtain a global smooth representative
that is a good chart at every time (eventually), even with a polynomial bound
on its image. -/
public theorem Portal.globalize {lo hi : 𝓡} (hY : Portal (Ioo lo hi) Y)
    (hab : a < b) (hI : Icc a b ⊆ Ioo lo hi)
    (h : SV Z Y (Ioo lo hi ×ˢ cslab 10)) (hp : Ev i, Pattern (Z i)) :
    ∃ Z', ImageRep a b Y Z' ∧
      ∃ d : ℝ, Ev i, ∀ s, ∀ q ∈ slab 9.5, ‖Z' i s q‖ ≤ scalePower d i := by
  obtain ⟨l, hlo, hla⟩ := exists_between (hI (left_mem_Icc.mpr hab.le)).1
  obtain ⟨r, hbr, hhi⟩ := exists_between (hI (right_mem_Icc.mpr hab.le)).2
  obtain ⟨x, hlx, hxa⟩ := exists_between hla
  obtain ⟨y, hby, hyr⟩ := exists_between hbr
  obtain ⟨L, hL⟩ := exists_represents l
  obtain ⟨R, hR⟩ := exists_represents r
  obtain ⟨C, hC⟩ := exists_represents x
  obtain ⟨D, hD⟩ := exists_represents y
  obtain ⟨d, hd⟩ := good hY h hp hL hR (fun _ hz => ⟨hlo.trans_le hz.1, hz.2.trans_lt hhi⟩)
  obtain ⟨f, hf⟩ := holds_exists.mp <| ((hL.lt hC hlx).and
    ((hC.lt hD ((hxa.trans hab).trans hby)).and (hD.lt hR hyr))).mono
    (fun _ hi => clip hi.1 hi.2.1 hi.2.2)
  refine ⟨(fun i s => Z i (f i s)), ⟨hab, ?_, ?_, ?_⟩, d, ?_⟩
  · exact ⟨hY.regular.mono (prod_mono_left hI),
      fun _ ht => hY.deck _ (hI ht), fun _ ht => hY.det _ (hI ht)⟩
  · refine (h.mono (prod_mono hI (cslab_mono (by norm_num)))).congr_represents ?_
    rintro p ⟨s, q⟩ hq hr
    have hc := hC.lt hr.fst (hxa.trans_le hq.1.1)
    have hd := hr.fst.lt hD (hq.1.2.trans_lt hby)
    internal i [hf, hc, hd]
    have ho : (p i).1 ∈ Ioo (C i) (D i) := ⟨hc, hd⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ho)] with p hp
    change Z i (f i p.1) p.2 = _
    rw [hf.2.1 hp]
    rfl
  · internal i
    refine ⟨⟨hp.smooth.comp ((hf.1.comp contDiff_fst).prodMk contDiff_snd),
      fun _ => hp.per _⟩, ?_, fun s q hq => (hd _ (hf.2.2 s) _ hq).2.1⟩
    intro s q hq q' hq'
    exact ⟨(hd _ (hf.2.2 s) _ hq).2.2 _ hq', hp.per _ _ _⟩
  · internal i
    exact fun s q hq => (hd _ (hf.2.2 s) _ hq).1

/-! ### Access on the tube -/

namespace ImageRep

/-- Any representative of an image point comes from a representative
of the preimage. -/
public theorem cover (h : ImageRep a b Y Z)
    {s : ℕ → ℝ} {x : ℕ → R3} (hs : Represents s t) (ht : t ∈ Icc a b)
    {q : AsymptoticVector3} (hq : q ∈ cslab 9.5) (hx : Represents x (CEu.ofVc (Y t q))) :
    ∃ p, Represents p (CEu.ofVc q) ∧ Ev i, Z i (s i) (p i) = x i :=
  (slice h.rep hs ht).surj_reps hq (open_strip.uniqueDiffOn (CEu.ofVc q) hq)
    (h.portal.verticalWithin ht hq (by norm_num)).surjective hx

private abbrev S (a b c : 𝓡) := Icc a b ×ˢ strip c

private theorem verticalUnique (t : 𝓡) : UniqueDiffOn 𝓡 (Prod.mk t ⁻¹' S a b c) := by
  apply IsOpen.uniqueDiffOn
  exact isOpen_iff_mem_nhds.mpr (fun _ hx =>
    mem_of_superset (open_strip.mem_nhds hx.2) fun _ hh => ⟨hx.1, hh⟩)

private theorem rep' (h : ImageRep a b Y Z) (hc : c ≤ 9.5) :
    SMRepOn (fun i => uncurry (Z i)) (uncurry (yc Y)) (S a b c) :=
  h.rep.mono (prod_mono_right (cslab_mono hc))

private theorem verticalDiff (h : ImageRep a b Y Z) (hc : c ≤ 9.5)
    (p) (hp : p ∈ S a b c) :
    DifferentiableAt 𝓡 (yc Y p.1) p.2 :=
  (slice (h.rep' hc) (represents_reprSeq p.1) hp.1).regOn.diff.differentiableAt
    (open_strip.mem_nhds hp.2)

public theorem det (h : ImageRep a b Y Z) (hc : c ≤ 9.5) :
    SS (fun i s q => (fderiv ℝ (Z i s) q).det)
      (fun s q => (jacobianWithin univ (Y s) q).det) (Icc a b ×ˢ cslab c) :=
  (h.rep' hc).det_snd verticalUnique (h.verticalDiff hc)

/-! ### Recognizing smooth representatives via composition -/

private abbrev region (a b : 𝓡) (Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (c : 𝓡) : Set (𝓡 × CEu 3) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ yc Y p.1 '' strip c}

section descent

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X (fun _ => E)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
    {u : ℕ → ℝ → R3 → E} {v : 𝓡 → CEu 3 → X} {r : ℝ}

private theorem descend (h : ImageRep a b Y Z) (hc : c ≤ 9.5)
    (hu : SMRepOn (fun i p => u i p.1 (Z i p.1 p.2))
      (fun p => v p.1 (yc Y p.1 p.2)) (S a b c)) :
    SMRepOn (fun i => uncurry (u i)) (uncurry v) (region a b Y c) := by
  have hs : UniqueDiffOn 𝓡 (S a b c) :=
    (col_uniqueDiffOn_Icc h.gap).prod open_strip.uniqueDiffOn
  refine ((SMRepOn.id.fst.prodMk (h.rep' hc)).left_of_comp
    (g := fun i => uncurry (u i)) (v := uncurry v) hs ?_ hu).mono ?_
  · rintro ⟨s, q⟩ hp
    exact injective_fderivWithin_fiber (hs _ hp) ((h.rep' hc).regOn.diff _ hp)
      (mem_of_superset (open_strip.mem_nhds hp.2) fun _ hq => ⟨hp.1, hq⟩)
      (h.portal.vertical hp.1 (cslab_mono (hc.trans (by norm_num)) hp.2)).injective
  · rintro p ⟨ht, q, hq, e⟩
    exact ⟨(p.1, q), ⟨ht, hq⟩, Prod.ext rfl e⟩

/-- Extend to the complement. Off the Col image a representative cannot
remain in the closed support of the real push, since then it would itself
come from a bounded (therefore moderate) sequence of preimages. -/
private theorem extend (h : ImageRep a b Y Z) (hr : r ≤ 9)
    (hp : Ev i, Print (Z i) r (u i))
    (hu : SMRepOn (fun i => uncurry (u i)) (uncurry v) (region a b Y 9.5))
    (hs : ∀ s ∈ Icc a b, ∀ x, v s x ≠ 0 → x ∈ yc Y s '' strip 9.5) :
    SMRepOn (fun i => uncurry (u i)) (uncurry v) (Icc a b ×ˢ univ) := by
  refine hu.cover ((SMRepOn.zero.congr ?_).congr_represents ?_)
  · rintro ⟨s, x⟩ ⟨⟨ht, _⟩, hx⟩
    exact by_contra fun e => hx ⟨ht, hs s ht x e⟩
  rintro p ⟨s, x⟩ ⟨⟨ht, _⟩, hx⟩ rp
  suffices hv : Ev i, p i ∉ tsupport (uncurry (u i)) from
    hv.mono fun _ => notMem_tsupport_iff_eventuallyEq.mp
  refine holds_not.mpr fun bad => ?_
  obtain ⟨q, hq⟩ := holds_exists.mp ((hp.and bad).mono fun _ h => h.1.support _ _ h.2)
  obtain ⟨y, hy, ry⟩ := capture_box (Represents.natCast 9) (show _ < (9.5 : 𝓡) by norm_num)
    (hq.mono fun _ h => ⟨h.1.trans hr, h.2.1⟩)
  exact hx ⟨ht, y, hy, ((slice h.rep rp.fst ht).repOn hy ry).eq_of_eq rp.snd
    (hq.mono fun _ h => h.2.2)⟩

private theorem descend_eq (h : ImageRep a b Y Z) (hc : c ≤ 9.5)
    {f : ℕ → ℝ × R3 → E}
    (hf : SMRepOn f (fun p => v p.1 (yc Y p.1 p.2)) (S a b c))
    (he : Ev i, ∀ s, ∀ q ∈ slab 9.5, u i s (Z i s q) = f i (s, q)) :
    SMRepOn (fun i => uncurry (u i)) (uncurry v) (region a b Y c) := by
  refine h.descend hc (hf.congr_represents ?_)
  intro p z hz rp
  have hp := represents_slab rp.snd (cslab_mono hc hz.2)
  internal i
  filter_upwards [continuousAt_snd.preimage_mem_nhds (isOpen_slab.mem_nhds hp)] with p hp
  exact he _ _ hp

end descent

/-! ### Push -/

private theorem draw_cancel (Y v : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) (h : (jacobianWithin univ Y x).det ≠ 0) :
    v (Y x) = (jacobianWithin univ Y x).det⁻¹ • fderiv 𝓡 Y x (draw Y v x) := by
  rw [← fderivWithin_univ]
  change _ = _ • dirDerivWithin univ _ Y x
  rw [← jacobianWithin_mulVec, draw, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, inv_smul_smul₀ h]

private theorem vec (h : ImageRep a b Y Z) (hc : c ≤ 9.5)
    {r : ℝ} {f u : ℕ → ℝ → R3 → R3} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hu : Ev i, VecPrint (Z i) r (f i) (u i))
    (hf : SV f (fun s => draw (Y s) (v s)) (Icc a b ×ˢ cslab c)) :
    SMRepOn (fun i => uncurry (u i)) (uncurry (yc v)) (region a b Y c) := by
  have hv := (h.rep' hc).fderiv_snd verticalUnique (h.verticalDiff hc) hf
  have hd (p) (hp : p ∈ S a b c) : (jacobianWithin univ (Y p.1) p.2.toVc).det ≠ 0 :=
    h.portal.det _ hp.1 _ (cslab_mono (hc.trans (by norm_num)) hp.2)
  refine h.descend_eq hc ((((h.det hc).inv hd).smul hv).congr ?_) (hu.mono fun _ h => h.formula)
  intro p hp
  exact draw_cancel _ _ _ (hd _ hp)

variable (h : ImageRep a b Y Z) {r : ℝ}
include h

/-- Vector print is a smooth representative (global in space). -/
public theorem vec_rep
    {f u : ℕ → ℝ → R3 → R3} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hr : r ≤ 9) (hu : Ev i, VecPrint (Z i) r (f i) (u i))
    (hf : SV f (fun s => draw (Y s) (v s)) (Icc a b ×ˢ cslab 9.5))
    (hs : ∀ s ∈ Icc a b, ∀ x, v s x ≠ 0 → x ∈ Y s '' cslab 9.5) :
    SV u v (Icc a b ×ˢ univ) :=
  h.extend hr (hu.mono fun _ h => h.toPrint) (h.vec le_rfl hu hf) hs

/-- Scalar print is a smooth representative (global in space). -/
public theorem scal_rep
    {f u : ℕ → ℝ → R3 → ℝ} {v : 𝓡 → AsymptoticVector3 → 𝓡}
    (hr : r ≤ 9) (hu : Ev i, ScalPrint (Z i) r (f i) (u i))
    (hf : SS f (fun s q => v s (Y s q)) (Icc a b ×ˢ cslab 9.5))
    (hs : ∀ s ∈ Icc a b, ∀ x, v s x ≠ 0 → x ∈ Y s '' cslab 9.5) :
    SS u v (Icc a b ×ˢ univ) :=
  h.extend hr (hu.mono fun _ h => h.toPrint)
    (h.descend_eq le_rfl hf (hu.mono fun _ h => h.formula)) hs

/-- Vector print is a smooth representative (inner tube). -/
public theorem vec_rep_tube
    {f u : ℕ → ℝ → R3 → R3} {v : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hu : Ev i, VecPrint (Z i) r (f i) (u i))
    (hf : SV f (fun s => draw (Y s) (v s)) (Icc a b ×ˢ cslab 8.5)) :
    SV u v (tube a b Y) :=
  h.vec (by norm_num) hu hf

end ImageRep
end
end HarmonicTransfer.PhysicalTransfer.Layer

end OAI.MathematicalPhysics.NavierStokes
