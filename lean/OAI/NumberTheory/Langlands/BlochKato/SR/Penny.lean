module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Bell
public import OAI.NumberTheory.Langlands.BlochKato.SR.Red
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quiet bells on compact pitch sets

Onset deficits are small for all temperatures in the test
range: we can saturate at one upper temperature,
then compare at word level by the mixed inequality.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

namespace Arena
variable (A : Arena T) (o : Bool) (i : T.I)

abbrev perchBell (τ) :=
  T.ins i (.start (T.bell o)) (A.rep i (A.g.o T.nil)) (ballQ τ)

abbrev hearBell (z) (s : ℝ) (τ) :=
  (T.view o i).rel.J (A.perchBell o i τ) (s • T.toll o i (T.record i z)) z

abbrev chink (τ z s) :=
  s - (A.hearBell o i z s (τ-1) - A.hearBell o i z s τ)

abbrev chordLen (τ) := dist (A.perchBell o i (τ-1)) (A.perchBell o i τ)

variable (r : T.Running) (t : (T.toll o).Strength 1)
include r t

lemma chink_abs (τ z) {s} (hs : 0 ≤ s) :
    |A.chink o i τ z s| ≤ s + A.chordLen o i τ * s := by
  have := (r.sound o i).cone
  unfold chink hearBell
  refine (abs_sub _ _).trans (add_le_add (abs_of_nonneg hs).le
    (((r.rel o i).1.J_lip ..).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)))
  rw [Tone.state_smul _ (t.good ..) hs,dist_dilate_zero _ hs]
  refine mul_le_of_le_one_right hs (le_of_sq_le_sq ?_ zero_le_one)
  rw [one_pow]; exact (t.norm ..).le

lemma chink_compare (τ z) {s} (hs : 0 ≤ s) (le : s ≤ T.d) :
    A.chink o i τ z s ≤ A.chink o i τ z T.d + |A.chordLen o i τ - 1| * T.d := by
  have := (r.sound o i).cone
  have d := r.d_pos.le
  have p := sub_nonneg.mpr le
  have e : A.chink o i τ z s - A.chink o i τ z T.d + (T.d-s) ≤
      A.chordLen o i τ * (T.d-s) := by
    let w := T.toll o i (T.record i z)
    refine le_trans ?_ (le_trans (le_abs_self _) (((r.rel o i).1.J_mixed _ _
      (T.d • w) (s • w) z).trans (mul_le_mul_of_nonneg_left ?_ dist_nonneg)))
    · unfold chink hearBell w; linarith
    rw [Tone.state_smul _ (t.good ..) d,Tone.state_smul _ (t.good ..) hs,
      dist_dilate_dilate _ d hs, abs_of_nonneg p]
    refine mul_le_of_le_one_right p (le_of_sq_le_sq ?_ zero_le_one)
    rw [one_pow]; exact (t.norm ..).le
  linarith [mul_le_mul (le_abs_self (A.chordLen o i τ - 1))
    (sub_le_self T.d hs) p (abs_nonneg _)]

end Arena

namespace Sky.Ignited
variable {Y : Sky T} (h : Y.Ignited) (o : Bool)
include h

lemma perch_close (τ) :
    (Y.forest.frame _).Close Y.V (Y.perchBell o τ)
      (fun i => (Y.A i.1).perchBell o i.2 τ) :=
  h.toStable.close (h.crown.ins _ _ (h.crown.origin _)) (fun p => (h.arena p).ins ..)

lemma chordLen (τ) :
    Tendsto (fun i => (Y.A i.1).chordLen o i.2 τ) Y.V.f (𝓝 1) := by
  have k := h.toStable.forest
  have d : dist (Y.perchBell o (τ-1)) (Y.perchBell o τ) = 1 := by
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [perchBell,perchBell,k.law.split_dist,dist_self,h.bell_mass]; ring
  rw [←d]
  refine ((k.metric _).metric _ _).congr_dist ?_
  have e := (show Tendsto _ _ _ from h.perch_close o (τ-1)).add (h.perch_close o τ)
  rw [add_zero] at e
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_dist_dist_le ..) e

lemma chink_cap (τ) :
    ∀ᶠ i in Y.V.f, ∀ z s, 0 ≤ s → s ≤ T.d →
      |(Y.A i.1).chink o i.2 τ z s| ≤ 3*T.d := by
  filter_upwards [(h.chordLen o τ).eventually_le_const (show (1:ℝ)<2 by norm_num)]
    with i l
  intro z s p le
  exact ((Y.A i.1).chink_abs _ _ h.run (h.toll_strength _ h.run.colors) _ _ p).trans
    (by linarith [mul_le_mul_of_nonneg_right l p])


lemma chink_limit {w : Y.Spot} {z} (hz : Y.Sees w z) (τ) :
    let g := fun t => Y.direct o w (T.toll o) T.d (Y.perchBell o t)
    Tendsto (fun j => (Y.A j.1.1).chink o j.1.2 τ j.2 T.d) w.f
      (𝓝 (T.d - (g (τ-1)-g τ))) := by
  have k := h.berth o hz
  have c (t) : ((Y.berth o w).forest.frame _).Close w.u (Y.perchBell o t)
      (fun j => (Y.A j.1.1).perchBell o j.1.2 t) :=
    (show Tendsto _ _ _ from h.perch_close o t).comp w.fst
  exact (k.watch.reads_close (k.timber.metric _)
    (h.calm _ _ (h.toll_strength o h.run.colors) h.run.d_pos.le)
    (c τ) (c (τ-1))).const_sub _

variable [Hearing] [Compression]


omit h [Hearing] [Compression] in
lemma compact_tail {I X : Type} {U : UFrame I} {Ω : I → Type}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    [TopologicalSpace X] {L : Set X} {f : Sigma Ω → X} {P : Sigma Ω → Prop}
    (hc : IsCompact L)
    (b : ∀ z ∈ L, ∀ w : U.Spot μ, Tendsto f w.f (𝓝 z) → ∀ᶠ j in w.f, P j) :
    ∀ᶠ j in U.tail μ, f j ∈ L → P j := by
  refine UFrame.tail_iff_spot.mpr fun w => ?_
  rcases w.val.mem_or_compl_mem {j | f j ∈ L} with a|a
  · obtain ⟨z,c,t⟩ := hc.ultrafilter_le_nhds (w.val.map f) (le_principal_iff.mpr a)
    exact (b z c w t).mono fun _ p _ => p
  · exact (show ∀ᶠ j in w.f, f j ∉ L from a).mono fun _ e h => (e h).elim

lemma hush {L : Set T.music.Time} (hc : IsCompact L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ τ in atTop,
      ∀ᶠ j in Y.V.tail (fun i => TimeGroup.kappa (T.Gr i.2)),
        T.blur j.1.2 j.2 ∈ L →
          ∀ s, 0 ≤ s → s ≤ T.d →
            (Y.A j.1.1).chink o j.1.2 τ j.2 s ≤ ε := by
  filter_upwards [h.quiet o h.run.colors hc (half_pos he)] with τ quiet
  refine compact_tail hc (fun z c w hz => ?_)
  have d := h.toll_strength o h.run.colors
  have u := (h.chink_limit o hz τ).add ((((h.chordLen o τ).comp w.fst).sub_const 1).abs.mul_const T.d)
  rw [sub_self,abs_zero,zero_mul,add_zero] at u
  filter_upwards [u.eventually_le_const ((quiet z c w hz).trans_lt (half_lt_self he))] with j b
  exact fun _ p q => ((Y.A j.1.1).chink_compare o j.1.2 h.run d τ j.2 p q).trans b

end Sky.Ignited
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Vacancy estimate for the private meter

Apply quietness to the private loss. At a compact set of scores,
all private temperatures between zero and the deck temperature
are treated at once. We then integrate; the outer tails suffice
without a separate measurability requirement here.

-/


namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.Filter
open scoped Topology

open _root_.MeasureTheory EN Lab Cal
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K}
  {T : Screen B S} {a : T.R}

private lemma bill_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {D : Set X} {A M δ : ℝ}
    (mass : μ.real Set.univ = A)
    (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (cap : ∀ x, |f x| ≤ M)
    (small : ∀ᵐ x ∂μ, x ∉ D → f x ≤ δ) :
    ∫ x, f x ∂μ ∈ Set.Icc (-(M*A)) (δ*A + M*μ.real D) := by
  classical
  subst A
  constructor
  · rw [neg_le]
    refine (neg_le_abs _).trans ?_
    rw [←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall cap)
  by_cases i : Integrable f μ
  swap
  · rw [integral_undef i]; positivity
  have b := measurableSet_toMeasurable μ D
  have j := (integrable_const (μ := μ) M).indicator b
  refine le_trans (integral_mono_ae i ((integrable_const δ).add j)
    (small.mono fun x h => ?_)) ?_
  · rw [Pi.add_apply]
    by_cases p : x ∈ toMeasurable μ D
    · rw [Set.indicator_of_mem p]
      exact (le_abs_self _).trans ((cap x).trans (le_add_of_nonneg_left hd))
    rw [Set.indicator_of_notMem p,add_zero]
    exact h (fun t => p (subset_toMeasurable μ D t))
  rw [integral_add' (integrable_const δ) j,integral_const,integral_indicator b,
    setIntegral_const]
  simp [measureReal_def,mul_comm]

private lemma mean_tiny
    {I J : Type} {U : UFrame I} {V : UFrame J} {X : I × J → Type}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)}
    (finite : ∀ i, IsFiniteMeasure (μ i)) {f : ∀ i, X i → ℝ} {D : ∀ i, Set (X i)}
    {A M δ ε : ℝ} (hm : 0 ≤ M) (hd : 0 ≤ δ) (low : δ*A < ε)
    (mass : ∀ i, (μ i).real Set.univ = A)
    (sparse : Tendsto (fun i => μ i (D i)) (U.prod V).f (𝓝 0))
    (cap : ∀ᶠ i in (U.prod V).f, ∀ x, |f i x| ≤ M)
    (small : ∀ i, ∀ᵐ x ∂(μ i), x ∉ D i → f i x ≤ δ) :
    ∀ᶠ i in U.f, V.mean (fun j => μ (i,j)) (fun j => f (i,j)) ≤ ε := by
  have := finite
  have p : ∀ᶠ i in (U.prod V).f, ∫ x, f i x ∂(μ i) ∈ Set.Icc (-(M*A)) ε := by
    have l := (((ENNReal.tendsto_toReal (by simp)).comp sparse).const_mul M).const_add (δ*A)
    rw [ENNReal.toReal_zero,mul_zero,add_zero] at l
    filter_upwards [cap,l.eventually_le_const low] with i b e
    exact Set.Icc_subset_Icc_right e (bill_bound (mass i) hm hd b (small i))
  filter_upwards [U.eventually_prod.mp p] with i b
  obtain ⟨x,h,e⟩ := isCompact_Icc.ultrafilter_le_nhds'
    (V.ultra.map (fun j => ∫ x, f (i,j) x ∂(μ (i,j)))) b
  exact le_trans (UFrame.mean_eq e).le h.2

namespace Duet
variable (s : Duet T) (r : T.Running) (k : (T.toll s.o).Strength 1)

private lemma takeBell (i g) (t : ℝ) :
    t • s.poster.leg i g =
      Tone.pull (T.pack i (.start (T.bell s.o))) (t • T.toll s.o i g) := by
  let p := T.pack i (.start (T.bell s.o))
  have e (x : T.plus i T.nil) :
      (T.socket i (.refl _) (T.peal s.o i g)).read (p x) = s.read i g x := by
    obtain ⟨y,rfl⟩ := p.symm.toEquiv.surjective x
    rw [show p (p.symm.toEquiv y) = y from p.toEquiv.apply_symm_apply y]
    exact add_comm ..
  funext x y
  change t * Tone.single (A := (T.plus i T.nil).lab) (s.read i g) 1 x y =
    t * T.toll s.o i g (p x) (p y)
  unfold Screen.toll Screen.fire Tone.single
  rw [e,e]

include r k

private lemma hears (j i z τ) :
    s.onset j i z τ = s.A.hearBell s.o i z ((s.h.pod j).f (T.blur i z)) τ := by
  have := (r.sound s.o i).cone
  unfold onset
  rw [s.takeBell]
  exact (r.rel s.o i).1.J_pull _ _ ((k.good ..).smul ((s.h.pod j).tile.nonneg _)) _

lemma deficit_chink (j) :
    s.deficit j = T.U.mean (fun i => (s.A.light i).clockSlot (s.h.pod j).coat)
      (fun i z => s.A.chink s.o i s.τ z ((s.h.pod j).f (T.blur i z))) := by
  simp only [deficit,hears s r k]

end Duet

namespace Sky.Ignited
variable [Hearing] [Compression] {Y : Sky T} (h : Y.Ignited) (o : Bool)
include h

private lemma pod (j : Pod T.music false (refrain T.d)) {ε} (he : 0 < ε) :
    ∀ᶠ τ in atTop, ∀ᶠ p in Y.U.f,
      T.U.mean (fun i => ((Y.A p).light i).clockSlot j.coat)
        (fun i z => (Y.A p).chink o i τ z (j.f (T.blur i z))) ≤ ε := by
  have c := j.coat.area_pos
  have d := h.run.d_pos
  have hi z : j.f z ≤ T.d := by
    have b := j.cover z
    simp [air,refrain] at b
    linarith
  let δ := ε/2/j.coat.area
  have hd : 0 < δ := by unfold δ; positivity
  let L : Set T.music.Time := {x | x.toAdd ∈ Set.Icc j.coat.lo j.coat.hi} ×ˢ Set.univ
  have cl : IsCompact L :=
    (isCompact_Icc (a := j.coat.lo) (b := j.coat.hi)).prod isCompact_univ
  filter_upwards [h.hush o cl hd] with τ hush
  let D := fun i : ℕ × T.I => {z | ¬(T.blur i.2 z ∈ L →
    ∀ s, 0 ≤ s → s ≤ T.d → (Y.A i.1).chink o i.2 τ z s ≤ δ)}
  refine mean_tiny (D := D)
    (μ := fun i => ((Y.A i.1).light i.2).clockSlot j.coat)
    (f := fun i z => (Y.A i.1).chink o i.2 τ z (j.f (T.blur i.2 z)))
    (M := 3*T.d) (A := j.coat.area) ?_ (by positivity) hd.le ?_ ?_ ?_ ?_ ?_
  · intro i; exact ⟨by rw [Lightbox.clockSlot_univ]; simp⟩
  · exact (div_mul_cancel₀ _ c.ne').trans_lt (half_lt_self he)
  · intro i
    rw [measureReal_def,Lightbox.clockSlot_univ,ENNReal.toReal_ofReal c.le]
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (UFrame.eventually_tail.mp hush) (fun _ => bot_le)
      (fun i => Measure.restrict_le_self (D i))
  · exact (h.chink_cap o τ).mono fun _ b z => b z _ (j.tile.nonneg _) (hi _)
  intro i
  exact (ae_restrict_mem (((Y.A i.1).light i.2).meas_times j.coat)).mono fun z hz good =>
    (not_not.mp good) ⟨⟨hz.1.1.le,hz.1.2.le⟩,trivial⟩ _ (j.tile.nonneg _) (hi _)

theorem pocket : Y.Private := by
  intro o d ε he
  suffices z : ∀ᶠ τ in atTop, ∀ j : d.I, ∀ᶠ p in Y.U.f,
      Duet.deficit ⟨Y.A p,o,d,τ⟩ j ≤ ε by
    obtain ⟨τ,w⟩ := z.exists
    refine ⟨τ,?_⟩
    change ∀ᶠ p in Y.U.f, ∀ j : d.I, Duet.deficit ⟨Y.A p,o,d,τ⟩ j ≤ ε
    exact eventually_all.mpr w
  refine eventually_all.mpr fun j => (h.pod o (d.pod j) he).mono fun τ b =>
    b.mono fun p g => le_trans
      (Duet.deficit_chink ⟨Y.A p,o,d,τ⟩ h.run (h.toll_strength o h.run.colors) j).le g

end Sky.Ignited
end OAI.NumberTheory.Langlands.BlochKato.SR

/-!
# Finishing the sky

Feed the activation endpoint of Red back into Azure,
ignite the marker charts, obtain private quietness,
feed this back to Red for tightness.
Choose ladder parameters before applying to a particular sky.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal

theorem curtains [Hearing] [Compression] (red : Red) (blue : Blue) : Finale := by
  intro K _ _ _ n m B S k hk ε he
  have kk : (1:ℝ) ≤ k := by exact_mod_cast Nat.le_trans (by decide) hk
  obtain ⟨t,many⟩ := exists_nat_gt (((k:ℝ)/2)/ε)
  have a : (k:ℝ)/2 ≤ ε*t := ((div_lt_iff₀' he).mp many).le
  refine ⟨ε,B.d*t,he,le_rfl,?_⟩
  intro T Y g top
  have h : Y.Ignited := ⟨g,blue g,(red g).1⟩
  let R : Rotor T := ⟨t,h.run.colors,top⟩
  exact ⟨(red g).2 h.pocket,_,_,⟨h.ride⟩,h.mirror,(h.balcony false).projection,
    h.warmth,h.color false R kk he a,h.color true R kk he a⟩

end OAI.NumberTheory.Langlands.BlochKato.SR
