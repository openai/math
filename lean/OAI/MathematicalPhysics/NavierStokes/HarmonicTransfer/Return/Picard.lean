module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.JetScale
import OAI.Combinatorics.Fin.SmallCardinal
import OAI.Analysis.AsymptoticField.CIWidth
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Return

open TwoRegionControl (Wind)
open Analysis.AsymptoticField Set Metric Filter
open scoped FastCol

variable [Scale]

@[expose] public section

/-! ## Abstract leg -/

/-- One segment with chart coordinates. -/
structure Leg where
  a : 𝓡
  b : 𝓡
  /-- Strain parameter (nonincreasing in norm); from `s` to `t` the physical
  horizontal expansion due to the strain would be the ratio `D t / D s`,
  vertical expansion its inverse square. In the chart only the vertical remains. -/
  D : 𝓡 → 𝓡
  /-- Chart domain. -/
  L : Set AsymptoticVector3
  /-- Thickness, and width for spatial jets. -/
  r : ℝ
  /-- Integrable weight for the forcing. -/
  m : 𝓡 → 𝓡
  /-- Amplitude for the forcing. -/
  M : ℝ
  /-- Total time-weight. -/
  δ : ℝ

namespace Leg

variable (l : Leg)

abbrev I := Icc l.a l.b

/-- Instantaneous axial vector field. -/
def lin (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  (deriv l.D t / l.D t) • ![0, 0, -(2 * x 2)]

/-- Linear transport, from s to t. -/
def push (s t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![x 0, x 1, (l.D s / l.D t) ^ 2 * x 2]

structure Valid : Prop where
  le : l.a ≤ l.b
  reg : Regular l.D
  pos : ∀ t, 0 < l.D t
  anti : Antitone (fun t => ‖l.D t‖)
  thick : Thick l.r l.L
  push_mem : ∀ t ∈ l.I, MapsTo (l.push l.b t) l.L l.L
  r_pos : 0 < l.r
  ni : NearlyInternalOn l.m l.I
  nonneg : ∀ t ∈ l.I, 0 ≤ l.m t
  integral : ‖intervalIntegral l.a l.b l.m‖ ≤ l.δ
  M_nonneg : 0 ≤ l.M
  small : l.M * l.δ < l.r

/-- Remaining field in chart coordinates. -/
structure Force (u : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry u) (l.I ×ˢ l.L)
  reg : ∀ t ∈ l.I, RegularOn (u t) l.L
  jet : ∀ t ∈ l.I, ∀ x ∈ l.L,
    JetBound (closedBall 0 l.r) (u t) x (l.M * ‖l.m t‖)

def update (u y : Wind) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  l.push l.b t x + intervalIntegral l.b t (fun s => l.push s t (u s (y s x)))

/-- Backward motion in the chart, labeled by endpoint. -/
def solve (u : Wind) (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Filter.limUnder Filter.atTop (fun n => (l.update u)^[n] (l.push l.b) t x)

structure Solution (u : Wind) : Prop where
  endpoint : ∀ x ∈ l.L, l.solve u l.b x = x
  mem : ∀ t ∈ l.I, MapsTo (l.solve u t) l.L l.L
  ni : NearlyInternalOn (Function.uncurry (l.solve u)) (l.I ×ˢ l.L)
  reg : ∀ t ∈ l.I, RegularOn (l.solve u t) l.L
  traj : ∀ x ∈ l.L, CTraj (l.lin + u) (fun t => l.solve u t x) l.I
  jet : ∀ t ∈ l.I, ∀ x ∈ l.L,
    JetBound (closedBall 0 l.r) (l.solve u t) x (max ‖x‖ l.r)
  diff : ∀ t ∈ l.I, ∀ x ∈ l.L,
    JetBound (closedBall 0 l.r) (l.solve u t - l.push l.b t) x (l.M * l.δ)
  finer : ∀ x ∈ l.L, ∀ ε : ℝ, 0 ≤ ε →
    (∀ t ∈ l.I, ‖u t (l.push l.b t x)‖ ≤ ε * ‖l.m t‖) →
      ∀ t ∈ l.I, ‖l.solve u t x - l.push l.b t x‖ ≤ ε * l.δ

lemma Solution.close {l : Leg} {u} (p : l.Solution u)
    (t : 𝓡) (ht : t ∈ l.I) (x : AsymptoticVector3) (hx : x ∈ l.L) :
    ‖l.solve u t x - l.push l.b t x‖ ≤ l.M * l.δ :=
  (p.diff t ht x hx).norm

end Leg

end

/-! ## Linear part and basic estimates -/

public theorem Thick.step {L} {r} (h : Thick r L) {x v} {t : 𝓡}
    (hx : x ∈ L) (hv : ‖v‖ ≤ r) (ht : ‖t‖ ≤ 1) : x + t • v ∈ L :=
  h.mem hx (by rw [add_sub_cancel_left]; exact um_smul_left ht hv)

namespace Path

variable {L : Set AsymptoticVector3} {r A : ℝ}

public theorem lip_jet {f : AsymptoticVector3 → AsymptoticVector3}
    (hr : 0 < r) (h : Thick r L) (hf : RegularOn f L)
    (hj : ∀ z ∈ L, JetBound (closedBall 0 r) f z A)
      {x y : AsymptoticVector3} (hx : x ∈ L) (hy : y ∈ L) :
    ‖f x - f y‖ ≤ ‖x - y‖ * (A / r) := by
  rcases le_total r ‖x - y‖ with hlo | hhi
  · apply (um_sub (hj x hx).norm (hj y hy).norm).trans
    rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm A]
    exact mul_le_mul_of_nonneg_right hlo ((norm_nonneg _).trans (hj x hx).norm)
  · refine hf.lip_of_cjet (h.isOpen hr) ?_ hr hj
    intro t ht
    exact h.step hy hhi ((norm_mono ht.1 ht.2).trans_eq norm_one)

/-- Uniformly Cauchy iterates (ultrametric range). -/
public theorem uniform {X : Type} {F : ℕ → X → AsymptoticVector3} {S : Set X} {c : ℕ → ℝ}
    (hc : Tendsto c atTop (nhds 0))
    (h : ∀ n m, n ≤ m → ∀ x ∈ S, ‖F m x - F n x‖ ≤ c n) :
    TendstoUniformlyOn F (fun x => limUnder atTop (fun n => F n x)) atTop S := by
  have u : UniformCauchySeqOn F atTop S := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (hc.eventually (gt_mem_nhds hε)).exists
    exact ⟨N, fun m hm n hn x hx => (dist_eq_norm ..).trans_lt
      ((um_trans' (h _ _ hm x hx) (h _ _ hn x hx)).trans_lt hN)⟩
  exact u.tendstoUniformlyOn_of_tendsto fun _ hx => (u.cauchySeq hx).tendsto_limUnder

end Path

open Return.Path

namespace Leg

def pushL (l : Leg) (s t : 𝓡) : AsymptoticVector3 →L[𝓡] AsymptoticVector3 :=
  LinearMap.toContinuousLinearMap
  { toFun := l.push s t
    map_add' := by
      intro x y
      exact ext3 rfl rfl (mul_add ..)
    map_smul' := by
      intro r x
      exact ext3 rfl rfl (mul_left_comm ..) }

variable {l : Leg} {x : AsymptoticVector3} {t : 𝓡} {u y : Wind}

lemma push_sub (l : Leg) (s t : 𝓡) (x y : AsymptoticVector3) :
    l.push s t (x - y) = l.push s t x - l.push s t y :=
  (l.pushL s t).map_sub x y

lemma tail_subset (ht : t ∈ l.I) : uIcc l.b t ⊆ l.I := by
  rw [uIcc_of_ge ht.2]; exact Icc_subset_Icc_left ht.1

public lemma push_coords (s t x) :
    l.push s t x 0 = x 0 ∧ l.push s t x 1 = x 1 ∧
      l.push s t x 2 = (l.D s / l.D t) ^ 2 * x 2 := ⟨rfl, rfl, rfl⟩

public theorem push_short (anti : Antitone fun t => ‖l.D t‖) {s t} (hst : t ≤ s) (x) :
    ‖l.push s t x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i; apply le_trans _ (norm_le_pi_norm x i)
  cases i using cases_fin_three
  · exact le_rfl
  · exact le_rfl
  · change ‖(l.D s / l.D t) ^ 2 * x 2‖ ≤ ‖x 2‖
    rw [norm_mul, norm_pow, norm_div]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (anti hst) (norm_nonneg _))

namespace Valid

variable (h : l.Valid)
include h

lemma end_mem : l.b ∈ l.I := right_mem_Icc.mpr h.le

lemma δ_nonneg : 0 ≤ l.δ := (norm_nonneg _).trans h.integral

lemma push_le {s t} (hst : t ≤ s) (x) : ‖l.push s t x‖ ≤ ‖x‖ :=
  push_short h.anti hst x

lemma push_ni {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {s t : X → 𝓡} {f : X → AsymptoticVector3} (hs : NearlyInternalOn s S)
      (ht : NearlyInternalOn t S) (hf : NearlyInternalOn f S) :
    NearlyInternalOn (fun x => l.push (s x) (t x) (f x)) S := by
  apply NearlyInternalOn.pi; apply cases_fin_three
  · exact hf.apply 0
  · exact hf.apply 1
  · exact (((h.reg.ni.comp hs (mapsTo_univ ..)).div
      (h.reg.ni.comp ht (mapsTo_univ ..)) (fun _ _ => (h.pos _).ne')).pow 2).mul (hf.apply 2)

lemma push_self (t x) : l.push t t x = x := by
  apply ext3 <;> simp [push_coords, (h.pos t).ne']

lemma push_comp (s t v x) : l.push t v (l.push s t x) = l.push s v x := by
  apply ext3 <;> simp only [push_coords]
  rw [← mul_assoc, ← mul_pow, mul_comm (l.D t / _), div_mul_div_cancel₀ (h.pos t).ne']

lemma push_deriv {y : 𝓡 → AsymptoticVector3} {y'} (hy : HasDerivWithinAt y y' l.I t) :
    HasDerivWithinAt (fun s => l.push t s (y s)) (l.lin t (y t) + y') l.I t := by
  rw [hasDerivWithinAt_pi] at hy ⊢
  have hh (i) (h0 : l.lin t (y t) i = 0) : (l.lin t (y t) + y') i = y' i := by
    rw [Pi.add_apply, h0, zero_add]
  apply cases_fin_three
  · rw [hh _ (mul_zero _)]
    exact hy 0
  · rw [hh _ (mul_zero _)]
    exact hy 1
  · change HasDerivWithinAt (fun s => (l.D t / l.D s) ^ 2 * y s 2)
      (deriv l.D t / l.D t * -(2 * y t 2) + y' 2) l.I t
    have hD := (differentiableOn_univ.mp h.reg.diff t).hasDerivAt
    have hd := ((hasDerivAt_const t (l.D t)).div hD (h.pos t).ne').pow 2
    convert! hd.hasDerivWithinAt.mul (hy 2) using 1
    have h0 := (h.pos t).ne'
    norm_num [h0]; field_simp

lemma integral_tail (ht : t ∈ l.I) : ‖intervalIntegral l.b t l.m‖ ≤ l.δ := by
  rw [intervalIntegral_symm (h.ni.mono (uIcc_subset_Icc ht h.end_mem)), norm_neg]
  exact (h.ni.norm_intervalIntegral_segment h.nonneg ht.1 ht.2 le_rfl).trans h.integral

lemma integral_push (ht : t ∈ l.I) {f : 𝓡 → AsymptoticVector3} {A : ℝ}
    (hf : NearlyInternalOn f l.I) (hA : 0 ≤ A) (hm : ∀ s ∈ l.I, ‖f s‖ ≤ A * ‖l.m s‖) :
    ‖intervalIntegral l.b t (fun s => l.push s t (f s))‖ ≤ A * l.δ := by
  have hs := tail_subset ht
  refine le_trans (norm_intervalIntegral_le_norm_intervalIntegral
    ((h.push_ni .id (.const t) hf).mono hs)
    (h.ni.mono hs) (fun _ hx => h.nonneg _ (hs hx)) hA ?_)
    (mul_le_mul_of_nonneg_left (h.integral_tail ht) hA)
  intro s hx
  apply le_trans _ (hm s (hs hx))
  rw [uIcc_of_ge ht.2] at hx
  exact h.push_le hx.1 _

end Valid

/-! ## Picard iterates in the chart -/

/-- The invariant: joint NI, and paths close to the linear ones; in particular they stay
in the domain. -/
structure Trial (l : Leg) (y : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry y) (l.I ×ˢ l.L)
  close : ∀ t ∈ l.I, ∀ x ∈ l.L, ‖y t x - l.push l.b t x‖ ≤ l.M * l.δ

def picard (l : Leg) (u : Wind) (n : ℕ) : Wind :=
  (l.update u)^[n] (l.push l.b)

lemma picard_succ (l : Leg) (u : Wind) (n : ℕ) :
    l.picard u (n + 1) = l.update u (l.picard u n) :=
  Function.iterate_succ_apply' ..

def rate (l : Leg) : ℝ := l.M * l.δ / l.r

namespace Valid

variable (h : l.Valid)
include h

lemma rate_nonneg : 0 ≤ l.rate :=
  div_nonneg (mul_nonneg h.M_nonneg h.δ_nonneg) h.r_pos.le

lemma rate_lt : l.rate < 1 := (div_lt_one h.r_pos).mpr h.small

lemma mem (hy : l.Trial y) (ht : t ∈ l.I) (hx : x ∈ l.L) : y t x ∈ l.L := by
  exact h.thick.mem (h.push_mem t ht hx) ((hy.close t ht x hx).trans h.small.le)

variable (hu : l.Force u)
include hu

lemma along_path (hy : l.Trial y) :
    NearlyInternalOn (fun p => u p.1 (y p.1 p.2)) (l.I ×ˢ l.L) :=
  hu.ni.comp (NearlyInternalOn.id.fst.prod hy.ni) (fun _ hp => ⟨hp.1, h.mem hy hp.1 hp.2⟩)

lemma along_ni (hy : l.Trial y) (hx : x ∈ l.L) :
    NearlyInternalOn (fun t => u t (y t x)) l.I :=
  (h.along_path hu hy).comp (.prod .id (.const x)) (fun _ ht => ⟨ht, hx⟩)

lemma integrand_ni (hy : l.Trial y) (hx : x ∈ l.L) (t : 𝓡) :
    NearlyInternalOn (fun s => l.push s t (u s (y s x))) l.I :=
  h.push_ni .id (.const t) (h.along_ni hu hy hx)

lemma update_trial (hy : l.Trial y) : l.Trial (l.update u y) where
  ni := by
    refine (h.push_ni (.const l.b) (.fst .id) (.snd .id)).add
      (NearlyInternalOn.ci ?_ (.const l.b) (.fst .id))
    exact h.push_ni (.snd .id) (.fst (.fst .id)) ((h.along_path hu hy).comp
      (.prod (.snd .id) (.snd (.fst .id))) (fun _ hp => ⟨tail_subset hp.1.1 hp.2, hp.1.2⟩))
  close t ht x hx := by
    rw [update, add_sub_cancel_left]
    exact h.integral_push ht (h.along_ni hu hy hx) h.M_nonneg
      fun s hs => (hu.jet s hs _ (h.mem hy hs hx)).norm

lemma picard_trial (n) : l.Trial (l.picard u n) := by
  induction n with
  | zero =>
    change l.Trial (l.push l.b)
    refine ⟨h.push_ni (.const l.b) (.fst .id) (.snd .id), fun t ht x hx => ?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg h.M_nonneg h.δ_nonneg
  | succ n ih => rw [picard_succ]; exact h.update_trial hu ih

/-- The key estimate: new gap controlled by the starting gap, the field gap
(integrated) and the old gap times a small factor (jet width in the denominator).
Max over these rather than sum. -/
lemma update_diff {v z : Wind} (hv : l.Force v) (hy : l.Trial y) (hz : l.Trial z)
    (hx : x ∈ l.L) {w} (hw : w ∈ l.L) {A ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ t ∈ l.I, ‖y t x - z t w‖ ≤ A)
    (hdiff : ∀ t ∈ l.I, ‖u t (z t w) - v t (z t w)‖ ≤ ε * ‖l.m t‖) (ht : t ∈ l.I) :
    ‖l.update u y t x - l.update v z t w‖ ≤ max ‖x - w‖ (max (A * l.rate) (ε * l.δ)) := by
  rw [update, update, add_sub_add_comm, ← push_sub]
  refine um_add' (h.push_le ht.2 _) ?_
  rw [← intervalIntegral_sub ((h.integrand_ni hu hy hx t).mono (tail_subset ht))
    ((h.integrand_ni hv hz hw t).mono (tail_subset ht))]
  simp_rw [← push_sub]
  have eq : A * l.rate = (A * l.M / l.r) * l.δ := by unfold rate; ring
  rw [eq, ← max_mul_of_nonneg _ _ h.δ_nonneg]
  refine h.integral_push ht ((h.along_ni hu hy hx).sub (h.along_ni hv hz hw))
    (hε.trans (le_max_right ..)) fun s hs => ?_
  rw [max_mul_of_nonneg _ _ (norm_nonneg _)]
  refine um_trans (le_trans ?_ (le_max_left ..)) ((hdiff s hs).trans (le_max_right ..))
  apply (lip_jet h.r_pos h.thick (hu.reg s hs) (hu.jet s hs)
    (h.mem hy hs hx) (h.mem hz hs hw)).trans
  apply (mul_le_mul_of_nonneg_right (hA s hs)
    (div_nonneg (mul_nonneg h.M_nonneg (norm_nonneg _)) h.r_pos.le)).trans_eq
  ring

lemma contracts {z : Wind} (hy : l.Trial y) (hz : l.Trial z)
    (hx : x ∈ l.L) {A : ℝ} (hA : ∀ t ∈ l.I, ‖y t x - z t x‖ ≤ A) (ht : t ∈ l.I) :
    ‖l.update u y t x - l.update u z t x‖ ≤ A * l.rate := by
  apply (h.update_diff hu hu hy hz hx hx (le_refl 0) hA
    (fun _ _ => by rw [sub_self, norm_zero, zero_mul]) ht).trans
  rw [sub_self, norm_zero, zero_mul]
  have hn := mul_nonneg ((norm_nonneg _).trans (hA t ht)) h.rate_nonneg
  exact max_le hn (max_le le_rfl hn)

/-! ## Convergence and trajectory equation -/

lemma mod_bound (hx : x ∈ l.L) (n m : ℕ) :
    ∀ t ∈ l.I, ‖l.picard u (m + n) t x - l.picard u n t x‖ ≤ l.M * l.δ * l.rate ^ n := by
  induction n with
  | zero =>
    intro t ht
    rw [pow_zero, mul_one]
    exact (h.picard_trial hu m).close t ht x hx
  | succ n ih =>
    intro t ht
    rw [← add_assoc, picard_succ, picard_succ, pow_succ, ← mul_assoc]
    exact h.contracts hu (h.picard_trial hu _) (h.picard_trial hu _) hx ih ht

lemma mod_ge (ht : t ∈ l.I) (hx : x ∈ l.L) {n m : ℕ} (hle : n ≤ m) :
    ‖l.picard u m t x - l.picard u n t x‖ ≤ l.M * l.δ * l.rate ^ n := by
  rw [← Nat.sub_add_cancel hle]
  exact h.mod_bound hu hx n _ t ht

omit hu in
lemma mod_tendsto :
    Tendsto (fun n : ℕ => l.M * l.δ * l.rate ^ n) atTop (nhds 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.rate_nonneg h.rate_lt).const_mul (l.M * l.δ)

lemma uniform_picard : TendstoUniformlyOn (fun n => Function.uncurry (l.picard u n))
    (Function.uncurry (l.solve u)) atTop (l.I ×ˢ l.L) :=
  Path.uniform h.mod_tendsto fun _ _ e _ hp => h.mod_ge hu hp.1 hp.2 e

lemma tendsto_picard (ht : t ∈ l.I) (hx : x ∈ l.L) :
    Tendsto (fun n => l.picard u n t x) atTop (nhds (l.solve u t x)) :=
  (h.uniform_picard hu).tendsto_at (x := (t, x)) ⟨ht, hx⟩

lemma rate_bound (hx : x ∈ l.L) (n) (t) (ht : t ∈ l.I) :
    ‖l.solve u t x - l.picard u n t x‖ ≤ l.M * l.δ * l.rate ^ n :=
  le_of_tendsto ((h.tendsto_picard hu ht hx).sub_const _).norm
    ((eventually_ge_atTop n).mono fun _ hm => h.mod_ge hu ht hx hm)

lemma solved : l.Trial (l.solve u) where
  ni := niOn_of_tendstoUniformlyOn (fun n => (h.picard_trial hu n).ni) (h.uniform_picard hu)
  close t ht x hx := by simpa only [pow_zero, mul_one] using! h.rate_bound hu hx 0 t ht

lemma fixed (ht : t ∈ l.I) (hx : x ∈ l.L) : l.solve u t x = l.update u (l.solve u) t x := by
  suffices ‖l.solve u t x - l.update u (l.solve u) t x‖ ≤ 0 by
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  apply ge_of_tendsto h.mod_tendsto
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
  refine um_trans' (h.rate_bound hu hx _ t ht) ?_
  rw [picard_succ, pow_succ, ← mul_assoc]
  exact h.contracts hu (h.solved hu) (h.picard_trial hu _) hx (h.rate_bound hu hx n) ht

lemma endpoint (hx : x ∈ l.L) : l.solve u l.b x = x := by
  rw [h.fixed hu h.end_mem hx, update, intervalIntegral_same, add_zero, h.push_self]

lemma traj_deriv (hx : x ∈ l.L) (ht : t ∈ l.I) :
    HasDerivWithinAt (fun s => l.solve u s x)
      ((l.lin + u) t (l.solve u t x)) l.I t := by
  let f (s) := l.push s t (u s (l.solve u s x))
  have hf : NearlyInternalOn f l.I := h.integrand_ni hu (h.solved hu) hx t
  -- To differentiate at `t`, represent `solve` using integration in that frame.
  let g (s) := l.push l.b t x + intervalIntegral l.b s f
  have hg (s) (hs : s ∈ l.I) : l.solve u s x = l.push t s (g s) := by
    rw [h.fixed hu hs hx, update]
    change _ = l.pushL t s (_ + intervalIntegral l.b s f)
    rw [map_add, ← intervalIntegral_clm (hf.mono (tail_subset hs))]
    exact congrArg₂ (· + ·) (h.push_comp ..).symm
      (intervalIntegral_congr fun _ _ => (h.push_comp ..).symm)
  have hd : HasDerivWithinAt g (u t (l.solve u t x)) l.I t := by
    rw [← show f t = u t (l.solve u t x) from h.push_self ..]
    exact (hasDerivWithinAt_intervalIntegral ordConnected_Icc hf h.end_mem ht).const_add _
  have hp := (h.push_deriv hd).congr hg (hg _ ht)
  have he := hg t ht
  rw [h.push_self] at he
  rw [← he] at hp
  exact hp

/-- Compare paths as we perturb the field and endpoint. -/
public theorem compare {v : Wind} (hv : l.Force v) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ t ∈ l.I, ∀ x ∈ l.L, ‖u t x - v t x‖ ≤ ε * ‖l.m t‖)
    (t) (ht : t ∈ l.I) (x) (hx : x ∈ l.L) (w) (hw : w ∈ l.L) :
    ‖l.solve u t x - l.solve v t w‖ ≤ max ‖x - w‖ (ε * l.δ) := by
  apply le_of_tendsto ((h.tendsto_picard hu ht hx).sub (h.tendsto_picard hv ht hw)).norm
  apply Eventually.of_forall
  intro n
  induction n generalizing t with
  | zero =>
    change ‖l.push _ _ _ - l.push _ _ _‖ ≤ _
    rw [← push_sub]; exact (h.push_le ht.2 _).trans (le_max_left ..)
  | succ n ih =>
    rw [picard_succ, picard_succ]
    apply (h.update_diff hu hv (h.picard_trial hu n) (h.picard_trial hv n) hx hw hε ih
      (fun s hs => hdiff s hs _ (h.mem (h.picard_trial hv n) hs hw)) ht).trans
    exact max_le (le_max_left ..) (max_le
      (mul_le_of_le_one_right ((norm_nonneg _).trans (le_max_left ..)) h.rate_lt.le)
      (le_max_right ..))

/-- For closeness to the linear motion we can even use a charge estimate along
that motion. -/
lemma finer (hx : x ∈ l.L) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ t ∈ l.I, ‖u t (l.push l.b t x)‖ ≤ ε * ‖l.m t‖)
    (t) (ht : t ∈ l.I) :
    ‖l.solve u t x - l.push l.b t x‖ ≤ ε * l.δ := by
  apply le_of_tendsto ((h.tendsto_picard hu ht hx).sub_const _).norm
  apply Eventually.of_forall
  have hn := mul_nonneg hε h.δ_nonneg
  intro n
  induction n generalizing t with
  | zero =>
    change ‖l.push _ _ _ - _‖ ≤ _
    rw [sub_self, norm_zero]; exact hn
  | succ n ih =>
    rw [picard_succ]
    have hp0 : l.Trial (l.push l.b) := h.picard_trial hu 0
    refine um_trans ((h.contracts hu (h.picard_trial hu n) hp0 hx ih ht).trans
      (mul_le_of_le_one_right hn h.rate_lt.le)) ?_
    rw [update, add_sub_cancel_left]
    exact h.integral_push ht (h.along_ni hu hp0 hx) hε hf

end Valid
end Leg

/-! ## Discs and spatial jets -/

namespace Path

variable {L : Set AsymptoticVector3} {r A : ℝ} {x : 𝓡 → AsymptoticVector3}

public theorem arc_eval (hd : Disc x) (hr : 0 < r)
    (hb : ∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ r) (hs : closedBall (x 0) r ⊆ L)
    {f : Wind} (hf : ∀ z, ‖z‖ < 1 → RegularOn (f z) L)
    (hj : ∀ z, ‖z‖ < 1 → ∀ y ∈ L, JetBound (closedBall 0 r) (f z) y A)
    (ha : ∀ y ∈ L, Disc (fun z => f z y)) :
    Disc (fun z => f z (x z)) := by
  have sub := ball_subset_closedBall.trans hs
  apply hd.compose_cjet_param hr hb (fun z hz => (hf z hz).mono sub)
    (fun y hy => ha _ (sub hy))
  intro z hz; refine ⟨A, ?_⟩
  rw [← show closedBall (0 : AsymptoticVector3) r =
    {v | ‖v‖ ≤ r} by ext; exact mem_closedBall_zero_iff]
  exact fun y hy => hj z hz y (sub hy)

lemma arc_recover {f : AsymptoticVector3 → AsymptoticVector3}
    (hr : 0 < r) (ht : Thick r L) (hf : NearlyInternalOn f L)
    (ha : ∀ x ∈ L, ‖f x‖ ≤ A)
    (hd : ∀ p, Disc p → p 0 ∈ L → (∀ z, ‖z‖ < 1 → ‖p z - p 0‖ ≤ r) →
      Disc (fun z => f (p z))) :
    RegularOn f L ∧ ∀ x ∈ L, JetBound (closedBall 0 r) f x A := by
  have hs : DiscRegion 𝓡 L (closedBall 0 r) :=
    ⟨closedBall_mem_nhds _ hr, fun _ _ hx hv _ hz => ht.step hx (mem_closedBall_zero_iff.mp hv) hz.le⟩
  have hmap : DiscMap 𝓡 L (closedBall 0 r) f A := by
    intro x hx v hv
    apply Disc.bdisc _ (fun z hz => ha _ (hs.add_smul hx hv hz))
    refine hd _ ((Disc.const x).add (Disc.id.smul (.const v))) ?_ ?_
    · rwa [zero_smul, add_zero]
    · rw [zero_smul, add_zero]; intro z hz
      rw [add_sub_cancel_left]
      exact um_smul_left hz.le (mem_closedBall_zero_iff.mp hv)
  exact ⟨hmap.regOn hs hf, fun _ => hmap.cjet hs hf⟩

end Path

namespace Leg.Valid

variable {l : Leg} (h : l.Valid)
include h

/-- Analytic dependence: we may even vary the path label a little. -/
public theorem disc {u : 𝓡 → Wind} {x : 𝓡 → AsymptoticVector3}
    (hu : ∀ z, ‖z‖ < 1 → l.Force (u z))
    (hd : ∀ t ∈ l.I, ∀ y ∈ l.L, Disc (fun z => u z t y))
    (hx : Disc x) (h0 : x 0 ∈ l.L) (hb : ∀ z, ‖z‖ < 1 → ‖x z - x 0‖ ≤ l.r)
    (t) (ht : t ∈ l.I) :
    Disc (fun z => l.solve (u z) t (x z)) := by
  have hm z hz := h.thick.mem h0 (hb z hz)
  refine Disc.of_eventually_tendsto (f := fun n z => l.picard (u z) n t (x z))
    (Eventually.of_forall ?_) fun z hz => h.tendsto_picard (hu z hz) ht (hm z hz)
  intro n
  induction n generalizing t with
  | zero => exact hx.map (l.pushL l.b t)
  | succ n ih =>
    have tr z hz := h.picard_trial (hu z hz) n
    simp_rw [picard_succ, update]
    refine (hx.map (l.pushL l.b t)).add (Disc.ci ?_ ?_)
    · intro s hs'
      have hs := tail_subset ht hs'
      have hy := tr 0 (by simp)
      refine Disc.map ?_ (l.pushL s t)
      refine arc_eval (ih s hs) h.r_pos ?_ (h.thick _ (h.mem hy hs h0))
        (fun z hz => (hu z hz).reg s hs) (fun z hz => (hu z hz).jet s hs) (hd s hs)
      intro z hz
      refine um_trans (((tr z hz).close s hs _ (hm z hz)).trans h.small.le)
        (um_via (l.push l.b s (x 0)) ?_ ?_)
      · rw [← push_sub]
        exact (h.push_le hs.2 _).trans (hb z hz)
      · rw [norm_sub_rev]
        exact (hy.close s hs _ h0).trans h.small.le
    · exact fun z hz =>
        (h.integrand_ni (hu z hz) (tr z hz) (hm z hz) t).mono (tail_subset ht)

variable {u : Wind}

-- Use an abstract `y` here to avoid unification unfolding `solve`.
omit h in
lemma trialNI {y : Wind} (hy : l.Trial y) :
    (∀ t ∈ l.I, NearlyInternalOn (y t) l.L) ∧ (∀ x ∈ l.L, NearlyInternalOn (fun t => y t x) l.I) :=
  ⟨fun t ht => hy.ni.comp ((NearlyInternalOn.const t).prod .id) (fun _ hx => ⟨ht, hx⟩),
    fun x hx => hy.ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ ht => ⟨ht, hx⟩)⟩

/-- Single-leg solver. -/
public theorem solution (hu : l.Force u) : l.Solution u := by
  have hy := h.solved hu
  obtain ⟨hs, hs'⟩ := trialNI hy
  have hd (p) (hp : Disc p) (h0 : p 0 ∈ l.L) hb :=
    h.disc (fun _ _ => hu) (fun _ _ _ _ => .const _) hp h0 hb
  -- Apply Cauchy's estimate to the displacement from the linear motion.
  have hh t ht := arc_recover h.r_pos h.thick
    ((hs t ht).sub (.clm .id (l.pushL l.b t))) (hy.close t ht)
    (fun p hp h0 hb => (hd p hp h0 hb t ht).sub (hp.map _))
  refine
    { endpoint := fun _ hx => h.endpoint hu hx
      mem := fun _ ht _ => h.mem hy ht
      ni := hy.ni
      reg := ?_
      traj := ?_
      jet := ?_
      diff := fun t ht => (hh t ht).2
      finer := fun _ hx _ => h.finer hu hx }
  · intro t ht
    refine ((hh t ht).1.add (.clm .id (l.pushL l.b t))).congr ?_
    exact fun _ _ => (sub_add_cancel ..).symm
  · intro x hx
    exact ⟨hs' x hx, fun _ ht => h.traj_deriv hu hx ht⟩
  · intro t ht x hx
    have sub := h.thick x hx
    refine (arc_recover h.r_pos (Thick.closedBall (x := x) le_rfl) ((hs t ht).mono sub) ?_
      (fun p hp h0 hb => hd p hp (sub h0) hb t ht)).2 x (mem_closedBall_self h.r_pos.le)
    intro y hm
    refine um_pass ((hy.close t ht y (sub hm)).trans (h.small.le.trans (le_max_right ..)))
      ((h.push_le ht.2 _).trans ?_)
    rw [mem_closedBall, dist_eq_norm] at hm
    exact um_pass (hm.trans (le_max_right ..)) (le_max_left ..)

end Leg.Valid

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
