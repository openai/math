module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Bridge.Anchorage -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Scales -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Elliptic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionNormalization -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Core -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price

-- internal

/-!
# Center forcing reduction (for C6)

Split a stress mode approximately into a gauge term and an off-pole conserved
term (`center`, at end).

First solve DZ on the mode to split off a gauge charge exactly, via approximation
by periodic frequencies where we have elliptic theory. Then trim conserved
forcing: a small cavity around the negative pole, correcting the divergence
with enough control of support by varying the lateral direction. Codimension 3
makes this an L²-small correction.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red

set_option autoImplicit false

-- begin internal

section
namespace Cavity
open scoped Est PD Price TensRing

open Filter Topology MeasureTheory
open scoped Accelerate FastGear
set_option synthInstance.maxSize 512

open Bridge

variable {k : ℕ} {s ω : ℝ}

/-! ## Mode estimates

A mode is determined under scaling by rotation. Thus for periodic modes,
strip estimates correspond to total estimates with √k extra.
-/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {f g : Pt → F}

theorem rotate_bound (hm : Gear.Mode ω f g) (hf : Gear.Has k s f) (hg : Gear.Has k s g)
    (i j : ℤ) : Gear.strip i s f ≤ Gear.strip j s f + Gear.strip j s g ∧
    Gear.strip i s g ≤ Gear.strip j s f + Gear.strip j s g := by
  have hb (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
      Gear.strip j s (a • f + b • g) ≤ Gear.strip j s f + Gear.strip j s g :=
    ((hf.smul a).strip_add (hg.smul b) j).trans (add_le_add
      ((hf.strip_smul a j).trans (mul_le_of_le_one_left (Gear.strip_nonneg ..) ha))
      ((hg.strip_smul b j).trans (mul_le_of_le_one_left (Gear.strip_nonneg ..) hb)))
  obtain ⟨he, he'⟩ := hm (2^(i-j)) (by positivity)
  have ha (v : Pt → F) := Gear.strip_patch v j (i-j) s
  simp only [show j + (i-j) = i by ring] at ha
  rw [← ha f, ← ha g, he, he', sub_eq_add_neg, ← neg_smul]
  exact ⟨hb _ _ (Real.abs_cos_le_one _) (by rw [abs_neg]; exact Real.abs_sin_le_one _),
    hb _ _ (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)⟩

theorem ub (hf : Gear.Has k s f) {M} (h : ∀ i, Gear.strip i s f ≤ M) :
    Gear.Ub s f M :=
  ⟨hf.1, fun i => ⟨hf.2.has i, h i⟩⟩

theorem ub_of_total (hk : 0 < k) (hm : Gear.Mode ω f g) {M N : ℝ}
    (hf : Gear.Bd k s f (M * √k)) (hg : Gear.Bd k s g (N * √k)) :
    Gear.Ub s f (M+N) ∧ Gear.Ub s g (M+N) := by
  have hb (u : ℝ) (hu : 0 ≤ u) (h : ∀ i, u ≤ Gear.strip i s f + Gear.strip i s g) :
      u ≤ M+N := by
    have hs := (DSS.periodNorm_mono k (fun _ => hu) h).trans
      (DSS.periodNorm_add_le k (fun i => Gear.strip i s f) (fun i => Gear.strip i s g))
    replace hs := hs.trans (add_le_add hf.2 hg.2)
    rw [DSS.periodNorm_const, abs_of_nonneg hu, ←add_mul, mul_comm _ (√k)] at hs
    exact le_of_mul_le_mul_left hs (by positivity)
  exact ⟨ub hf.1 (fun i => hb _ (Gear.strip_nonneg ..)
      (fun j => (rotate_bound hm hf.1 hg.1 i j).1)),
    ub hg.1 (fun i => hb _ (Gear.strip_nonneg ..)
      (fun j => (rotate_bound hm hf.1 hg.1 i j).2))⟩

theorem ub_strip (hm : Gear.Mode ω f g) (hf : Gear.Has k s f) (hg : Gear.Has k s g)
    (M N : ℝ) (hM : Gear.strip 0 s f ≤ M) (hN : Gear.strip 0 s g ≤ N) :
    Gear.Ub s f (M+N) ∧ Gear.Ub s g (M+N) :=
  ⟨ub hf fun i => (rotate_bound hm hf hg i 0).1.trans (add_le_add hM hN),
    ub hg fun i => (rotate_bound hm hf hg i 0).2.trans (add_le_add hM hN)⟩

theorem push_mode {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (T : (Pt → F) → Pt → G)
    (hm : Gear.Mode ω f g)
    (h : ∀ t : ℝ, 0 < t → ∀ u : Pt → F, ∀ s r : ℝ,
      Gear.scale t u = s • f + r • g →
      Gear.scale t (T u) = s • T f + r • T g) :
    Gear.Mode ω (T f) (T g) := by
  intro t ht
  obtain ⟨he, he'⟩ := hm t ht
  rw [sub_eq_add_neg, ← neg_smul] at he ⊢
  exact ⟨h t ht _ _ _ he, h t ht _ _ _ he'⟩

variable {k : ℋ ℕ} {f g : ℋ (Pt → F)} {w : ℋ ℝ}

theorem bounded_of_total (hk : Ev (0 < k)) (hm : Ev (Gear.Mode w f g))
    (hf : Gear.O k s f (√k)) (hg : Gear.O k s g (√k)) :
    Gear.Bounded k s f ∧ Gear.Bounded k s g := by
  obtain ⟨M, hM, hf⟩ := hf
  obtain ⟨N, hN, hg⟩ := hg
  constructor
  all_goals
    refine ⟨M+N, by positivity, ?_⟩
    evt [hk, hm, hf, hg]
    rw [mul_one]
    have hb := ub_of_total hk hm hf hg
  · exact ⟨hf.1, hb.1⟩
  · exact ⟨hg.1, hb.2⟩

theorem mode_lim {f₀ g₀ : Pt → F} (hw : Cv w ω)
    (hm : Ev (Gear.Mode w f g)) (hf : ∀ x, Cv (f x) (f₀ x)) (hg : ∀ x, Cv (g x) (g₀ x)) :
    Gear.Mode ω f₀ g₀ := by
  intro t ht
  have hc : Cv (Real.cos (w * Real.log t)) (Real.cos (ω * Real.log t)) :=
    hw.post (f := fun u => Real.cos (u * Real.log t)) (by fun_prop)
  have hd : Cv (Real.sin (w * Real.log t)) (Real.sin (ω * Real.log t)) :=
    hw.post (f := fun u => Real.sin (u * Real.log t)) (by fun_prop)
  constructor
  · funext x
    have he := Tendsto.sub (Tendsto.smul hc (hf x)) (Tendsto.smul hd (hg x))
    exact tendsto_nhds_unique_of_eventuallyEq (hf (t • x)) he
      (hm.mono (fun h => congrFun (h t ht).1 x))
  · funext x
    have he := Tendsto.add (Tendsto.smul hd (hf x)) (Tendsto.smul hc (hg x))
    exact tendsto_nhds_unique_of_eventuallyEq (hg (t • x)) he
      (hm.mono (fun h => congrFun (h t ht).2 x))

theorem strip_zero_bound {f₀ : Pt → F} (hf : Gear.StripLim s f f₀)
    (hr : Ev (Gear.Has k s f)) (hg : Gear.Has 0 s f₀) :
    ∃ M : ℝ, 0 < M ∧ Ev (Gear.strip 0 s f ≤ M) := by
  refine ⟨1 + Gear.strip 0 s f₀, add_pos_of_pos_of_nonneg zero_lt_one (Gear.strip_nonneg ..), ?_⟩
  evt [hr, (hf.cv 0).ev (gt_mem_nhds zero_lt_one)] with hr he
  have hl := (hr.punc.sub hg).strip_add hg 0
  rw [sub_add_cancel] at hl
  exact hl.trans (add_le_add_left he.le _)

theorem O_root {f₀ g₀ : Pt → F} (hf : Gear.StripLim s f f₀) (hg : Gear.StripLim s g g₀)
    (hf₀ : Gear.Has 0 s f₀) (hg₀ : Gear.Has 0 s g₀)
    (hf' : Ev (Gear.Has k s f)) (hg' : Ev (Gear.Has k s g))
    (hm : Ev (Gear.Mode w f g)) :
    Gear.O k s f (√k) ∧ Gear.O k s g (√k) := by
  obtain ⟨M, hM, hf⟩ := strip_zero_bound hf hf' hf₀
  obtain ⟨N, hN, hg⟩ := strip_zero_bound hg hg' hg₀
  constructor
  all_goals
    refine ⟨M+N, by positivity, ?_⟩
    evt [hf, hg, hf', hg', hm]
    have hb := ub_strip hm hf' hg' M N hf hg
    rw [mul_comm _ (√k)]
  · exact hb.1.bd hf'.periodic
  · exact hb.2.bd hg'.periodic

end

/-! ## Retuning a mode -/

/-- Modulate a pair to shift its frequency by w. -/
def spin (f g : Vec) (w : ℝ) : Vec := fun x =>
  Real.cos (w*Real.log (len x)) • f x - Real.sin (w*Real.log (len x)) • g x

section

variable {f g : Vec}

theorem spin_origin (hf : f 0 = 0) (g w) : spin f g w 0 = 0 := by simp [spin, hf]

theorem spin_zero (f g) : spin f g 0 = f := by ext; simp [spin]

theorem spin_mode (hm : Gear.Mode ω f g) (hf : f 0 = 0) (hg : g 0 = 0) (w : ℝ) :
    Gear.Mode (ω+w) (spin f g w) (spin g (-f) w) := by
  intro t ht
  constructor
  all_goals
    ext x i
    change spin _ _ _ (t • x) i = _
    by_cases hx : x = 0
    · subst x; simp [spin_origin hf, spin_origin hg]
    have he : f (t • x) = _ := congrFun (hm t ht).1 x
    have he' : g (t • x) = _ := congrFun (hm t ht).2 x
    simp only [spin, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, len_smul, abs_of_pos ht, Real.log_mul ht.ne' (len_pos.mpr hx).ne',
      add_mul, mul_add, Real.cos_add, Real.sin_add, he, he']
    ring

theorem spin_frost {q : ℕ∞} (hf : Gear.C q f) (hg : Gear.C q g)
    {w : ℋ ℝ} {w₀ : ℝ} (hw : Cv w w₀) :
    Frost q (spin f g w) (spin f g w₀) := by
  intro x hx
  have hf' := Floe.fixed (hf.2 x hx)
  have hg' := Floe.fixed (hg.2 x hx)
  have hl := (len_pos.mpr hx).ne'
  have : Floe q (spin f g (snow w w₀)) x := by
    unfold spin
    est <;> first | exact hl | exact Floe.const hw
  exact fun y hy => this y hy

theorem spin_C {q : ℕ∞} (hf : Gear.C q f) (hg : Gear.C q g) (w) :
    Gear.C q (spin f g w) :=
  ⟨spin_origin hf.1 _ _, frost_const.mp (spin_frost hf hg cv_const)⟩

end

def Returns (k : ℕ) (w : ℝ) : Prop :=
  ∃ m : ℤ, w * Real.log (2^k) = m * (2 * Real.pi)

theorem returns_near (ω : ℝ) :
    ∃ (k : ℋ ℕ) (w : ℋ ℝ), Ev (0 < k) ∧ Cv w 0 ∧ Ev (Returns k (ω+w)) := by
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ ∃ k : ℕ, 0 < k ∧ Returns k (ω+t) := by
    let a := 2 * Real.pi / Real.log 2
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨q, hb, hc⟩ := exists_rat_btwn
      ((div_lt_div_iff_of_pos_right ha).mpr (show ω < ω + ε by price))
    refine ⟨q*a-ω, sub_pos.mpr ((div_lt_iff₀ ha).mp hb),
      (sub_lt_iff_lt_add'.mpr ((lt_div_iff₀ ha).mp hc)).le, q.den, q.den_pos, q.num, ?_⟩
    have hd : 0 < (q.den : ℝ) := by positivity
    rw [show ω + (q*a-ω) = q*a by ring, Real.log_pow, Rat.cast_def]
    unfold a
    field_simp
  obtain ⟨w, hw, -, hk⟩ := Gear.exists_tiny (fun t => ∃ k : ℕ, 0 < k ∧ Returns k (ω+t))
    (fun ε he => Ev.all (h ε he))
  obtain ⟨k, hk⟩ := Ev.exists_iff.mp hk
  exact ⟨k, w, (Ev.and_iff.mp hk).1, hw, (Ev.and_iff.mp hk).2⟩

theorem returns_pair {f g : Vec} (hr : Returns k ω) (hm : Gear.Mode ω f g) :
    Gear.Periodic k f ∧ Gear.Periodic k g := by
  obtain ⟨m, he⟩ := hr
  unfold Gear.Periodic
  have hs : Real.sin (m * (2 * Real.pi)) = 0 := by
    simpa using Real.sin_add_int_mul_two_pi 0 m
  have h := hm (2^k) (by positivity)
  rw [he, hs, Real.cos_int_mul_two_pi] at h
  simpa using h

variable {m : ℕ}

theorem periodic_approx {f g : Vec} (hf : Gear.C m f) (hg : Gear.C m g) (hm : Gear.Mode ω f g) :
    ∃ (k : ℋ ℕ) (w : ℋ ℝ) (u v : ℋ Vec), Ev (0 < k) ∧ Cv w ω ∧ Ev (Gear.Mode w u v) ∧
      Frost m u f ∧ Frost m v g ∧ Gear.O k m u (√k) ∧ Gear.O k m v (√k) := by
  obtain ⟨k, t, hk, ht, hr⟩ := returns_near ω
  have hw := Ev.all (spin_mode hm hf.1 hg.1 t)
  have hu := spin_frost hf hg ht
  have hv := spin_frost hg hf.neg ht
  rw [spin_zero] at hu hv
  refine ⟨k, ω+t, _, _, hk, ?_, hw, hu, hv, O_root
    (hu.stripLim le_rfl) (hv.stripLim le_rfl) hf.punc hg.punc ?_ ?_ hw⟩
  · simpa using! Tendsto.const_add ω ht
  · evt [hr, hw]
    exact (spin_C hf hg t).has (returns_pair hr hw).1
  · evt [hr, hw]
    exact (spin_C hg hf.neg t).has (returns_pair hr hw).2

/-! ## Local algebra -/

variable {g : Met} {q : ℕ∞}

theorem D_linear {u v : Met} (hu : Gear.C 1 u) (hv : Gear.C 1 v) (g : Met) (s t : ℝ) :
    D g (s • u + t • v) = s • D g u + t • D g v :=
  funext fun x => D_lin s t (hu.2 x) (hv.2 x)

theorem Z_linear {u v : Vec} (hu : Gear.C 1 u) (hv : Gear.C 1 v) (g : Met) (s t : ℝ) :
    Z g (s • u + t • v) = s • Z g u + t • Z g v :=
  funext fun x => Z_lin s t (hu.2 x) (hv.2 x)

theorem D_C (hg : Gear.C (q+1) g) (ht : Temp g) {u : Met} (hu : Gear.C (q+1) u) :
    Gear.C q (D g u) :=
  ⟨D_zero, frost_const.mp ((frost_const.mpr hg.2).D ht (frost_const.mpr hu.2))⟩

theorem Z_C (hg : Gear.C (q+1) g) (ht : Temp g) {u : Vec} (hu : Gear.C (q+1) u) :
    Gear.C q (Z g u) :=
  ⟨Z_zero _, frost_const.mp ((frost_const.mpr hg.2).Z ht (frost_const.mpr hu.2))⟩

theorem D_mode (hc : Gear.CSS g) {u v : Met} (hm : Gear.Mode ω u v)
    (hu : Gear.C 1 u) (hv : Gear.C 1 v) :
    Gear.Mode ω (D g u) (D g v) := by
  apply push_mode _ hm
  intro t ht w s r he
  rw [←D_scale ht, hc _ ht, he, D_linear hu hv]

theorem Z_mode (hc : Gear.CSS g) {u v : Vec} (hm : Gear.Mode ω u v)
    (hu : Gear.C 1 u) (hv : Gear.C 1 v) :
    Gear.Mode ω (Z g u) (Z g v) := by
  apply push_mode _ hm
  intro t ht w s r he
  rw [←Z_scale ht, hc _ ht, he, Z_linear hu hv]

/-! ## Periodic gauge inversion preserves modes -/

variable {a : Anchor} {K : ℝ}

def lap (g : Met) (u : Vec) := D g (Z g u)

theorem lap_kernel (ha : Dock m k a K) {u : Vec} (hu : Gear.Has k 10 u)
    (he : lap a.g u = 0) : u = 0 := by
  unfold lap at he
  have hc : Gear.O k 1.505 u 0 := by
    apply (ha.lower (Nat.zero_le _)).moored.DZ_coercive (Ev.all hu)
    simp only [he]
    exact Gear.pace_zero (Ev.all le_rfl)
  obtain ⟨M, -, hc⟩ := hc
  have hb : Gear.Bd k 1.505 u 0 := by
    simp only [mul_zero] at hc
    exact Ev.const_iff.mp hc
  exact hb.eq_zero ha.pos

theorem lap_linear (ha : Dock m k a K) {u v : Vec}
    (hu : Gear.Has k 10 u) (hv : Gear.Has k 10 v) (s t : ℝ) :
    lap a.g (s • u + t • v) = s • lap a.g u + t • lap a.g v := by
  have hg : Gear.C 2 a.g := ha.has.c (n := 2) (by unfold fuel; price)
  have cu : Gear.C 2 u := hu.c (n := 2) (by norm_num)
  have cv : Gear.C 2 v := hv.c (n := 2) (by norm_num)
  unfold lap
  rw [Z_linear (cu.lower (by decide)) (cv.lower (by decide))]
  exact D_linear (Z_C hg ha.temp cu) (Z_C hg ha.temp cv) _ _ _

theorem lap_unique (ha : Dock m k a K) {u v : Vec}
    (hu : Gear.Has k 10 u) (hv : Gear.Has k 10 v)
    (he : lap a.g u = lap a.g v) : u = v := by
  apply sub_eq_zero.mp
  apply lap_kernel ha (hu.sub hv)
  simpa [sub_eq_add_neg, he] using lap_linear ha hu hv 1 (-1)

theorem lap_mode (ha : Dock m k a K) (hc : Gear.CSS a.g) {u v : Vec}
    (hu : Gear.Has k 10 u) (hv : Gear.Has k 10 v)
    (hm : Gear.Mode ω (lap a.g u) (lap a.g v)) : Gear.Mode ω u v := by
  intro t ht
  have L {w : Vec} (hw : Gear.Has k 10 w) {s r : ℝ}
      (he : Gear.scale t (lap a.g w) = s • lap a.g u + r • lap a.g v) :
      Gear.scale t w = s • u + r • v := by
    apply lap_unique ha (hw.scale ht) ((hu.smul _).add (hv.smul _))
    rw [lap_linear ha hu hv, ←he]
    unfold lap
    rw [←D_scale ht, ←Z_scale ht, hc _ ht]
  obtain ⟨he, he'⟩ := hm _ ht
  rw [sub_eq_add_neg, ←neg_smul] at he ⊢
  exact ⟨L hu he, L hv he'⟩

theorem dock_times (ha : Dock m 1 a K) (hc : Gear.CSS a.g) (hk : 0 < k) : Dock m k a K :=
  { ha with pos := hk, has := ha.has.period (hc.periodic) }

variable {n : ℕ}

theorem close_lap (ha : Dock (n+10) 1 a K)
    {k : ℋ ℕ} {u f : ℋ Vec} {f₀ : Vec}
    (hu : Gear.Bounded k ((n+10 : ℕ) + (2 : ℝ)) u)
    (hf : Frost (n+10 : ℕ) f f₀) (hz : f₀ 0 = 0)
    (he : Ev (lap a.g u = f)) :
    ∃ u₀ : Vec, Gear.C (n+7) u₀ ∧ (∀ x, Cv (u x) (u₀ x)) ∧ lap a.g u₀ = f₀ := by
  obtain ⟨u₀, hz', h⟩ := crystal (n := n+7) hu (by price)
  push_cast at h
  refine ⟨u₀, ⟨hz', fun x hx => (h x hx).reg⟩, fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · subst x
      rw [hz']
      exact cv_const.congr_ev (hu.has.mono (fun h => h.1.symm))
    · exact (h x hx x cv_const).cv [] (by simp)
  have hg : Gear.C 2 a.g := ha.has.c (n := 2) (by unfold fuel; price)
  have hl : Frost 0 (lap a.g u) (lap a.g u₀) := by
    apply (frost_const.mpr (hg.lower (by decide)).2).D ha.temp
    apply (frost_const.mpr hg.2).Z ha.temp
    exact fun x hx y hy => (h x hx y hy).lower (le_trans (by decide : (0 : ℕ∞)+1+1 ≤ 7) le_add_self)
  funext x
  by_cases hx : x = 0
  · subst x
    rw [lap, D_zero, hz]
  have hu' : Cv (lap a.g u x) (lap a.g u₀ x) := (hl x hx x cv_const).cv [] (by simp)
  have hf' : Cv (f x) (f₀ x) := (hf x hx x cv_const).cv [] (by simp)
  exact tendsto_nhds_unique_of_eventuallyEq hu' hf' (he.mono (fun h => congrFun h x))

/-- Invert DZ on the mode (arbitrary real frequency). Solve on periodic
approximants by elliptic theory; by equivariance and uniqueness these solutions
are modes. Thus total estimates imply strip estimates. Pass to limit. -/
theorem lap_solve (ha : Dock (n+10) 1 a K) (hc : Gear.CSS a.g) (hn : 20 ≤ n)
    {f g : Vec} (hf : Gear.C (n+10 : ℕ) f) (hg : Gear.C (n+10 : ℕ) g) (hm : Gear.Mode ω f g) :
    ∃ u v : Vec, Gear.Mode ω u v ∧ Gear.C (n+7) u ∧ Gear.C (n+7) v ∧
      lap a.g u = f ∧ lap a.g v = g := by
  obtain ⟨k, w, _, _, hk, hw, hm', hfc, hgc, hf', hg'⟩ := periodic_approx hf hg hm
  have hd : Ev (Dock (n+10) k a K) := hk.mono (dock_times ha hc)
  have ha' : Moored (n+10) k a := ⟨K, hd⟩
  obtain ⟨u, hu, hu'⟩ := Moored.DZ_surj (by omega) ha' hf'
  obtain ⟨v, hv, hv'⟩ := Moored.DZ_surj (by omega) ha' hg'
  have h₁ : (10 : ℝ) ≤ (n+10 : ℕ) + 2 := by price
  have hm'' : Ev (Gear.Mode w u v) := by
    evt [hd, hu, hv, hm', hu'.has, hv'.has] with hd hu hv hm' hu' hv'
    apply lap_mode hd hc (hu'.lower h₁) (hv'.lower h₁)
    unfold lap
    rwa [hu, hv]
  obtain ⟨h₁, h₂⟩ := bounded_of_total hk hm'' hu' hv'
  obtain ⟨u₀, hu₀, hcu, hlu⟩ := close_lap ha h₁ hfc hf.1 hu
  obtain ⟨v₀, hv₀, hcv, hlv⟩ := close_lap ha h₂ hgc hg.1 hv
  exact ⟨u₀, v₀, mode_lim hw hm'' hcu hcv, hu₀, hv₀, hlu, hlv⟩

/-! ## The cavity

Use width d. The cavity and transition annulus lie
strictly around the negative pole.
-/

def ray (x : Pt) : Pt := (len x)⁻¹ • x

def height (x : Pt) : ℝ := 1 + ray x 0

def remove (d : ℝ) (x : Pt) : ℝ := rise (2 - height x / d^2)

variable {x : Pt} {d : ℝ}

def Thin (d : ℝ) := 0 < d ∧ d ≤ 0.1

def Cup (d : ℝ) (x : Pt) := height x ≤ 2*d^2

def Band (d : ℝ) (x : Pt) := d^2 ≤ height x ∧ Cup d x

theorem ray_coord (hx : x ≠ 0) (i : IX) : x i = len x * ray x i := by
  have hl := (len_pos.mpr hx).ne'
  simp [ray, hl]

theorem ray_len (hx : x ≠ 0) : len (ray x) = 1 := by
  have hl := (len_pos.mpr hx).ne'
  simp [ray, hl]

theorem ray_abs (hx : x ≠ 0) (i) : |ray x i| ≤ 1 := by
  simpa only [ray_len hx] using abs_apply_le_len (ray x) i

theorem ray_smul {r : ℝ} (hr : 0 < r) (x) : ray (r • x) = ray x := by
  simp [ray, abs_of_pos hr, smul_smul, hr.ne']

@[local est] theorem ray_reg (hx : x ≠ 0) : CAt q ray x := by
  have hl := (len_pos.mpr hx).ne'
  unfold ray; est; exact hl

@[local est] theorem ht_reg (hx : x ≠ 0) : CAt q height x := by unfold height; est

theorem ht_smul {r : ℝ} (hr : 0 < r) (x) : height (r • x) = height x := by
  rw [height, height, ray_smul hr]

theorem ray_tail (hx : x ≠ 0) : len (X.tail (ray x)) ^ 2 = 1 - (ray x 0)^2 := by
  price! [X.len_sq_tail (ray x), ray_len hx]

theorem cup_tail (hd : Thin d) (hx : x ≠ 0) (hc : Cup d x) :
    len (X.tail (ray x)) ≤ 2*d := by
  unfold Cup height at hc
  price! [hd.1, ray_tail hx, sq_nonneg (1+ray x 0)]

theorem cup_back (hd : Thin d) (hc : Cup d x) : ray x 0 ≤ -1/2 := by
  unfold Cup height at hc
  price! [hd.1, hd.2]

theorem cup_spatial (hd : Thin d) (hx : x ≠ 0) (hc : Cup d x) (i : Fin 3) :
    |ray x i.succ| ≤ 2*d :=
  (abs_apply_le_len (X.tail (ray x)) i).trans (cup_tail hd hx hc)

theorem band_big (hd : Thin d) (hx : x ≠ 0) (hb : Band d x) :
    ∃ i : Fin 3, d/2 ≤ |ray x i.succ| := by
  have hd0 := hd.1
  have hl : d^2 ≤ len (X.tail (ray x))^2 := by
    have h₁ := hb.1
    unfold height at h₁
    rw [ray_tail hx]
    price! [cup_back hd hb.2]
  by_contra! hh
  have ha (i : Fin 3) : X.tail (ray x) i ^ 2 < (d/2)^2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos (half_pos hd0)]; exact hh i)
  rw [len_sq, Fin.sum_univ_three] at hl
  price [ha 0, ha 1, ha 2]

/-! Six faces over the Band. Partition of unity (`shade`) on the Band,
each piece where one lateral coordinate is large with correct sign.
Divergence solution operators used downstream are independent of d. -/

abbrev Face := Fin 3 × Bool

def sign (p : Face) : ℝ := if p.2 then 1 else -1

def edge (p : Face) : Pt := Pi.single p.1.succ (sign p)

theorem lateral (p) : Lateral (edge p) := by
  constructor
  · unfold edge
    rw [len_single]
    unfold sign; split <;> norm_num
  · simp [edge, Ne.symm (Fin.succ_ne_zero _)]

def score (d : ℝ) (p : Face) (x : Pt) : ℝ :=
  rise (4 * (sign p * ray x p.1.succ) / d - 1)

def clarity (d : ℝ) (x : Pt) := ∑ p, score d p x

def glaze (s : ℝ) := s + rise (1 - s)

def shade (d : ℝ) (p : Face) (x : Pt) := score d p x / glaze (clarity d x)

theorem score_le (d p x) : score d p x ≤ clarity d x :=
  Finset.single_le_sum (f := fun q => score d q x) (fun _ _ => rise_nn _) (Finset.mem_univ p)

theorem clear_pos (d x) : 0 < glaze (clarity d x) := by
  have h : 0 ≤ clarity d x := Finset.sum_nonneg (fun _ _ => rise_nn _)
  unfold glaze
  rcases h.eq_or_lt with he | he
  · rw [←he, sub_zero, rise_one le_rfl]; norm_num
  · exact add_pos_of_pos_of_nonneg he (rise_nn _)

theorem shade_bound (d p x) : |shade d p x| ≤ 1 := by
  unfold shade
  rw [abs_div, abs_of_pos (clear_pos d x), div_le_one (clear_pos d x),
    abs_of_nonneg (show 0 ≤ score d p x from rise_nn _)]
  exact (score_le d p x).trans (le_add_of_nonneg_right (rise_nn _))

theorem shades (hd : Thin d) (hx : x ≠ 0) (hb : Band d x) : ∑ p, shade d p x = 1 := by
  obtain ⟨i, hi⟩ := band_big hd hx hb
  have he : ∃ p : Face, d/2 ≤ sign p * ray x p.1.succ := by
    rcases le_abs.mp hi with h|h
    · exact ⟨(i, true), by simpa [sign] using h⟩
    · exact ⟨(i, false), by simpa [sign] using h⟩
  obtain ⟨p, hp⟩ := he
  have hs : score d p x = 1 := rise_one (by price [hd.1])
  have hc := hs ▸ score_le d p x
  unfold shade
  rw [← Finset.sum_div, div_eq_one_iff_eq (clear_pos d x).ne', glaze, rise_zero (by price), add_zero]
  rfl

theorem shade_side (hd : Thin d) (hx : x ≠ 0) {p} (hp : shade d p x ≠ 0) :
    shoulder (edge p) (d/4) x := by
  have hh : d/4 ≤ sign p * ray x p.1.succ := by
    by_contra! he
    have : score d p x = 0 := rise_zero (by price [hd.1])
    exact hp (by rw [shade, this, zero_div])
  rw [shoulder, edge, single_dotProduct, ray_coord hx p.1.succ]
  price [len_nonneg x]

theorem shade_smul {r : ℝ} (hr : 0 < r) (d p x) : shade d p (r•x) = shade d p x := by
  simp only [shade, clarity, score, ray_smul hr]

theorem shade_reg (hx : x ≠ 0) (p) : CAt q (shade d p) x := by
  have hs (p) : CAt q (score d p) x := by unfold score; est
  have hc : CAt q (clarity d) x := by unfold clarity; est
  unfold shade glaze
  est
  exact (clear_pos d x).ne'

theorem remove_smul {r : ℝ} (hr : 0 < r) (d x) :
    remove d (r•x) = remove d x := by simp only [remove, ht_smul hr]

theorem remove_reg (hx : x ≠ 0) : CAt q (remove d) x := by
  unfold remove; est

theorem remove_outer (hd : Thin d) (hc : ¬ Cup d x) : remove d x = 0 := by
  have h := lt_of_not_ge hc
  exact rise_zero (by rw [sub_nonpos, le_div_iff₀ (pow_pos hd.1 2)]; exact h.le)

theorem remove_inner (hd : Thin d) (hc : height x < d^2) : remove d x = 1 :=
  rise_one (by price [hd.1])

theorem remove_local (hd : Thin d) (hx : x ≠ 0) (hb : ¬Band d x) :
    ∃ s : ℝ, remove d =ᶠ[𝓝 x] fun _ => s := by
  have hc := (ht_reg (q := 0) hx).continuousAt
  by_cases hh : Cup d x
  · have h : height x < d^2 := lt_of_not_ge (fun he => hb ⟨he, hh⟩)
    exact ⟨1, (hc.eventually (gt_mem_nhds h)).mono (fun _ => remove_inner hd)⟩
  · exact ⟨0, (hc.eventually (lt_mem_nhds (lt_of_not_ge hh))).mono (fun _ h => remove_outer hd h.not_ge)⟩

theorem ht_pd (hx : x ≠ 0) (i : IX) :
    len x * pd i height x = (if 0 = i then 1 else 0) - ray x 0 * ray x i := by
  have hl := (len_pos.mpr hx).ne'
  unfold height ray
  simp only [Pi.smul_apply, smul_eq_mul]
  pdiff
  · rw [show axis Pt i = Pi.single i 1 by rfl, dotProduct_single, Pi.single_apply]
    field_simp; ring
  · exact hl

theorem ht_small (hd : Thin d) (hx : x ≠ 0) (hc : Cup d x) (i : IX) :
    |len x * pd i height x| ≤ 2*d := by
  rw [ht_pd hx]
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl, ←sq, ← ray_tail hx, abs_of_nonneg (sq_nonneg _)]
    price [cup_tail hd hx hc, len_nonneg (X.tail (ray x)), hd.2]
  | succ i =>
    rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero _)), zero_sub, abs_neg, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ray_abs hx _)).trans (cup_spatial hd hx hc i)

/-- Fixed bound on the derivative of the transition function. -/
def RiseOK (A : ℝ) := 1 ≤ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |pd () rise t| ≤ A

theorem riseOK : ∃ A, RiseOK A := by
  have hc : Continuous (pd () rise) :=
    continuous_iff_continuousAt.mpr (fun t => (show CAt 0 (pd () rise) t from by est).continuousAt)
  obtain ⟨A, h⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 A, le_max_left .., fun t ht => (h t ht).trans (le_max_right ..)⟩

theorem remove_pd (hx : x ≠ 0) (i : IX) :
    pd i (remove d) x = -(pd i height x / d^2) * pd () rise (2-height x / d^2) := by
  unfold remove
  pdiff
  simp [div_eq_mul_inv]

variable {A M : ℝ}

theorem remove_pd_bound (ha : RiseOK A) (hd : Thin d) (hx : x ≠ 0) (hb : Band d x) (i) :
    |len x * pd i (remove d) x| ≤ 2*A/d := by
  have hs := hd.1
  have ht : 2-height x/d^2 ∈ Set.Icc (0 : ℝ) 1 := by
    have hc := hb.2; unfold Cup at hc; price [hb.1]
  rw [remove_pd hx, ←mul_assoc, mul_neg, ←mul_div_assoc, abs_mul, abs_neg, abs_div,
    abs_of_nonneg (sq_nonneg d)]
  calc
    _ ≤ (2*d/d^2)*A := mul_le_mul
      (div_le_div_of_nonneg_right (ht_small hd hx hb.2 i) (by positivity))
      (ha.2 _ ht) (by positivity) (by positivity)
    _ = _ := by field_simp

/-! ## Small L² in a cavity -/

def width (d : ℝ) : Pt := X.cons 2 (fun _ => 4*d)

def box (d : ℝ) := Set.Icc (-width d) (width d)

theorem box_mem (hd : Thin d) (hx : x ≠ 0) (hc : Cup d x) (hl : len x ≤ 2) : x ∈ box d := by
  have h (i : IX) : |x i| ≤ width d i := by
    cases i using Fin.cases with
    | zero => exact (abs_apply_le_len x 0).trans hl
    | succ i =>
      change _ ≤ 4*d
      price [ray_coord hx i.succ, len_nonneg x, cup_spatial hd hx hc i]
  exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩

section

open Torus

theorem box_small (hd : Thin d) : (μ 4).real (box d) ≤ 4096*d^3 := by
  have hv : (μ 4) (box d) ≤ volume (box d) :=
    le_trans (μ_le_restrict 4 _) (Measure.restrict_le_self _)
  apply (ENNReal.toReal_mono isCompact_Icc.measure_ne_top hv).trans
  have hd := hd.1
  have he : -width d ≤ width d := by
    intro i
    cases i using Fin.cases <;> simp [width, hd.le]
  rw [Real.volume_Icc_pi_toReal he, Fin.prod_univ_succ]
  simp only [width, Fin.isValue, X.cons_zero, Pi.neg_apply, sub_neg_eq_add, X.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ge_iff_le]
  price

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : Pt → F}

omit [FiniteDimensional ℝ F] in
theorem box_bd (hd : Thin d) (hm : 0 ≤ M) (hp : Per f) (hc : Continuous f)
    (hs : ∀ x ∈ Torus.cube 4, f x ≠ 0 → x ∈ box d ∧ ‖f x‖ ≤ M/d) :
    Bd 0 f (64*M*√d) := by
  apply bd_of_proj hp hc
  intro L hl
  let u (x : Pt) : ℂ := L (f x)
  have hu : Continuous u := by unfold u; fun_prop
  have hv := memLp_μ hu 2
  apply (bd_fc_iff hv).mpr
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hb : MeasurableSet (box d) := measurableSet_Icc
  calc
    _ ≤ ∫ x, (box d).indicator (fun _ => (M/d)^2) x ∂μ 4 := by
      apply integral_mono_ae (hv.integrable_norm_pow (by norm_num))
        ((integrable_const _).indicator hb)
      filter_upwards [ae_cube 4] with x hx
      by_cases h : f x = 0
      · simp only [u, h, map_zero, Complex.ofReal_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      obtain ⟨hxb, hf⟩ := hs x hx h
      rw [Set.indicator_of_mem hxb]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact le_trans (by simpa [u] using L.le_of_opNorm_le hl (f x)) hf
    _ ≤ _ := by
      rw [integral_indicator hb, setIntegral_const, smul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (box_small hd) (sq_nonneg _)).trans
      apply le_of_eq
      rw [mul_pow _ (√d), Real.sq_sqrt hd.1.le]
      have := hd.1
      field_simp
      ring

theorem cup_ub (hd : Thin d) (hm : 0 ≤ M) (hf : Gear.C 0 f)
    (hs : ∀ x, x ≠ 0 → f x ≠ 0 → Cup d x ∧ ‖f x‖ ≤ M/d) :
    Gear.Ub 0 f (64*M*√d) := by
  refine ⟨hf.1, fun i => ?_⟩
  have hc := DSS.window_χ.continuous_loc i (fun x hx => (hf.2 x hx).continuousAt)
  apply box_bd hd hm (DSS.per_loc _ _ _) hc
  intro x hx
  rw [DSS.window_χ.loc_apply _ _ hx]
  unfold DSS.patch
  intro hs'
  have hv : DSS.χ x ≠ 0 := by intro he; simp [he] at hs'
  have hf' : f ((2 : ℝ)^i • x) ≠ 0 := by intro he; simp [he] at hs'
  obtain ⟨hl, hr⟩ := DSS.tsupport_χ (subset_tsupport _ hv)
  have hx0 : x ≠ 0 := len_pos.mp (by price)
  obtain ⟨hb, hb'⟩ := hs _ (smul_ne_zero (by positivity) hx0) hf'
  rw [Cup, ht_smul (by positivity)] at hb
  refine ⟨box_mem hd hx0 hb hr.le, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (DSS.χ_mem x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (DSS.χ_mem x).2).trans hb'

end

/-! ## Preparing and splitting the charge -/

section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def times (u : Pt → ℝ) (f : Pt → F) (x : Pt) : F := u x • f x

theorem times_C {u : Pt → ℝ} {f : Pt → F} (hu : ∀ x, x ≠ 0 → CAt q u x)
    (hf : Gear.C q f) : Gear.C q (times u f) :=
  ⟨by rw [times, hf.1, smul_zero], fun x hx => (hu x hx).smul (hf.2 x hx)⟩

theorem times_mode {u : Pt → ℝ} {f g : Pt → F}
    (hu : ∀ t : ℝ, 0 < t → ∀ x, u (t • x) = u x)
    (hm : Gear.Mode ω f g) : Gear.Mode ω (times u f) (times u g) := by
  apply push_mode _ hm
  intro t ht w s r he
  funext x
  have he' : w (t • x) = s • f x + r • g x := congrFun he x
  change u (t • x) • w (t • x) = s • (u x • f x) + r • (u x • g x)
  rw [hu _ ht, he']
  module

theorem sub_mode {f g u v : Pt → F} (h : Gear.Mode ω f g) (h' : Gear.Mode ω u v) :
    Gear.Mode ω (f-u) (g-v) := by
  intro t ht
  rw [Gear.scale_sub, Gear.scale_sub, (h t ht).1, (h t ht).2, (h' t ht).1, (h' t ht).2]
  constructor <;> module

theorem sum_mode {f g : Face → Pt → F} (h : ∀ p, Gear.Mode ω (f p) (g p)) :
    Gear.Mode ω (∑ p, f p) (∑ p, g p) := by
  intro t ht
  have he (u : Face → Pt → F) : Gear.scale t (∑ p, u p) = ∑ p, Gear.scale t (u p) := by
    funext x
    change (∑ p, u p) (t•x) = _
    simp only [Finset.sum_apply]; rfl
  constructor
  · simp only [he, fun p => (h p t ht).1, Finset.smul_sum, Finset.sum_sub_distrib]
  · simp only [he, fun p => (h p t ht).2, Finset.smul_sum, Finset.sum_add_distrib]

end

theorem times_D {u : Pt → ℝ} {f : Met} (hu : CAt 1 u x) (hf : CAt 1 f x) (g i) :
    D g (times u f) x i = u x * D g f x i + ∑ j, len x * pd j u x * f x j i := by
  rw [D_eq (f := times u f) (fun _ => hu.smul hf), D_eq (fun _ => hf)]
  unfold C times
  pdiff
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  tens_ring

def bubble (d : ℝ) := times (F := Ten) (remove d)

def loadFace (g : Met) (d : ℝ) (p : Face) (f : Met) : Vec :=
  times (shade d p) (D g (bubble d f))

/-- Conserved remainder before cutting the cavity. -/
structure Reserve (n : ℕ) (g f : Met) (M : ℝ) : Prop where
  C : Gear.C (n+6) f
  sym : f.Symm
  div : D g f = 0
  bound (x : Pt) : ‖f x‖ ≤ M

namespace Reserve

variable {f : Met} (h : Reserve n g f M)
include h

theorem nonneg : 0 ≤ M := (norm_nonneg _).trans (h.bound 0)

theorem C1 : Gear.C 1 f := h.C.lower (le_trans (by decide : (1 : ℕ∞) ≤ 6) le_add_self)

theorem bub_C (d) : Gear.C (n+6) (bubble d f) := times_C (fun _ hx => remove_reg hx) h.C

theorem bub_C1 (d) : Gear.C 1 (bubble d f) := times_C (fun _ hx => remove_reg hx) h.C1

theorem flux_eq (hx : x ≠ 0) (d i) :
    D g (bubble d f) x i = ∑ j, len x * pd j (remove d) x * f x j i := by
  rw [bubble, times_D (remove_reg hx) (h.C1.2 x hx), h.div]
  simp

theorem flux_mem (hd : Thin d) (he : D g (bubble d f) x ≠ 0) : x ≠ 0 ∧ Band d x := by
  have hx : x ≠ 0 := by rintro rfl; exact he D_zero
  refine ⟨hx, ?_⟩
  by_contra hn
  obtain ⟨_, hl⟩ := remove_local hd hx hn
  apply he
  funext i
  rw [h.flux_eq hx]
  simp [fun j => pd_congr j hl]

theorem flux_bound (ha : RiseOK A) (hd : Thin d) (hx : x ≠ 0) (hb : Band d x) :
    ‖D g (bubble d f) x‖ ≤ 8*A*M/d := by
  have hs := hd.1
  have ha0 := ha.1
  have hm := h.nonneg
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 8*A*M/d)]
  intro i
  rw [h.flux_eq hx]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _j : IX, (2*A/d) * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (remove_pd_bound ha hd hx hb j)
        ((norm_le_pi_norm (f x j) i).trans ((norm_le_pi_norm (f x) j).trans (h.bound x)))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp; ring

theorem face_active {p} (hd : Thin d) (he : loadFace g d p f x ≠ 0) :
    x ≠ 0 ∧ Band d x ∧ shoulder (edge p) (d/4) x := by
  rw [loadFace, times] at he
  obtain ⟨hs, hf⟩ := smul_ne_zero_iff.mp he
  obtain ⟨hx, hb⟩ := h.flux_mem hd hf
  exact ⟨hx, hb, shade_side hd hx hs⟩

theorem faces (hd : Thin d) : ∑ p, loadFace g d p f = D g (bubble d f) := by
  funext x
  simp only [Finset.sum_apply, loadFace, times, ← Finset.sum_smul]
  by_cases he : D g (bubble d f) x = 0
  · rw [he, smul_zero]
  obtain ⟨hx, hb⟩ := h.flux_mem hd he
  rw [shades hd hx hb, one_smul]

theorem bub_small (hd : Thin d) : Gear.Ub 0 (bubble d f) (64*M*√d) := by
  apply cup_ub hd h.nonneg ((h.bub_C d).lower (by simp))
  intro x _ he
  rw [bubble, times] at he ⊢
  refine ⟨by by_contra hc; exact (smul_ne_zero_iff.mp he).1 (remove_outer hd hc), ?_⟩
  have hl : |remove d x| ≤ 1 :=
    (abs_of_nonneg (show 0 ≤ remove d x from rise_nn _)).trans_le
      (Real.smoothTransition.le_one _)
  rw [norm_smul, Real.norm_eq_abs]
  apply ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (h.bound x)).trans
  exact (le_div_iff₀ hd.1).mpr (mul_le_of_le_one_right h.nonneg (by price [hd.2]))

end Reserve

/-! ## Repair

A `Shop` installs the six fixed solvers (`spread`) for D and keeps track of
the constants. Correct the divergence of `bubble`, piecewise: on each face
choose the solver that routes out from the cavity. Thus the correction
(`aid`) is dark near the negative pole; after subtracting the bubble and
adding the corrections the repaired tensor is dark there too.

The expense is small, `O(√d)` in strip L² thanks to
`O(d³)` volume, `O(1/d)` source amplitude and the Ripple estimates.
-/

structure Shop (n : ℕ) (a : Anchor) (A : ℝ) (P : Face → ℝ) : Prop where
  high : 20 ≤ n
  css : Gear.CSS a.g
  reg : Gear.C (n+6) a.g
  temp : Temp a.g
  global : Global 25 a
  riseOK : RiseOK A
  expense (p) : Lift 0 (0+1) 0 (spread a (edge p)) (P p)
  smooth (p) : ∃ C, Lift (n+5) (n+5+1) 0 (spread a (edge p)) C

theorem shop (hn : 20 ≤ n) (ha : Dock (n+10) 1 a K) (hc : Gear.CSS a.g) :
    ∃ A P, Shop n a A P := by
  obtain ⟨A, hA⟩ := riseOK
  have hg := ha.has.c (n := n+6) (by unfold fuel; price)
  push_cast at hg
  have h := coat ha.moored
  have h' : Coat (load (n+10)) 0 a := ⟨h.ice, h.ok, Ev.all (by intro _ x; simp)⟩
  have hb (p) (s : ℝ) (hs : |s| ≤ (n+10 : ℕ) + (20 : ℝ)) :
      ∃ C, Lift s (s+1) 0 (spread a (edge p)) C := by
    obtain ⟨C, hc⟩ := ((h'.weft (lateral p)).hoist le_rfl (slots_ok hs)).flat
    exact ⟨C, Ev.const_iff.mp hc⟩
  choose P hP using fun p => hb p 0 (by rw [abs_zero]; positivity)
  exact ⟨A, P, hn, hc, hg, ha.temp, exposed ha, hA, hP,
    fun p => hb p _ (by price)⟩

def aid (a : Anchor) (d : ℝ) (p : Face) (f : Met) :=
  spread a (edge p) (loadFace a.g d p f)

def loss (a : Anchor) (d : ℝ) (f : Met) :=
  bubble d f - ∑ p, aid a d p f

def repair (a : Anchor) (d : ℝ) (f : Met) := f - loss a d f

def fee (A : ℝ) (P : Face → ℝ) (M : ℝ) :=
  64*M + ∑ p, P p * (64*(8*A*M))

theorem D_diff {u v : Met} (hu : Gear.C 1 u) (hv : Gear.C 1 v) (g : Met) :
    D g (u-v) = D g u - D g v := by
  simpa [sub_eq_add_neg] using D_linear hu hv g 1 (-1)

theorem D_sum {u : Face → Met} (hu : ∀ p, Gear.C 1 (u p))
    (g) (S : Finset Face) :
    D g (∑ p ∈ S, u p) = ∑ p ∈ S, D g (u p) := by
  induction S using Finset.induction_on with
  | empty => simpa using D_diff Gear.c_zero Gear.c_zero g
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp, ←ih]
    have hc : Gear.C 1 (∑ p ∈ S, u p) := Gear.c_sum (fun p _ => hu p)
    simpa only [one_smul] using D_linear (hu p) hc g 1 1

theorem sym_sub {u v : Met} (hu : u.Symm) (hv : v.Symm) : (u-v).Symm :=
  fun x i j => congrArg₂ (·-·) (hu x i j) (hv x i j)

theorem sym_sum {u : Face → Met} (hu : ∀ p, (u p).Symm) :
    (∑ p, u p).Symm := by
  intro x i j
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun p _ => hu p x i j)

def south : Pt := X.cons (-1) 0

theorem south_neg : south 0 < 0 := by simp [south]

theorem south_len : len south = 1 := by
  have := X.len_sq_cons (-1) (0 : X 3)
  rw [len_zero] at this
  apply (sq_eq_sq₀ (len_nonneg south) zero_le_one).mp
  unfold south
  rw [this]; norm_num

theorem south_ht : height south = 0 := by
  simp only [height, ray, south_len, inv_one, one_smul]
  simp [south]

theorem south_ne : south ≠ 0 := len_ne_zero.mp (by rw [south_len]; exact one_ne_zero)

theorem south_dark {p} {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x in 𝓝 south, x 0 < 0 ∧ ¬ shoulder (edge p) t x := by
  refine ((continuous_apply _).continuousAt.eventually (gt_mem_nhds south_neg)).and ?_
  unfold shoulder
  simp only [not_le, edge, single_dotProduct]
  apply ContinuousAt.eventually_lt (continuousAt_const.mul (continuous_apply _).continuousAt) (by fun_prop)
  rw [south_len]
  simpa [south] using ht

namespace Shop

variable {P : Face → ℝ} (sh : Shop n a A P)
include sh

theorem one : (1 : ℕ∞) ≤ n := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) sh.high)

section

variable {f : Met} (h : Reserve n a.g f M) (d : ℝ) (p : Face)
include h

theorem face_C : Gear.C (n+5) (loadFace a.g d p f) := by
  have h6 : (n : ℕ∞)+5+1 = n+6 := by rw [add_assoc]; rfl
  apply times_C (fun x hx => shade_reg hx p)
  exact D_C (by rw [h6]; exact sh.reg) sh.temp (by rw [h6]; exact h.bub_C d)

theorem face_has : Gear.Has 0 (n+5) (loadFace a.g d p f) := by
  have hc : Gear.C (n+5 : ℕ) (loadFace a.g d p f) := by push_cast; exact sh.face_C h d p
  simpa using hc.punc

theorem face_has6 : Gear.Has 0 6 (loadFace a.g d p f) :=
  (sh.face_has h d p).lower (by exact_mod_cast (show 6 ≤ n+5 by have := sh.high; omega))

theorem aid_C : Gear.C n (aid a d p f) := by
  obtain ⟨_, hl⟩ := sh.smooth p
  exact (hl.has (sh.face_has6 h d p) (sh.face_has h d p)).c (by price)

theorem aid_spec :
    D a.g (aid a d p f) = loadFace a.g d p f ∧ Met.Symm (aid a d p f) :=
  let hc := sh.face_C h d p
  spread_solves sh.global (lateral p)
    (hc.lower (le_trans (by decide : (2 : ℕ∞) ≤ 5) le_add_self)).2 hc.1

theorem loss_C : Gear.C n (loss a d f) :=
  ((h.bub_C d).lower le_self_add).sub (Gear.c_sum (fun p _ => sh.aid_C h d p))

theorem loss_sym : Met.Symm (loss a d f) :=
  sym_sub (fun x i j => congrArg (remove d x * ·) (h.sym x i j))
    (sym_sum (fun p => (sh.aid_spec h d p).2))

variable (hd : Thin d)
include hd

theorem loss_div : D a.g (loss a d f) = 0 := by
  have hc := fun p => (sh.aid_C h d p).lower sh.one
  rw [loss, D_diff (h.bub_C1 d) (Gear.c_sum (fun p _ => hc p)), D_sum hc]
  simp only [fun p => (sh.aid_spec h d p).1, h.faces hd, sub_self]

theorem aid_small : Gear.Ub 0 (aid a d p f) (P p * (64*(8*A*M)*√d)) := by
  have hm := h.nonneg
  have ha := sh.riseOK.1
  apply Gear.Ub.lower _ (t := 0) (s := 0+1) (by norm_num)
  apply (sh.expense p).uloc (sh.face_has6 h d p)
  apply cup_ub hd (by positivity) ((sh.face_C h d p).lower (by simp))
  intro x hx he
  obtain ⟨_, hb, -⟩ := h.face_active hd he
  rw [loadFace, times, norm_smul]
  exact ⟨hb.2, le_trans (mul_le_of_le_one_left (norm_nonneg _) (shade_bound ..))
    (h.flux_bound sh.riseOK hd hx hb)⟩

theorem loss_small : Gear.Ub 0 (loss a d f) (fee A P M * √d) := by
  rw [fee, add_mul, Finset.sum_mul]
  unfold loss
  apply (h.bub_small hd).sub
  apply Gear.ub_sum
  intro p _
  rw [mul_assoc]
  exact sh.aid_small h d p hd

theorem aid_dark : ∀ᶠ y in 𝓝 south, aid a d p f y = 0 := by
  have ht : 0 < d/4 := by price [hd.1]
  filter_upwards [south_dark (p := p) ht] with y hy
  by_contra he
  obtain ⟨x, hx, hr⟩ := spread_reach sh.global (lateral p) he
  obtain ⟨hx0, hb, hs⟩ := h.face_active hd hx
  have he' : x 0 ≤ -len x / 2 := by
    price! [cup_back hd hb.2, ray_coord hx0 0, len_nonneg x]
  exact (hr.side ht.le (by price [hd.2]) he' hs).elim hy.1.not_ge hy.2

theorem dark : ∀ᶠ y in 𝓝 south, repair a d f y = 0 := by
  have hh : height south < d^2 := south_ht.trans_lt (pow_pos hd.1 _)
  filter_upwards [(ht_reg (q := 0) south_ne).continuousAt.eventually (gt_mem_nhds hh),
    eventually_all.mpr (fun p => sh.aid_dark h d p hd)] with y hy hz
  simp only [repair, loss, bubble, Pi.sub_apply, times, remove_inner hd hy, Finset.sum_apply,
    hz, Finset.sum_const_zero, one_smul, sub_zero, sub_self]

theorem repaired : Gear.C n (repair a d f) ∧ Met.Symm (repair a d f) ∧
    D a.g (repair a d f) = 0 ∧ Gear.strip 0 0 (f - repair a d f) ≤ fee A P M * √d := by
  unfold repair
  refine ⟨(h.C.lower le_self_add).sub (sh.loss_C h d),
    sym_sub h.sym (sh.loss_sym h d), ?_, ?_⟩
  · rw [D_diff h.C1 ((sh.loss_C h d).lower sh.one), h.div, sh.loss_div h d hd, sub_self]
  · rw [sub_sub_cancel]
    exact (sh.loss_small h d hd).strip_le 0

end

theorem spread_mode (p) {u v : Vec} (hm : Gear.Mode ω u v)
    (hu : Gear.Has 0 6 u) (hv : Gear.Has 0 6 v) :
    Gear.Mode ω (spread a (edge p) u) (spread a (edge p) v) := by
  have hc := sh.global.canvas (lateral p) (k := 0) (by intro; simp)
  apply push_mode _ hm
  intro t ht w s r he
  have hz : zoom a t = a := anchor_ext rfl rfl (sh.css _ ht)
  have hs : Gear.scale t (spread a (edge p) w) = spread a (edge p) (Gear.scale t w) := by
    funext x
    have hx := spread_zoom a (edge p) w x ht
    rw [hz] at hx
    exact hx.symm
  rw [hs, he, hc.lin (soft_of_has (bridge_has hu)) (soft_of_has (bridge_has hv))]

theorem mode_repair {u v : Met}
    (hu : Reserve n a.g u M) (hv : Reserve n a.g v M)
    (hm : Gear.Mode ω u v) (d : ℝ) :
    Gear.Mode ω (repair a d u) (repair a d v) := by
  have hb : Gear.Mode ω (bubble d u) (bubble d v) :=
    times_mode (fun _ ht => remove_smul ht d) hm
  apply sub_mode hm
  apply sub_mode hb
  apply sum_mode
  intro p
  apply sh.spread_mode p _ (sh.face_has6 hu d p) (sh.face_has6 hv d p)
  exact times_mode (fun _ ht => shade_smul ht d p)
    (D_mode sh.css hb (hu.bub_C1 d) (hv.bub_C1 d))

end Shop

/-! ## Assembly -/

theorem mode_bound {u v : Met} (hm : Gear.Mode ω u v)
    (hu : Gear.C (n+6) u) (hv : Gear.C (n+6) v) :
    ∃ M, (∀ x, ‖u x‖ ≤ M) ∧ ∀ x, ‖v x‖ ≤ M := by
  have h6 : ((6 : ℕ) : ℕ∞) ≤ n + 6 := le_add_self
  obtain ⟨hb, hb'⟩ := ub_strip hm (hu.lower h6).punc (hv.lower h6).punc _ _ le_rfl le_rfl
  obtain ⟨_, _, he⟩ := DSS.ub_embed (d := 4) (E := Ten) (6 : ℕ) 0 (by norm_num)
  have hj := he (bridge_ub.mp hb).2
  have hj' := he (bridge_ub.mp hb').2
  have b {w : Met} {M} (hz : w 0 = 0) (hj : DSS.JetBd 0 w M) (x) : ‖w x‖ ≤ M := by
    by_cases hx : x = 0
    · rw [hx, hz, norm_zero]
      exact hj.nonneg
    · exact hj.eval hx
  exact ⟨_, b hu.1 hj, b hv.1 hj'⟩

theorem narrow (r : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ d, Thin d ∧ r * √d ≤ ε := by
  have h : ∀ᶠ d in 𝓝 (0 : ℝ), r * √d < ε := by
    have hc : Continuous (fun d : ℝ => r*√d) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa))
  have hs : ∀ᶠ d in 𝓝[>] (0 : ℝ), Thin d ∧ r * √d ≤ ε := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ)<0.1)),
      h.filter_mono nhdsWithin_le_nhds] with d hd hd' hd''
    exact ⟨⟨hd, (show d < 0.1 from hd').le⟩, hd''.le⟩
  exact hs.exists

theorem split (hn : 20 ≤ n) (ha : Dock (n+10) 1 a K) (hc : Gear.CSS a.g)
    {u v : Met} (hu : Gear.C ⊤ u) (hv : Gear.C ⊤ v)
    (hsu : u.Symm) (hsv : v.Symm) (hm : Gear.Mode ω u v) :
    ∃ y z M, Gear.Mode ω y z ∧ Gear.C (n+1) y ∧ Gear.C (n+1) z ∧
      Gear.Mode ω (u-Z a.g y) (v-Z a.g z) ∧
      Reserve n a.g (u-Z a.g y) M ∧ Reserve n a.g (v-Z a.g z) M := by
  have hg : Gear.C ((n+10 : ℕ)+ (1 : ℕ∞)) a.g := by
    have hg := ha.has.c (n := n+10+1) (by unfold fuel; price)
    simpa only [Nat.cast_add, Nat.cast_one] using hg
  obtain ⟨y, z, hmode, hy, hz, he, he'⟩ := lap_solve ha hc hn
    (D_C hg ha.temp (hu.lower le_top)) (D_C hg ha.temp (hv.lower le_top))
    (D_mode hc hm (hu.lower le_top) (hv.lower le_top))
  have hg' : Gear.C (n+6+1) a.g :=
    hg.lower (by push_cast; gcongr; decide)
  rw [← show (n : ℕ∞)+6+1 = n+7 by rw [add_assoc]; rfl] at hy hz
  have cy := Z_C hg' ha.temp hy
  have cz := Z_C hg' ha.temp hz
  have h6 : (1 : ℕ∞) ≤ n+6 := le_trans (by decide : (1 : ℕ∞) ≤ 6) le_add_self
  have hsub := sub_mode hm (Z_mode hc hmode (hy.lower le_add_self) (hz.lower le_add_self))
  have cu := (hu.lower le_top).sub cy
  have cv := (hv.lower le_top).sub cz
  obtain ⟨M, bu, bv⟩ := mode_bound hsub cu cv
  have hl : (n : ℕ∞)+1 ≤ n+6+1 := add_le_add_left le_self_add _
  refine ⟨y, z, M, hmode, hy.lower hl, hz.lower hl, hsub,
    ⟨cu, sym_sub hsu (Z_symm y), ?_, bu⟩, ⟨cv, sym_sub hsv (Z_symm z), ?_, bv⟩⟩
  · rw [D_diff (hu.lower le_top) (cy.lower h6), ←he, lap, sub_self]
  · rw [D_diff (hv.lower le_top) (cz.lower h6), ←he', lap, sub_self]

end Cavity
end

-- end internal

open Filter Topology

open Cavity -- internal

/-- Split a smooth stress forcing mode (any real frequency) approximately
into a gauge control and a conserved forcing away from the negative pole. -/
public theorem center {n : ℕ} (hn : 20 ≤ n)
    {g : Met} (hg : Gear.C (fuel (n + 10)) g)
    (hc : Gear.CSS g) (ht : Temp g) (hp : Pole g)
    {ω : ℝ} {f₁ f₂ : Met}
    (hf : Gear.Mode ω f₁ f₂)
    (hs₁ : f₁.Symm) (hs₂ : f₂.Symm)
    (hf₁ : Gear.C ⊤ f₁) (hf₂ : Gear.C ⊤ f₂)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y₁ y₂ s₁ s₂,
      Gear.Mode ω y₁ y₂ ∧ Gear.Mode ω s₁ s₂ ∧
      Gear.C (n+1) y₁ ∧ Gear.C (n+1) y₂ ∧
      Gear.C n s₁ ∧ Gear.C n s₂ ∧
      Met.Symm s₁ ∧ Met.Symm s₂ ∧
      D g s₁ = 0 ∧ D g s₂ = 0 ∧
      (∀ᶠ x in 𝓝 (X.cons (-1) 0), s₁ x = 0 ∧ s₂ x = 0) ∧
      Gear.strip 0 0 (f₁ - Z g y₁ - s₁) ≤ ε ∧
      Gear.strip 0 0 (f₂ - Z g y₂ - s₂) ≤ ε := /-impl-/ by
  let a : Anchor := ⟨1/3, 2/3, g⟩
  have ha : ∃ K, Dock (n+10) 1 a K :=
    Dock.exists (by decide) (by dsimp [a]; norm_num) (by dsimp [a]; norm_num)
      (by dsimp [a]; norm_num) (hg.has hc.periodic) ht hp
  obtain ⟨K, ha⟩ := ha
  obtain ⟨A, P, sh⟩ := shop hn ha hc
  obtain ⟨y, z, M, hmode, hy, hz, hsub, h₁, h₂⟩ := split hn ha hc hf₁ hf₂ hs₁ hs₂ hf
  obtain ⟨d, hd, hde⟩ := narrow (fee A P M) he
  obtain ⟨c₁, s₁, k₁, b₁⟩ := sh.repaired h₁ d hd
  obtain ⟨c₂, s₂, k₂, b₂⟩ := sh.repaired h₂ d hd
  exact ⟨y, z, _, _, hmode, sh.mode_repair h₁ h₂ hsub d, hy, hz, c₁, c₂, s₁, s₂, k₁, k₂,
    (sh.dark h₁ d hd).and (sh.dark h₂ d hd), b₁.trans hde, b₂.trans hde⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red
