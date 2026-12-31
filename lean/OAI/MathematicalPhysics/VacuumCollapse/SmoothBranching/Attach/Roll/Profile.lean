module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollSpool
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear

/-!
# Profiles for the rolling splice

Here are the estimates involved in the diagonal argument, expressed
using scaled errors seen from any epoch. We work in the coordinates of
the end of the plateau (offset zero).

The profile is an O(δ) error globally, o(δ) as one moves increasingly
late relative to the splice. We start with a connector tracking a path
and supplying even the latter accuracy globally. We patch, then paste
chamber corrections; and keep this profile. It allows the base geometry
to persist and helps control the size of errors uniformly on the plateau.

Final assembly (`unspool`) changes coordinates by another fixed number
of epochs before the splice; it also puts the tracking graph under the
vacuum umbrella in the round case.

Here we also do this for a continuous sweep of such walks sharing an
early prefix. The splice and dwelling times can be budgeted uniformly
in the sweep. Our profile tests can vary the sweep parameter arbitrarily.

Concludes with `SpoolAPI` (sweeping whole families).

See Id, Ak3, L.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Cyl
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

def δ (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹

theorem δ_pos (j : ℕ) : 0 < δ j := by unfold δ; positivity

theorem δ_mem (j : ℕ) : δ j ∈ Ioc 0 1 :=
  ⟨δ_pos _, inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))⟩

theorem δ_tendsto : Tendsto δ atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop

abbrev Schedule := ℕ → ℤ → ℝ

structure Early (s : Schedule) : Prop where
  range (j n) : s j n ∈ Icc (δ j) 1
  early (j n) : n ≤ 0 → s j n = δ j

section

structure Path [Setup] (k : ℕ) (L : unitInterval → Lyric) : Prop where
  positive : 0 < Setup.p
  high : High k Setup.g
  echo : Echo Setup.p Setup.g
  base (w t) : Base (station L w t)
  curve (p : unitInterval × ℝ) :
    TendsCOn k (𝓝 p) (fun v => met (station L v.1 v.2)) (met (station L p.1 p.2)) X
  same (u v t) : t ≤ 0.1 ∨ Setup.z.crease = false → station L u t = station L v t
  secant : TendsCOn k atTop
    (fun j => (δ j)⁻¹ • (met (station L 0 (δ j)) - met Setup.g))
    (met (@Lyric.slope (L 0))) X

end

section

variable {ι : Type}

def Small (l : Filter ι) (j : ι → ℕ) (r : ι → ℝ) : Prop :=
  Tendsto (fun i => r i * δ (j i)) l (𝓝 0)

def Test (N : ℕ → ℤ) (l : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (r : ι → ℝ) : Prop :=
  Small l j r ∨ (Tendsto (fun i => N (j i) + n i) l atTop ∧ r = (δ ∘ j)⁻¹)

/-- Error against the scheduled path, at all epochs against the two
tests. In particular, in the small test one can make the normalization
sensitive enough to recover actual O(δ) estimates. -/
def Profile [Setup] (k : ℕ) (L : unitInterval → Lyric) (s : Schedule) (N : ℕ → ℤ)
    (f : ℕ → unitInterval → Fabric) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {j : ι → ℕ} {n : ι → ℤ} {r : ι → ℝ}, ∀ w : ι → unitInterval,
  Tendsto j l atTop → Test N l j n r →
  TendsCOn k l (fun i => r i • (met (roll (f (j i) (w i)) (n i)) -
    met (station L (w i) (s (j i) (n i))))) 0 X

variable {k m : ℕ} {l : Filter ι} {j : ι → ℕ} {n : ι → ℤ} {r : ι → ℝ}
variable {s : Schedule} {N : ℕ → ℤ} {f g : ℕ → unitInterval → Fabric}

theorem Test.mono {l' : Filter ι} (h : Test N l j n r) (hl : l' ≤ l) :
    Test N l' j n r :=
  h.imp (fun h => Tendsto.mono_left h hl) (fun h => ⟨h.1.mono_left hl, h.2⟩)

private theorem add_scaled {p q v : ι → Glass} {x : V 4}
    (hp : TendsCAt k l (fun i => r i • (p i - q i)) 0 x)
    (hq : TendsCAt k l (fun i => r i • (q i - v i)) 0 x) :
    TendsCAt k l (fun i => r i • (p i - v i)) 0 x := by
  refine (hp.add hq).congr (.of_forall fun z => ?_) (.of_forall fun _ => zero_add _)
  simp only [Pi.smul_apply, Pi.sub_apply, ← smul_add, sub_add_sub_cancel]

private theorem scale_small {p : ι → Glass} {q : Glass} {x : V 4}
    (hr : Small l j r)
    (hp : TendsCAt k l (fun i => (δ (j i))⁻¹ • p i) q x) :
    TendsCAt k l (fun i => r i • p i) 0 x := by
  refine ((tendsCAt_const hr).smul hp).congr
    (.of_forall fun z => ?_) (.of_forall fun _ => zero_smul _ _)
  rw [Pi.smul_apply, smul_smul, mul_assoc, mul_inv_cancel₀ (δ_pos _).ne', mul_one]
  rfl

/-- Recover uniform estimates over all early epochs, locally on a compact set. -/
private theorem uniform
    (p : ℕ → unitInterval → ℤ → Glass) {K : Set (V 4)} (hc : IsCompact K)
    (hd : ∀ᶠ j in atTop, ∀ u n x, x ∈ K → ContDiffAt ℝ k (p j u n) x)
    (ht : ∀ {j : ℕ → ℕ} {n : ℕ → ℤ} {r : ℕ → ℝ}, ∀ w : ℕ → unitInterval,
      Tendsto j atTop atTop → (∀ i, n i ≤ 0) → Small atTop j r →
      TendsCOn k atTop (fun i => r i • p (j i) (w i) (n i)) 0 K) :
    ∃ c > 0, ∀ᶠ j in atTop, ∀ u, ∀ n ≤ 0, PDE.CBall k K (p j u n) (c * δ j) := by
  by_contra h
  have bad (i : ℕ) :
      ∃ j ≥ i, ∃ u, ∃ n ≤ 0, ∃ x ∈ K, ContDiffAt ℝ k (p j u n) x ∧
        δ j / δ i < jnorm k (p j u n) x := by
    by_contra hb
    refine h ⟨(δ i)⁻¹, inv_pos.mpr (δ_pos _), ?_⟩
    filter_upwards [eventually_ge_atTop i, hd] with j hj hd' u n hn
    rw [← div_eq_inv_mul]
    exact ⟨(div_pos (δ_pos _) (δ_pos _)).le, hd' u n,
      fun x hx => le_of_not_gt fun hl => hb ⟨j, hj, u, n, hn, x, hx, hd' _ _ _ hx, hl⟩⟩
  choose j hj w n hn x hx hcd hlt using bad
  let r (i : ℕ) := δ i / δ (j i)
  have hr : Small atTop j r := δ_tendsto.congr
    (fun _ => (div_mul_cancel₀ _ (δ_pos _).ne').symm)
  have t := ht w (tendsto_atTop_mono hj tendsto_id) hn hr
  have tx : Tendsto x atTop (𝓝ˢ K) :=
    (tendsto_principal.mpr (Eventually.of_forall hx)).mono_right principal_le_nhdsSet
  have ev := ((t.tendsto_jnorm_sub hc (le_refl (k:ℕ∞ω))).comp (tendsto_id.prodMk tx)).eventually
    (gt_mem_nhds zero_lt_one)
  obtain ⟨i, hi⟩ := ev.exists
  change jnorm k (r i • p (j i) (w i) (n i) - 0) (x i) < 1 at hi
  have hr' : 0 < r i := div_pos (δ_pos _) (δ_pos _)
  rw [sub_zero, jnorm_const_smul _ (hcd i), Real.norm_of_nonneg hr'.le,
    ← lt_div_iff₀' hr',
    one_div, show (r i)⁻¹ = _ from inv_div _ _] at hi
  exact hi.not_gt (hlt i)

private theorem small_bound {p : ι → Glass} {x : V 4} {c : ℝ}
    (hr : Small l j r) (hb : ∀ᶠ z in l ×ˢ 𝓝 x,
      ContDiffAt ℝ k (p z.1) z.2 ∧ jnorm k (p z.1) z.2 ≤ c * δ (j z.1)) :
    TendsCAt k l (fun i => r i • p i) 0 x := by
  refine .of_tendsto_jnorm (hb.mono fun _ h => contDiffAt_const.smul h.1) ?_
  have ht : Tendsto (fun z => |r z.1 * δ (j z.1)| * c) (l ×ˢ 𝓝 x) (𝓝 0) := by
    simpa only [abs_zero, zero_mul, Function.comp_def] using
      (((Tendsto.abs hr).mul_const c).comp (tendsto_fst (g := 𝓝 x)))
  refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ ht
  filter_upwards [hb] with z hz
  rw [jnorm_const_smul _ hz.1, Real.norm_eq_abs, abs_mul, abs_of_pos (δ_pos _),
    mul_right_comm _ (δ _), mul_assoc]
  exact mul_le_mul_of_nonneg_left hz.2 (abs_nonneg _)

section
variable [Setup]

theorem len_top (hp : 0 < Setup.P) : Tendsto len atTop atTop :=
  tendsto_intCast_atTop_atTop.atTop_mul_const hp

theorem len_bot (hp : 0 < Setup.P) : Tendsto len atBot atBot :=
  (tendsto_neg_atTop_atBot.comp ((len_top hp).comp tendsto_neg_atBot_atTop)).congr
    fun z => by simp

variable {L : unitInterval → Lyric} (w : ι → unitInterval)

theorem Path.period (hp : Path k L) : 0 < Setup.P := shift_pos (by exact_mod_cast hp.positive)

theorem Path.lower (hp : Path k L) (hm : m ≤ k) : Path m L :=
  ⟨hp.positive, hp.high.lower hm, hp.echo, hp.base,
    fun _ _ hx => (hp.curve _ _ hx).of_le (by exact_mod_cast hm), hp.same,
    fun _ hx => (hp.secant _ hx).of_le (by exact_mod_cast hm)⟩

theorem Profile.lower (hf : Profile k L s N f) (hm : m ≤ k) : Profile m L s N f :=
  fun w hj ht _ hx => (hf w hj ht _ hx).of_le (by exact_mod_cast hm)

theorem Profile.limit {w : ι → unitInterval} {v : unitInterval}
    (hf : Profile k L s N f) (hp : Path k L)
    (hj : Tendsto j l atTop) (hw : Tendsto w l (𝓝 v))
    {t : ℝ} (hs : Tendsto (fun i => s (j i) (n i)) l (𝓝 t)) :
    TendsCOn k l (fun i => met (roll (f (j i) (w i)) (n i))) (met (station L v t)) X := by
  intro x hx
  have test : Test N l j n (fun _ => 1) :=
    .inl ((δ_tendsto.comp hj).congr (fun _ => (one_mul _).symm))
  have ha := (hf w hj test x hx).add ((hp.curve (v, t) x hx).reindex (hw.prodMk_nhds hs))
  refine ha.congr (.of_forall fun _ => ?_) (.of_forall fun _ => zero_add _)
  simp only [one_smul, Pi.sub_apply, sub_add_cancel]

theorem Profile.base (hf : Profile k L s N f) (hp : Path k L) (hs : Early s) :
    ∀ᶠ j in atTop, ∀ v, Base (f j v) := by
  refine eventually_uniform fun w v hw => mem_iff_ultrafilter.mpr fun u hu =>
    stable_base_met (n := k) hp.positive fun n => ?_
  let t j := s j (n j)
  have hr (j) : t j ∈ Icc 0 1 :=
    ⟨(δ_pos j).le.trans (hs.range j _).1, (hs.range j _).2⟩
  have hmem : Tendsto t u (𝓟 (Icc 0 1)) := tendsto_principal.mpr (.of_forall hr)
  obtain ⟨t', ht', ht⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map t) hmem
  exact ⟨_, hp.base v t', hf.limit (n := n) hp (tendsto_id.mono_left hu)
    (hw.mono_left hu) ht⟩

private theorem path_early (hp : Path k L) (hs : Early s)
    (hj : Tendsto j l atTop) (hn : ∀ᶠ i in l, n i ≤ 0) (hr : Small l j r) :
    TendsCOn k l
      (fun i => r i • (met (station L (w i) (s (j i) (n i))) - met Setup.g)) 0 X := by
  intro x hx
  refine (scale_small hr ((hp.secant x hx).reindex hj)).congr ?_ (.refl ..)
  have he := (δ_tendsto.comp hj).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 0.1))
  filter_upwards [tendsto_fst.eventually hn, tendsto_fst.eventually he] with z hz hd
  rw [hs.early _ _ hz, hp.same 0 (w z.1) (δ (j z.1)) (.inl hd)]

private theorem early_profile (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hj : Tendsto j l atTop) (hn : ∀ᶠ i in l, n i ≤ 0) (hr : Small l j r) :
    TendsCOn k l (fun i => r i • (met (roll (f (j i) (w i)) (n i)) - met Setup.g)) 0 X :=
  fun _ hx => add_scaled (hf (n := n) w hj (.inl hr) _ hx)
    (path_early w hp hs hj hn hr _ hx)

theorem Profile.ring_bound (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hd : ∀ᶠ j in atTop, ∀ v, High k (f j v)) :
    ∃ c > 0, ∀ᶠ j in atTop, ∀ v, ∀ n ≤ 0,
      PDE.CBall k ring (met (roll (f j v) n) - met Setup.g) (c * δ j) :=
  uniform (fun j v n => met (roll (f j v) n) - met Setup.g) compact_ring
    (hd.mono fun _ h v n _ hx =>
      ((h v).roll n _ (ring_subset hx)).sub (hp.high _ (ring_subset hx)))
    (fun w hj hn hr _ hx => early_profile w hf hp hs hj (.of_forall hn) hr _ (ring_subset hx))

private theorem epoch (hp : 0 < Setup.P) {t : ℝ} (ht : t ≤ 3) :
    ∃ n ≤ 0, t - len n ∈ Icc 3 (3 + Setup.P) := by
  let x := (t - 3) / Setup.P
  refine ⟨⌊x⌋, ?_, ?_⟩
  · have hx : x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le
    exact_mod_cast (Int.floor_le x).trans hx
  · have h := (le_div_iff₀ hp).mp (Int.floor_le x)
    have h' := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one x)
    rw [len]
    constructor <;> linarith only [h, h']

theorem Profile.plateau_bound (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hd : ∀ᶠ j in atTop, ∀ v, High k (f j v)) (t : Side) :
    ∃ c > 0, ∀ᶠ j in atTop, ∀ v, PlateauClose t k (f j v) (c * δ j) := by
  obtain ⟨c, hc, hb⟩ := uniform
    (fun j v n => t.pull (roll (f j v) n) - t.pull Setup.g)
    (compact_box 3 (3 + Setup.P) 1)
    (hd.mono fun j h v n _ _ =>
      ((t.cd_pull ((h v).roll n)).sub (t.cd_pull hp.high)).contDiffAt)
    (fun w hj hn hr _ _ =>
      t.tends_pull (early_profile w hf hp hs hj (.of_forall hn) hr) _ (mem_univ _))
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb, hd] with j hj hj' v
  specialize hj v
  specialize hj' v
  refine ⟨(mul_pos hc (δ_pos j)).le, fun _ _ =>
    ((t.cd_pull hj').sub (t.cd_pull hp.high)).contDiffAt, fun y hy => ?_⟩
  obtain ⟨n, hn, ht⟩ := epoch hp.period hy.2
  have he : t.pull (roll (f j v) n) - t.pull Setup.g =
      fun x => (t.pull (f j v) - t.pull Setup.g) (x + tx (len n) 0) := by
    funext x
    rw [Pi.sub_apply, Pi.sub_apply, ← t.pull_roll, ← t.pull_roll, echo_roll hp.echo]
  have hz : R (y - tx (len n) 0) ≤ 1 := by
    rw [← R_shift _ (len n), sub_add_cancel]
    exact Side.buffer_bound hy.1
  have h := (hj n hn).bound _ ⟨by simpa using ht, hz⟩
  rwa [he, jnorm_comp_add_right, sub_add_cancel] at h

/-! ### Patching preserves the profile -/

variable {p : ℕ → unitInterval → Fabric} {η c : ℝ}

private theorem center_limit (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ j in atTop, ∀ v, Patched k Setup.g (roll (f j v) (-N j)) η (c * δ j) (p j v))
    (hj : Tendsto j l atTop) (hr : Small l j r) :
    TendsCOn k l (fun i => r i • (met (p (j i) (w i)) - met Setup.g)) 0 univ := by
  intro x _
  rcases lt_or_ge (rad x) 0.04 with hi|hi
  · refine (contDiffAt_const (c := 0)).tendsCAt.congr ?_ (.refl ..)
    have hev := continuous_rad.continuousAt.eventually (gt_mem_nhds hi)
    filter_upwards [tendsto_fst.eventually (hj.eventually he), tendsto_snd.eventually hev]
      with z hz hl
    rw [Pi.smul_apply, Pi.sub_apply, (hz (w z.1)).inner _ hl, sub_self, smul_zero]
  rcases lt_or_ge 0.25 (rad x) with ho|ho
  · have hx : x ∈ X := rad_pos_iff.mp (lt_trans (by norm_num) ho)
    have hn : ∀ᶠ i in l, -N (j i) ≤ 0 :=
      ((hN.comp hj).eventually (eventually_ge_atTop 0)).mono fun _ h => neg_nonpos.mpr h
    refine (early_profile w hf hp hs hj hn hr x hx).congr ?_ (.refl ..)
    have hev := continuous_rad.continuousAt.eventually (lt_mem_nhds ho)
    filter_upwards [tendsto_fst.eventually (hj.eventually he), tendsto_snd.eventually hev]
      with z hz hl
    simp only [Pi.smul_apply, Pi.sub_apply, (hz (w z.1)).outer _ hl]
  · apply small_bound (c := c) hr
    have hev : ∀ᶠ y in 𝓝 x, y ∈ ring := continuous_rad.continuousAt
      (Icc_mem_nhds (lt_of_lt_of_le (by norm_num) hi) (ho.trans_lt (by norm_num)))
    filter_upwards [tendsto_fst.eventually (hj.eventually he), tendsto_snd.eventually hev]
      with z hz hl
    exact ⟨(hz (w z.1)).close.contDiffAt _ hl, (hz (w z.1)).close.bound _ hl⟩

/-- Dichotomy: the view is sweeping out of the splice toward
the connector (patch now out of sight), or it's bounded or moving
toward earlier times relative to the splice (both data and station
within O(δ) of the tangent). For convenience in the latter argument,
the patch-center error against the tangent converges even through the origin. -/
private theorem patch_limit (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ j in atTop, ∀ v, Patched k Setup.g (roll (f j v) (-N j)) η (c * δ j) (p j v))
    {u : Ultrafilter ι} (hj : Tendsto j u atTop) (ht : Test N u j n r) :
    TendsCOn k u (fun i => r i •
      (met (roll (roll (p (j i) (w i)) (N (j i))) (n i)) -
        met (station L (w i) (s (j i) (n i))))) 0 X := by
  intro x hx
  let m (i : ι) := N (j i) + n i
  by_cases hm : Tendsto m u atTop
  · refine (hf w hj ht x hx).congr ?_ (.refl ..)
    have hl : Tendsto (fun z => ell z.2 + len (m z.1)) (↑u ×ˢ 𝓝 x) atTop :=
      ((contDiffAt_ell (m := ∞) hx).continuousAt.tendsto.comp tendsto_snd).add_atTop
        (((len_top hp.period).comp hm).comp tendsto_fst)
    have hx' : ∀ᶠ y in 𝓝 x, y ∈ X := isOpen_X.mem_nhds hx
    filter_upwards [tendsto_fst.eventually (hj.eventually he), tendsto_snd.eventually hx',
      hl.eventually (eventually_gt_atTop (Real.log 0.25))] with z hz hy hl'
    simp only [Pi.smul_apply, Pi.sub_apply]
    rw [met_roll, met_roll, (hz (w z.1)).right ((zoom_X _).mpr hy)]
    rwa [ell_zoom hy, add_assoc, add_comm (len _), ← len_add]
  · have hr := ht.resolve_right (fun h => hm h.1)
    obtain ⟨b, hb⟩ := not_forall.mp (mt tendsto_atTop.2 hm)
    have hmb := Ultrafilter.eventually_not.mpr hb
    have hn : ∀ᶠ i in u, n i ≤ 0 := by
      filter_upwards [hmb, hj.eventually (hN.eventually (eventually_ge_atTop b))] with i hi hi'
      exact nonpos_of_add_le_right ((lt_of_not_ge hi).le.trans hi')
    let q i := Real.exp (len (m i))
    have hq : Tendsto q u (𝓟 (Icc 0 (Real.exp (len b)))) :=
      tendsto_principal.mpr (hmb.mono fun _ hi => ⟨(Real.exp_pos _).le,
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (Int.cast_le.mpr (lt_of_not_ge hi).le) hp.period.le)⟩)
    obtain ⟨Q, -, hQ⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map q) hq
    change Tendsto q u (𝓝 Q) at hQ
    have hz : TendsCAt k u (fun i => zoom (m i)) (fun y => Q • y) x := by
      refine ((tendsCAt_const hQ).smul tendsCAt_id).congr ?_ (.refl ..)
      exact .of_forall (fun _ => (zoom_eq ..).symm)
    have h1 := hz.andThen (center_limit w hf hp hs hN he hj hr _ (mem_univ _))
    have h2 := path_early w hp hs hj hn hr x hx
    refine (h1.sub h2).congr (.of_forall fun z => ?_) (.of_forall fun _ => sub_self _)
    simp only [Pi.smul_apply, Pi.sub_apply, ← smul_sub]
    rw [← met_roll, ← met_roll, echo_roll hp.echo, sub_sub_sub_cancel_right, roll_roll]

theorem Profile.patch (hf : Profile k L s N f) (hp : Path k L) (hs : Early s)
    (hN : Tendsto N atTop atTop)
    (he : ∀ᶠ j in atTop, ∀ v, Patched k Setup.g (roll (f j v) (-N j)) η (c * δ j) (p j v)) :
    Profile k L s N (fun j v => roll (p j v) (N j)) := by
  intro ι l j n r w hj ht x hx
  rcases eq_or_ne l ⊥ with rfl|hl
  · exact (contDiffAt_const (c := 0)).tendsCAt.congr (by simp) (.refl ..)
  · have : l.NeBot := ⟨hl⟩
    exact .of_ultrafilter fun u hu =>
      patch_limit w hf hp hs hN he (hj.mono_left hu) (ht.mono hu) x hx

end

/-! ### Pasting preserves the profile -/

structure Speed where
  C : ℝ
  lag : ℝ
  ρ : ℝ → ℝ
  pos : 0 < C
  lim : Tendsto ρ atTop (𝓝 0)

abbrev Solution [Setup] (m : ℕ) (T σ B : ℝ) (N : ℤ)
    (ob : Side → Set (V 4)) (sp : Side → Speed) (d : Side → ℝ)
    (g : Fabric) (h : Side → Glass) : Prop :=
  ∀ t : Side, Corrected t m (ob t) (sp t).C (sp t).lag (sp t).ρ σ (d t) B (start T N)
    (t.pull g) (h t)

variable [Setup]
variable {ob : Side → Set (V 4)} {sp : Side → Speed}
variable {B : ℕ → ℝ} {T σ c : ℝ}

private theorem film_limit {t : Side} {s : Speed} {a : ℝ}
    (hp : 0 < Setup.P) (ha : 0 < a) (hc : 0 ≤ c)
    {p q v : ι → Glass}
    (he : ∀ᶠ i in l,
      Corrected t k (ob t) s.C s.lag s.ρ σ (a * δ (j i)) (B (j i)) (start T (N (j i))) (p i) (q i) ∧
      Film t k (B (j i)) σ c (p i) (q i) (v i))
    (hj : Tendsto j l atTop) (ht : Test N l j n r) :
    TendsCOn k l (fun i => r i • (t.push (v i) ∘ zoom (n i))) 0 X := by
  apply t.tends_push (he.mono fun _ h _ => h.2.cap)
  intro x _
  let L := l ×ˢ 𝓝 x
  let y i (w : V 4) := w + tx (len (n i)) 0
  let d (z : ι × V 4) := δ (j z.1)
  have hd (z) : 0 < d z := δ_pos _
  let time (z : ι × V 4) := y z.1 z.2 0 - start T (N (j z.1))
  let rate z := |s.ρ (time z)| + a * d z
  let J (z : ι × V 4) := jnorm k (v z.1 ∘ y z.1) z.2
  have hw : ∀ᶠ z in L, ContDiffAt ℝ k (v z.1 ∘ y z.1) z.2 ∧
      J z ≤ c * s.C * a * d z ∧ J z ≤ c * rate z * a * d z := by
    filter_upwards [tendsto_fst.eventually he] with z hz
    obtain ⟨h, h'⟩ := hz
    refine ⟨h'.cd.contDiffAt.comp _ (contDiffAt_id.add contDiffAt_const), ?_⟩
    rw [show J z = jnorm k (v z.1) (y z.1 z.2) from jnorm_comp_add_right ..]
    have ad := (mul_pos ha (hd z)).le
    simp only [mul_assoc]
    by_cases hy : y z.1 z.2 ∈ t.work (B (j z.1))
    · have h1 := h'.bound _ hy
      refine ⟨h1.trans (mul_le_mul_of_nonneg_left (h.close.bound _ hy) hc),
        h1.trans (mul_le_mul_of_nonneg_left ((h.gain _ hy).trans ?_) hc)⟩
      exact mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self _) _) ad
    · rw [h'.jzero hy]
      have hpC := s.pos
      have := hd z
      unfold rate
      constructor <;> positivity
  rcases ht with h|⟨hn, rfl⟩
  · exact small_bound (c := c * s.C * a) h (hw.mono fun _ h => ⟨h.1, h.2.1⟩)
  have ht : Tendsto time L atTop := by
    have h1 : Tendsto (fun z => z.2 0 + T) L (𝓝 (x 0 + T)) :=
      ((continuous_apply _).continuousAt.tendsto.comp tendsto_snd).add_const T
    refine (h1.add_atTop ((len_top hp).comp (hn.comp tendsto_fst))).congr fun z => ?_
    simp only [time, y, start, Pi.add_apply, tx_zero, Function.comp_apply, len_add]
    ring
  have ht' : Tendsto rate L (𝓝 0) := by
    have h1 : Tendsto d L (𝓝 0) := δ_tendsto.comp (hj.comp tendsto_fst)
    simpa only [abs_zero, mul_zero, add_zero, rate, Function.comp_apply] using
      (s.lim.comp ht).abs.add (h1.const_mul a)
  have ht'' : Tendsto (fun z => c * rate z * a) L (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (ht'.const_mul c).mul_const a
  refine .of_tendsto_jnorm (hw.mono fun _ h => contDiffAt_const.smul h.1)
    (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ ht'')
  filter_upwards [hw] with z hz
  change jnorm k ((d z)⁻¹ • (v z.1 ∘ y z.1)) _ ≤ _
  rw [jnorm_const_smul _ hz.1, Real.norm_of_nonneg (inv_nonneg.mpr (hd z).le),
    inv_mul_le_iff₀ (hd z), mul_comm (d z)]
  exact hz.2.2

private theorem paste_profile {L : unitInterval → Lyric}
    {h d : ℕ → unitInterval → Side → Glass} {a : Side → ℝ}
    (hf : Profile k L s N f) (hp : 0 < Setup.P) (ha : ∀ t, 0 < a t) (hc : 0 ≤ c)
    (he : ∀ᶠ j in atTop, ∀ v,
      Solution k T σ (B j) (N j) ob sp (fun t => a t * δ j) (f j v) (h j v) ∧
      Pasted k (B j) σ c (f j v) (h j v) (d j v) (g j v)) :
    Profile k L s N g := by
  intro ι l j n r w hj ht x hx
  have hd (t : Side) := film_limit (p := fun i => t.pull (f (j i) (w i))) hp (ha t) hc
    ((hj.eventually he).mono fun i h => ⟨(h (w i)).1 t, (h (w i)).2.film t⟩) hj ht x hx
  refine add_scaled ?_ (hf w hj ht x hx)
  refine ((hd .west).add (hd .east)).congr ?_ (.of_forall fun _ => zero_add _)
  filter_upwards [tendsto_fst.eventually (hj.eventually he)] with z hz
  simp only [Pi.smul_apply, Pi.sub_apply, Function.comp_apply, met_roll,
    (hz (w z.1)).2.met_eq,
    Pi.add_apply, add_sub_cancel_left, smul_add]

/-! ## Assembly at the plateau epoch -/

/-- Product of the roll at a given sequence index, still in the
coordinates of the end of the plateau. `N` periods back is the splice.
`b` gives an index-independent buffer; before `b` (in splice coordinates)
we're still on the tangent.

We describe vacuum in either chamber, through a slightly narrower
region and with the same obstacle convention. -/
structure Rolled (k : ℕ) (ob : Side → Set (V 4)) (b B : ℝ) (N : ℤ)
    (f : Fabric) : Prop where
  high : High k f
  base : Base f
  core (x : V 4) : x ∈ X → ell x + len N < b → f x = Setup.g x
  vac (t : Side) (x : V 4) : x 0 ≤ B - 2 → R x ≤ wide → 0 ≤ t.dist x →
    ((∀ y, y ∉ ob t) ∨ ∃ K, IsClosed K ∧ x ∈ K ∧
      ∀ y ∈ K, 0 ≤ t.dist y →
        y 0 ≤ B - 2 ∧ R y ≤ wide ∧ y ∉ ob t ∧ PDE.PastStep (t.pull f) K y) →
    VacuumAt f (t.point x)

/-- Fixed-index continuity, through order k. -/
def Flows (k : ℕ) (f : unitInterval → Fabric) : Prop :=
  ∀ v, TendsCOn k (𝓝 v) (met ∘ f) (met (f v)) X

omit [Setup] in
theorem Flows.lower {f} (h : Flows k f) (hm : m ≤ k) : Flows m f :=
  fun _ _ hx => (h _ _ hx).of_le (by exact_mod_cast hm)

omit [Setup] in
theorem Flows.high {f} (h : Flows k f) (v) : High k (f v) :=
  fun _ hx => (h _ _ hx).contDiffAt

theorem Flows.shift {f} (h : Flows k f) (n : ℤ) : Flows k (fun v => roll (f v) n) :=
  fun v => tends_roll (h v) n

/-- Corrections continuously chosen when there are no obstacles on this side. -/
private def Repairs (t : Side) (k : ℕ) (ob : Set (V 4)) (sp : Speed) (σ d B a : ℝ)
    (g : unitInterval → Fabric) (h : unitInterval → Glass) : Prop :=
  (∀ v, Corrected t k ob sp.C sp.lag sp.ρ σ d B a (t.pull (g v)) (h v)) ∧
  (ob = ∅ → ∀ v, TendsCOn 2 (𝓝 v) h (h v) (interior (t.work B)))

private def Available (t : Side) (k : ℕ) (ob : Set (V 4)) (sp : Speed) (T σ d B a : ℝ)
    (f : unitInterval → Fabric) : Prop :=
  ∀ g, Flows 3 g →
    (∀ v, Comparison t (input k) (2*T) σ (t.pull Setup.g) d (t.pull (f v)) a (t.pull (g v))) →
    ∃ h, Repairs t k ob sp σ d B a g h

private def Works (k : ℕ) (ob : Side → Set (V 4)) (T σ : ℝ)
    (B : ℕ → ℝ) (f : ℕ → unitInterval → Fabric) (N : ℕ → ℤ) (sp : Side → Speed) : Prop :=
  ∀ t, ∀ n : ℕ, 0 < n → ∀ᶠ j in atTop,
    Available t k (ob t) (sp t) T σ (n * δ j) (B j) (start T (N j)) (f j)

omit [Setup] in
private theorem ev_sides {P : ι → Side → Prop} (h : ∀ t, ∀ᶠ i in l, P i t) :
    ∀ᶠ i in l, ∀ t, P i t := by
  filter_upwards [h .west, h .east] with i hw he t
  cases t <;> assumption

/-- Allocate splice lead time for each of a growing list of possible
bounds on the error. Later we cash in just a single choice on each side.
This way we can splice first and see what bound is needed afterwards. -/
private theorem choose_length {η : ℝ} (hg : Grid η σ T) (hp : 0 < Setup.P)
    (hb : ∀ j, 1 ≤ B j)
    (hf : ∀ᶠ j in atTop, Flows (input k) (f j) ∧ ∀ v, Base (f j v))
    (ht : ∀ t, Turns t k (t.pull Setup.g) (ob t)) :
    ∃ N sp, Tendsto N atTop atTop ∧ Works k ob T σ B f N sp := by
  have hT := hg.time
  choose ε hε C hC lag hlag ρ hρ h using
    fun t => ht t (2*T) (by positivity) σ hg.collar
  let sp (t) : Speed := ⟨C t, lag t, ρ t, hC t, hρ t⟩
  let P (j : ℕ) (t : Side) (n : ℕ) (a : ℝ) : Prop :=
    (n * δ j ∈ Ioc 0 (ε t) ∧ Flows (input k) (f j) ∧ ∀ v, Base (f j v)) →
    Available t k (ob t) (sp t) T σ (n * δ j) (B j) a (f j)
  have h1 (j : ℕ) (t : Side) (n : ℕ) : ∀ᶠ a in atBot, P j t n a := by
    unfold P
    rw [eventually_imp_distrib_left]
    rintro ⟨hd, hf, hbase⟩
    filter_upwards [h t _ hd _ (hb j) _ (fun v => t.geometry_pull (hf.high v) (hbase v))
      (fun v => t.tends (hf v))] with a ha g hg cmp
    exact ha _ cmp (fun v => t.tends (hg v))
  have h2 (j : ℕ) (t : Side) : ∀ᶠ a in atBot, ∀ n ≤ j, P j t n a :=
    (eventually_all_finite (finite_Iic j)).mpr (fun n _ => h1 j t n)
  have hs : Tendsto (start T) atTop atBot := by
    unfold start
    simpa only [sub_eq_add_neg, Function.comp_apply] using
      tendsto_atBot_add_const_right _ (-T) (tendsto_neg_atTop_atBot.comp (len_top hp))
  have h3 (j : ℕ) : ∃ b ≥ (j:ℤ), ∀ t n, n ≤ j → P j t n (start T b) :=
    ((eventually_ge_atTop _).and (hs.eventually (ev_sides (h2 j)))).exists
  choose N hN he using h3
  refine ⟨N, sp,
    tendsto_atTop_mono hN tendsto_natCast_atTop_atTop, fun t n hn => ?_⟩
  have hd : Tendsto (fun j => n * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using δ_tendsto.const_mul (n:ℝ)
  filter_upwards [eventually_ge_atTop n, hd.eventually (ge_mem_nhds (hε t)), hf]
    with j hj hj' hfj
  exact he j t n hj ⟨⟨mul_pos (by positivity) (δ_pos _), hj'⟩, hfj⟩

private theorem pasted_vac [CurvatureAPI] {B : ℝ} {N : ℤ} {a : Side → ℝ}
    {g f : Fabric} {h d : Side → Glass}
    (hf : Pasted k B σ c g h d f) (hd : High 2 f) (hb : Base f)
    (hs : Solution k T σ B N ob sp a g h)
    (t : Side) (x : V 4) (ht : x 0 ≤ B - 2) (hr : R x ≤ wide) (hx : 0 ≤ t.dist x)
    (hv : (∀ y, y ∉ ob t) ∨ ∃ K, IsClosed K ∧ x ∈ K ∧
      ∀ y ∈ K, 0 ≤ t.dist y →
        y 0 ≤ B - 2 ∧ R y ≤ wide ∧ y ∉ ob t ∧ PDE.PastStep (t.pull f) K y) :
    VacuumAt f (t.point x) := by
  refine (t.vac_pull hd hb).mp (Vac.congr ?_ (hf.pull_eq ht hr hx))
  have hm := mem_work ht hr hx
  rcases hv with hv|⟨K, hK, hxK, hv⟩
  · exact (hs t).vac univ isClosed_univ (fun y _ =>
      ⟨hv y, fun _ _ _ => .of_forall fun _ => mem_univ _⟩) x ⟨mem_univ _, hm⟩
  refine (hs t).vac K hK ?_ x ⟨hxK, hm⟩
  rintro y ⟨hy, hyw⟩
  obtain ⟨ht', hr', hy', hstep⟩ := hv y hy hyw.2.1
  refine ⟨hy', ?_⟩
  rwa [PDE.PastStep, ← (hf.pull_eq ht' hr' hyw.2.1).eq_of_nhds]

omit [Setup] in
private theorem choose_ev {α : Type} [Nonempty α] {P : ι → α → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ u : ι → α, ∀ᶠ i in l, P i (u i) := by
  obtain ⟨_, he, hp⟩ := eventually_iff_exists_mem.mp h
  choose! u hu using hp
  exact ⟨u, mem_of_superset he hu⟩

variable {L : unitInterval → Lyric}

def Stays (k : ℕ) (ob : Side → Set (V 4)) (b B : ℝ) (N : ℤ) (f : unitInterval → Fabric) : Prop :=
  (∀ v, Rolled k ob b B N (f v)) ∧ ((∀ t, ob t = ∅) → Flows 2 f)

private theorem paste_sequence [CurvatureAPI] (hk : 2 ≤ k)
    (hp : Path k L) (hs : Early s) (hg : Profile k L s N g) {b : ℝ}
    (hc : ∀ᶠ j in atTop, Flows k (g j) ∧
      (∀ v, ∀ x ∈ X, ell x + len (N j) < b → met (g j v) x = met Setup.g x))
    (hσ : 0 < σ) {a : Side → ℝ} (ha : ∀ t, 0 < a t)
    (he : ∀ᶠ j in atTop, ∃ h : unitInterval → Side → Glass,
      ∀ t, Repairs t k (ob t) (sp t) σ (a t * δ j) (B j) (start T (N j)) (g j) (fun v => h v t)) :
    ∃ f b, Profile k L s N f ∧
      ∀ᶠ j in atTop, Stays k ob b (B j) (N j) (f j) := by
  obtain ⟨h, hh⟩ := choose_ev he
  obtain ⟨c, hc0, paste⟩ := pastes k
  have he' : ∀ᶠ j in atTop,
      ∃ (d : unitInterval → Side → Glass) (f : unitInterval → Fabric),
        ∀ v, Pasted k (B j) σ c (g j v) (h j v) (d v) (f v) := by
    filter_upwards [hh] with j hj
    choose d f hf using fun v => paste hσ (fun t => ⟨_, _, _, _, _, _, (hj t).1 v⟩)
    exact ⟨d, f, hf⟩
  obtain ⟨d, hd⟩ := choose_ev he'
  obtain ⟨f, hf⟩ := choose_ev hd
  have hf' : Profile k L s N f := paste_profile hg hp.period ha hc0
    ((hh.and hf).mono fun _ hj v => ⟨fun t => (hj.1 t).1 v, hj.2 v⟩)
  obtain ⟨D, hD⟩ := ell_bounds
  let M := max (sp .west).lag (sp .east).lag
  have hM (t : Side) : (sp t).lag ≤ M := by
    cases t
    · exact le_max_left ..
    · exact le_max_right ..
  refine ⟨f, min b (-T - M - D), hf', ?_⟩
  filter_upwards [hc, hh, hf, hf'.base hp hs] with j hc' hj hfj hb
  refine ⟨?_, fun hob v => Pasted.tends hfj (hc'.1.lower hk v) (fun t => (hj t).2 (hob t) v)⟩
  intro v
  specialize hfj v
  specialize hb v
  have high := hfj.high (hc'.1.high v)
  refine ⟨high, hb, ?_, pasted_vac hfj (high.lower hk) hb (fun t => (hj t).1 v)⟩
  intro x hx hl
  rw [lt_min_iff] at hl
  apply EAlg.mat_injective
  change met (f j v) x = met Setup.g x
  rw [hfj.unchanged, hc'.2 v x hx hl.1]
  rintro t y rfl hy
  apply ((hj t).1 v).early y hy
  have hy' := (abs_le.mp (hD t y (Side.buffer_bound (Side.work_buffer hy)))).1
  rw [start]
  linarith only [hl.2, hM t, hy']

private theorem patch_sequence [CurvatureAPI] (hk : 2 ≤ k)
    {η : ℝ} {p : ℕ → unitInterval → Fabric}
    (hp : Path (input k) L) (hs : Early s)
    (hf : Profile (input k) L s N f)
    (hv : Clean Setup.g)
    (hN : Tendsto N atTop atTop) (hg : Grid η σ T)
    (hw : Works k ob T σ B f N sp)
    (he : ∀ᶠ j in atTop, ∀ v, Patched (input k) Setup.g (roll (f j v) (-N j)) η (c * δ j) (p j v))
    (hflow : ∀ᶠ j in atTop, Flows (input k) (p j))
    (he' : ∀ᶠ j in atTop, ∀ v, Clean (roll (f j v) (-N j))) :
    ∃ f' b, Profile k L s N f' ∧
      ∀ᶠ j in atTop, Stays k ob b (B j) (N j) (f' j) := by
  let g j v := roll (p j v) (N j)
  have hp' : Profile (input k) L s N g := hf.patch hp hs hN he
  have hd : ∀ᶠ j in atTop, Flows (input k) (g j) :=
    hflow.mono fun _ h => h.shift _
  have hk' : k ≤ input k := by unfold input; omega
  have sol (t : Side) :
      ∃ a > 0, ∀ᶠ j in atTop,
        ∃ h, Repairs t k (ob t) (sp t) σ (a * δ j) (B j) (start T (N j)) (g j) h := by
    obtain ⟨d, hd0, hpl⟩ := hp'.plateau_bound hp hs (hd.mono fun _ h => h.high) t
    obtain ⟨n, hn⟩ := exists_nat_gt d
    have hn0 := hd0.trans hn
    refine ⟨n, hn0, ?_⟩
    have hl := ((len_top hp.period).comp hN).eventually (eventually_ge_atTop (T+1))
    filter_upwards [hw t n (by exact_mod_cast hn0), he, he', hl, hp'.base hp hs, hpl, hd]
      with j hwj hj hj' hlj hb hc hdj
    exact hwj _ (hdj.lower (by unfold input; omega)) (fun v =>
      (hj v).comparison (hk.trans hk') hg hv (hj' v) hlj (hb v)
        (PDE.CBall.mono (hc v) (mul_le_mul_of_nonneg_right hn.le (δ_pos j).le)))
  choose a ha hq using sol
  refine paste_sequence (B := B) (sp := sp) (T := T) (b := Real.log 0.04) hk
    (hp.lower hk') hs (hp'.lower hk') ?_ hg.collar.1 ha ?_
  · filter_upwards [hd, he] with j hdj hej
    exact ⟨hdj.lower hk', fun v _ hx => (hej v).left hp.echo hx⟩
  · filter_upwards [ev_sides hq] with j hj
    choose h hh using hj
    exact ⟨fun v t => h t v, hh⟩

abbrev reserve (k : ℕ) := input k + 1000

/-- Higher-order input for the roll. A connector with errors o(δ)
in all epochs supplies the profile for every choice of N. -/
structure Connector (k : ℕ) (L : unitInterval → Lyric) (s : Schedule)
    (f : ℕ → unitInterval → Fabric) : Prop where
  profile (N : ℕ → ℤ) : Profile k L s N f
  flow : ∀ᶠ j in atTop, Flows k (f j)
  clean : ∀ᶠ j in atTop, ∀ v, Clean (f j v)

theorem rolling [Binding.API] [CurvatureAPI] (hk : 2 ≤ k)
    (hp : Path (reserve k) L)
    (hs : Early s) (hf : Connector (reserve k) L s f)
    (hgood : Good Setup.g) (hv : Clean Setup.g)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall (met Setup.g) (tx 0 y) 0.001)
    (ht : ∀ t, Turns t k (t.pull Setup.g) (ob t)) (hb : ∀ j, 1 ≤ B j) :
    ∃ N, Tendsto N atTop atTop ∧ ∃ g b, Profile k L s N g ∧
      ∀ᶠ j in atTop, Stays k ob b (B j) (N j) (g j) := by
  have hk' : 100 ≤ input k := by unfold input; omega
  have hkr : input k ≤ reserve k := Nat.le_add_right ..
  have hk2 : 2 ≤ reserve k := (by omega : 2 ≤ input k).trans hkr
  obtain ⟨η, hη, ε, hε, C, _, prep⟩ := patch hk' hp.high hgood hv hw
  obtain ⟨σ, T, hg⟩ := grid hη
  have base := Profile.base (hf.profile 0) hp hs
  obtain ⟨N, sp, hN, works⟩ := choose_length hg hp.period hb
    ((hf.flow.mono fun _ h => h.lower hkr).and base) ht
  have hf' : Profile _ _ _ _ _ := hf.profile N
  obtain ⟨d, hd, bound⟩ := hf'.ring_bound hp hs (hf.flow.mono fun _ h => h.high)
  have hd' : Tendsto (fun j => d * δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using δ_tendsto.const_mul d
  have he : ∀ᶠ j in atTop, ∀ v, Clean (roll (f j v) (-N j)) := by
    filter_upwards [hf.flow, hf.clean, base] with j hj hvj hbj v
    exact (hvj v).roll ((hj.lower hk2).high v) (hbj v) _
  have he' : ∀ᶠ j in atTop, ∃ p, Flows (input k) p ∧
      ∀ v, Patched (input k) Setup.g (roll (f j v) (-N j)) η (C * d * δ j) (p v) := by
    filter_upwards [hf.flow, he, hN.eventually (eventually_ge_atTop 0), bound,
      hd'.eventually (ge_mem_nhds hε)] with j hj hvj hNj hbj hdj
    rw [mul_assoc]
    obtain ⟨p, pat, flow⟩ := prep _ ⟨mul_pos hd (δ_pos j), hdj⟩ _ (hj.shift _) hvj
      (fun v => hbj v _ (neg_nonpos.mpr hNj))
    exact ⟨p, flow, pat⟩
  obtain ⟨p, he''⟩ := choose_ev he'
  exact ⟨N, hN, patch_sequence hk (hp.lower hkr) hs (hf'.lower hkr) hv hN hg
    works (he''.mono fun _ h => h.2) (he''.mono fun _ h => h.1) he⟩

end

/-! ## Back to final coordinates -/

private theorem graph_step {Γ : RadGraph} (hr : Γ.Reg 2 univ) {g : Glass}
    (hout : Γ.Outflow g univ)
    {x : V 4} (hx : Γ.gap x ≤ 0) (hs : Sliced (g x)) :
    PDE.PastStep g {y | Γ.gap y ≤ 0} x := by
  rcases hx.eq_or_lt with hx|hx
  case inr =>
    exact .of_mem_nhds ((hr.eventually_neg (mem_univ _) hx).mono fun _ h => h.le)
  intro v hv hb
  have hd := (hr.cd_gap_zero (mem_univ _) hx).differentiableAt (by decide)
  let w := tx 0 (angle (sp x))
  have hw : fderiv ℝ Γ.gap x w = 1 :=
    RadGraph.fderiv_gap_ray (hr.sp_ne (mem_univ _) hx) hd
  have ht : Tendsto (fun t : ℝ => v - t • w) (𝓝[>] 0) (𝓝 v) := by
    have h : Continuous (fun t : ℝ => v - t • w) := by fun_prop
    simpa only [zero_smul, sub_zero] using h.continuousAt (x := 0) |>.continuousWithinAt
      (s := Ioi 0) |>.tendsto
  obtain ⟨t, ht0, hbt⟩ :=
    (eventually_mem_nhdsWithin.and
      ((tendsto_const_nhds.bil ht ht).eventually (gt_mem_nhds hb))).exists
  have hvt : (v - t • w) 0 = v 0 := by simp [w]
  have hp := hout (mem_univ _) hx (hs.causal_iff.mpr ⟨hbt.le, hvt.symm ▸ hv.le⟩)
  rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_nonneg] at hp
  have hneg : fderiv ℝ Γ.gap x (-v) < 0 := by
    rw [map_neg, neg_lt_zero]; exact lt_of_lt_of_le ht0 hp
  have ha : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
    have ha := (hasDerivAt_const (0:ℝ) x).sub ((hasDerivAt_id' (0:ℝ)).smul_const v)
    rw [one_smul, zero_sub] at ha
    exact ha
  have he : HasFDerivAt Γ.gap (fderiv ℝ Γ.gap x) ((fun t : ℝ => x - t • v) 0) := by
    simpa only [zero_smul, sub_zero] using hd.hasFDerivAt
  have hd' : HasDerivAt (fun t : ℝ => Γ.gap (x - t • v)) (fderiv ℝ Γ.gap x (-v)) 0 :=
    he.comp_hasDerivAt (l := Γ.gap) (l' := fderiv ℝ Γ.gap x) _ ha
  filter_upwards [eventually_mem_nhdsWithin,
    hd'.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)] with u hu hu'
  rw [smul_eq_mul, zero_add, zero_smul, sub_zero, hx, sub_zero, inv_mul_lt_iff₀ hu, mul_zero] at hu'
  exact hu'.le

section
variable [Setup] [ECore]

private def Tested (f : Fabric) (m : ℝ) (off : ℤ) (u : V 4) : Prop :=
  Setup.z.crease = true ∨
  (Setup.z.crease = false ∧ ∃ Γ : RadGraph, Γ.Reg 2 univ ∧
    (∀ t x, rad x = 1 → Γ.r (t, x) ≤ 0.183) ∧
    Γ.Outflow (ge f) univ ∧
    (∀ t x, rad x = 1 → t ≤ len off → Γ.r (t, x) ≤ ECore.Γ.r (t, x) + m) ∧
    Γ.gap u ≤ 0)

def EdgeEcho : Prop :=
  Setup.z.crease = false → ∀ (t : ℝ) x, rad x = 1 → ∀ n : ℤ,
    ECore.Γ.r (t + len n, x) = ECore.Γ.r (t,x)

omit [Setup] [ECore] in
private theorem wide_gap {Γ : RadGraph} (h : ∀ t x, rad x = 1 → Γ.r (t, x) ≤ 0.183)
    {x : V 4} (hx : Γ.gap x ≤ 0) : R x ≤ wide :=
  (sub_nonpos.mp hx).trans ((h _ _ (rad_angle _)).trans (by norm_num [wide]))

private theorem obstruction {f : Fabric} {m B : ℝ} {off : ℤ} {x : V 4}
    (he : EdgeEcho) (hf : Base f) (ht : x 0 ≤ B - 2)
    (test : Tested (roll f (-off)) m off (x + tx (len off) 0)) :
    (∀ y, y ∉ obstacle .east m) ∨
    ∃ K, IsClosed K ∧ x ∈ K ∧
      ∀ y ∈ K, 0 ≤ Side.east.dist y →
        y 0 ≤ B - 2 ∧ R y ≤ wide ∧ y ∉ obstacle .east m ∧
        PDE.PastStep (ge f) K y := by
  rcases test with hc|⟨ha, Γ, hr, hb, hout, hl, hx⟩
  · left; intro y hy; exact Bool.false_ne_true (hy.2.1.symm.trans hc)
  right
  have hcl : IsClosed {y | Γ.gap y ≤ 0} := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun y hy => ?_)
    exact (hr.eventually_pos (mem_univ _) (lt_of_not_ge hy)).mono fun _ h => h.not_ge
  let z : V 4 := tx (len off) 0
  refine ⟨{y | y 0 ≤ B - 2} ∩ {y | Γ.gap (y+z) ≤ 0},
    (isClosed_le (continuous_apply _) continuous_const).inter
      (hcl.preimage (continuous_id.add continuous_const)),
    ⟨ht, hx⟩, ?_⟩
  rintro y ⟨hyt, hy⟩ hd
  change Γ.gap (y + tx (len off) 0) ≤ 0 at hy
  have hyw := wide_gap hb hy
  rw [R_shift] at hyw
  refine ⟨hyt, hyw, ?_, ?_⟩
  · rintro ⟨-, -, ht0, ho⟩
    rw [RadGraph.gap, RadGraph.base, sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero] at hy
    have h' := hl _ _ (rad_angle (sp y))
      (show y 0 + len off ≤ len off from add_le_of_nonpos_left ht0)
    rw [he ha _ _ (rad_angle _)] at h'
    exact ho.not_ge (sub_le_iff_le_add'.mpr ((sub_nonpos.mp hy).trans h'))
  · have hm : ge (roll f (-off)) (y+z) = ge f y := by
      change Side.east.pull _ (y + tx (len off) 0) = _
      rw [Side.east.pull_roll, add_assoc, ← tx_add, len_neg]
      simp [Side.pull]
    have hs : Sliced (ge (roll f (-off)) (y+z)) := by
      rw [hm]
      exact hf.sliced_e (le_trans (by norm_num [rim]) (sub_nonneg.mp hd))
    intro v hv hb
    filter_upwards [eventually_mem_nhdsWithin, graph_step hr hout hy hs v hv
      (show bil (ge _ (y+z)) v v < 0 by rwa [hm])] with a a0 h
    constructor
    · exact (sub_le_self _ (mul_pos a0 hv).le).trans hyt
    · change Γ.gap (y - a • v + z) ≤ 0
      rw [sub_add_eq_add_sub]; exact h

private def Sized (l B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ (t : Side) x, R x ≤ wide → ell (t.point x) ≤ l → x 0 ≤ B - 2

omit [Setup] [ECore] in
private theorem sizing (l : ℝ) : ∃ B, Sized l B := by
  obtain ⟨C, hc⟩ := ell_bounds
  refine ⟨max 1 (l+C+2), le_max_left .., fun t x hx hl => ?_⟩
  rw [le_sub_iff_add_le]
  apply le_max_of_le_right
  linarith only [hl, (abs_le.mp (hc t x (hx.trans (by norm_num [wide])))).1]

private theorem vacuum_final [CurvatureAPI]
    {k : ℕ} (hk : 2 ≤ k) {m b B l : ℝ} {N off : ℤ} {f : Fabric}
    (hf : Rolled k (fun t => obstacle t m) b B N f) (hz : Sized l B)
    (he : EdgeEcho) {u : V 4}
    (test : Tested (roll f (-off)) m off u)
    (hr : R u ≤ wide) (hl : rad (ofE u) ≤ Real.exp (l + len off)) :
    VacuumAt (roll f (-off)) (ofE u) := by
  apply VacuumAt.roll (hf.high.lower hk) hf.base (ofE_ne u)
  have h : ell (zoom (-off) (ofE u)) ≤ l := by
    rw [ell_zoom (ofE_ne u), len_neg, ← sub_eq_add_neg, sub_le_iff_le_add, ← Real.exp_le_exp,
      exp_ell (ofE_ne u)]
    exact hl
  let x := u + tx (len (-off)) 0
  have e : zoom (-off) (ofE u) = Side.east.point x := Side.east.zoom_point ..
  rw [e] at h ⊢
  have rx : R x ≤ wide := by simpa [x] using hr
  rcases le_total rim (R x) with hside|hside
  · have ht := hz.2 _ _ rx h
    refine hf.vac _ _ ht rx (sub_nonneg.mpr hside) (obstruction (off := off) he hf.base ht ?_)
    rw [show x + tx (len off) 0 = u by simp [x, add_assoc, ← tx_add]]
    exact test
  · let y := Side.west.inv (Side.east.point x)
    have ey : Side.west.point y = Side.east.point x := Side.west.point_inv (Side.east.point_mem x)
    have ry : R y = R x := Side.west.R_inv_point ..
    have ry' : R y ≤ wide := ry.trans_le rx
    rw [← ey] at h ⊢
    exact hf.vac _ _ (hz.2 _ _ ry' h) ry' (sub_nonneg.mpr (ry.trans_le hside))
      (.inl fun _ ho => by cases ho.1)

/-- Schedule relative to plateau coordinates. -/
structure Paced (pace : ℝ → ℝ) (s : Schedule) (top : ℕ → ℤ) : Prop extends Early s where
  mono (j : ℕ) : Monotone (s j)
  slow (j : ℕ) (n : ℤ) : s j (n+1) - s j n ≤ pace (δ j)
  late (j : ℕ) (n : ℤ) : top j - (j:ℤ) ≤ n → s j n = 1
  top_nonneg (j : ℕ) : 0 ≤ top j

/- Late rebase by a fixed additional number of epochs. -/

section

variable {k : ℕ} {m b B : ℝ} {N : ℤ} {f : Fabric}

omit [ECore] in
private theorem core_buffer (hp : 0 < Setup.P) (b : ℝ) :
    ∃ e : ℤ, ∀ x ∈ X, rad x ≤ Real.exp 100 ∨
      (∃ u, x = ofE u ∧ R u ≤ 0.21 ∧ u 0 ≤ 1) → ell x - len e < b := by
  obtain ⟨C, hC⟩ := ell_bounds
  obtain ⟨e, he⟩ := ((len_top hp).eventually
    (eventually_gt_atTop (max 100 (C+1) - b))).exists
  refine ⟨e, fun x hx hr => ?_⟩
  rw [sub_lt_comm]
  refine lt_of_le_of_lt (sub_le_sub_right ?_ _) he
  rcases hr with hr|⟨u, rfl, hu, ht⟩
  · exact le_max_of_le_left (Real.exp_le_exp.mp ((exp_ell hx).trans_le hr))
  · have h : ell (ofE u) - u 0 ≤ C :=
      (abs_le.mp (hC .east u (hu.trans (by norm_num)))).2
    exact le_max_of_le_right (by linarith only [h, ht])

private theorem core_final (hf : Rolled k (fun t => obstacle t m) b B N f)
    (he : Echo Setup.p Setup.g) {e : ℤ} {x : V 4} (hx : x ∈ X) (hl : ell x - len e < b) :
    roll f (-(N + e)) x = Setup.g x := by
  have hl' : ell (zoom (-(N+e)) x) + len N < b := by
    rw [ell_zoom hx, len_neg, len_add]
    linarith only [hl]
  exact (hf.core _ ((zoom_X _).mpr hx) hl').trans (he.int_mul (-(N+e)) x)

end

variable {L : unitInterval → Lyric}

omit [ECore] in
/-- Replace the station by that of a limiting walk. This uses precisely
the Focus restriction: changing walks only needs unscaled continuity off
their common detuning prefix. -/
private theorem station_diff {k : ℕ} (hp : Path k L)
    {ι : Type} {l : Filter ι} {w : ι → unitInterval} {v : unitInterval}
    (hw : Tendsto w l (𝓝 v)) {r t : ι → ℝ} (ht : ∀ i, t i ∈ Icc 0 1)
    (hf : Setup.z.crease = true → Tendsto t l (𝓝 0) ∨ r = 1) :
    TendsCOn k l (fun i => r i •
      (met (station L (w i) (t i)) - met (station L v (t i)))) 0 X := by
  intro x hx
  by_cases hr : r = 1
  case neg =>
    have he : ∀ᶠ i in l, t i ≤ 0.1 ∨ Setup.z.crease = false := by
      cases hc : Setup.z.crease
      · exact .of_forall fun _ => .inr rfl
      · exact (((hf hc).resolve_right hr).eventually
          (ge_mem_nhds (by norm_num : (0:ℝ) < 0.1))).mono fun _ h => .inl h
    refine (contDiffAt_const (c := 0)).tendsCAt.congr ?_ (.refl ..)
    filter_upwards [tendsto_fst.eventually he] with z hz
    rw [hp.same _ v _ hz, sub_self, smul_zero]
    rfl
  subst r
  simp only [Pi.one_apply, one_smul]
  rcases eq_or_ne l ⊥ with rfl|hl
  · exact (contDiffAt_const (c := 0)).tendsCAt.congr (by simp) (.refl ..)
  · have : l.NeBot := ⟨hl⟩
    refine .of_ultrafilter fun u hu => ?_
    obtain ⟨s, _, hs⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map t)
      (show Tendsto t u (𝓟 (Icc 0 1)) from tendsto_principal.mpr (.of_forall ht))
    change Tendsto t u (𝓝 s) at hs
    have h := hp.curve (v, s) x hx
    exact ((h.reindex ((hw.mono_left hu).prodMk_nhds hs)).sub
      (h.reindex (tendsto_const_nhds.prodMk_nhds hs))).congr (.of_forall fun _ => rfl)
        (.of_forall fun _ => sub_self _)

variable [Target]

omit [ECore] in
private theorem errors_east [Lyric] (r : Reel) {ι : Type} (l : Filter ι)
    (j : ι → ℕ) (n : ι → ℤ) (c : ι → ℝ)
    (h : TendsCOn reelOrder l (fun i => c i •
      (met (roll (r.g (j i)) (n i)) - met (Lyric.g (r.s (j i) (n i))))) 0 X) :
    TendsCOn reelOrder l (fun i => c i •
      ((fun u => ge (r.g (j i)) (u + tx (n i * Setup.P) 0)) -
        ge (Lyric.g (r.s (j i) (n i))))) 0 univ := by
  intro x hx
  refine (Side.east.tends_pull h x hx).congr (.of_forall fun z => ?_) (.refl ..)
  simp only [Pi.smul_apply, Pi.sub_apply, Side.east.pull_roll]
  rfl

/-- Given tangent and connector data for the requested pace, unspool. -/
theorem unspool [CurvatureAPI] [Binding.API] [RollSupport]
    {s : Schedule} {top : ℕ → ℤ} {pace : ℝ → ℝ} {f : ℕ → unitInterval → Fabric}
    (hk : reelOrder ≤ Setup.θ.W)
    (hp : Path (reserve Setup.θ.W) L)
    (hs : Paced pace s top)
    (hf : Connector (reserve Setup.θ.W) L s f)
    (hgood : Good Setup.g) (hv : Clean Setup.g) (he : EdgeEcho)
    (hw : ∃ y, rad y = 0.125 ∧ Coord.WBall (met Setup.g) (tx 0 y) 0.001)
    (ha : ∀ v, station L v 1 = Setup.anchor.g) :
    ∃ A : Album, A.Good L pace := by
  have hk2 : 2 ≤ Setup.θ.W := le_trans (by unfold reelOrder; omega) hk
  have hp' := (hp.lower (show Setup.θ.W ≤ reserve Setup.θ.W by
    unfold reserve input; omega)).lower hk
  let l (j : ℕ) := len (top j) + j
  choose B hB using fun j => sizing (l j)
  obtain ⟨m, hm, ht⟩ := RollSupport.turns
  obtain ⟨N, hN, g, b, hg, tail⟩ :=
    rolling hk2 hp hs.toEarly hf hgood hv hw ht (fun j => (hB j).1)
  obtain ⟨e, he'⟩ := core_buffer hp.period b
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp tail
  let i j := j + j₀
  have hji (j) : j ≤ i j := Nat.le_add_right ..
  have hi : Tendsto i atTop atTop := tendsto_atTop_mono hji tendsto_id
  have hr0 (j) := hj₀ (i j) (Nat.le_add_left ..)
  let o (j) := N (i j) + e
  let A : Album :=
    { δ := δ ∘ i
      off := o
      top := fun j => o j + top (i j)
      s := fun j n => s (i j) (-o j + n)
      g := fun j v => roll (g (i j) v) (-o j)
      L := fun j => Real.exp (l (i j) + len (o j)) }
  refine ⟨A, ?_, ?_⟩
  case refine_2 =>
    intro hc j v
    have hob (t) : obstacle t m = ∅ := by simp [obstacle, hc]
    exact (((hr0 j).2 hob).shift (-o j)) v
  intro w v hw
  have hr (j) := (hr0 j).1 (w j)
  let := L v
  let r := A.take w
  change r.Unspools pace
  have ho : Tendsto o atTop atTop := tendsto_atTop_add_const_right _ e (hN.comp hi)
  have htop : Tendsto r.top atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (hs.top_nonneg _)) ho
  have err {ι : Type} (F : Filter ι) (j : ι → ℕ) (n : ι → ℤ) (c : ι → ℝ)
      (hj : Tendsto j F atTop) (test : r.Test F j n c) (focus : r.Focus F j n c) :
      TendsCOn reelOrder F (fun z => c z • (met (roll (r.g (j z)) (n z)) -
        met (Lyric.g (r.s (j z) (n z))))) 0 X := by
    have tt : Test N F (i ∘ j) (fun z => -o (j z) + n z) c := by
      rcases test with sm|⟨hn, hc⟩
      · exact .inl sm
      refine .inr ⟨(tendsto_atTop_add_const_left _ (-e) hn).congr fun z => ?_, hc⟩
      simp only [Function.comp_apply, o]; omega
    intro x hx
    have hrange (z) : r.s (j z) (n z) ∈ Icc 0 1 :=
      ⟨(δ_pos _).le.trans (hs.range _ _).1, (hs.range _ _).2⟩
    refine add_scaled ?_ (station_diff hp' (hw.comp hj) hrange focus x hx)
    refine ((hg.lower hk) (w ∘ j) (hi.comp hj) tt x hx).congr (.of_forall fun z => ?_) (.refl ..)
    rw [← roll_roll]
    rfl
  refine ⟨fun _ => δ_mem _, δ_tendsto.comp hi, ho, htop, fun _ _ => hs.range _ _,
    fun _ _ _ h => hs.mono _ (by gcongr), ?_, ?_, ?_, ?_, fun j => base_roll (hr j).base _,
    fun j _ hx => (((hr j).high.lower hk).roll _) _ hx, ?_, ?_, ?_, ?_,
    err,
    fun F j n c hj test focus => errors_east r F j n c (err F j n c hj test focus)⟩
  · intro j n
    simpa only [r, Album.take, A, Function.comp_apply, add_assoc] using hs.slow (i j) (-o j + n)
  · intro j n hn
    change n ≤ o j at hn
    exact hs.early _ _ (by omega)
  · intro j n hn
    apply hs.late
    change o j + top (i j) - (j:ℤ) ≤ n at hn
    have := hji j
    omega
  · intro H
    refine ⟨Real.tendsto_exp_atTop.comp ((len_top hp.period).comp htop), ?_, ?_⟩
    · refine (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp hi)).congr
        (fun j => ?_)
      change Real.exp (i j) = Real.exp _ / Real.exp (len (o j + top (i j)))
      rw [← Real.exp_sub, len_add (o j) (top (i j))]
      congr 1
      dsimp only [l]
      ring
    · have hc : Tendsto (fun j => s (i j) (top (i j))) atTop (𝓝 1) :=
        tendsto_const_nhds.congr (fun _ => (hs.late _ _ (sub_le_self _ (by positivity))).symm)
      intro x hx
      rw [← ha v]
      have hk' : vesselOrder ≤ reelOrder := by unfold vesselOrder reelOrder; omega
      refine ((Profile.limit (hg.lower hk) hp' hi hw hc x hx).of_le
        (by exact_mod_cast hk')).congr (.of_forall ?_) (.refl ..)
      rintro ⟨j, y⟩
      change met (roll (g (i j) (w j)) (top (i j))) y =
        met (roll (g (i j) (w j)) (-o j)) (Real.exp (len (o j + top (i j))) • y)
      rw [← zoom_eq, ← met_roll, roll_roll, neg_add_cancel_left]
  · exact fun j _ hx hl => core_final (hr j) hp.echo hx (he' _ hx (.inl hl))
  · intro j u hu ht
    have hx := ofE_ne u
    have hc : r.g j (ofE u) = Setup.g (ofE u) :=
      core_final (hr j) hp.echo hx (he' _ hx (.inr ⟨u, rfl, hu, ht⟩))
    simp only [ge, back, place, met, hc]
  · refine fun hfalse => ⟨m, hm, fun j Γ reg bound out near u hu hl => ?_⟩
    have upper := fun t x hx => (bound t x hx).2
    exact vacuum_final hk2 (hr j) (hB _) he
      (.inr ⟨hfalse, Γ, reg, upper, out, near, hu⟩) (wide_gap upper hu) hl
  · exact fun htrue j _ => vacuum_final hk2 (hr j) (hB _) he (.inl htrue)

end

/-! ### Putting in connector data -/

variable [Setup] {L : unitInterval → Lyric}

/-- Connector capability needed from pacing along the lyric. -/
def Shadowing (k : ℕ) (L : unitInterval → Lyric) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) 1, ∀ R : ℝ, ∀ ε > (0:ℝ), ∃ h > (0:ℝ),
    ∀ s : ℤ → ℝ, (∀ n, s n ∈ Icc a 1) → (∀ n, |s (n+1) - s n| ≤ h) →
    ∃ f, Flows k f ∧ (∀ v, Clean (f v)) ∧ ∀ v n, PDE.CBall k (band (-R) R)
      (met (roll (f v) n) - met (station L v (s n))) ε

omit [Setup] in
private theorem ramp (pace : ℝ → ℝ) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < pace x)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) :
    ∃ s top, Paced pace s top ∧ ∀ j n, |s j (n+1) - s j n| ≤ h j := by
  let d j := min (pace (δ j)) (h j)
  have dpos (j) : 0 < d j := lt_min (hp _ (δ_mem j)) (hh j)
  let s (j : ℕ) (n : ℤ) := min (max (δ j) (δ j + n * d j)) 1
  have mono (j) : Monotone (s j) := by
    intro n m le
    have := dpos j
    unfold s
    gcongr
  have slow (j n) : s j (n+1) - s j n ≤ d j := by
    unfold s
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
      sub_le_iff_le_add', ← min_add_add_right, ← max_add_add_right]
    have := dpos j
    gcongr <;> exact le_add_of_nonneg_right this.le
  have late (j : ℕ) : ∃ b ≥ (0:ℤ), ∀ n : ℤ, b - j ≤ n → s j n = 1 := by
    obtain ⟨b, hb⟩ := exists_nat_gt (1 / d j)
    refine ⟨(b : ℤ) + j, by positivity, fun n hn => min_eq_right (le_max_of_le_right ?_)⟩
    rw [add_sub_cancel_right] at hn
    exact ((div_lt_iff₀ (dpos j)).mp (hb.trans_le (by exact_mod_cast hn))).le.trans
      (le_add_of_nonneg_left (δ_pos _).le)
  choose t ht hlt using late
  refine ⟨s, t, ⟨⟨fun _ _ =>
    ⟨le_min (le_max_left ..) (δ_mem _).2, min_le_right ..⟩, ?_⟩, mono,
    fun _ _ => (slow ..).trans (min_le_left ..), hlt, ht⟩, ?_⟩
  · intro j n hn
    unfold s
    rw [max_eq_left, min_eq_left (δ_mem j).2]
    exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (dpos j).le)
  · intro j n
    rw [abs_of_nonneg (sub_nonneg.mpr (mono j (by omega)))]
    exact (slow ..).trans (min_le_right ..)

theorem paced_connector {k : ℕ} (hs : Shadowing k L)
    (pace : ℝ → ℝ) (hp : ∀ x ∈ Ioc (0:ℝ) 1, 0 < pace x) :
    ∃ s top f, Paced pace s top ∧ Connector k L s f := by
  choose h hh shadow using fun j => hs _ (δ_mem j) (j:ℝ) _ (mul_pos (δ_pos j) (δ_pos j))
  obtain ⟨s, top, hs', slow⟩ := ramp pace hp h hh
  choose f hd hv hb using fun j => shadow j _ (hs'.range j) (slow j)
  refine ⟨s, top, f, hs', ?_, .of_forall hd, .of_forall hv⟩
  intro N ι l j n r w hj ht x hx
  have hδ := δ_tendsto.comp hj
  have hr : Tendsto (fun i => |r i| * (δ (j i) * δ (j i))) l (𝓝 0) := by
    rcases ht with ht|⟨_, rfl⟩
    · have h := (Tendsto.abs ht).mul hδ
      rw [abs_zero, mul_zero] at h
      refine h.congr fun i => ?_
      rw [abs_mul, abs_of_pos (δ_pos _), mul_assoc, Function.comp_apply]
    · refine hδ.congr fun i => ?_
      rw [Pi.inv_apply, Function.comp_apply, abs_of_pos (inv_pos.mpr (δ_pos _)),
        inv_mul_cancel_left₀ (δ_pos _).ne']
  have hn : ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ band (-(j z.1 : ℝ)) (j z.1) := by
    have he := (contDiffAt_ell (m := ∞) hx).continuousAt.abs.eventually
      (gt_mem_nhds (lt_add_one _))
    have hx' : ∀ᶠ y in 𝓝 x, y ∈ X := isOpen_X.mem_nhds hx
    have hj' := (tendsto_natCast_atTop_atTop.comp hj).eventually
      (eventually_ge_atTop (|ell x| + 1))
    filter_upwards [tendsto_fst.eventually hj', tendsto_snd.eventually he,
      tendsto_snd.eventually hx'] with z h1 h2 h3
    exact ⟨h3, abs_le.mp (h2.le.trans h1)⟩
  have ball (i) := (hb (j i) (w i) (n i)).smul (r i)
  exact .of_tendsto_jnorm (hn.mono fun _ hz => (ball _).contDiffAt _ hz)
    (squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..)
      (hn.mono fun _ hz => (ball _).bound _ hz) (hr.comp tendsto_fst))

end

/-!
## Vacuum path and round/corner tracking

The inputs for unspooling, including rendering a vacuum path
with arbitrarily slow schedule. This proves `SpoolAPI`.
-/

open scoped Ultra.UPar

open Set Filter Cyl Setup
open scoped ContDiff Topology Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

theorem clean_of_vac [EAlg.GeometryAPI] {k : ℕ} {f : Fabric}
    (hk : 2 ≤ k) (hc : IsCd k f) (hg : Good f) (hv : Render.Vac Cal.ceiling f) :
    Clean f := by
  intro x hx hl
  exact hv.ricci hg (hc.of_le (by exact_mod_cast hk))
    ⟨hx, hl.trans (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num))⟩

variable [Target] [Setup] [SetupBasic]

section
variable [Geometry.EdgeFacts] [BaseStation] [ECore] [PlacementBasic]

theorem edge_echo : EdgeEcho := by
  intro b
  have he : Bichar.shift P (ge g) = ge g := by
    funext x
    have h := Side.east.pull_roll g 1 x
    rw [echo_roll SetupBasic.echo, show len 1 = P by simp [len]] at h
    exact h.symm
  have h := Geometry.EdgeFacts.periodic (SetupBasic.hasEdge b).toEdge SetupBasic.P_pos he
  intro t x hx n
  rw [PlacementBasic.edge b _ x hx, PlacementBasic.edge b _ x hx]
  have ht : Function.Periodic (fun s => (Geometry.edge (ge g) World.rim World.stop).r s x) P :=
    fun s => congrArg (fun a : Geometry.Sheet => a.r s x) h.sheet
  unfold len
  rw [← zsmul_eq_mul]
  exact ht.zsmul n t

end

variable {L : unitInterval → Lyric}

omit [Target] [SetupBasic] in
theorem Tunes.floor (h : Tunes L) (i) : Cal.Floor z p (notes L i) :=
  @LyricBasic.floor _ _ (h.basic i.1) _

theorem Tunes.path (h : Tunes L) : Path θ.M L := by
  refine ⟨SetupBasic.floor.reg.hp,
    fun _ hx => contDiffAt_met (SetupBasic.floor.cd.contDiffAt hx), SetupBasic.echo,
    fun v t => (h.floor (v, t)).base, fun i x hx => tendsCAt_met (h.cont i x hx), h.same, ?_⟩
  intro x hx
  have ht : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨δ_tendsto, .of_forall δ_pos⟩
  have hm : θ.M ≤ z.U := by unfold Cal.Zone.U θ; omega
  refine (((tendsCAt_met (@LyricBasic.secant _ _ (h.basic 0) x hx)).reindex ht).of_le
    (by exact_mod_cast hm)).congr (.of_forall fun z => ?_) (.refl ..)
  simp only [met, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub]

omit [Target] [SetupBasic] in
theorem Tunes.gauge (h : Tunes L) (t) :
    (cdGauge θ.M).Tendsto (notes L) (𝓝 t) (notes L t) := by
  have l := h.floor t
  exact (cdGauge_tendsto_iff_echo l.reg.hp
    (.of_forall fun i => ⟨(h.floor i).cd.at_zero, (h.floor i).reg.echo⟩)
    l.cd l.reg.echo).mpr (h.cont t)

omit [Target] [SetupBasic] in
theorem Tunes.uniform (ht : Tunes L)
    {K : Set (unitInterval × ℝ)} (hc : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∃ h > (0:ℝ), ∀ x ∈ K, ∀ y, dist y x ≤ h →
      cdGauge θ.M (notes L y - notes L x) ε := by
  let c (i : unitInterval × ℝ) := {x | cdGauge θ.M (notes L x - notes L i) (ε/2)}
  have hs : K ⊆ ⋃ i, interior (c i) := fun x _ =>
    mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (ht.gauge x _ (half_pos he))⟩
  obtain ⟨h, hp, hh⟩ :=
    lebesgue_number_lemma_of_metric hc (fun _ => isOpen_interior) hs
  refine ⟨h/2, half_pos hp, fun x hx y hy => ?_⟩
  obtain ⟨i, hi⟩ := hh x hx
  rw [← sub_sub_sub_cancel_right _ _ (notes L i), ← add_halves ε]
  exact (cdGauge_valid _).sub
    (show y ∈ c i from interior_subset (hi (Metric.mem_ball.mpr (hy.trans_lt (half_lt_self hp)))))
    (show x ∈ c i from interior_subset (hi (Metric.mem_ball_self hp)))

omit [Target] [Setup] [SetupBasic] in
theorem attenuation (k : ℕ) (r ε : ℝ) (he : 0 < ε) :
    ∃ η > (0:ℝ), ∀ f b : Fabric, IsCd k (f-b) →
    (∀ x ∈ band (-r) r, cnorm k (f-b) x ≤ η) →
    PDE.CBall k (band (-r) r) (met f - met b) ε := by
  let L : EAlg.Ten ℝ →L[ℝ] Mat 4 4 := EAlg.mat
  let A := ‖L‖ + 1
  let B := max 1 (Real.exp r)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hn : 0 < ε / A / B ^ k := by positivity
  refine ⟨_, hn, fun f b hc hs => ?_⟩
  rw [show met f - met b = met (f-b) by funext; simp [met]]
  refine ⟨he.le, fun _ hx => contDiffAt_met (hc.contDiffAt hx.1), fun x hx => ?_⟩
  refine (jnorm_clm_comp_of_le L (hc.contDiffAt hx.1)
    (show ‖L‖ ≤ A from (lt_add_one _).le)).trans ?_
  rw [← le_div_iff₀' ha]
  have hi : (rad x)⁻¹ ≤ Real.exp r := by
    rw [← exp_ell hx.1, ← Real.exp_neg, Real.exp_le_exp, neg_le]
    exact hx.2.1
  refine (jnorm_le_cnorm hc hx.1).trans ?_
  calc
    _ ≤ B ^ k * (ε / A / B ^ k) := by
      unfold B
      gcongr
      · exact jnorm_nonneg ..
      · exact hs x hx
    _ ≤ ε / A := by rw [mul_div_cancel₀ _ (by positivity)]

variable [EAlg.GeometryAPI] [Render.PaceAPI]

theorem Tunes.shadowing (ht : Tunes L) {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ θ.M - Render.loss 1)
    (hm : Render.coreLevel + Render.loss 1 ≤ θ.M) : Shadowing k L := by
  intro a _ r ε he
  let K : Set (unitInterval × ℝ) := univ ×ˢ Icc a 1
  have hc : IsCompact K := isCompact_univ.prod isCompact_Icc
  have im : (cdGauge θ.M).Compact (notes L '' K) := by
    refine Gauge.compact_image hc ?_ ?_
    · intro t _
      have l := ht.floor t
      exact l.reg.echo.cd_mem l.reg.hp l.cd
    · exact fun t _ _ h => (ht.gauge t _ h).filter_mono nhdsWithin_le_nhds
  have root := SetupBasic.floor.reg
  obtain ⟨d, q, pq⟩ := Render.PaceAPI.vac root.hα root.hp hm im
    (forall_mem_image.mpr fun _ _ => (ht.floor _).reg)
    (forall_mem_image.mpr fun _ _ => (ht.floor _).damp.of_le (by change θ.M ≤ 101 * θ.M; omega))
  obtain ⟨η, hp, cb⟩ := attenuation k r ε he
  obtain ⟨d', hd, sh⟩ := pq.shadow r η hp
  obtain ⟨h, hh, pace⟩ := ht.uniform hc d' hd.1
  refine ⟨h, hh, fun s hr hs => ?_⟩
  let f v n := notes L (v, s n)
  have mem (v n) : (v, s n) ∈ K := ⟨mem_univ _, hr _⟩
  have slow (v) : Render.Slow θ.M (notes L '' K) d' (f v) := by
    refine ⟨fun n => mem_image_of_mem _ (mem v n), fun n => pace _ (mem v n) (v, s (n+1)) ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_le hh.le (hs n)
  have s0 (v) := (slow v).mono hd.2
  have cd (v) := pq.toPace.cd (s0 v)
  refine ⟨q ∘ f, ?_, fun v =>
    clean_of_vac h2 ((cd v).of_le (by exact_mod_cast hk)) (pq.damped (s0 v)).ma.base.good
      (pq.vac (s0 v)), fun v n => cb _ _ ?_ ?_⟩
  · intro v x hx
    suffices h : (cdGauge (θ.M - Render.loss 1)).Tendsto (q ∘ f) (𝓝 v) (q (f v)) from
      tendsCAt_met ((of_cdGauge_tendsto (cd v) h x hx).of_le (by exact_mod_cast hk))
    intro e he
    obtain ⟨μ, hm, hq⟩ := pq.continuous (s0 v) e he
    obtain ⟨r, hr, hf⟩ := ht.uniform hc μ hm
    filter_upwards [Metric.closedBall_mem_nhds v hr] with w hw
    refine hq (f w) (fun n => hf _ (mem v n) (w, s n) ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le hw hr.le
  · apply IsCd.sub
    · have h := pq.toPace.cd ((s0 v).shift n)
      rw [pq.shift (s0 v) n] at h
      exact h.of_le (by exact_mod_cast hk)
    · exact (ht.floor (v, s n)).cd.of_le
        (by exact_mod_cast hk.trans (Nat.sub_le ..))
  · exact fun x hx => (cnorm_mono hk).trans (sh _ (slow v) n x hx)

variable [Geometry.EdgeFacts] [CurvatureAPI] [Binding.API]
  [BaseStation] [ECore] [PlacementBasic] [RollSupport]

theorem Tunes.album (ht : Tunes L)
    (pace : ℝ → ℝ) (hpace : ∀ x ∈ Ioc 0 1, 0 < pace x) :
    ∃ A : Album, A.Good L pace := by
  have hw : reelOrder ≤ θ.W := by
    have := SetupBasic.large
    unfold reelOrder
    omega
  have h2 : 2 ≤ reserve θ.W := by unfold reserve; omega
  have hk : reserve θ.W ≤ θ.M - Render.loss 1 := by
    unfold reserve input
    apply Nat.le_sub_of_add_le
    rw [Render.loss_eq]
    upar at SetupBasic.valid.tower
  have hm : Render.coreLevel + Render.loss 1 ≤ θ.M := by
    rw [Render.coreLevel_eq, Render.baseLevel_eq, Render.loss_eq]
    upar at SetupBasic.valid.tower
  obtain ⟨s, top, f, hs, hf⟩ := paced_connector (ht.shadowing h2 hk hm) pace hpace
  have l := SetupBasic.floor
  have hk' := hk.trans (Nat.sub_le ..)
  refine unspool hw (ht.path.lower hk') hs hf l.base.good
    (clean_of_vac (h2.trans hk') l.cd l.base.good l.reg.vac) edge_echo ?_ ?_
  · obtain ⟨x, hx⟩ := exists_ne (0 : V 3)
    let y := (0.125 / rad x) • x
    have hy : rad y = 0.125 := by
      have := rad_pos_iff.mpr hx
      rw [rad_smul, abs_of_pos (by positivity), div_mul_cancel₀ _ this.ne']
    exact ⟨y, hy, by simpa only [one_smul] using
      SetupBasic.wards.rim 1 0 y zero_lt_one (by norm_num) hy⟩
  · exact fun v => congrArg _ (@LyricBasic.right _ _ (ht.basic v) _ (le_refl 1))

public theorem spool : SpoolAPI :=
  ⟨Tunes.album⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Attach.Roll.spool

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Roll
