module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Adia.Gas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.PulseProps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Frozen geometry on the adiabatic patches

Helpers for both the transport engines and the radial construction.
See `Adia/Gas.lean` for the division into patches.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open Ultra.Extensions
open scoped FilterAll

open Set Filter
open scoped Topology ContDiff FastInstances

/-! ## Real halo helpers -/

section
namespace Ultra

variable {x y z : Hy ℝ} {a b : ℝ}

lemma Near.absR (hx : Near (𝓝 a) x) :
    Near (𝓝 |a|) |x| :=
  hx.tendsto.abs

lemma Near.sqrtR (hx : Near (𝓝 a) x) :
    Near (𝓝 √a) √x :=
  hx.tendsto.sqrt

lemma Near.expR (hx : Near (𝓝 a) x) :
    Near (𝓝 (Real.exp a)) (Real.exp x) :=
  hx.tendsto.rexp

lemma Near.sub0R (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    Near (𝓝 0) (x - y) := by
  simpa only [sub_self] using hx.sub hy

lemma Near.transR (hx : Near (𝓝 a) x) (h : Near (𝓝 0) (y - x)) :
    Near (𝓝 a) y := by
  simpa only [zero_add, sub_add_cancel] using h.add hx

lemma Near.limitedR (hx : Near (𝓝 a) x) : x ≲ 1 :=
  bound_one_iff.mpr ⟨_, (hx.absR.ev_lt (.const _) (lt_add_one _)).mono fun h => h.le⟩

lemma Bound.nearR (hx : x ≲ 1) : ∃ a, Near (𝓝 a) x := by
  obtain ⟨_, h⟩ := bound_one_iff.mp hx
  exact exists_near_of_norm_le h

lemma Bound.mul_nearR (hx : x ≲ 1) (hy : Near (𝓝 0) y) : Near (𝓝 0) (x * y) := by
  obtain ⟨_, h⟩ := hx.nearR
  simpa only [mul_zero] using h.mul hy

lemma Near.squeezeR (hy : Near (𝓝 0) y) (hx : Ev (|x| ≤ y)) : Near (𝓝 0) x := by
  have : x ≲ y := Bound.of_abs_le (filter_all _ => (¡hx).trans (le_abs_self _))
  exact near_zero_iff.mpr (this.trans_strict (near_zero_iff.mp hy))

lemma Near.exists_IccR (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y)
    (hz : Ev (z ∈ Icc x y)) : ∃ c ∈ Icc a b, Near (𝓝 c) z := by
  obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_near (x := z) (filter_all _ =>
    ⟨(¡((Near.const _).ev_lt hx (sub_one_lt _))).le.trans (¡hz).1,
      (¡hz).2.trans (¡(hy.ev_lt (.const _) (lt_add_one _))).le⟩)
  exact ⟨c, ⟨hx.le hc (filter_all _ => (¡hz).1), hc.le hy (filter_all _ => (¡hz).2)⟩, hc⟩

lemma Near.exists_uIccR (hx : Near (𝓝 a) x) (hy : Near (𝓝 b) y)
    (hz : Ev (z ∈ uIcc x y)) : ∃ c ∈ uIcc a b, Near (𝓝 c) z :=
  (hx.min hy).exists_IccR (hx.max hy) hz

end Ultra
end

namespace Sphere.Adia
open scoped RealArith
open Ultra

/-! ## Band and support -/

namespace Band

variable {q z : ℝ}

lemma energy_iff (hz : 0 < z) :
    Band q z ↔ |Radial.energy q z| ∈ Icc 1 3000 := by
  rw [Band, Radial.energy, abs_div, abs_of_pos hz, mem_Icc, mem_Icc, le_div_iff₀ hz,
    one_mul, div_le_iff₀ hz]

lemma limit {Q Z : Hy ℝ} (hQ : Near (𝓝 q) Q) (hZ : Near (𝓝 z) Z)
    (h : Ev (Band Q Z)) : Band q z := by
  have hw := (((hZ.pow 2).div (.const 2) (by norm_num)).sub hQ).absR
  exact ⟨hZ.le hw (filter_all _ => (¡h).1),
    hw.le ((Near.const _).mul hZ) (filter_all _ => (¡h).2)⟩

lemma nonneg (h : Band q z) : 0 ≤ z := by
  rarith [h.2, abs_nonneg (z^2 / 2 - q)]

lemma pos (h : Band q z) (hne : q ≠ 0) : 0 < z := by
  refine h.nonneg.lt_of_ne' ?_
  rintro rfl
  apply hne
  rarith [abs_le.mp h.2]

lemma upper (h : Band q z) (hq : q ≤ 20) : z < 10000 := by
  by_contra! hz
  rarith [abs_le.mp h.2, hq, hz, hz * hz]

lemma gap (h : Band q z) (hq : q ≤ 20) : |q| ≤ 10000*z := by
  rw [abs_le]
  constructor <;> rarith [abs_le.mp h.2, h.nonneg, h.nonneg * h.upper hq, sq_nonneg z]

end Band

namespace Tracks

variable {r : Radial} {y : ℝ} {g g' : Hy (ℝ → ℝ)} {u : Hy ℝ}

lemma congr (h : Tracks r y g) (he : Ev (g = g')) : Tracks r y g' where
  nonneg := filter_all _ => (¡he) ▸ ¡h.nonneg
  vacuum := filter_all _ => (¡he) ▸ ¡h.vacuum
  band z hp hz := h.band z hp (filter_all _ => (¡he) ▸ ¡hz)
  amplitude hp _ hz := (h.amplitude hp hz).congr (filter_all _ => by rw [¡he])
  decay hp hz := (h.decay hp hz).congr (filter_all _ => by rw [¡he])

lemma pos (h : Tracks r y g) (hu : Ev (g u ≠ 0)) : Ev (0 < u) :=
  filter_all _ => lt_of_not_ge fun hle => (¡hu) ((¡h.vacuum) _ hle)

lemma population (h : Tracks r y g) (hu : Ev (g u ≠ 0)) :
    ∃ z, Band (r.q y) z ∧ Near (𝓝 (z^2)) u := by
  have he : Ev (√u ^ 2 = u) := filter_all _ => Real.sq_sqrt (¡(h.pos hu)).le
  obtain ⟨z, hz, hb⟩ := h.band (√u) (filter_all _ => Real.sqrt_pos.mpr ¡(h.pos hu))
    (filter_all _ => by rw [¡he]; exact ¡hu)
  exact ⟨z, hb, (hz.pow 2).congr he⟩

lemma support (h : Tracks r y g) (hq : r.q y ≤ 20) :
    Ev (∀ v, g v ≠ 0 → v ∈ Ioo 0 (10000^2)) := by
  refine ev_forall.mpr fun v => ev_imp.mpr fun hv => ev_and.mpr ⟨h.pos hv, ?_⟩
  obtain ⟨z, hb, hz⟩ := h.population hv
  exact hz.ev_lt (.const _) (by gcongr; exacts [hb.nonneg, hb.upper hq])

lemma gas_pos (h : Tracks r y g) {u₀ : ℝ} (hp : 0 < u₀) (hu : Near (𝓝 u₀) u) :
    Near (𝓝 (r.pulse.gas ((0,y),u₀))) (g u) := by
  have hz := Real.sqrt_pos.mpr hp
  refine ((h.amplitude hz hu.sqrtR).div (hu.sqrtR.pow 2) (by positivity)).congr ?_
  filter_upwards [hu.ev_pos hp] with _ hpos
  rw [Real.sq_sqrt hpos.le, mul_div_cancel_left₀ _ hpos.ne']

lemma gas_off (h : Tracks r y g) (hne : r.q y ≠ 0) {u₀ : ℝ} (hu : Near (𝓝 u₀) u) :
    Near (𝓝 (r.pulse.gas ((0,y),u₀))) (g u) := by
  rcases lt_or_ge 0 u₀ with hp | hp
  · exact h.gas_pos hp hu
  rw [r.pulse_vacuum _ hp]
  refine (Near.const 0).congr ?_
  suffices hz : Ev (g u = 0) from filter_all _ => (¡hz).symm
  by_contra h0
  obtain ⟨z, hb, hz⟩ := h.population (ev_not.mpr h0)
  exact hp.not_gt (hu.unique hz ▸ sq_pos_of_pos (hb.pos hne))

end Tracks

/-! ## Two radial charts -/

namespace Route

variable (R : Route)

lemma m_ne : (R.m : ℕ∞ω) ≠ 0 := by
  have := R.two_le
  exact_mod_cast show R.m ≠ 0 by omega

lemma m_le_n : R.m ≤ R.n :=
  (Nat.le_add_right _ _).trans R.order

lemma n_ge : 2 ≤ R.n := R.two_le.trans R.m_le_n

lemma path_one : R.path 1 = R.final := R.roll.late _ le_rfl

lemma exists_path_mem (x : ℝ) : ∃ t ∈ Icc (0:ℝ) 1, R.path x = R.path t := by
  rcases le_total x 0 with h | h
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, R.roll.early x h⟩
  rcases le_total x 1 with g | g
  · exact ⟨x, ⟨h,g⟩, rfl⟩
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, (R.roll.late x g).trans R.path_one.symm⟩

lemma lo_lt : R.lo < R.final.h :=
  R.path_one ▸ (R.roll.frozen 1).lo_lt

lemma core_lt (x : ℝ) : -4 < R.root .I x :=
  (R.roll.frozen x).c_lower

lemma top_eq (x : ℝ) : R.top x = (R.path x).Y - (R.path x).h := by
  rw [R.roll.fixed_h]; rfl

lemma root_lt (x : ℝ) : R.root .I x < R.top x := by
  rw [R.top_eq]
  exact (R.roll.frozen x).c_lt

lemma root_zero (c : Side) (x : ℝ) : (R.profile c x).q (R.root c x) = 0 := by
  cases c
  · exact (R.roll.frozen x).qI_c
  · exact R.roll.root x

lemma rate (c : Side) (x : ℝ) : -(R.profile c x).k (R.root c x) ∈ Ioc 0 1 := by
  cases c
  · exact ⟨(R.roll.frozen x).κ_pos, (R.roll.frozen x).κ_le⟩
  · have h := R.roll.rate x
    rwa [Shot.χ, R.roll.fixed_h] at h

lemma cd_root (c : Side) : ContDiff ℝ R.n (R.root c) := by
  cases c
  · exact contDiff_iff_contDiffAt.mpr (fun x => (R.roll.low x).c)
  · exact contDiff_const

lemma cd_Y : ContDiff ℝ R.n (fun x => (R.path x).Y) :=
  contDiff_iff_contDiffAt.mpr (fun x => (R.roll.low x).Y)

lemma cd_top : ContDiff ℝ R.n R.top :=
  R.cd_Y.sub contDiff_const

/-- Open domain of each model. -/
def Zone : Side → ℝ → ℝ → Prop
  | .I, x, y => y < R.top x
  | .E, x, y => R.lo < y ∧ y < (R.path x).Y - (R.path x).c

lemma root_zone (c : Side) (x : ℝ) : R.Zone c x (R.root c x) := by
  cases c
  · exact R.root_lt x
  · exact ⟨R.lo_lt, lt_sub_comm.mp (R.root_lt x)⟩

lemma open_zone (c : Side) : IsOpen {v : ℝ × ℝ | R.Zone c v.1 v.2} := by
  cases c
  · exact isOpen_lt continuous_snd (R.cd_top.continuous.comp continuous_fst)
  · exact (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd
      ((R.cd_Y.sub (R.cd_root .I)).continuous.comp continuous_fst))

namespace Zone

variable {R} {c : Side} {x y : ℝ}

lemma eventually (h : R.Zone c x y) : ∀ᶠ v in 𝓝 (x,y), R.Zone c v.1 v.2 :=
  (R.open_zone c).mem_nhds h

lemma topI (h : R.Zone .I x y) : y < (R.path x).Y - (R.path x).h :=
  (R.top_eq x) ▸ show y < R.top x from h

lemma frozen (h : R.Zone c x y) : (R.profile c x).FrozenAt y := by
  cases c
  · exact (R.roll.frozen x).frozenI _ h.topI
  · exact (R.roll.frozen x).frozenE _ h.1 h.2

lemma low (h : R.Zone c x y) : Radial.LowAt R.n (R.profile c) x y := by
  cases c
  · exact (R.roll.low x).I _ h.topI
  · exact (R.roll.low x).E _ h.1 h.2

lemma q_neg (h : R.Zone c x y) (hy : y < R.root c x) : (R.profile c x).q y < 0 := by
  cases c
  · exact (R.roll.frozen x).qI_neg y hy
  · exact R.roll.q_neg x y h.1 hy

lemma q_pos (h : R.Zone c x y) (hy : R.root c x < y) : 0 < (R.profile c x).q y := by
  cases c
  · exact (R.roll.frozen x).qI_pos y hy h.topI
  · exact (R.roll.frozen x).qE_pos y (by rw [R.roll.fixed_h]; exact hy) h.2

lemma q_ne (h : R.Zone c x y) (hy : y ≠ R.root c x) : (R.profile c x).q y ≠ 0 :=
  hy.lt_or_gt.elim (fun hlt => (h.q_neg hlt).ne) (fun hgt => (h.q_pos hgt).ne')

lemma q_le (h : R.Zone c x y) : (R.profile c x).q y ≤ 20 := by
  cases c
  · rcases lt_or_ge y (-4) with hy | hy
    · exact (h.q_neg (hy.trans (R.core_lt x))).le.trans (by norm_num)
    · exact le_of_abs_le ((R.roll.frozen x).qI_bound _ hy h.topI)
  · exact ((R.roll.frozen x).qE_bound _ h.1 h.2).2.le

lemma regular (h : R.Zone c x y) (hy : y ≠ R.root c x) :
    Radial.RegularAt R.n (R.profile c) x y :=
  h.low.regular (h.q_ne hy)

lemma gas (h : R.Zone c x y) {z : ℝ} (hz : (R.profile c x).f y z ≠ 0) :
    |Radial.energy ((R.profile c x).q y) z| ∈ (R.path x).prim ∪ (R.path x).sec := by
  have hp := (h.frozen.support z hz).1
  have hf := (h.frozen.f_nonneg z).lt_of_ne' hz
  have fr := R.roll.frozen x
  have prim {e} (he : e ∈ (R.path x).prim) : |e| ∈ (R.path x).prim := by
    rwa [abs_of_pos (lt_trans (by norm_num) (fr.primary he).1)]
  have sec {e} (he : e ∈ (R.path x).sec) : |e| ∈ (R.path x).sec := by
    rwa [abs_of_pos (lt_trans (by norm_num) (fr.secondary he).1)]
  cases c
  · rcases (fr.gasI _ h.topI z hp).mp hf with h|h
    · exact .inl (prim h)
    · right; rw [← abs_neg]; exact sec h
  · rcases (fr.gasE _ h.1 h.2 z hp).mp hf with h|h
    · exact .inr (sec h.1)
    · left; rw [← abs_neg]; exact prim h.1

lemma start (h : R.Zone c 0 y) (z : ℝ) : (R.profile c 0).f y z = 0 := by
  by_contra hz
  simpa only [R.roll.start_prim, R.roll.start_sec, union_empty, notMem_empty] using h.gas hz

lemma start_gas (h : R.Zone c 0 y) (s u : ℝ) :
    (R.profile c 0).pulse.gas ((s,y),u) = 0 := by
  simp only [Radial.pulse, h.start, zero_div]

lemma band (h : R.Zone c x y) {z : ℝ} (hz : (R.profile c x).f y z ≠ 0) :
    Band ((R.profile c x).q y) z := by
  rw [Band.energy_iff (h.frozen.support _ hz).1]
  have fr := R.roll.frozen x
  rcases h.gas hz with hp|hs
  · exact ⟨le_trans (by norm_num) (fr.primary hp).1.le,
      (fr.primary hp).2.le.trans (by norm_num)⟩
  · exact ⟨le_trans (by norm_num) (fr.secondary hs).1.le,
      (fr.secondary hs).2.le.trans (by norm_num)⟩

lemma cd_gas (h : R.Zone c x y) (hy : y ≠ R.root c x) (u : ℝ) :
    ContDiffAt ℝ R.n (fun t : (ℝ × ℝ) × ℝ =>
      (R.profile c t.1.1).pulse.gas t) ((x,y),u) := by
  exact ((h.regular hy).rad _ R.n_ge u).comp
    (f := fun t => (t.1.1,t.1.2,t.2)) ((x,y),u) (by fun_prop)

lemma final (h : R.Zone c 1 y) (s : ℝ) :
    (R.profile c 1).pulse.Regular R.n (s,y) ∧ (R.profile c 1).pulse.Solves 1 (s,y) ∧
    (R.profile c 1).pulse.Positive (s,y) := by
  have hh := R.roll.final_high
  rw [← R.path_one] at hh
  cases c
  · exact hh.pulse_I R.n_ge (R.roll.frozen 1) _ h.topI
  · exact hh.pulse_E R.n_ge (R.roll.frozen 1) _ h.1 h.2

lemma tracks (h : R.Zone c x y) {X Y : Hy ℝ} (hX : Near (𝓝 x) X) (hY : Near (𝓝 y) Y) :
    Tracks (R.profile c x) y (fun u => (R.profile c X).pulse.gas ((0,Y),u)) := by
  have ht := hX.prodMk hY
  have hw : Ev (R.Zone c X Y) := ht.ev h.eventually
  have eq {Z : Hy ℝ} (hp : Ev (0 < Z)) :
      Ev ((R.profile c X).f Y Z = Z^2 * (R.profile c X).pulse.gas ((0,Y),Z^2)) :=
    filter_all _ => Radial.f_eq_pulse_gas _ (0,Y) ¡hp
  refine ⟨filter_all _ => ((¡hw).frozen.pulse_positive (t := (0,Y))).nonneg,
    filter_all _ => fun _ => Radial.pulse_vacuum _ _, ?_, ?_, ?_⟩
  · intro Z hp hz
    have hb : Ev (Band ((R.profile c X).q Y) Z) := filter_all _ => by
      apply (¡hw).band
      rw [¡(eq hp)]
      exact mul_ne_zero (pow_ne_zero _ (¡hp).ne') ¡hz
    obtain ⟨z, _, hZ⟩ := isCompact_Icc.exists_near (x := Z)
      (filter_all _ => ⟨(¡hp).le, ((¡hb).upper (¡hw).q_le).le⟩)
    exact ⟨z, hZ, Band.limit (ht.map_nhds h.low.q) hZ hb⟩
  · intro z hp Z hZ
    exact ((hX.prodMk (hY.prodMk hZ)).map_nhds (h.low.f z)).congr (eq (hZ.ev_pos hp))
  · intro Z hp hZ
    obtain ⟨B, hB⟩ := h.low.f_bound
    refine ((Bound.const (B^2)).mul_nearR hZ).squeezeR ?_
    filter_upwards [ht.ev hB, hp, eq hp] with _ hB hp he
    rw [← he, abs_of_nonneg (by positivity), div_le_iff₀ hp]
    rarith [sq_le_sq' (abs_le.mp (hB Z hp)).1 (abs_le.mp (hB Z hp)).2]

end Zone

/-! ## Width conditions -/

/-- Shared strict clearances for a sufficiently small width. -/
structure Safe (ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < 1
  core : ∀ x, -4 + 4*ε < R.root .I x
  lo : R.lo + 4*ε < R.final.h
  gap : ∀ x, R.root .I x + 4*ε < R.top x
  collar : ∀ c x y, |y - R.root c x| ≤ 2*ε →
    (R.profile c x).k y ∈ Ioo (-101/100) 0 ∧ |(R.profile c x).q y| < 1/4

lemma path_congr {x x' : ℝ} (he : R.path x = R.path x') (c : Side) :
    R.profile c x = R.profile c x' ∧ R.root c x = R.root c x' := by
  cases c <;> simp only [profile, root, he, and_self]

lemma ev_path {p : Hy (ℝ → Prop)}
    (hc : Ev (∀ x t, R.path x = R.path t → p t → p x))
    (h : ∀ t : Hy ℝ, ∀ x, Near (𝓝 x) t → Ev (p t)) :
    Ev (∀ x, p x) := by
  refine ev_forall.mpr fun u => ?_
  obtain ⟨t, ht⟩ := ev_exists.mp (Ev.of_forall (R.exists_path_mem u))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_near (ev_and.mp ht).1
  exact filter_all _ => (¡hc) _ _ (¡ht).2 ¡(h _ _ hx)

lemma near_root (c : Side) {x : ℝ} {t : Hy ℝ} (ht : Near (𝓝 x) t) :
    Near (𝓝 (R.root c x)) (R.root c t) :=
  ht.map_nhds ((R.cd_root c).continuous.continuousAt)

lemma eventually_safe : ∀ᶠ ε in 𝓝[>] (0:ℝ), R.Safe ε := by
  refine eventually_iff_near.mpr fun ε hp => ?_
  have he := hp.of_within
  have h4 := (Near.const 4).mul he
  have lo := ((Near.const _).add h4).ev_lt (.const _) (by simpa using R.lo_lt)
  have core : Ev (∀ x, -4 + 4*ε < R.root .I x) := by
    refine R.ev_path ?_ (fun _ x ht => ?_)
    · exact filter_all _ => fun _ _ e => by rw [(R.path_congr e .I).2]; exact id
    · exact ((Near.const _).add h4).ev_lt (R.near_root _ ht) (by simpa using R.core_lt x)
  have gap : Ev (∀ x, R.root .I x + 4*ε < R.top x) := by
    refine R.ev_path ?_ (fun _ x ht => ?_)
    · exact filter_all _ => fun _ _ e => by simp only [root, top, e, imp_self]
    · exact ((R.near_root _ ht).add h4).ev_lt
        (ht.map_nhds R.cd_top.continuous.continuousAt) (by simpa using R.root_lt x)
  have collar (c) : Ev (∀ x y, |y - R.root c x| ≤ 2*ε →
      (R.profile c x).k y ∈ Ioo (-101/100) 0 ∧ |(R.profile c x).q y| < 1/4) := by
    refine R.ev_path ?_ (fun _ x ht => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_)
    · exact filter_all _ => fun _ _ e => by rw [(R.path_congr e c).1, (R.path_congr e c).2]; exact id
    · have hY := (R.near_root c ht).transR (((Bound.const 2).mul_nearR he).squeezeR hy)
      have hl := (R.root_zone c x).low
      refine ev_and.mpr ⟨((ht.prodMk hY).map_nhds hl.k).open isOpen_Ioo ?_,
        ((ht.prodMk hY).map_nhds hl.q).absR.ev_lt (.const _) ?_⟩
      · constructor <;> rarith [(R.rate c x).1, (R.rate c x).2]
      · rw [R.root_zero, abs_zero]; norm_num
  exact filter_all _ => ⟨¡hp.mem_of_within, ¡(he.ev_lt (.const _) zero_lt_one),
    ¡core, ¡lo, ¡gap, fun | .I => ¡(collar .I) | .E => ¡(collar .E)⟩

end Route

/-! ## Boxes -/

namespace Box

variable {D : Box} {s x y L : ℝ}

structure Regular (D : Box) : Prop where
  left : Continuous D.left
  right : Continuous D.right
  cont : Continuous D.a
  inside : ∀ s, D.a s ∈ D.inside s

lemma Regular.along (h : D.Regular) {p : ℝ → ℝ} (hp : Continuous p) :
    (D.along p).Regular :=
  ⟨h.left.comp hp, h.right.comp hp, h.cont.comp hp, fun _ => h.inside _⟩

lemma Regular.isClosed (h : D.Regular) : IsClosed {t : ℝ × ℝ | t.2 ∈ D.seg t.1} :=
  (isClosed_le (h.left.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (h.right.comp continuous_fst))

lemma Regular.isOpen (h : D.Regular) : IsOpen {t : ℝ × ℝ | t.2 ∈ D.inside t.1} :=
  (isOpen_lt (h.left.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (h.right.comp continuous_fst))

lemma Regular.eventually (h : D.Regular) (hy : y ∈ D.inside s) :
    ∀ᶠ t in 𝓝 (s,y), t.2 ∈ D.inside t.1 :=
  h.isOpen.mem_nhds hy

lemma Regular.lt (h : D.Regular) (s : ℝ) : D.left s < D.right s :=
  (h.inside s).1.trans (h.inside s).2

lemma Regular.anchor (h : D.Regular) (s : ℝ) : D.a s ∈ D.seg s :=
  Ioo_subset_Icc_self (h.inside s)

lemma Regular.subset (h : D.Regular) (hy : y ∈ D.seg s) :
    uIcc (D.a s) y ⊆ D.seg s :=
  ordConnected_Icc.uIcc_subset (h.anchor s) hy

lemma Regular.subset_inside (h : D.Regular) (hy : y ∈ D.inside s) :
    uIcc (D.a s) y ⊆ D.inside s :=
  ordConnected_Ioo.uIcc_subset (h.inside s) hy

lemma width_ge (hx : x ∈ D.seg s) (hy : y ∈ D.seg s) : |x-y| ≤ D.width s := by
  rw [width, abs_le]; constructor <;> rarith [hx.1, hx.2, hy.1, hy.2]

lemma weight_pos (D : Box) (L s y : ℝ) : 0 < D.weight L s y :=
  Real.exp_pos _

lemma one_le_weight (D : Box) (hL : 0 ≤ L) (s y : ℝ) : 1 ≤ D.weight L s y :=
  Real.one_le_exp (by positivity)

lemma weight_a (D : Box) (L s : ℝ) : D.weight L s (D.a s) = 1 := by
  simp [weight]

lemma cont_weight (D : Box) (L s : ℝ) : Continuous (D.weight L s) :=
  by unfold weight; fun_prop

lemma Regular.weight_le (h : D.Regular) (hL : 0 ≤ L) (hy : y ∈ D.seg s) :
    D.weight L s y ≤ Real.exp (L * D.width s) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (width_ge hy (h.anchor s)) hL)

lemma weight_mul (L : ℝ) (hx : x ∈ uIcc (D.a s) y) :
    Real.exp (L * |y-x|) * D.weight L s x = D.weight L s y := by
  rw [weight, weight, ← Real.exp_add]
  congr 1
  rcases mem_uIcc.mp hx with ⟨h,h'⟩|⟨h,h'⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr (h.trans h'))]
    rarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h'),
      abs_of_nonpos (sub_nonpos.mpr (h.trans h'))]
    rarith

lemma weight_mono (hL : 0 ≤ L) (hx : x ∈ uIcc (D.a s) y) :
    D.weight L s x ≤ D.weight L s y := by
  rw [← weight_mul L hx]
  exact le_mul_of_one_le_left (weight_pos ..).le (Real.one_le_exp (by positivity))

lemma dist_mul_weight (hL : 0 < L) (hx : x ∈ uIcc (D.a s) y) :
    |y-x| * D.weight L s x ≤ D.weight L s y / L := by
  rw [le_div_iff₀' hL, ← mul_assoc, ← weight_mul L hx]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (lt_add_one _).le)
    (weight_pos ..).le

lemma integral_weight (D : Box) (hL : 0 < L) (s y : ℝ) :
    |∫ x in D.a s..y, D.weight L s x| ≤ D.weight L s y / L := by
  obtain ⟨d,hd,he⟩ : ∃ d : ℝ, |d| = 1 ∧ ∀ x ∈ uIcc (D.a s) y, |x-D.a s| = d * (x-D.a s) := by
    rcases le_total (D.a s) y with h|h
    · rw [uIcc_of_le h]
      exact ⟨1, abs_one, fun x hx => by rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]⟩
    · rw [uIcc_of_ge h]
      exact ⟨-1, by simp, fun x hx => by rw [neg_one_mul, abs_of_nonpos (sub_nonpos.mpr hx.2)]⟩
  have e : L*d * (∫ x in D.a s..y, D.weight L s x) = D.weight L s y - 1 := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.exp (L*d*(x-D.a s))) _ _]
    · rw [sub_self, mul_zero, Real.exp_zero, weight, he _ right_mem_uIcc, mul_assoc]
    · intro x hx
      apply (((hasDerivAt_id' x).sub_const _).const_mul _).exp.congr_deriv
      rw [weight, he _ hx, ← mul_assoc L d]
      rarith
    · exact (continuous_const.mul (D.cont_weight _ _)).intervalIntegrable _ _
  apply_fun abs at e
  rw [abs_mul, abs_mul, abs_of_pos hL, hd, mul_one,
    abs_of_nonneg (sub_nonneg.mpr (D.one_le_weight hL.le s y))] at e
  rw [le_div_iff₀' hL, e]
  exact (sub_one_lt _).le

end Box

lemma abs_integral_le {a b : ℝ} {f g : ℝ → ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (h : ∀ x ∈ uIcc a b, |f x| ≤ g x) :
    |∫ x in a..b, f x| ≤ |∫ x in a..b, g x| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    exact (intervalIntegral.norm_integral_le_of_norm_le (f := f) hab (.of_forall fun x hx =>
      h x (Ioc_subset_Icc_self hx)) hg).trans (le_abs_self _)
  · rw [uIcc_of_ge hab] at h
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_symm b a, abs_neg, abs_neg]
    exact (intervalIntegral.norm_integral_le_of_norm_le (f := f) hab (.of_forall fun x hx =>
      h x (Ioc_subset_Icc_self hx)) hg.symm).trans (le_abs_self _)

lemma Box.abs_integral_le_weight {D : Box} {s y L C : ℝ} {f : ℝ → ℝ}
    (hL : 0 < L) (hC : 0 ≤ C)
    (h : ∀ x ∈ uIcc (D.a s) y, |f x| ≤ C * D.weight L s x) :
    |∫ x in D.a s..y, f x| ≤ C * (D.weight L s y / L) := by
  refine (abs_integral_le (g := fun x => C * D.weight L s x)
    ((continuous_const.mul (D.cont_weight _ _)).intervalIntegrable _ _) h).trans ?_
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hC]
  exact mul_le_mul_of_nonneg_left (D.integral_weight hL s y) hC

/-! ## Radial bounds for paired trials -/

lemma Paired.q {D : Box} {B L δ s y : ℝ} {v w : Pot}
    (h : Paired D L δ v w) (hv : v.Good B) (hw : w.Good B) (hD : D.Regular)
    (hL : 0 < L) (hy : y ∈ D.seg s) :
    |v.q (s,y) - w.q (s,y)| ≤ δ * (D.weight L s y / L) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := D.a s) (b := y)
    (f := fun x => v.q (s,x) - w.q (s,x)) (f' := fun x => -v.k (s,x) - -w.k (s,x))
    (fun x _ => (hv.dq s x).sub (hw.dq s x))
    (((hv.cont_k.neg.sub hw.cont_k.neg).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  rw [h.anchor, sub_self, sub_zero] at e
  rw [← e]
  refine Box.abs_integral_le_weight hL h.nonneg fun x hx => ?_
  rw [neg_sub_neg, abs_sub_comm]
  exact h.weighted s x (hD.subset hy hx)

lemma mvt_open (f f' : ℝ → ℝ) (a b : ℝ) (hc : ContinuousOn f (uIcc a b))
    (hd : ∀ x ∈ uIoo a b, HasDerivAt f (f' x) x)
    (hne : a ≠ b) :
    ∃ x ∈ uIoo a b, f b - f a = f' x * (b - a) := by
  rcases hne.lt_or_gt with h|h
  · rw [uIcc_of_le h.le] at *
    rw [uIoo_of_lt h] at hd ⊢
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f f' h hc hd
    exact ⟨x, hx, ((eq_div_iff (sub_pos.mpr h).ne').mp e).symm⟩
  · rw [uIcc_of_ge h.le] at *
    rw [uIoo_of_gt h] at hd ⊢
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f f' h hc hd
    exact ⟨x, hx, by rarith [(eq_div_iff (sub_pos.mpr h).ne').mp e]⟩

lemma mvt (f f' : ℝ → ℝ) (a b : ℝ) (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) :
    ∃ x ∈ uIcc a b, f b - f a = f' x * (b - a) := by
  by_cases h : a = b
  · subst h; exact ⟨_, left_mem_uIcc, by simp⟩
  obtain ⟨x,hx,e⟩ := mvt_open f f' a b (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) h
  exact ⟨x, Ioo_subset_Icc_self hx, e⟩

lemma mvt_abs {f : ℝ → ℝ} (f' : ℝ → ℝ) {a b C : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h : ∀ x ∈ uIcc a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * |b - a| := by
  obtain ⟨x,hx,e⟩ := mvt _ _ _ _ hd
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (h x hx) (abs_nonneg _)

lemma Pot.Good.q_lip {v : Pot} {B : ℝ} (hv : v.Good B) (s x y : ℝ) :
    |v.q (s,y) - v.q (s,x)| ≤ B * |y-x| :=
  mvt_abs (f := fun r => v.q (s,r)) (fun r => -v.k (s,r)) (fun _ _ => hv.dq ..)
    (fun _ _ => by rw [abs_neg]; exact hv.bound_k _)

lemma Pot.Good.k_lip {v : Pot} {B : ℝ} (hv : v.Good B) (s x y : ℝ) :
    |v.k (s,y) - v.k (s,x)| ≤ B * |y-x| :=
  mvt_abs (f := fun r => v.k (s,r)) (fun r => v.ky (s,r))
    (fun _ _ => hv.dk ..) (fun _ _ => hv.bound_ky _)

lemma Paired.q_global {D : Box} {B L δ : ℝ} {v w : Pot}
    (h : Paired D L δ v w) (hv : v.Good B) (hw : w.Good B) (s y : ℝ) :
    |v.q (s,y) - w.q (s,y)| ≤ 3 * δ * Real.exp (L * D.width s) * |y - D.a s| := by
  have he := sub_eq_zero.mpr (h.anchor s)
  rw [← sub_zero (v.q (s,y) - _), ← he]
  refine mvt_abs (f := fun r => v.q (s,r) - w.q (s,r))
    (fun r => -v.k (s,r) - -w.k (s,r)) (fun _ _ => (hv.dq ..).sub (hw.dq ..)) ?_
  intro x _
  rw [neg_sub_neg, abs_sub_comm]
  exact h.outside s x

/-! ## Freezing on bounded time intervals -/

namespace Slow

variable {m : ℕ} {p : Hy (ℝ → ℝ)}

lemma cont (hp : Slow m p) : Ev (Continuous p) :=
  filter_all _ => (¡hp.cd).continuous

lemma range_at (hp : Slow m p) (s : Hy ℝ) : Ev (p s ∈ Icc 0 1) :=
  filter_all _ => (¡hp.range) s

lemma near (hp : Slow m p) (s : Hy ℝ) : ∃ x, Near (𝓝 x) (p s) :=
  (isCompact_Icc.exists_near (hp.range_at s)).imp fun _ h => h.2

lemma freeze (hp : Slow m p) (hm : (m : ℕ∞ω) ≠ 0) {x : ℝ} {s t : Hy ℝ}
    (hs : Near (𝓝 x) (p s)) (ht : t - s ≲ 1) : Near (𝓝 x) (p t) := by
  obtain ⟨r, hr⟩ := ev_exists.mp (filter_all _ =>
    mvt p (deriv p) s t (fun z _ => ((¡hp.cd).differentiable hm z).hasDerivAt))
  exact hs.transR ((ht.mul_nearR (hp.deriv_near r)).congr
    (filter_all _ => by rw [mul_comm, ← (¡hr).2]))

lemma deriv_comp (hp : Slow m p) (hm : (m : ℕ∞ω) ≠ 0)
    {f : ℝ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f) (hn : 1 ≤ n)
    (s : Hy ℝ) : Near (𝓝 0) (deriv (fun t => f (p t)) s) := by
  obtain ⟨x, hx⟩ := hp.near s
  have hd := (hx.map_nhds (hf.continuous_deriv hn).continuousAt).limitedR
  exact (hd.mul_nearR (hp.deriv_near s)).congr (filter_all _ =>
    (((hf.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hn)) (p s)).hasDerivAt).comp s
      (((¡hp.cd).differentiable hm s).hasDerivAt)).deriv.symm)

end Slow

/-! ## Patch geometry -/

lemma Route.one_le (R : Route) : 1 ≤ (R.m : ℕ∞ω) := by
  exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) R.two_le)

namespace Patch

variable (P : Patch)

abbrev Zone : ℝ → ℝ → Prop := P.route.Zone P.region.side

lemma cd_center : ContDiff ℝ P.route.m P.center :=
  (P.route.cd_root P.region.side).of_le (by exact_mod_cast P.route.m_le_n)

lemma cd_top : ContDiff ℝ P.route.m P.route.top :=
  P.route.cd_top.of_le (by exact_mod_cast P.route.m_le_n)

lemma cd_left : ContDiff ℝ P.route.m P.box.left := by
  cases h : P.region <;> simp only [box, h]
  · exact contDiff_const
  · exact P.cd_center.add contDiff_const
  · exact P.cd_center.sub contDiff_const

lemma cd_right : ContDiff ℝ P.route.m P.box.right := by
  cases h : P.region <;> simp only [box, h]
  · exact P.cd_center.sub contDiff_const
  · exact P.cd_top.sub contDiff_const
  · exact P.cd_center.add contDiff_const

lemma cd_a : ContDiff ℝ P.route.m P.box.a := by
  match h : P.region with
  | .core => simp only [box, h]; exact contDiff_const
  | .third | .strip .E => simp only [box, h]; exact P.cd_center.add contDiff_const
  | .strip .I => simp only [box, h]; exact P.cd_center.sub contDiff_const

lemma cd_edge : ContDiff ℝ P.route.m P.edge := by
  match h : P.region with
  | .core | .strip .E => unfold edge; simp only [h]; exact P.cd_center.sub contDiff_const
  | .third => unfold edge; simp only [h]; exact P.cd_top.sub contDiff_const
  | .strip .I => unfold edge; simp only [h]; exact P.cd_center.add contDiff_const

lemma near_a {t : Hy ℝ} {x : ℝ} (ht : Near (𝓝 x) t) :
    Near (𝓝 (P.box.a x)) (P.box.a t) :=
  ht.map_nhds P.cd_a.continuous.continuousAt

lemma near_edge {t : Hy ℝ} {x : ℝ} (ht : Near (𝓝 x) t) :
    Near (𝓝 (P.edge x)) (P.edge t) :=
  ht.map_nhds P.cd_edge.continuous.continuousAt

lemma deriv_a {p : Hy (ℝ → ℝ)} (hp : Slow P.route.m p) (s : Hy ℝ) :
    Near (𝓝 0) (deriv (fun t => P.box.a (p t)) s) :=
  hp.deriv_comp P.route.m_ne P.cd_a P.route.one_le _

lemma deriv_edge {p : Hy (ℝ → ℝ)} (hp : Slow P.route.m p) (s : Hy ℝ) :
    Near (𝓝 0) (deriv (fun t => P.edge (p t)) s) :=
  hp.deriv_comp P.route.m_ne P.cd_edge P.route.one_le _

lemma deriv_center {p : Hy (ℝ → ℝ)} (hp : Slow P.route.m p) (s : Hy ℝ) :
    Near (𝓝 0) (deriv (fun t => P.center (p t)) s) :=
  hp.deriv_comp P.route.m_ne P.cd_center P.route.one_le _

abbrev Safe : Prop := P.route.Safe P.ε

namespace Safe

variable {P}

lemma a_inside (h : P.Safe) (x : ℝ) : P.box.a x ∈ P.box.inside x := by
  match hr : P.region with
  | .core | .third | .strip .I | .strip .E =>
    simp only [Box.inside, box, center, hr, Region.side]
    constructor <;> rarith [h.pos, h.core x, h.gap x]

lemma edge_inside (h : P.Safe) (x : ℝ) : P.edge x ∈ P.box.inside x := by
  match hr : P.region with
  | .core | .third | .strip .I | .strip .E =>
    simp only [Box.inside, box, edge, center, hr, Region.side]
    constructor <;> rarith [h.pos, h.core x, h.gap x]

lemma a_mem (h : P.Safe) (x : ℝ) : P.box.a x ∈ P.box.seg x :=
  Ioo_subset_Icc_self (h.a_inside x)

lemma edge_mem (h : P.Safe) (x : ℝ) : P.edge x ∈ P.box.seg x :=
  Ioo_subset_Icc_self (h.edge_inside x)

lemma regular (h : P.Safe) : P.box.Regular :=
  ⟨P.cd_left.continuous, P.cd_right.continuous, P.cd_a.continuous, h.a_inside⟩

lemma along {p : Hy (ℝ → ℝ)} (h : P.Safe) (hp : Slow P.route.m p) :
    Ev ((P.box.along p).Regular) :=
  filter_all _ => h.regular.along ¡hp.cont

lemma zone (h : P.Safe) {x y : ℝ} (hy : y ∈ P.box.seg x) : P.Zone x y := by
  have hg := h.gap x
  match hr : P.region with
  | .core | .third | .strip .I =>
    simp only [Box.seg, box, center, Zone, hr, Region.side, Route.Zone] at hy ⊢
    rarith [hy.2, h.pos, hg]
  | .strip .E =>
    simp only [Box.seg, box, center, Zone, hr, Region.side, Route.Zone, Route.root] at hy ⊢
    simp only [Route.root, Route.top] at hg
    constructor <;> rarith [hy.1, hy.2, h.pos, hg, h.lo]

lemma frozen (h : P.Safe) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    (P.model x).FrozenAt y :=
  (h.zone hy).frozen

lemma low (h : P.Safe) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    Radial.LowAt P.route.n P.model x y :=
  (h.zone hy).low

lemma q_ne (h : P.Safe) {x y : ℝ} (hy : y ∈ P.box.seg x) (hne : y ≠ P.center x) :
    (P.model x).q y ≠ 0 :=
  (h.zone hy).q_ne hne

lemma a_ne (h : P.Safe) (x : ℝ) : P.box.a x ≠ P.center x := by
  match hr : P.region with
  | .core | .third | .strip .I | .strip .E =>
    simp only [box, center, hr, Region.side]
    rarith [h.pos, h.core x]

lemma edge_ne (h : P.Safe) (x : ℝ) : P.edge x ≠ P.center x := by
  match hr : P.region with
  | .core | .third | .strip .I | .strip .E =>
    simp only [edge, center, hr, Region.side]
    rarith [h.pos, h.gap x]

lemma a_q_ne (h : P.Safe) (x : ℝ) : (P.model x).q (P.box.a x) ≠ 0 :=
  h.q_ne (h.a_mem x) (h.a_ne x)

lemma edge_q_ne (h : P.Safe) (x : ℝ) : (P.model x).q (P.edge x) ≠ 0 :=
  h.q_ne (h.edge_mem x) (h.edge_ne x)

lemma core_left (h : P.Safe) (hr : P.region = .core) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    y < P.center x := by
  simp only [Box.seg, box, hr] at hy
  rarith [hy.2, h.pos]

lemma core_q (h : P.Safe) (hr : P.region = .core) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    (P.model x).q y < 0 :=
  (h.zone hy).q_neg (h.core_left hr hy)

lemma core_k (h : P.Safe) (hr : P.region = .core) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    (P.model x).k y < 0 := by
  have hl := h.core_left hr hy
  simp only [center, model, hr] at hl ⊢
  exact (P.route.roll.frozen x).kI_neg y hl.le

lemma third_right (h : P.Safe) (hr : P.region = .third) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    P.center x < y := by
  simp only [Box.seg, box, hr] at hy
  rarith [hy.1, h.pos]

lemma third_q (h : P.Safe) (hr : P.region = .third) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    0 < (P.model x).q y :=
  (h.zone hy).q_pos (h.third_right hr hy)

lemma off (h : P.Safe) (hr : ¬ P.region.IsStrip) {x y : ℝ} (hy : y ∈ P.box.seg x) :
    y ≠ P.center x := by
  cases e : P.region
  · exact (h.core_left e hy).ne
  · exact (h.third_right e hy).ne'
  · exact (hr ⟨_,e⟩).elim

end Safe

variable {P}

lemma seg_strip (hr : P.region.IsStrip) {x y : ℝ} :
    y ∈ P.box.seg x ↔ |y-P.center x| ≤ 2*P.ε := by
  obtain ⟨_,e⟩ := hr
  simp only [Box.seg, box, e, abs_le, mem_Icc]
  constructor <;> intro h <;> constructor <;> rarith [h]

lemma Safe.strip (h : P.Safe) (hr : P.region.IsStrip) {x y : ℝ}
    (hy : y ∈ P.box.seg x) :
    (P.model x).k y ∈ Ioo (-101/100) 0 ∧ |(P.model x).q y| < 1/4 :=
  h.collar _ _ _ ((seg_strip hr).mp hy)

/-! ## Extracting frozen points -/

variable {p : Hy (ℝ → ℝ)} {s y : Hy ℝ} {x y₀ : ℝ}

lemma frame_at (hx : Near (𝓝 x) (p s)) (hy : Ev (y ∈ P.box.seg (p s))) :
    ∃ y₀, P.Frame p s y x y₀ := by
  obtain ⟨y₀,_,h⟩ := (hx.map_nhds P.cd_left.continuous.continuousAt).exists_IccR
    (hx.map_nhds P.cd_right.continuous.continuousAt) hy
  exact ⟨y₀, hy, hx, h⟩

lemma frame (P : Patch) (hp : Slow P.route.m p) (hy : Ev (y ∈ P.box.seg (p s))) :
    ∃ x y₀, P.Frame p s y x y₀ := by
  obtain ⟨x,hx⟩ := hp.near s
  exact ⟨x, frame_at hx hy⟩

lemma Safe.frame_a (h : P.Safe) (hx : Near (𝓝 x) (p s)) :
    P.Frame p s (P.box.a (p s)) x (P.box.a x) :=
  ⟨filter_all _ => h.a_mem _, hx, P.near_a hx⟩

lemma Safe.frame_edge (h : P.Safe) (hx : Near (𝓝 x) (p s)) :
    P.Frame p s (P.edge (p s)) x (P.edge x) :=
  ⟨filter_all _ => h.edge_mem _, hx, P.near_edge hx⟩

namespace Frame

lemma unit (fr : P.Frame p s y x y₀) (hp : Slow P.route.m p) : x ∈ Icc 0 1 :=
  fr.near_p.closed isClosed_Icc (hp.range_at s)

lemma seg (fr : P.Frame p s y x y₀) : y₀ ∈ P.box.seg x :=
  ⟨(fr.near_p.map_nhds P.cd_left.continuous.continuousAt).le fr.near_y (ev_and.mp fr.mem).1,
    fr.near_y.le (fr.near_p.map_nhds P.cd_right.continuous.continuousAt) (ev_and.mp fr.mem).2⟩

lemma zone (fr : P.Frame p s y x y₀) (h : P.Safe) : P.Zone x y₀ :=
  h.zone fr.seg

lemma low (fr : P.Frame p s y x y₀) (h : P.Safe) :
    Radial.LowAt P.route.n P.model x y₀ :=
  h.low fr.seg

lemma frozen (fr : P.Frame p s y x y₀) (h : P.Safe) : (P.model x).FrozenAt y₀ :=
  h.frozen fr.seg

lemma pair (fr : P.Frame p s y x y₀) : Near (𝓝 (x,y₀)) (p s,y) :=
  fr.near_p.prodMk fr.near_y

lemma q (fr : P.Frame p s y x y₀) (h : P.Safe) :
    Near (𝓝 ((P.model x).q y₀)) ((P.model (p s)).q y) :=
  fr.pair.map_nhds (fr.low h).q

lemma k (fr : P.Frame p s y x y₀) (h : P.Safe) :
    Near (𝓝 ((P.model x).k y₀)) ((P.model (p s)).k y) :=
  fr.pair.map_nhds (fr.low h).k

lemma weight (fr : P.Frame p s y x y₀) (L : ℝ) :
    Near (𝓝 (P.box.weight L x y₀)) ((P.box.along p).weight L s y) :=
  ((Near.const _).mul (fr.near_y.sub (P.near_a fr.near_p)).absR).expR

end Frame

lemma Input.support {d : Hy Data} {H : Hy ℝ} (hi : P.Input p d H) (h : P.Safe) :
    Ev (∀ s u, d (s,u) ≠ 0 → u ∈ Ioo 0 (10000^2)) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨x,hx⟩ := hi.slow.near s
  exact (hi.tracks hx).support (h.zone (h.a_mem x)).q_le

lemma Emission.support {d : Hy Data} {W : Hy (Set (ℝ × ℝ))}
    {v : Hy Pot} {g : Hy Gas} (he : P.Emission p W d v g)
    (h : P.Safe) (hp : Slow P.route.m p) :
    Ev (∀ s, ∀ y ∈ P.box.seg (p s), ∀ u, g ((s,y),u) ≠ 0 → u ∈ Ioo 0 (10000^2)) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨_, _, fr⟩ := P.frame hp hy
  exact (he.tracks fr).support (fr.zone h).q_le

end Patch

end Sphere.Adia

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
