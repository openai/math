module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Basic
import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Filter
open scoped Topology NNReal

variable {F : Type} [Field F] [NumberField F] [Places F]
variable {Λ Λ' Λ'' A : Type}

variable {ι : Type*} {l : Filter ι}

/-- Upper bound in the limit (no lower boundedness or filter properness required). -/
def UpperLim (f : ι → ℝ) (l : Filter ι) (y : ℝ) : Prop :=
  ∀ ⦃z⦄, y < z → ∀ᶠ i in l, f i < z

namespace UpperLim
variable {f g : ι → ℝ} {x y : ℝ}

lemma of_tendsto (h : Tendsto f l (𝓝 x)) : UpperLim f l x :=
  fun _ hz => h.eventually (gt_mem_nhds hz)

lemma const (x : ℝ) : UpperLim (fun _ => x) l x :=
  of_tendsto tendsto_const_nhds

lemma of_le (h : UpperLim g l x) (e : f ≤ᶠ[l] g) : UpperLim f l x := by
  intro z hz
  filter_upwards [h hz,e] with i hi he using he.trans_lt hi

lemma add (h : UpperLim f l x) (k : UpperLim g l y) :
    UpperLim (fun i => f i + g i) l (x + y) := by
  intro z hz
  filter_upwards [h (show x < x + (z-(x+y))/2 by linarith),
    k (show y < y + (z-(x+y))/2 by linarith)] with i hi hj
  linarith

lemma le [l.NeBot] (h : UpperLim g l y) (hf : Tendsto f l (𝓝 x)) (e : f ≤ᶠ[l] g) :
    x ≤ y := by
  by_contra! z
  obtain ⟨u,yu,ux⟩ := exists_between z
  obtain ⟨i,hi,hi'⟩ := (((h.of_le e) yu).and (hf.eventually (lt_mem_nhds ux))).exists
  exact hi.not_gt hi'

variable {α : Type*}

lemma sum (s : Finset α) {f : ι → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, UpperLim (fun i => f i a) l (g a)) :
    UpperLim (fun i => ∑ a ∈ s, f i a) l (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (l:=l) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

lemma multiset_sum (s : Multiset α) {f : ι → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ s, UpperLim (fun i => f i a) l (g a)) :
    UpperLim (fun i => (s.map (f i)).sum) l ((s.map g).sum) := by
  induction s using Multiset.induction_on with
  | empty => simpa using const (l:=l) 0
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h a (by simp)).add (ih fun x hx => h x (by simp [hx]))

lemma mark_sum (s : Multiset α) {f : ι → α → Multiset α → ℝ} {g}
    (h : ∀ a t, a ::ₘ t = s → UpperLim (fun i => f i a t) l (g a t)) :
    UpperLim (fun i => markSum s (f i)) l (markSum s g) := by
  classical
  unfold markSum
  exact multiset_sum s fun a ha => h a _ (Multiset.cons_erase ha)

end UpperLim

lemma Band.tendsto_mass (b : Band) :
    Tendsto (fun x => (b.grow x).mass) (𝓝 0) (𝓝 b.mass) := by
  have ta : Tendsto (fun x => (b.grow x).a) (𝓝 0) (𝓝 b.a) :=
    (show Tendsto (fun x => b.a - x) (𝓝 0) (𝓝 b.a) from
      by simpa using (tendsto_const_nhds (x:=b.a)).sub (tendsto_id (x:=𝓝 (0:ℝ)))).congr'
        (by filter_upwards [b.interval_mem]; exact fun x hx => (b.grow_a hx).symm)
  have tb : Tendsto (fun x => (b.grow x).b) (𝓝 0) (𝓝 b.b) :=
    (show Tendsto (fun x => b.b + x) (𝓝 0) (𝓝 b.b) from
      by simpa using (tendsto_const_nhds (x:=b.b)).add (tendsto_id (x:=𝓝 (0:ℝ)))).congr'
        (by filter_upwards [b.interval_mem]; exact fun x hx => (b.grow_b hx).symm)
  exact (tendsto_const_nhds.div ta b.pos.ne').sub (tendsto_const_nhds.div tb b.pos_b.ne')

namespace Sensor

variable {s : Sensor F A} {d : Scheme F A → ℝ}

lemma slack_nonneg (i : s.I) : 0 ≤ s.slack i :=
  div_nonneg ((arch_const 0).symm.trans_le (arch_mono fun _ => s.cert.nonneg i _)) (s.band i).pos.le

@[simp] lemma resp_zero (s : Sensor F A) (d : Scheme F A → ℝ) (i : s.I) :
    s.resp d i 0 = d (.ink s) := by simp [resp]

namespace Admissible

variable (h : s.Admissible d)
include h

lemma tendsto_actPlus (i : s.I) :
    Tendsto (fun x => (s.resp d i x - d (.ink s)) / x) (𝓝[>] 0) (𝓝 (s.actPlus d i)) := by
  have h' := (h i).1.hasDerivWithinAt_rightDeriv_of_mem_interior
    (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h'
  simpa [show slope (s.resp d i) 0 = _ from funext (slope_def_field _ 0),
    actMinus, actPlus] using h'

lemma tendsto_actMinus (i : s.I) :
    Tendsto (fun x => (s.resp d i x - d (.ink s)) / x) (𝓝[<] 0) (𝓝 (s.actMinus d i)) := by
  have h' := (h i).1.hasDerivWithinAt_leftDeriv_of_mem_interior
    (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)
  rw [hasDerivWithinAt_iff_tendsto_slope] at h'
  simpa [show slope (s.resp d i) 0 = _ from funext (slope_def_field _ 0),
    actMinus, actPlus] using h'

lemma actMinus_le (i : s.I) : s.actMinus d i ≤ s.actPlus d i :=
  (h i).1.leftDeriv_le_rightDeriv_of_mem_interior
    (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem)

lemma actMinus_nonneg (i : s.I) : 0 ≤ s.actMinus d i := by
  apply ge_of_tendsto (h.tendsto_actMinus i)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
    with x hx hi
  change x < 0 at hx
  apply div_nonneg_of_nonpos _ hx.le
  simpa using neg_nonpos.mpr ((h i).2 x hi 0 (s.band i).zero_mem hx.le).1

lemma actPlus_le (i : s.I) : s.actPlus d i ≤ (s.band i).mass := by
  apply le_of_tendsto_of_tendsto (h.tendsto_actPlus i)
    ((s.band i).tendsto_mass.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
    with x hx hi
  change 0 < x at hx
  simpa [div_le_iff₀' hx] using ((h i).2 0 (s.band i).zero_mem x hi hx.le).2

lemma secPlus (i : s.I) {x} (hx : x ∈ (s.band i).interval) (hpos : 0 < x) :
    s.actPlus d i ≤ (s.resp d i x - d (.ink s)) / x := by
  have := (h i).1.rightDeriv_le_slope_of_mem_interior
    (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem) hx hpos
  simpa [actPlus, slope_def_field] using this

lemma secMinus (i : s.I) {x} (hx : x ∈ (s.band i).interval) (hneg : x < 0) :
    (s.resp d i x - d (.ink s)) / x ≤ s.actMinus d i := by
  have := (h i).1.slope_le_leftDeriv_of_mem_interior hx
    (mem_interior_iff_mem_nhds.mpr (s.band i).interval_mem) hneg
  rw [slope_comm] at this
  simpa [actMinus, slope_def_field] using this

lemma support (i : s.I) {x} (hx : x ∈ (s.band i).interval) :
    x * s.actMinus d i ≤ s.resp d i x - d (.ink s) := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · exact (div_le_iff_of_neg' hneg).mp (h.secMinus _ hx hneg)
  · simp
  · exact (le_div_iff₀' hpos).mp ((h.actMinus_le i).trans (h.secPlus _ hx hpos))

lemma charge_le : |s.charge d| ≤ s.ceiling := by
  unfold charge ceiling
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (slack_nonneg i)]
  gcongr
  split
  · rw [abs_of_nonneg ((h.actMinus_nonneg i).trans (h.actMinus_le i))]
    exact h.actPlus_le i
  · rw [abs_of_nonneg (h.actMinus_nonneg i)]
    exact (h.actMinus_le i).trans (h.actPlus_le i)

end Admissible

variable {d' : ι → Scheme F A → ℝ}

/-- Admissibility is closed under pointwise limits on responses. -/
lemma admissible_limit [l.NeBot] (h : ∀ᶠ j in l, s.Admissible (d' j))
    (e : ∀ i x, Tendsto (fun j => s.resp (d' j) i x) l (𝓝 (s.resp d i x))) :
    s.Admissible d := by
  intro i
  refine ⟨⟨convex_Ioo ..,?_⟩,?_⟩
  · intro x hx y hy a b an bn ab
    apply le_of_tendsto_of_tendsto (e _ _) (((e _ _).const_smul a).add ((e _ _).const_smul b))
    filter_upwards [h] with j hj using (hj i).1.2 hx hy an bn ab
  · intro x hx y hy xy
    apply isClosed_Icc.mem_of_tendsto ((e i y).sub (e i x))
    filter_upwards [h] with j hj using (hj i).2 x hx y hy xy

private lemma upper_of_bound {X : Type*} {m : Filter X} [m.NeBot]
    {c : ι → ℝ} {u : X → ι → ℝ} {v : X → ℝ} {a : ℝ}
    (h : ∀ᶠ x in m, c ≤ᶠ[l] u x) (e : ∀ x, Tendsto (u x) l (𝓝 (v x)))
    (g : Tendsto v m (𝓝 a)) : UpperLim c l a := by
  intro z hz
  obtain ⟨x,hx,ex⟩ := (h.and (g.eventually (gt_mem_nhds hz))).exists
  exact ((UpperLim.of_tendsto (e x)).of_le hx) ex

lemma charge_usc [l.NeBot] (h : ∀ᶠ j in l, s.Admissible (d' j))
    (e : ∀ i x, Tendsto (fun j => s.resp (d' j) i x) l (𝓝 (s.resp d i x))) :
    UpperLim (fun j => s.charge (d' j)) l (s.charge d) := by
  have hd := admissible_limit h e
  apply UpperLim.sum
  intro i _
  have e0 : Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s))) := by simpa using e i 0
  refine UpperLim.add ?_ (.const _)
  by_cases hf : 0 ≤ s.fee i
  · simp only [hf, _root_.ite_true]
    refine upper_of_bound ?_
      (fun x => (((e i x).sub e0).div_const x).const_mul (s.fee i))
      ((hd.tendsto_actPlus i).const_mul _)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
      with x hx hi
    filter_upwards [h] with j hj using mul_le_mul_of_nonneg_left (hj.secPlus i hi hx) hf
  · simp only [hf, _root_.ite_false]
    refine upper_of_bound ?_
      (fun x => (((e i x).sub e0).div_const x).const_mul (s.fee i))
      ((hd.tendsto_actMinus i).const_mul _)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (s.band i).interval_mem]
      with x hx hi
    filter_upwards [h] with j hj using
      mul_le_mul_of_nonpos_left (hj.secMinus i hi hx) (le_of_not_ge hf)

end Sensor

variable {d : Scheme F A → ℝ} {d' : ι → Scheme F A → ℝ}

lemma IsTariff.limit [l.NeBot] (h : ∀ᶠ j in l, IsTariff (d' j))
    (e : ∀ s, Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s)))) :
    IsTariff d :=
  fun s => Sensor.admissible_limit (h.mono fun _ hj => hj s) (fun _ _ => e _)

lemma isTariff_const (c : ℝ) : IsTariff (fun _ : Scheme F A => c) := by
  intro s i
  refine ⟨convexOn_const _ (convex_Ioo ..), ?_⟩
  intro x _ y _ xy
  rw [show s.resp (fun _ => c) i = fun _ => c from rfl, sub_self]
  exact ⟨le_rfl,mul_nonneg (sub_nonneg.mpr xy) (Band.mass_pos _).le⟩

lemma Scheme.charge_usc (k : Scheme F A) [l.NeBot] (h : ∀ᶠ j in l, IsTariff (d' j))
    (e : ∀ s, Tendsto (fun j => d' j (.ink s)) l (𝓝 (d (.ink s)))) :
    UpperLim (fun j => k.charge (d' j)) l (k.charge d) := by
  cases k with
  | ink s => exact Sensor.charge_usc (h.mono fun _ hj => hj s) (fun _ _ => e _)
  | tab _ => exact .const _

lemma Scheme.charge_le (k : Scheme F A) (h : IsTariff d) :
    |k.charge d| ≤ k.ceiling := by
  cases k with
  | ink s => exact (h s).charge_le
  | tab _ => exact le_rfl

lemma Scheme.ceiling_nonneg (k : Scheme F A) : 0 ≤ k.ceiling :=
  (abs_nonneg _).trans (k.charge_le (isTariff_const 0))

lemma Sensor.charge_congr (s : Sensor F A) {d e}
    (h : ∀ i, s.resp d i = s.resp e i) : s.charge d = s.charge e := by
  simp only [Sensor.charge, Sensor.actPlus, Sensor.actMinus, h]

lemma Scheme.charge_congr (k : Scheme F A) {d e : Scheme F A → ℝ}
    (h : ∀ s, d (.ink s) = e (.ink s)) : k.charge d = k.charge e := by
  cases k with
  | ink s => exact s.charge_congr (fun _ => funext fun _ => h _)
  | tab _ => rfl

@[simp] lemma Scheme.ceiling_bare : (ink (.bare : Sensor F A)).ceiling = 0 := by
  have : IsEmpty (Sensor.bare : Sensor F A).I := inferInstanceAs (IsEmpty Empty)
  simp [ceiling, Sensor.ceiling]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
