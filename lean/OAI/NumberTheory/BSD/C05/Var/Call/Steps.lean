module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Analysis lemmas for variation -/

/-!
## One limit for the mesh argument

Inner radius/grid index varies fastest, while recovery stage tends to
infinity in the outer limit. Fix an ultrafilter refining this iteration.
Also a little API for one-sided asymptotics here.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Variation

structure Tick where
  stage : ℕ
  fine : ℕ

namespace Tick

def iter : Filter Tick :=
  (atTop.curry atTop).map (fun p : ℕ × ℕ => mk p.1 p.2)

lemma mem_iter {s : Set Tick} :
    s ∈ iter ↔ ∀ᶠ i in atTop, ∀ᶠ n in atTop, mk i n ∈ s :=
  mem_map.trans mem_curry_iff

local instance : iter.NeBot where
  ne' := fun h => by
    obtain ⟨i, hi⟩ := (mem_iter.mp (show ∅ ∈ iter by rw [h]; trivial)).exists
    obtain ⟨n,hn⟩ := hi.exists
    exact hn

def ultra : Ultrafilter Tick := Ultrafilter.of iter

abbrev ν : Filter Tick := (ultra : Filter Tick)

scoped notation:50 f:51 " ⇝ " x:51 => Filter.Tendsto f ν (nhds x)

lemma ev_choose {X : Tick → Type*} [∀ τ, Nonempty (X τ)] {p : ∀ τ, X τ → Prop}
    (h : ∀ᶠ τ in ν, ∃ x, p τ x) : ∃ f : ∀ τ, X τ, ∀ᶠ τ in ν, p τ (f τ) := by
  classical
  refine ⟨fun τ => if h : ∃ x, p τ x then h.choose else Classical.ofNonempty, ?_⟩
  filter_upwards [h] with τ hτ
  simpa [hτ] using hτ.choose_spec

lemma ev_all {X : Tick → Type*} [∀ τ, Nonempty (X τ)] {p q : ∀ τ, X τ → Prop}
    (h : ∀ f : ∀ τ, X τ, (∀ᶠ τ in ν, p τ (f τ)) → ∀ᶠ τ in ν, q τ (f τ)) :
    ∀ᶠ τ in ν, ∀ x, p τ x → q τ x := by
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  push Not at he
  obtain ⟨f,hf⟩ := ev_choose he
  obtain ⟨_,⟨_,hno⟩,hyes⟩ := (hf.and (h f (hf.mono fun _ => And.left))).exists
  exact hno hyes

lemma eventually_tick {P : Tick → Prop}
    (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop, P ⟨i,n⟩) : ∀ᶠ τ in ν, P τ :=
  Ultrafilter.of_le iter (mem_iter.mpr h)

lemma stage_lim : Tendsto stage ν atTop := by
  intro s hs
  exact eventually_tick (P := fun τ => τ.stage ∈ s) ((eventually_mem_set.mpr hs).mono fun _ h =>
    Eventually.of_forall fun _ => h)

lemma fine_lim : Tendsto fine ν atTop := fun _ hs =>
  eventually_tick (Eventually.of_forall fun _ => hs)

def s (τ : Tick) : ℝ := 1 / (τ.fine + 1 : ℝ)

lemma pos (τ : Tick) : 0 < τ.s := by unfold s; positivity

lemma s_lim : s ⇝ (0 : ℝ) := tendsto_one_div_add_atTop_nhds_zero_nat.comp fine_lim

lemma tconst {X : Type*} [TopologicalSpace X] (x : X) : (fun _ => x) ⇝ x := tendsto_const_nhds

lemma has_lim {X : Type*} [TopologicalSpace X] {K : Set X} (h : IsCompact K)
    {f : Tick → X} (hf : ∀ᶠ τ in ν, f τ ∈ K) : ∃ x ∈ K, f ⇝ x :=
  h.ultrafilter_le_nhds' (ultra.map f) hf

/-- Upper asymptotic bound by a real, i.e. `f ≤ a + o(1)`. -/
def UB (f : Tick → ℝ) (a : ℝ) : Prop :=
  ∃ g : Tick → ℝ, (g ⇝ a) ∧ f ≤ᶠ[ν] g

namespace UB

variable {f g : Tick → ℝ} {a b : ℝ}

lemma of_lim (h : f ⇝ a) : UB f a := ⟨_, h, Eventually.of_forall fun _ => le_rfl⟩

lemma const (a : ℝ) : UB (fun _ => a) a := of_lim tendsto_const_nhds

lemma eventually_lt (h : UB f a) (hab : a < b) : ∀ᶠ τ in ν, f τ < b := by
  obtain ⟨g, hg, hfg⟩ := h
  filter_upwards [hfg, hg.eventually_lt_const hab] with τ h₁ h₂
  exact lt_of_le_of_lt h₁ h₂

lemma of_lt (h : ∀ b, a < b → ∀ᶠ τ in ν, f τ < b) : UB f a := by
  refine ⟨fun τ => max (f τ) a, tendsto_order.2 ⟨?_, ?_⟩,
    Eventually.of_forall fun _ => le_max_left ..⟩
  · exact fun _ h' => Eventually.of_forall fun _ => lt_of_lt_of_le h' (le_max_right ..)
  · exact fun b hab => (h b hab).mono fun _ h' => max_lt h' hab

lemma relax (h : UB f a) (hab : a ≤ b) : UB f b :=
  of_lt fun _ h' => h.eventually_lt (hab.trans_lt h')

lemma mono (h : UB f a) (le : g ≤ᶠ[ν] f) : UB g a := by
  obtain ⟨k,hk,l⟩ := h
  exact ⟨k,hk,le.trans l⟩

lemma le (h : UB f a) (hlim : f ⇝ b) : b ≤ a := by
  obtain ⟨g, hg, hfg⟩ := h
  exact le_of_tendsto_of_tendsto hlim hg hfg

lemma nonneg (h : UB f a) (hf : ∀ᶠ τ in ν, 0 ≤ f τ) : 0 ≤ a :=
  (h.mono (g := fun _ => 0) hf).le tendsto_const_nhds

lemma squeeze (h : UB f a) (h' : UB (fun τ => -f τ) (-a)) : f ⇝ a := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun _ hb => h.eventually_lt hb⟩
  filter_upwards [h'.eventually_lt (neg_lt_neg hb)] with τ hτ
  exact neg_lt_neg_iff.mp hτ

lemma add (hf : UB f a) (hg : UB g b) : UB (fun τ => f τ + g τ) (a + b) := by
  obtain ⟨h, hh, lh⟩ := hf
  obtain ⟨k, hk, lk⟩ := hg
  refine ⟨_, hh.add hk, ?_⟩
  filter_upwards [lh,lk] with τ h₁ h₂
  exact add_le_add h₁ h₂

lemma sub (hf : UB f a) (hg : g ⇝ b) : UB (fun τ => f τ - g τ) (a - b) := by
  simpa only [sub_eq_add_neg] using hf.add (of_lim hg.neg)

lemma mul (hg : UB g b) (hf : f ⇝ a) (hf0 : ∀ᶠ τ in ν, 0 ≤ f τ) :
    UB (fun τ => f τ * g τ) (a*b) := by
  obtain ⟨k,hk,l⟩ := hg
  refine ⟨_,hf.mul hk,?_⟩
  filter_upwards [l,hf0] with τ
  exact mul_le_mul_of_nonneg_left

lemma of_lower_case
    (h : ∀ b, (∀ᶠ τ in ν, b ≤ f τ) → UB f a) : UB f a := by
  refine of_lt fun b hb => ?_
  by_contra hnot
  exact hnot ((h b (by simpa using Ultrafilter.eventually_not.mpr hnot)).eventually_lt hb)

lemma sum {ι : Type*} (I : Finset ι) {F : ι → Tick → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ I, UB (F i) (a i)) : UB (fun τ => ∑ i ∈ I, F i τ) (∑ i ∈ I, a i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using const 0
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma exists_upper (h : UB f a) : ∃ b, ∀ᶠ τ in ν, f τ ≤ b := by
  obtain ⟨b,hb⟩ := exists_gt a
  exact ⟨b,(h.eventually_lt hb).mono fun _ hτ => hτ.le⟩

end UB

lemma exists_lim {f : Tick → ℝ}
    (h : ∃ a, ∀ᶠ τ in ν, a ≤ f τ) (k : ∃ b, ∀ᶠ τ in ν, f τ ≤ b) : ∃ x, f ⇝ x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  obtain ⟨x,_,hx⟩ := has_lim (f := f) (isCompact_Icc (a := a) (b := b)) (ha.and hb)
  exact ⟨x,hx⟩

end Tick
end OAI.NumberTheory.BSD.C05.Variation
end
end

/-!
## One-sided secant

Find a right supporting line of slope the chord slope. Allows
downward jumps (as in variation).
-/

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Variation

/-- If backward slopes at each point are bounded above, some point
admits the secant slope as a right supporting slope. -/
public lemma right_secant (f : ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ K : ℝ, ∀ s ∈ Set.Icc (0:ℝ) t, f t - f s ≤ (t-s)*K) :
    ∃ t ∈ Set.Ico (0:ℝ) 1, ∀ u, t < u → u ≤ 1 →
      (u-t) * (f 1 - f 0) ≤ f u - f t := by
  let g s := f s - s * (f 1 - f 0)
  by_cases h0 : ∀ u ∈ Set.Icc (0:ℝ) 1, f 0 ≤ g u
  · exact ⟨0, ⟨le_rfl,zero_lt_one⟩, fun u hu hu' => by
      have := h0 u ⟨hu.le,hu'⟩
      dsimp [g] at this
      linarith⟩
  push Not at h0
  obtain ⟨x,hx,hg⟩ := h0
  let S := {s ∈ Set.Icc (0:ℝ) 1 | g s ≤ g x}
  let t := sSup S
  have hne : S.Nonempty := ⟨x,hx,le_rfl⟩
  have hs : IsLUB S t := isLUB_csSup hne ⟨1,fun _ h => h.1.2⟩
  have ht := hs.mem_closure hne
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := closure_minimal (fun _ => And.left) isClosed_Icc ht
  obtain ⟨K,hK⟩ := h t ht'

  have hgt : g t ≤ g x := by
    suffices t ∈ {s | g t ≤ g x + (t-s) * (K - (f 1 - f 0))} by simpa using this
    refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop)) ht
    intro s hs'
    have ha := hs'.2
    have hb := hK s ⟨hs'.1.1, hs.1 hs'⟩
    dsimp [g] at ha ⊢
    linarith only [ha,hb]
  have ht1 : t ≠ 1 := by
    intro eq
    rw [eq] at hgt
    have hz : g 1 = f 0 := by simp [g]
    exact ((hz.symm.trans_le hgt).not_gt) hg
  refine ⟨t, ⟨ht'.1, lt_of_le_of_ne ht'.2 ht1⟩, fun u hu hu' => ?_⟩
  have : g t ≤ g u := hgt.trans (le_of_not_ge fun hle =>
    (not_le.mpr hu) (hs.1 ⟨⟨ht'.1.trans hu.le, hu'⟩, hle⟩))
  dsimp [g] at this
  linarith only [this]

end OAI.NumberTheory.BSD.C05.Variation

/-!
## Strike grids

Uniform grid in a fixed interval, step o(s). Integral bound by
one-step asymptotics. Also monotone near-optimizers on a finite mesh.
-/

noncomputable section
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Tick

@[expose] public section

/-- Interval of strikes, centered at zero. -/
structure Rail where
  B : ℝ
  pos : 0 < B

def Tick.n (τ : Tick) : ℕ := (τ.fine + 1)^2

lemma Tick.n_pos (τ : Tick) : 0 < τ.n := by unfold n; positivity

namespace Rail

variable (r : Rail)

def span := Set.Icc (-r.B) r.B

lemma left_mem : -r.B ∈ r.span := Set.left_mem_Icc.mpr (by linarith [r.pos])

lemma right_mem : r.B ∈ r.span := Set.right_mem_Icc.mpr (by linarith [r.pos])

def gap (τ : Tick) := (2*r.B*τ.s)*τ.s

lemma gap_pos (τ) : 0 < r.gap τ := by
  have := r.pos
  have := τ.pos
  unfold gap
  positivity

lemma gap_ratio_lim : (fun τ => r.gap τ / τ.s) ⇝ 0 := by
  simp only [gap, mul_div_cancel_right₀ _ (Tick.pos _).ne']
  simpa using s_lim.const_mul (2*r.B)

lemma gap_lim : r.gap ⇝ 0 := by
  simpa using! (s_lim.const_mul (2*r.B)).mul s_lim

def t (τ : Tick) (i : ℕ) := -r.B + r.gap τ * i

lemma t_step (τ i) : r.t τ (i+1) = r.t τ i + r.gap τ := by
  simp [t, mul_add, add_assoc]

lemma t_first (τ) : r.t τ 0 = -r.B := by simp [t]

lemma t_last (τ) : r.t τ τ.n = r.B := by
  unfold t gap s Tick.n
  push_cast
  field_simp
  ring

lemma t_mono (τ) : Monotone (r.t τ) := monotone_nat_of_le_succ fun i => by
  rw [t_step]
  exact le_add_of_nonneg_right (r.gap_pos τ).le

lemma t_mem {τ : Tick} {i} (hi : i ≤ τ.n) : r.t τ i ∈ r.span :=
  ⟨(r.t_first τ ▸ r.t_mono τ (Nat.zero_le i)), r.t_last τ ▸ r.t_mono τ hi⟩

/-- Index just below target strike. -/
def ix (x : ℝ) (τ : Tick) := ⌊(x + r.B) / r.gap τ⌋₊

lemma ix_mono {x y} (h : x ≤ y) (τ) : r.ix x τ ≤ r.ix y τ :=
  Nat.floor_mono (div_le_div_of_nonneg_right (add_le_add_left h _) (r.gap_pos τ).le)

lemma ix_node (τ i) : r.ix (r.t τ i) τ = i := by
  have he : (r.t τ i + r.B) / r.gap τ = i := by
    rw [div_eq_iff (r.gap_pos τ).ne', t]
    ring
  rw [ix, he, Nat.floor_natCast]

lemma ix_left (τ) : r.ix (-r.B) τ = 0 := by rw [← r.t_first τ, ix_node]

lemma ix_right (τ) : r.ix r.B τ = τ.n := by rw [← r.t_last τ, ix_node]

lemma ix_le {x} (hx : x ∈ r.span) (τ) : r.ix x τ ≤ τ.n := by
  rw [← r.ix_right τ]; exact r.ix_mono hx.2 τ

lemma ix_lim {x} (hx : x ∈ r.span) : (fun τ => r.t τ (r.ix x τ)) ⇝ x := by
  have hl : (fun τ => x - r.gap τ) ⇝ x := by simpa using (tconst x).sub r.gap_lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro τ
    have hi := (div_lt_iff₀ (r.gap_pos τ)).mp (Nat.lt_floor_add_one ((x+r.B)/r.gap τ))
    unfold t ix
    linarith only [hi]
  · intro τ
    have hi := (le_div_iff₀ (r.gap_pos τ)).mp
      (Nat.floor_le (div_nonneg (show 0 ≤ x+r.B by linarith [hx.1]) (r.gap_pos τ).le))
    unfold t ix
    linarith only [hi]

end Rail
end

namespace Rail
open intervalIntegral
variable (r : Rail) {g : ℝ → ℝ}

/-- Worst excess over the target incremental bound on a single step
also controls long stretches of steps. -/
lemma worst (τ : Tick) (f : ℕ → ℝ) (hg : Continuous g) :
    ∃ j, j < τ.n ∧ ∃ v ∈ Set.Icc (r.t τ j) (r.t τ (j+1)),
      ∀ a b, a ≤ b → b ≤ τ.n →
      f a - f b ≤
        ((∫ u in -r.B..r.t τ b, g u) - (∫ u in -r.B..r.t τ a, g u)) +
          (r.t τ b - r.t τ a) * ((f j - f (j+1)) / r.gap τ - g v) := by

  choose v hv hvmin using fun i => isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (r.t_mono τ (Nat.le_succ i))) hg.continuousOn
  obtain ⟨j,hj,hmax⟩ := (Finset.range τ.n).exists_max_image
    (fun i => (f i - f (i+1)) / r.gap τ - g (v i)) ⟨0,Finset.mem_range.mpr τ.n_pos⟩
  let c := (f j - f (j+1)) / r.gap τ - g (v j)
  refine ⟨j, Finset.mem_range.mp hj, v j, hv j, fun a b hab hb => ?_⟩
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    have hi := hmax b (Finset.mem_range.mpr hb)
    rw [sub_le_iff_le_add, div_le_iff₀ (r.gap_pos τ)] at hi
    change f b - f (b+1) ≤ (c + g (v b)) * r.gap τ at hi
    have hint : (∫ _u in (r.t τ b)..r.t τ (b+1), g (v b)) ≤
        ∫ u in (r.t τ b)..r.t τ (b+1), g u :=
      integral_mono_on (r.t_mono τ (Nat.le_succ b)) intervalIntegrable_const
        (hg.intervalIntegrable ..) (fun _ hx => hvmin b hx)
    rw [integral_const, smul_eq_mul] at hint
    rw [← integral_add_adjacent_intervals (hg.intervalIntegrable _ (r.t τ b))
      (hg.intervalIntegrable (r.t τ b) (r.t τ (b+1)))]
    rw [t_step] at hint ⊢
    dsimp only [c] at hi
    linarith only [hint, hi, ih (Nat.le_of_succ_le hb)]

/-- If the mesh-step slopes are asymptotically bounded by a
continuous target, increments are asymptotically bounded by changes
in the integral. -/
public lemma integral_bound (hg : Continuous g) {f : Tick → ℕ → ℝ}
    (h : ∀ (j : Tick → ℕ) (_ : ∀ τ, j τ < τ.n) (t : ℝ),
      ((fun τ => r.t τ (j τ)) ⇝ t) →
      UB (fun τ => (f τ (j τ) - f τ (j τ + 1)) / r.gap τ) (g t))
    {x y} (hx : x ∈ r.span) (hy : y ∈ r.span) (hxy : x ≤ y) :
    UB (fun τ => f τ (r.ix x τ) - f τ (r.ix y τ))
      ((∫ u in -r.B..y, g u) - (∫ u in -r.B..x, g u)) := by
  choose j hj v hv hb using fun τ => r.worst τ (f τ) hg
  obtain ⟨t,_,ht⟩ := has_lim (f := fun τ => r.t τ (j τ)) isCompact_Icc
    (Eventually.of_forall fun τ => r.t_mem (hj τ).le)
  have hv' : v ⇝ t := by
    have hh : (fun τ => r.t τ (j τ + 1)) ⇝ t := by
      simpa [t_step] using ht.add r.gap_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht hh (fun τ => (hv τ).1) (fun τ => (hv τ).2)

  have hu := (h j hj t ht).sub ((hg.tendsto t).comp hv')
  have hu' := hu.mul ((r.ix_lim hy).sub (r.ix_lim hx)) (Eventually.of_forall fun τ =>
    sub_nonneg.mpr (r.t_mono τ (r.ix_mono hxy τ)))
  have hc : Continuous (fun t => ∫ u in -r.B..t, g u) :=
    continuous_primitive hg.intervalIntegrable _
  have he := (UB.of_lim (((hc.tendsto y).comp (r.ix_lim hy)).sub
    ((hc.tendsto x).comp (r.ix_lim hx)))).add hu'
  rw [sub_self, mul_zero, add_zero] at he
  exact he.mono (Eventually.of_forall fun τ => hb τ _ _ (r.ix_mono hxy τ) (r.ix_le hy τ))

end Rail

/-- Monotone near-optimizers with fixed ends, from a one-step
crossing inequality. -/
public lemma monotone_mesh {K : Type*} [Lattice K] [BoundedOrder K]
    (f : ℕ → K → ℝ) {n : ℕ} (hn : 0 < n)
    (hfirst : ∀ x, f 0 x ≤ f 0 ⊤) (hlast : ∀ x, f n x ≤ f n ⊥)
    (cross : ∀ i x y, f i x + f (i+1) y ≤ f i (x ⊔ y) + f (i+1) (x ⊓ y))
    {ε : ℝ} (he : 0 < ε) :
    ∃ u : ℕ → K, u 0 = ⊤ ∧ u n = ⊥ ∧ Antitone u ∧
      ∀ i x, f i x ≤ f i (u i) + ε := by
  have hb (i) : BddAbove (Set.range (f i)) := by
    induction i with
    | zero => exact ⟨_,by rintro _ ⟨x,rfl⟩; exact hfirst x⟩
    | succ i ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨b + f (i+1) ⊥ - f i ⊥, ?_⟩
      rintro _ ⟨x,rfl⟩
      have h := cross i ⊥ x
      rw [bot_sup_eq, bot_inf_eq] at h
      linarith only [h, hb (Set.mem_range_self x)]

  let S (i) := {x : K // (⨆ y, f i y) < f i x + ε ∧ (i = n → x = ⊥)}
  let init : S 0 := ⟨⊤, (ciSup_le hfirst).trans_lt (lt_add_of_pos_right _ he), by omega⟩
  have step (i) (x : S i) : ∃ y : S (i+1), y.val ≤ x.val := by
    by_cases hi : i+1 = n
    · subst n
      exact ⟨⟨⊥, (ciSup_le hlast).trans_lt (lt_add_of_pos_right _ he), fun _ => rfl⟩, bot_le⟩
    obtain ⟨y,hy⟩ := exists_lt_of_lt_ciSup (f := f (i+1))
      (sub_lt_self _ (sub_pos.mpr x.property.1))
    refine ⟨⟨x.val ⊓ y, ?_, fun h => (hi h).elim⟩, inf_le_left⟩
    linarith only [hy, le_ciSup (hb i) (x.val ⊔ y), cross i x.val y]
  choose next hnext using step
  let u := Nat.rec (motive := S) init next
  exact ⟨fun i => (u i).val, rfl, (u n).property.2 rfl,
    antitone_nat_of_succ_le fun i => hnext i (u i),
    fun i x => (le_ciSup (hb i) x).trans (u i).property.1.le⟩

end OAI.NumberTheory.BSD.C05.Variation
end

/-!
## A finite-box selection principle

One-sided discrete divergence bound at a suitable point, for errors
vanishing uniformly on finite boxes. Choose the boxes in advance,
within a given neighbourhood; the selected points approach the centre.
-/

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Variation

open Tick

variable {I : Type*} [Fintype I]

namespace Box
section
variable [DecidableEq I]

lemma sum_line {m : ℕ} {a : ℝ} {f : (I → ℕ) → ℝ}
    (hf : ∀ n, (∀ i, n i ≤ m) → |f n| ≤ m * a / 2)
    (i : I) :
    (∑ v : I → Fin m,
      (f ((fun j => (v j).val) + Pi.single i 1) - f (fun j => (v j).val) - a)) ≤ 0 := by
  rw [← (Equiv.piSplitAt i (fun _ => Fin m)).symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_nonpos fun w _ => ?_
  let n (k : ℕ) (j : I) := if h : j = i then k else (w ⟨j,h⟩).val
  have hb (k) (h : k ≤ m) : |f (n k)| ≤ m * a / 2 := hf _ fun j => by
    dsimp [n]
    split
    · exact h
    · exact (Fin.is_lt _).le
  calc
    _ = ∑ k : Fin m, (f (n (k.val + 1)) - f (n k.val) - a) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 3 <;> (funext j; by_cases e : j = i <;> simp [Equiv.piSplitAt_symm_apply, n, e])

    _ ≤ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul,
        Fin.sum_univ_eq_sum_range (fun k => f (n (k+1)) - f (n k)),
        Finset.sum_range_sub (fun k => f (n k))]
      linarith only [(abs_le.mp (hb m le_rfl)).2, (abs_le.mp (hb 0 (Nat.zero_le _))).1]

lemma divergence {m : ℕ} (hm : 0 < m) {a : ℝ} {f : I → (I → ℕ) → ℝ}
    (hf : ∀ i n, (∀ j, n j ≤ m) → |f i n| ≤ m * a / 2) :
    ∃ n, (∀ i, n i < m) ∧ ∑ i, (f i (n + Pi.single i 1) - f i n) ≤ Fintype.card I * a := by
  have hu := Finset.sum_nonpos (s := Finset.univ) (fun i _ => sum_line (hf i) i)
  rw [Finset.sum_comm] at hu
  by_contra! hn
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine not_lt_of_ge hu (Finset.sum_pos (fun v _ => ?_) Finset.univ_nonempty)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_pos]
  exact hn _ (fun i => (v i).isLt)

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pt (x : E) (d : I → Tick → E) (τ : Tick) (n : I → ℕ) : E :=
  x + ∑ i, (n i * τ.s) • d i τ

/-- Box of points (restricted to a given neighbourhood). -/
public def points (x : E) (d : I → Tick → E) (K : Set E) (τ : Tick) : Set E :=
  pt x d τ '' {n | ∀ i, (n i : ℝ) * τ.s ≤ 1} ∩ K

public lemma points_finite (x : E) (d : I → Tick → E) (K : Set E) (τ : Tick) :
    (points x d K τ).Finite :=
  ((Set.Finite.pi' fun _ : I =>
    show {n : ℕ | (n : ℝ) * τ.s ≤ 1}.Finite from
      (Set.finite_Iic ⌊1 / τ.s⌋₊).subset fun _ hn =>
        Nat.le_floor ((le_div_iff₀ τ.pos).mpr hn)).image _).inter_of_left _

public lemma points_subset (x : E) (d : I → Tick → E) (K : Set E) (τ : Tick) :
    points x d K τ ⊆ K :=
  Set.inter_subset_right

variable {x : E} {d : I → Tick → E} {K : Set E}

lemma pt_step [DecidableEq I] (τ : Tick) (n : I → ℕ) (i : I) :
    pt x d τ (n + Pi.single i 1) = pt x d τ n + τ.s • d i τ := by
  simp only [pt, Pi.add_apply, Nat.cast_add, add_mul, add_smul, Finset.sum_add_distrib, add_assoc]
  congr 2
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma pt_dist {τ : Tick} {n : I → ℕ} {r : ℝ} (h : ∀ i, (n i : ℝ) * τ.s ≤ r) :
    dist (pt x d τ n) x ≤ r * ∑ i, ‖d i τ‖ := by
  rw [pt, dist_eq_norm, add_sub_cancel_left, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) τ.pos.le)]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

lemma side {b : ℝ} (hb : 0 < b) :
    ∀ᶠ τ in ν, ∃ m : ℕ, 0 < m ∧ b ≤ m * τ.s ∧ m * τ.s ≤ 2*b := by
  filter_upwards [s_lim.eventually_lt_const hb] with τ hτ
  have hr := div_pos hb τ.pos
  refine ⟨⌈b / τ.s⌉₊, Nat.ceil_pos.mpr hr, (div_le_iff₀ τ.pos).mp (Nat.le_ceil _), ?_⟩
  apply (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hr.le).le τ.pos.le).trans
  rw [add_mul, div_mul_cancel₀ _ τ.pos.ne']
  linarith

lemma fixed_scale {F : I → Tick → E → ℝ} {v : I → E}
    (h : K ∈ 𝓝 x) (hd : ∀ i, d i ⇝ v i)
    (hF : ∀ i (p : Tick → E), (∀ᶠ τ in ν, p τ ∈ points x d K τ) → (fun τ => F i τ (p τ)) ⇝ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ τ in ν, ∃ p ∈ points x d K τ, (∀ i, p + τ.s • d i τ ∈ points x d K τ) ∧
      dist p x < ε ∧ ∑ i, (F i τ (p + τ.s • d i τ) - F i τ p) / τ.s < ε := by
  classical
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨C,hC⟩ := exists_gt (∑ i, ‖v i‖)
  obtain ⟨b,hb,hb1,hbc,hbe⟩ :
      ∃ b : ℝ, 0 < b ∧ 2*b < 1 ∧ 2*b*C < min r ε ∧ Fintype.card I * b < ε := by
    have h2 := s_lim.const_mul 2
    rw [mul_zero] at h2
    have h3 := h2.mul_const C
    rw [zero_mul] at h3
    have h4 := s_lim.const_mul (Fintype.card I : ℝ)
    rw [mul_zero] at h4
    obtain ⟨τ,hτ⟩ := ((h2.eventually_lt_const zero_lt_one).and
      ((h3.eventually_lt_const (lt_min hr he)).and (h4.eventually_lt_const he))).exists
    exact ⟨τ.s, τ.pos, hτ⟩

  have hu : ∀ᶠ τ in ν, ∀ i, ∀ p ∈ points x d K τ, |F i τ p| ≤ b*b / 2 := by
    refine eventually_all.mpr fun i => ev_all fun p hp => ?_
    exact (hF i p hp).abs.eventually_le_const (by simpa using show 0 < b*b/2 by positivity)
  filter_upwards [hu, side hb, (tendsto_finsetSum Finset.univ
    (fun i _ => (hd i).norm)).eventually_le_const hC] with τ hu' hm hC'
  obtain ⟨m,hm,hm1,hm2⟩ := hm
  have ok (n : I → ℕ) (hn : ∀ i, n i ≤ m) :
      pt x d τ n ∈ points x d K τ ∧ dist (pt x d τ n) x < ε := by
    have ha (i) := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) τ.pos.le).trans hm2
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (((pt_dist (x := x) ha).trans
      (mul_le_mul_of_nonneg_left hC' (by positivity))).trans_lt hbc)
    exact ⟨⟨⟨n, fun i => (ha i).trans hb1.le, rfl⟩, hsub h₁⟩, h₂⟩
  obtain ⟨n,hn,hdiv⟩ := divergence (a := b) (f := fun i n => F i τ (pt x d τ n) / τ.s) hm (by
    intro i n hn
    rw [abs_div, abs_of_pos τ.pos, div_le_iff₀ τ.pos]
    apply (hu' i _ (ok n hn).1).trans
    linarith only [mul_le_mul_of_nonneg_right hm1 hb.le])

  obtain ⟨h₁,h₂⟩ := ok n fun i => (hn i).le
  refine ⟨_, h₁, fun i => ?_, h₂, ?_⟩
  · rw [← pt_step]
    refine (ok _ fun j => ?_).1
    by_cases e : j = i
    · subst j; simpa using Nat.succ_le_of_lt (hn i)
    · simpa [e] using (hn j).le
  · simpa only [pt_step, sub_div] using hdiv.trans_lt hbe

/-- Discrete box selection. The difference quotient sum is at most
o(1); no regularity of the error functions required. -/
public lemma select {F : I → Tick → E → ℝ} {v : I → E}
    (h : K ∈ 𝓝 x) (hd : ∀ i, d i ⇝ v i)
    (hF : ∀ i (p : Tick → E), (∀ᶠ τ in ν, p τ ∈ points x d K τ) → (fun τ => F i τ (p τ)) ⇝ 0) :
    ∃ p : Tick → E, (∀ᶠ τ in ν, p τ ∈ points x d K τ) ∧
      (∀ i, ∀ᶠ τ in ν, p τ + τ.s • d i τ ∈ points x d K τ) ∧
      (p ⇝ x) ∧ UB (fun τ => ∑ i, (F i τ (p τ + τ.s • d i τ) - F i τ (p τ)) / τ.s) 0 := by
  let S τ := {p ∈ points x d K τ | ∀ i, p + τ.s • d i τ ∈ points x d K τ}
  let score (τ : Tick) p := max (dist p x) (∑ i, (F i τ (p + τ.s • d i τ) - F i τ p) / τ.s)
  have hex {ε : ℝ} (he : 0 < ε) : ∀ᶠ τ in ν, ∃ p ∈ S τ, score τ p < ε := by
    filter_upwards [fixed_scale h hd hF he] with _ ⟨p,h₁,h₂,h₃,h₄⟩
    exact ⟨p,⟨h₁,h₂⟩,max_lt h₃ h₄⟩

  obtain ⟨p,hp⟩ := ev_choose (show ∀ᶠ τ in ν, ∃ p ∈ S τ, ∀ q ∈ S τ, score τ p ≤ score τ q from by
    filter_upwards [hex zero_lt_one] with τ ⟨p,h₁,_⟩
    exact Set.exists_min_image _ _ ((points_finite x d K τ).subset fun _ => And.left) ⟨p,h₁⟩)
  have hs {ε : ℝ} (he : 0 < ε) : ∀ᶠ τ in ν, score τ (p τ) < ε := by
    filter_upwards [hp, hex he] with _ h₁ ⟨q,h₂,h₃⟩
    exact (h₁.2 q h₂).trans_lt h₃
  exact ⟨p, hp.mono (fun _ h' => h'.1.1), fun i => hp.mono (fun _ h' => h'.1.2 i),
    Metric.tendsto_nhds.mpr fun _ he => (hs he).mono fun _ h' => (max_lt_iff.mp h').1,
    UB.of_lt fun _ he => (hs he).mono fun _ h' => (max_lt_iff.mp h').2⟩

end Box
end OAI.NumberTheory.BSD.C05.Variation
