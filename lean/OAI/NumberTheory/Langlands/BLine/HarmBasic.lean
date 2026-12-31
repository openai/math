module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.BLine.DiskBasic

/-! # Elementary properties of harmonic functions on the line -/

@[expose] public section

noncomputable section

open Topology Filter Set

namespace OAI.NumberTheory.Langlands.BLine

variable {K : Type*} [NontriviallyNormedField K]

variable [IsUltrametricDist K]
variable {x : BLine K} {f g : K → ℝ} {S T : Set (BLine K)} {a : K}

theorem eventually_cn {p : K → Prop} (h : ∀ᶠ z in x.cn, p z) :
    ∀ᶠ y in 𝓝 x, ∀ᶠ z in y.cn, p z := by
  simpa only [cn, eventually_comap, eventually_eventually_nhds] using h

theorem extend_congr (h : f =ᶠ[x.cn] g) : extend f x = extend g x :=
  limsup_congr h

theorem HarmAt.congr (hf : HarmAt x f) (h : f =ᶠ[x.cn] g) : HarmAt x g := by
  obtain ⟨s, m, c, h₁, h₂⟩ := hf
  exact ⟨_, _, _, h₁, h.symm.trans h₂⟩

theorem HarmOn.congr (hf : HarmOn S f) (h : ∀ x ∈ S, f =ᶠ[x.cn] g) : HarmOn S g :=
  fun x hx => (hf x hx).congr (h x hx)

theorem HarmOn.mono (hf : HarmOn S f) (h : T ⊆ S) : HarmOn T f :=
  fun x hx => hf x (h hx)

omit [IsUltrametricDist K] in
private theorem eventually_pos {s : Finset K} (h : ∀ a ∈ s, 0 < x a) :
    ∀ᶠ y : BLine K in 𝓝 x, ∀ a ∈ s, 0 < y a :=
  (eventually_all_finset _).mpr fun a ha => (continuous_eval a).continuousAt (lt_mem_nhds (h a ha))

theorem HarmAt.eventually (hf : HarmAt x f) : ∀ᶠ y in 𝓝 x, HarmAt y f := by
  obtain ⟨s, m, c, h₁, h₂⟩ := hf
  filter_upwards [eventually_pos h₁, eventually_cn h₂] with y hy hy' using ⟨s, m, c, hy, hy'⟩

theorem harmAt_const (c : ℝ) : HarmAt x (fun _ => c) :=
  ⟨∅, 0, c, by simp, by simp⟩

theorem harmOn_const (c : ℝ) : HarmOn S (fun _ => c) :=
  fun _ _ => harmAt_const c

theorem harmAt_log_dist (h : 0 < x a) : HarmAt x (fun z => Real.log (dist z a)) :=
  ⟨{a}, fun _ => 1, 0, by simpa, by simp⟩

theorem harmOn_log_dist (h : pt a ∉ S) : HarmOn S (fun z => Real.log (dist z a)) :=
  fun y hy => harmAt_log_dist ((y.nonneg _).lt_of_ne fun e => h ((eq_pt_iff.mpr e.symm) ▸ hy))

theorem HarmAt.add (hf : HarmAt x f) (hg : HarmAt x g) :
    HarmAt x (fun z => f z + g z) := by
  classical
  obtain ⟨s, m, c, hs, hf⟩ := hf
  obtain ⟨t, n, d, ht, hg⟩ := hg
  refine ⟨s ∪ t, fun a => (if a ∈ s then m a else 0) + (if a ∈ t then n a else 0), c+d,
    fun a ha => (Finset.mem_union.mp ha).elim (hs _) (ht _), ?_⟩
  filter_upwards [hf, hg] with z hf hg
  simp only [hf, hg, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter]
  simp [add_assoc, add_left_comm]

theorem HarmOn.add (hf : HarmOn S f) (hg : HarmOn S g) :
    HarmOn S (fun z => f z + g z) :=
  fun x hx => (hf x hx).add (hg x hx)

theorem HarmAt.const_mul (hf : HarmAt x f) (c : ℝ) :
    HarmAt x (fun z => c * f z) := by
  obtain ⟨s, m, d, hs, hf⟩ := hf
  refine ⟨s, fun a => c * m a, c*d, hs, ?_⟩
  filter_upwards [hf] with z hf
  simp only [hf, mul_add, Finset.mul_sum, mul_assoc]

theorem HarmOn.const_mul (hf : HarmOn S f) (c : ℝ) : HarmOn S (fun z => c * f z) :=
  fun x hx => (hf x hx).const_mul c

theorem HarmAt.neg (hf : HarmAt x f) : HarmAt x (fun z => -f z) := by
  simpa using hf.const_mul (-1)

theorem HarmOn.neg (hf : HarmOn S f) : HarmOn S (fun z => -f z) :=
  fun x hx => (hf x hx).neg

theorem HarmAt.sub (hf : HarmAt x f) (hg : HarmAt x g) : HarmAt x (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem HarmOn.sub (hf : HarmOn S f) (hg : HarmOn S g) : HarmOn S (fun z => f z - g z) :=
  fun x hx => (hf x hx).sub (hg x hx)

variable {ι : Type*} {t : Finset ι} {u : ι → K → ℝ}

theorem HarmAt.sum (h : ∀ i ∈ t, HarmAt x (u i)) :
    HarmAt x (fun z => ∑ i ∈ t, u i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using harmAt_const (x := x) 0
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa [hi] using h.1.add (ih h.2)

theorem HarmOn.sum (h : ∀ i ∈ t, HarmOn S (u i)) : HarmOn S (fun z => ∑ i ∈ t, u i z) :=
  fun x hx => HarmAt.sum (fun i hi => h i hi x hx)

/-! ### Extension -/

theorem tendsto_log_dist (h : 0 < x a) :
    Tendsto (fun z => Real.log (dist z a)) x.cn (𝓝 (Real.log (x a))) :=
  (tendsto_iff.mp (tendsto_pt_cn x) a).log h.ne'

variable {s : Finset K} {m : K → ℝ} {c : ℝ}

private theorem tendsto_repr (hs : ∀ a ∈ s, 0 < x a)
    (hf : ∀ᶠ z in x.cn, f z = c + ∑ a ∈ s, m a * Real.log (dist z a)) :
    Tendsto f x.cn (𝓝 (c + ∑ a ∈ s, m a * Real.log (x a))) :=
  (tendsto_const_nhds.add (tendsto_finsetSum _ fun a ha =>
    (tendsto_log_dist (hs a ha)).const_mul (m a))).congr' (EventuallyEq.symm hf)

variable [IsAlgClosed K]

theorem extend_eq_of_tendsto (h : Tendsto f x.cn (𝓝 c)) : extend f x = c :=
  h.limsup_eq

@[simp]
theorem extend_const (c : ℝ) (x : BLine K) : extend (fun _ => c) x = c :=
  extend_eq_of_tendsto tendsto_const_nhds

theorem extend_log_dist (h : 0 < x a) :
    extend (fun z => Real.log (dist z a)) x = Real.log (x a) :=
  extend_eq_of_tendsto (tendsto_log_dist h)

theorem eventually_extend_repr (hs : ∀ a ∈ s, 0 < x a)
    (hf : ∀ᶠ z in x.cn, f z = c + ∑ a ∈ s, m a * Real.log (dist z a)) :
    ∀ᶠ y : BLine K in 𝓝 x, extend f y = c + ∑ a ∈ s, m a * Real.log (y a) := by
  filter_upwards [eventually_pos hs, eventually_cn hf] with y hs hf
    using extend_eq_of_tendsto (tendsto_repr hs hf)

namespace HarmAt

theorem tendsto (hf : HarmAt x f) : Tendsto f x.cn (𝓝 (extend f x)) := by
  obtain ⟨_, _, _, hs, hf⟩ := hf
  rw [extend_eq_of_tendsto (tendsto_repr hs hf)]
  exact tendsto_repr hs hf

theorem continuousAt (hf : HarmAt x f) : ContinuousAt (extend f) x := by
  obtain ⟨_, m, _, hs, hf⟩ := hf
  refine ContinuousAt.congr_of_eventuallyEq ?_ (eventually_extend_repr hs hf)
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun a ha =>
    ((continuous_eval a).continuousAt.log (hs a ha).ne').const_mul (m a))

theorem extend_pt (hf : HarmAt (pt a) f) : extend f (pt a) = f a := by
  obtain ⟨_, _, _, hs, hf⟩ := hf
  rw [extend_eq_of_tendsto (tendsto_repr hs hf)]
  rw [cn_pt] at hf
  exact hf.self_of_nhds.symm

theorem extend_add (hf : HarmAt x f) (hg : HarmAt x g) :
    extend (fun z => f z + g z) x = extend f x + extend g x :=
  extend_eq_of_tendsto (hf.tendsto.add hg.tendsto)

theorem extend_sub (hf : HarmAt x f) (hg : HarmAt x g) :
    extend (fun z => f z - g z) x = extend f x - extend g x :=
  extend_eq_of_tendsto (hf.tendsto.sub hg.tendsto)

theorem extend_neg (hf : HarmAt x f) : extend (fun z => -f z) x = -extend f x :=
  extend_eq_of_tendsto hf.tendsto.neg

theorem extend_const_mul (hf : HarmAt x f) (c : ℝ) :
    extend (fun z => c * f z) x = c * extend f x :=
  extend_eq_of_tendsto (hf.tendsto.const_mul c)

theorem extend_sum (h : ∀ i ∈ t, HarmAt x (u i)) :
    extend (fun z => ∑ i ∈ t, u i z) x = ∑ i ∈ t, extend (u i) x :=
  extend_eq_of_tendsto (tendsto_finsetSum _ fun i hi => (h i hi).tendsto)

end HarmAt

theorem HarmOn.continuousOn (hf : HarmOn S f) : ContinuousOn (extend f) S :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

end OAI.NumberTheory.Langlands.BLine
