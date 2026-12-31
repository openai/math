module

public import OAI.NumberTheory.Langlands.Fock.Cuts
public import OAI.NumberTheory.Langlands.Fock.Lane
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Fock weight

A character (positive multiplicative linear functional) for
convolution on lanes with at-most-exponential growth.

Sum over subsets of an N+N window, weighting each lane by 1/N,
then take an ultralimit. Overlap becomes negligible.
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

/-- Growth bound template. -/
@[expose] def scale (a b : ℝ) (u : Grade) : ℝ := a * b ^ u.card

/-- At most exponential. -/
@[expose] def Moderate (f : Grade → ℝ) : Prop :=
  ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u, |f u| ≤ scale a b u

/-- Convolution of functions on grades. -/
@[expose] def conv (f g : Grade → ℝ) (u : Grade) : ℝ :=
  ∑ c : Cuts u, f c.l * g c.r

private theorem cuts_sum (u : Grade) (f : Grade → Grade → ℝ) :
    (∑ c : Cuts u, f c.l c.r) = ∑ v ∈ u.powerset, f v (u \ v) := by
  rw [← Finset.sum_attach u.powerset]
  exact Fintype.sum_equiv (Cuts.equiv u) _ (fun v => f v (u \ v))
    (fun c => congrArg (f c.l) c.cut.eq_sdiff)

theorem conv_scale (a b c d : ℝ) :
    conv (scale a b) (scale c d) = scale (a*c) (b+d) := by
  funext u
  rw [conv, cuts_sum u (fun v w => scale a b v * scale c d w)]
  have h := Finset.prod_add (fun _ => b) (fun _ => d) u
  simp only [Finset.prod_const] at h
  unfold scale
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem conv_add_left (f g h : Grade → ℝ) :
    conv (f+g) h = conv f h + conv g h := by
  funext u; simp [conv, add_mul, Finset.sum_add_distrib]

private theorem conv_add_right (f g h : Grade → ℝ) :
    conv f (g+h) = conv f g + conv f h := by
  funext u; simp [conv, mul_add, Finset.sum_add_distrib]

variable {f g : Grade → ℝ}

namespace Moderate

theorem bounded (a : ℝ) (h : ∀ u, |f u| ≤ a) : Moderate f :=
  ⟨a, 1, (abs_nonneg _).trans (h ∅), zero_le_one, fun u => by simpa [scale] using h u⟩

theorem const (a : ℝ) : Moderate (fun _ => a) :=
  bounded |a| (fun _ => le_rfl)

theorem mono_abs (hg : Moderate g) (h : ∀ u, |f u| ≤ |g u|) : Moderate f :=
  let ⟨_,_,ha,hb,k⟩ := hg
  ⟨_,_,ha,hb,fun u => (h u).trans (k u)⟩

theorem of_abs_le (hg : Moderate g) (h : ∀ u, |f u| ≤ g u) : Moderate f :=
  hg.mono_abs (fun u => (h u).trans (le_abs_self _))

theorem of_le (hg : Moderate g) (p : ∀ u, 0 ≤ f u) (h : ∀ u, f u ≤ g u) : Moderate f :=
  hg.of_abs_le (fun u => by rw [abs_of_nonneg (p u)]; exact h u)

theorem add (hf : Moderate f) (hg : Moderate g) : Moderate (fun u => f u + g u) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,j⟩ := hg
  refine ⟨a+c,max b d, add_nonneg ha hc, le_max_of_le_left hb, fun u => ?_⟩
  refine (abs_add_le _ _).trans ((add_le_add (h u) (j u)).trans ?_)
  unfold scale
  rw [add_mul]
  gcongr
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem const_mul (hf : Moderate f) (r : ℝ) : Moderate (fun u => r * f u) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine ⟨|r| * a, b, by positivity, hb, fun u => ?_⟩
  rw [abs_mul, scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h u) (abs_nonneg _)

theorem neg (hf : Moderate f) : Moderate (-f) :=
  hf.mono_abs (fun _ => le_of_eq (abs_neg _))

theorem sub (hf : Moderate f) (hg : Moderate g) : Moderate (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem conv (hf : Moderate f) (hg : Moderate g) : Moderate (conv f g) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,j⟩ := hg
  refine ⟨_,_,mul_nonneg ha hc, add_nonneg hb hd, fun u => ?_⟩
  rw [← conv_scale]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => ?_))
  rw [abs_mul]
  exact mul_le_mul (h _) (j _) (abs_nonneg _) ((abs_nonneg _).trans (h _))

theorem scale {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) : Moderate (scale a b) :=
  ⟨_,_,ha,hb,fun _ => le_of_eq (abs_of_nonneg (mul_nonneg ha (pow_nonneg hb _)))⟩

end Moderate

/-! Construction -/
end OAI.NumberTheory.Langlands.Fock
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.Fock

variable {f g : Grade → ℝ}

open Finset

def window (n : ℕ) : Grade := disjSum (range n) (range n)

def weightAt (n : ℕ) (u : Grade) : ℝ := (n : ℝ)⁻¹ ^ u.card

def sample (n : ℕ) (f : Grade → ℝ) : ℝ :=
  ∑ u ∈ (window n).powerset, f u * weightAt n u

theorem sample_mono (n : ℕ) (h : f ≤ g) : sample n f ≤ sample n g :=
  sum_le_sum (fun u _ => mul_le_mul_of_nonneg_right (h u) (by unfold weightAt; positivity))

def cutsEmb : (Σ u : Grade, Cuts u) ↪ Grade × Grade :=
  ⟨fun x => (x.2.l, x.2.r), by
    rintro ⟨u,⟨_,_,p⟩⟩ ⟨v,⟨_,_,q⟩⟩ h
    cases h; cases p.unique q; rfl⟩

theorem sample_conv_le (n : ℕ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    sample n (conv f g) ≤ sample n f * sample n g := by
  let s := (window n).powerset
  let t := s.sigma (fun u => univ (α := Cuts u))
  let H (p : Grade × Grade) := f p.1 * weightAt n p.1 * (g p.2 * weightAt n p.2)
  calc
    _ = ∑ p ∈ t.map cutsEmb, H p := by
      rw [sum_map, sum_sigma]
      unfold sample conv
      refine sum_congr rfl (fun u _ => ?_)
      rw [sum_mul]
      refine sum_congr rfl (fun c _ => ?_)
      change _ = H (c.l, c.r)
      dsimp only [H, weightAt]
      rw [c.cut.card, pow_add]
      ring
    _ ≤ ∑ p ∈ s ×ˢ s, H p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨⟨u,c⟩,h,rfl⟩ := mem_map.mp hp
        have hu := mem_powerset.mp (mem_sigma.mp h).1
        exact mem_product.mpr ⟨mem_powerset.mpr (c.cut.left.trans hu),
          mem_powerset.mpr (c.cut.right.trans hu)⟩
      · intro p _ _
        exact mul_nonneg (mul_nonneg (hf _) (by unfold weightAt; positivity))
          (mul_nonneg (hg _) (by unfold weightAt; positivity))
    _ = _ := by rw [sum_product, sample, sample, sum_mul_sum]

open Filter Topology

def ultra : Ultrafilter ℕ := Ultrafilter.of atTop

theorem slower : (ultra : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

def Tracks (f : Grade → ℝ) (a : ℝ) : Prop := Tendsto (fun n => sample n f) ultra (𝓝 a)

theorem scale_tracks (a b : ℝ) : Tracks (scale a b) (a * (Real.exp b ^ 2)) := by
  apply Tendsto.mono_left _ slower
  refine ((Real.tendsto_one_add_div_pow_exp b).pow 2 |>.const_mul a).congr (fun n => ?_)
  have h := prod_one_add (f := fun _ => b / n) (window n)
  simp only [prod_const] at h
  rw [← pow_mul, ← show (window n).card = n * 2 by simp [window, mul_two], h, mul_sum]
  exact sum_congr rfl (fun u _ => by rw [scale, weightAt, div_eq_mul_inv, mul_pow, mul_assoc])

theorem tracks_exists (hf : Moderate f) : ∃ a, Tracks f a := by
  obtain ⟨a,b,_,_,h⟩ := hf
  obtain ⟨K,hK⟩ := exists_gt (a * (Real.exp b ^ 2))
  have he : ∀ᶠ n in (ultra : Filter ℕ), sample n f ∈ Set.Icc (-K) K := by
    filter_upwards [show ∀ᶠ n in (ultra : Filter ℕ), sample n (scale a b) < K from
      (scale_tracks a b) (gt_mem_nhds hK)] with n hn
    rw [Set.mem_Icc, ← abs_le]
    refine le_trans ?_ hn.le
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun u _ => ?_))
    have p : 0 ≤ weightAt n u := by unfold weightAt; positivity
    rw [abs_mul, abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_right (h u) p
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (s := Set.Icc (-K) K)
    (ultra.map (fun n => sample n f)) (le_principal_iff.mpr he)
  exact ⟨x,hx⟩

def modSpace : Submodule ℝ (Grade → ℝ) where
  carrier := {f | Moderate f}
  zero_mem' := Moderate.const 0
  add_mem' := Moderate.add
  smul_mem' r _ h := Moderate.const_mul h r

theorem weight_exists : ∃ W : (Grade → ℝ) →ₗ[ℝ] ℝ, ∀ f, Moderate f → Tracks f (W f) := by
  choose l hl using fun x : modSpace => tracks_exists (f := x.1) x.2
  let L : modSpace →ₗ[ℝ] ℝ := {
    toFun := l
    map_add' := by
      intro x y
      refine tendsto_nhds_unique (hl (x+y)) ?_
      exact (Tendsto.add (hl x) (hl y)).congr (fun n => by simp [sample, add_mul, sum_add_distrib])
    map_smul' := by
      intro r x
      refine tendsto_nhds_unique (hl (r • x)) ?_
      exact (Tendsto.const_mul r (hl x)).congr (fun n => by simp [sample, mul_sum, mul_assoc])
  }
  obtain ⟨W,h⟩ := L.exists_extend
  refine ⟨W,fun f hf => ?_⟩
  have e : W f = l ⟨f,hf⟩ := LinearMap.congr_fun h (⟨f,hf⟩ : modSpace)
  exact e.symm ▸ hl ⟨f,hf⟩

/-- The Fock lane weighting functional.
Outside moderate-growth functions it is extended arbitrarily. -/
public def weight : (Grade → ℝ) →ₗ[ℝ] ℝ :=
  weight_exists.choose

namespace weight

theorem tracks (hf : Moderate f) : Tendsto (fun n => sample n f) ultra (𝓝 (weight f)) :=
  weight_exists.choose_spec f hf

public theorem mono (hf : Moderate f) (hg : Moderate g) (h : ∀ u, f u ≤ g u) :
    weight f ≤ weight g :=
  le_of_tendsto_of_tendsto' (tracks hf) (tracks hg) (fun n => sample_mono n h)

public theorem nonneg (hf : Moderate f) (h : ∀ u, 0 ≤ f u) : 0 ≤ weight f := by
  rw [← map_zero weight]
  exact mono (Moderate.const _) hf h

public theorem abs_mono (hg : Moderate g) (h : ∀ u, |f u| ≤ g u) :
    |weight f| ≤ weight g := by
  have hf := hg.of_abs_le h
  rw [abs_le, ← map_neg]
  exact ⟨mono hg.neg hf (fun u => (abs_le.mp (h u)).1),
    mono hf hg (fun u => (abs_le.mp (h u)).2)⟩

def error (f g : Grade → ℝ) : ℝ := weight f * weight g - weight (conv f g)

theorem error_add_left (f f' g : Grade → ℝ) : error (f+f') g = error f g + error f' g := by
  simp only [error, conv_add_left, map_add]; ring

theorem error_add_right (f g g' : Grade → ℝ) : error f (g+g') = error f g + error f g' := by
  simp only [error, conv_add_right, map_add]; ring

theorem error_nonneg (hf : Moderate f) (hg : Moderate g) (p : 0 ≤ f) (q : 0 ≤ g) :
    0 ≤ error f g :=
  sub_nonneg.mpr (le_of_tendsto_of_tendsto' (tracks (hf.conv hg))
    ((tracks hf).mul (tracks hg)) (fun n => sample_conv_le n p q))

theorem scale_weight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    weight (scale a b) = a * (Real.exp b ^ 2) :=
  tendsto_nhds_unique (tracks (Moderate.scale ha hb)) (scale_tracks _ _)

theorem kill (hf : Moderate f) (L : (Grade → ℝ) → ℝ)
    (add : ∀ x y, L (x+y) = L x + L y)
    (pos : ∀ x, Moderate x → 0 ≤ x → 0 ≤ L x)
    (test : ∀ a b, 0 ≤ a → 0 ≤ b → L (scale a b) = 0) :
    L f = 0 := by
  obtain ⟨a,b,ha,hb,k⟩ := id hf
  have s := Moderate.scale ha hb
  have p := pos (scale a b + f) (s.add hf) (fun u =>
    neg_le_iff_add_nonneg'.mp (abs_le.mp (k u)).1)
  have q := pos _ (s.sub hf) (sub_nonneg.mpr (fun u => (abs_le.mp (k u)).2))
  rw [add, test a b ha hb, zero_add] at p
  have e := add (scale a b - f) f
  rw [sub_add_cancel, test a b ha hb] at e
  linarith

public theorem convolution (hf : Moderate f) (hg : Moderate g) :
    weight (conv f g) = weight f * weight g := by
  have step (z : Grade → ℝ) (hz : Moderate z) (p : 0 ≤ z) : error f z = 0 := by
    refine kill hf (fun x => error x z) (fun _ _ => error_add_left ..)
      (fun _ hx q => error_nonneg hx hz q p) (fun a b ha hb => ?_)
    refine kill hz (error (scale a b)) (error_add_right _)
      (fun _ hx q => error_nonneg (Moderate.scale ha hb) hx
        (fun _ => mul_nonneg ha (pow_nonneg hb _)) q)
      (fun c d hc hd => ?_)
    rw [error, conv_scale, scale_weight ha hb, scale_weight hc hd,
      scale_weight (mul_nonneg ha hc) (add_nonneg hb hd), Real.exp_add]
    ring
  refine (sub_eq_zero.mp (show error f g = 0 from ?_)).symm
  exact kill hg _ (error_add_right f) (fun x hx q => le_of_eq (step x hx q).symm)
    (fun _ _ ha hb => step _ (Moderate.scale ha hb) (fun _ => mul_nonneg ha (pow_nonneg hb _)))

public theorem vacuum (h : ∀ u, u ≠ ∅ → f u = 0) : weight f = f ∅ := by
  have m : Moderate f := by
    refine Moderate.bounded |f ∅| (fun u => ?_)
    by_cases e : u = ∅
    · rw [e]
    · rw [h _ e, abs_zero]; exact abs_nonneg _
  refine tendsto_nhds_unique (tracks m) (tendsto_const_nhds.congr (fun n => ?_))
  rw [sample, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))
    (fun u _ hu => by rw [h _ hu, zero_mul])]
  simp [weightAt]

/-- The grade family has weight 1. -/
@[expose] public def Pulse {I : Type} (e : I ↪ Grade) : Prop :=
  ∀ (f : Grade → ℝ) (r : ℝ), (∀ i, f (e i) = r) →
    (∀ u, u ∉ Set.range e → f u = 0) → weight f = r

theorem pulse {I : Type} (e : I ↪ Grade) (T : ℕ → Finset I) (d : ℕ)
    (idx : ∀ n i, e i ⊆ window n ↔ i ∈ T n)
    (card : ∀ i, (e i).card = d)
    (count : ∀ n, (T n).card = n ^ d) : Pulse e := by
  intro f r h k
  have m : Moderate f := by
    refine Moderate.bounded |r| (fun u => ?_)
    by_cases z : u ∈ Set.range e
    · obtain ⟨i,rfl⟩ := z
      rw [h]
    · rw [k _ z, abs_zero]; exact abs_nonneg _
  refine tendsto_nhds_unique (tracks m) (tendsto_const_nhds.congr' ?_)
  apply Eventually.filter_mono slower
  filter_upwards [eventually_gt_atTop 0] with n hn
  have sub : (T n).map e ⊆ (window n).powerset := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    exact mem_powerset.mpr ((idx _ _).mpr hi)
  rw [sample, ← sum_subset sub, sum_map]
  · simp only [h, weightAt, card, sum_const, count, nsmul_eq_mul, Nat.cast_pow, inv_pow]
    rw [mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]
  · intro u hu hn
    have z : u ∉ Set.range e := by
      rintro ⟨i,rfl⟩
      exact hn (mem_map.mpr ⟨i,(idx _ _).mp (mem_powerset.mp hu),rfl⟩)
    rw [k _ z, zero_mul]

public theorem left : Pulse Lane.left := by
  apply pulse _ range 1
  · intro n i
    change {Sum.inl i} ⊆ window n ↔ _
    simp [window]
  · intro i; exact card_singleton _
  · simp

public theorem right : Pulse Lane.right := by
  apply pulse _ range 1
  · intro n i
    change {Sum.inr i} ⊆ window n ↔ _
    simp [window]
  · intro i; exact card_singleton _
  · simp

public theorem both : Pulse Lane.both := by
  apply pulse _ (fun n => range n ×ˢ range n) 2
  · rintro n ⟨i,j⟩
    change disjSum {i} {j} ⊆ window n ↔ _
    simp only [disjSum_subset, singleton_subset_iff, window, toLeft_disjSum,
      toRight_disjSum, mem_product]
  · rintro ⟨i,j⟩
    change (disjSum {i} {j}).card = _
    rw [card_disjSum, card_singleton, card_singleton]
  · simp [pow_two]

end weight
end OAI.NumberTheory.Langlands.Fock
