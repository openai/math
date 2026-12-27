module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Bay
public import Mathlib.Order.Filter.Cocardinal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Rational interpolants near a Gauss point

Values and valuations over our fixed algebraic closure `Ω q` of ℚ_[q].
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
open Common Filter Topology
open Nat (Primes)
open scoped BSD.LocalNorm

variable {q : Primes}

/-- Additive valuation normalized at the base. -/
def ν (x : Ω q) : ℝ := -Real.log ‖x‖ / Real.log q.val

lemma ν_base (x : ℚ_[q]) :
    ν (algebraMap _ (Ω q) x) = x.valuation := by
  have hql : 0 < Real.log q.val := Real.log_pos (by exact_mod_cast q.prop.one_lt)
  rw [ν, norm_algebraMap']
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Padic.norm_eq_zpow_neg_valuation hx, Real.log_zpow, Int.cast_neg, neg_mul, neg_neg,
    mul_div_cancel_right₀ _ hql.ne']

variable {x y : Ω q}

lemma ν_eq (h : ‖x‖ = ‖y‖) : ν x = ν y := by rw [ν, ν, h]
lemma ν_unit (h : ‖x‖ = 1) : ν x = 0 := by simp [ν, h]
lemma ν_one : ν (1 : Ω q) = 0 := ν_unit norm_one

lemma ν_q : ν (q.val : Ω q) = 1 := by
  rw [← map_natCast (algebraMap ℚ_[q] _), ν_base]
  simp

lemma ν_mul (hx : x ≠ 0) (hy : y ≠ 0) : ν (x * y) = ν x + ν y := by
  rw [ν, ν, ν, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add, add_div]

lemma ν_inv (x : Ω q) : ν x⁻¹ = -ν x := by
  rw [ν, ν, norm_inv, Real.log_inv, neg_div]

lemma ν_pow (x : Ω q) (n : ℕ) : ν (x ^ n) = n * ν x := by
  rw [ν, ν, norm_pow, Real.log_pow, ← mul_neg, mul_div_assoc]

lemma ν_le_iff (hx : x ≠ 0) (hy : y ≠ 0) : ν x ≤ ν y ↔ ‖y‖ ≤ ‖x‖ := by
  have hql : 0 < Real.log q.val := Real.log_pos (by exact_mod_cast q.prop.one_lt)
  rw [ν, ν, div_le_div_iff_of_pos_right hql, neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

lemma ν_lt_iff (hx : x ≠ 0) (hy : y ≠ 0) : ν x < ν y ↔ ‖y‖ < ‖x‖ :=
  lt_iff_lt_of_le_iff_le (ν_le_iff hy hx)

lemma ν_pos_iff (hx : x ≠ 0) : 0 < ν x ↔ ‖x‖ < 1 := by
  rw [← ν_one (q:=q), ν_lt_iff one_ne_zero hx, norm_one]

lemma ne_of_ν_pos (hx : 0 < ν x) : x ≠ 0 := by
  intro h
  simp [ν,h] at hx

lemma ν_min_le_add (hx : x ≠ 0) (hy : y ≠ 0) (h : x + y ≠ 0) :
    min (ν x) (ν y) ≤ ν (x + y) := by
  rw [min_le_iff, ν_le_iff hx h, ν_le_iff hy h, ← le_max_iff]
  exact IsUltrametricDist.norm_add_le_max ..

lemma norm_sub_of_lt (h : ‖x‖ < ‖y‖) : ‖x - y‖ = ‖y‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm,
    norm_neg, max_eq_right h.le]
  rw [norm_neg]; exact h.ne

lemma norm_unit_ne (h : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)


lemma count_pull {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Tendsto f cocountable cocountable :=
  fun _ h => mem_cocountable.mpr ((mem_cocountable.mp h).preimage hf)

lemma count_near {P : ℚ_[q] → Prop} (h : ∀ᶠ x in cocountable, P x) (a : ℚ_[q]) :
    ∃ x, ‖x - a‖ < 1 ∧ P x := by
  have d : Dense (⋂ x ∈ {x | P x}ᶜ, {x}ᶜ) :=
    dense_biInter_of_isOpen (fun _ _ => isClosed_singleton.isOpen_compl)
      (mem_cocountable.mp h) (fun _ _ => dense_compl_singleton _)
  obtain ⟨x,hx,kx⟩ := d.inter_open_nonempty (Metric.ball a 1) Metric.isOpen_ball
    ⟨a,Metric.mem_ball_self one_pos⟩
  refine ⟨x,by simpa [dist_eq_norm] using hx,?_⟩
  exact not_not.mp (fun h => Set.mem_iInter₂.mp kx x h rfl)

lemma count_unit {P : ℚ_[q] → Prop} (h : ∀ᶠ x in cocountable, P x) :
    ∃ x, ‖x‖ = 1 ∧ P x := by
  obtain ⟨x,hx,kx⟩ := count_near h 1
  have : ‖(x - 1) + 1‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, max_eq_right hx.le]
    rw [norm_one]; exact hx.ne
  exact ⟨x,by simpa using this,kx⟩


open scoped Bay

lemma ν_scale (L : Bay q) [L.Small] (hx : x ∈ L) :
    ∃ z : ℤ, (Module.finrank ℚ_[q] L : ℝ) * ν x = z := by
  let t : L := ⟨_,hx⟩
  refine ⟨(Algebra.norm ℚ_[q] t).valuation, ?_⟩
  rw [← ν_pow, ← ν_base]
  apply ν_eq
  rw [norm_algebraMap',norm_pow]
  exact (LocalFld.norm_norm_eq ℚ_[q] L t).symm

open IntermediateField in
lemma ν_rational (x : Ω q) : ∃ r : ℚ, ν x = r := by
  let L : Bay q := ℚ_[q]⟮x⟯
  have : L.Small := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  obtain ⟨z,h⟩ := ν_scale L (mem_adjoin_simple_self _ x)
  refine ⟨z / Module.finrank ℚ_[q] L, ?_⟩
  push_cast
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')).mpr
    ((mul_comm ..).trans h)

/-- Probe the edge at Gauss directed toward `x=0`. -/
def Ev (q : Primes) : Filter (Ω q) :=
  cocountable ⊓ comap norm (𝓝[<] 1)

lemma ev_le : Ev q ≤ cocountable := inf_le_left
lemma ev_norm : Tendsto norm (Ev q) (𝓝[<] 1) := tendsto_comap.mono_left inf_le_right


lemma ev_lt : ∀ᶠ x in Ev q, ‖x‖ < 1 :=
  ev_norm.eventually self_mem_nhdsWithin

lemma ev_gt {r : ℝ} (hr : r < 1) : ∀ᶠ x in Ev q, r < ‖x‖ :=
  (ev_norm.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hr)

lemma ev_ne_zero : ∀ᶠ x in Ev q, x ≠ 0 :=
  (ev_gt zero_lt_one).mono fun _ h => norm_pos_iff.mp h

lemma ev_ν : Tendsto ν (Ev q) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hu : Tendsto (@norm (Ω q) _) (Ev q) (𝓝 1) := ev_norm.mono_right nhdsWithin_le_nhds
    unfold ν
    simpa using (hu.log one_ne_zero).neg.div_const (Real.log q.val)
  · filter_upwards [ev_ne_zero,ev_lt] with x a b using (ν_pos_iff a).mpr b

private lemma near_one (r : ℝ) (h : r < 1) :
    ∃ x : Ω q, 0 < ‖x‖ ∧ r < ‖x‖ ∧ ‖x‖ < 1 := by
  obtain ⟨a,ha,ha1⟩ : ∃ a : Ω q, 0 < ‖a‖ ∧ ‖a‖ < 1 := by
    have hn : (q.val : Ω q) ≠ 0 := Nat.cast_ne_zero.mpr q.prop.ne_zero
    exact ⟨_,norm_pos_iff.mpr hn,(ν_pos_iff hn).mp (by rw [ν_q]; positivity)⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (max_lt h zero_lt_one)
  have : n ≠ 0 := by rintro rfl; simp at hn; linarith
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (Nat.pos_of_ne_zero this)
  rw [norm_pow] at ha ha1 hn
  rw [pow_lt_one_iff_of_nonneg (norm_nonneg _) this] at ha1
  rw [pow_lt_pow_iff_left₀ (le_max_right ..) (norm_nonneg _) this, max_lt_iff] at hn
  exact ⟨x,hn.2,hn.1,ha1⟩

instance : (Ev q).NeBot := by
  refine ⟨fun h => ?_⟩
  have empt : ∅ ∈ Ev q := by rw [h]; trivial
  obtain ⟨s,hs,t,ht,e⟩ := mem_inf_iff.mp empt
  obtain ⟨u,hu,sub⟩ := mem_comap.mp ht
  obtain ⟨r,hr,i⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hu
  obtain ⟨x,nz,lo,hi⟩ := near_one (q:=q) r hr
  let f (y : ℚ_[q]) := x * algebraMap _ _ y
  have inj : Function.Injective f := fun _ _ e =>
    (algebraMap _ _).injective (mul_left_cancel₀ (norm_pos_iff.mp nz) e)
  obtain ⟨y,hy,hys⟩ := count_unit ((count_pull inj).eventually (eventually_mem_set.mpr hs))
  suffices f y ∈ (∅ : Set (Ω q)) from this
  rw [e]
  exact ⟨hys,sub (i (by rw [show ‖f y‖ = ‖x‖ by simp [f,hy]];exact ⟨lo,hi⟩))⟩


/-- A rational function by split factors. -/
inductive Bud (q : Primes)
| const (a : Ω q) (h : a ≠ 0)
| lin (a : Ω q)
| ratio (f g : Bud q)

namespace Bud

def run : Bud q → Ω q → Ω q
| .const a _, _ => a
| .lin a, x => x - a
| .ratio f g, x => f.run x / g.run x

def Over : Bud q → Bay q → Prop
| .const a _, K => a ∈ K
| .lin a, K => a ∈ K
| .ratio f g, K => f.Over K ∧ g.Over K

/-- Gauss value. -/
def u : Bud q → ℝ
| .const a _ => ν a
| .lin a => if ‖a‖ < 1 then 0 else ν a
| .ratio f g => f.u - g.u

/-- Outgoing slope towards the origin. -/
def v : Bud q → ℝ
| .const .. => 0
| .lin a => if ‖a‖ < 1 then 1 else 0
| .ratio f g => f.v - g.v

variable {K L : Bay q} {f : Bud q}

lemma Over.mono (h : f.Over K) (e : K ≤ L) : f.Over L := by
  induction f with
  | const => exact e h
  | lin => exact e h
  | ratio f g ih jh => exact ⟨ih h.1,jh h.2⟩

lemma Over.run_mem (h : f.Over K) (hx : x ∈ K) : f.run x ∈ K := by
  induction f with
  | const => exact h
  | lin => exact K.sub_mem hx h
  | ratio f g ih jh => exact K.div_mem (ih h.1) (jh h.2)


lemma ev_nz (f : Bud q) : ∀ᶠ x in Ev q, f.run x ≠ 0 := by
  induction f with
  | const _ h => exact .of_forall (fun _ => h)
  | lin a =>
    have : ∀ᶠ x in cocountable, x ≠ a := by
      rw [Filter.Eventually,mem_cocountable]
      exact (Set.countable_singleton a).mono fun _ h => not_not.mp h
    exact (this.mono fun _ h => sub_ne_zero.mpr h).filter_mono ev_le
  | ratio f g ih jh =>
    filter_upwards [ih,jh] with x hx kx using div_ne_zero hx kx

lemma ev_ν (f : Bud q) : ∀ᶠ x in Ev q, ν (f.run x) = f.u + ν x * f.v := by
  induction f with
  | const => simp [run,u,v]
  | lin a =>
    simp only [run,u,v]
    split
    next h =>
      filter_upwards [ev_gt h] with x hx
      rw [zero_add,mul_one]
      exact ν_eq ((norm_sub_rev ..).trans (norm_sub_of_lt hx))
    next h =>
      filter_upwards [ev_lt] with x hx
      rw [mul_zero,add_zero]
      exact ν_eq (norm_sub_of_lt (hx.trans_le (not_lt.mp h)))
  | ratio f g ih jh =>
    filter_upwards [ih,jh,f.ev_nz,g.ev_nz] with x hx kx nz nz'
    rw [run,u,v,div_eq_mul_inv,ν_mul nz (inv_ne_zero nz'),ν_inv,hx,kx]
    ring

end Bud
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame
