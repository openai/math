module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import Mathlib.Algebra.BigOperators.Field

/-!
# Euler characteristics from raw lengths

# Clear sections

The cost of boundary saturation vanishes asymptotically (on diagonal widths).
Clear staircases correctly yield Euler characteristics by summing cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section
namespace Fam
namespace Model

open Filter Topology

variable {D : DivSys} {F : Fam D} {ι : Type*} [Fintype ι]

def volume (M : F.Model) (w : Width) : ℝ := (F.ell w M.val ⊥).toReal

/-- Raw residual. -/
def remainder (M : F.Model) (w : Width) : ℝ := M.volume w - (quad w + polar M.charges w)

structure Trace (M : F.Model) (p : ι → ℝ) (N : ι → F.Model) : Prop where
  mass : ∑ i, p i = 1
  volume (w) : M.volume w = ∑ i, p i * (N i).volume w

variable [AxisAPI] [F.Sound]

lemma tendsto_remainder (M : F.Model) : Tendsto (fun w => (M.remainder w : EReal)) atTop (𝓝 M.chi) := by
  exact (F.ax.chi_limit M).congr (F.ax.resid_all M)

lemma chi_eq {M : F.Model} {r : ℝ} (hr : Tendsto M.remainder atTop (𝓝 r)) :
    M.chi = r :=
  tendsto_nhds_unique M.tendsto_remainder (EReal.tendsto_coe.mpr hr)

lemma FiniteChi.tendsto {M : F.Model} (h : M.FiniteChi) :
    Tendsto M.remainder atTop (𝓝 M.chi.toReal) := by
  refine EReal.tendsto_coe.mp ?_
  rw [EReal.coe_toReal (F.ax.chi_ne_top M) h]
  exact M.tendsto_remainder

variable [BasicAPI]

lemma charge_total_limit (M : F.Model) (i) :
    Tendsto (fun a => (F.band i a M.val ⊥).toReal - a) atTop (𝓝 (M.charges i)) := by
  refine EReal.tendsto_coe.mp ?_
  rw [F.ax.charge_top]
  refine (F.ax.charge_limit M i F.actual_top).congr fun a => ?_
  rw [rep_top, inf_top_eq, F.basic.rk_top, one_mul, EReal.coe_sub]
  congr 1
  exact (EReal.coe_ennreal_toReal (F.basic.band_finite i a M.small ⊥).ne).symm

namespace Trace

variable {M : F.Model} {p : ι → ℝ} {N : ι → F.Model} (t : M.Trace p N)

include t

omit [AxisAPI] in
lemma band (i a) :
    (F.band i a M.val ⊥).toReal = ∑ j, p j * (F.band i a (N j).val ⊥).toReal := by
  have h (m : F.Model) :
      Tendsto (fun b => m.volume (wp i a b) / b) atTop (𝓝 ((F.band i a m.val ⊥).toReal)) :=
    F.basic.tendsto_band i a m.small ⊥
  apply tendsto_nhds_unique (h M)
  simp_rw [t.volume, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (h _).const_mul _

lemma charges (i) : M.charges i = ∑ j, p j * (N j).charges i := by
  apply tendsto_nhds_unique (M.charge_total_limit i)
  refine (tendsto_finsetSum _ (fun j _ => ((N j).charge_total_limit i).const_mul (p j))).congr fun a => ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t.mass, one_mul, t.band]

lemma remainder (w) : M.remainder w = ∑ j, p j * (N j).remainder w := by
  simp_rw [Model.remainder, t.volume, polar, t.charges,
    mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, t.mass, one_mul]

lemma chi (h : ∀ j, (N j).FiniteChi) :
    M.chi = ↑(∑ j, p j * (N j).chi.toReal) := by
  apply chi_eq
  rw [funext t.remainder]
  exact tendsto_finsetSum _ fun j _ => (h j).tendsto.const_mul _

lemma finite (h : ∀ j, (N j).FiniteChi) : M.FiniteChi := by
  simp [FiniteChi, t.chi h]

end Trace
end Model
end Fam
end Section
end OAI.NumberTheory.Langlands.BlochKato

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section.Fam

open Filter Topology

variable {D : DivSys} {F : Fam D}

/-- Cost of boundary saturation vanishes. -/
def Clear (F : Fam D) (x : F) : Prop :=
  Tendsto (fun t => F.ell (fun _ => t) (F.bd x) x) atTop (𝓝 0)

namespace Clear

variable {x y : F}

lemma closed (h : F.bd x = x) : F.Clear x := by
  simp [Clear,h]

lemma bot : F.Clear ⊥ := closed F.bd_bot

lemma inf (hx : F.Clear x) (hy : F.Clear y) : F.Clear (x ⊓ y) := by
  unfold Clear at *
  rw [F.bd_inf]
  have h := hx.add hy
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) (fun _ => (F.ell _).inf_cross ..)

lemma split (hi : F.Clear (x ⊓ y)) (hs : F.Clear (x ⊔ y)) : F.Clear x := by
  unfold Clear at *
  have h := hs.add hi
  rw [zero_add,F.bd_inf] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) (fun t => ?_)
  rw [← (F.ell _).diag_eq (F.le_bd x) y]
  exact add_le_add
    ((F.ell _).mono_left (sup_le (F.bd.monotone le_sup_left)
      (le_sup_right.trans (F.le_bd _))))
    ((F.ell _).mono_left (inf_le_inf_left _ (F.le_bd y)))

lemma steps {ι : Type*} [LinearOrder ι] (B P : ι → F) (s : Finset ι)
    (hb : Monotone B) (hp : Antitone P)
    (b : ∀ i, F.Clear (B i)) (p : ∀ i, F.Clear (P i))
    (q : ∀ i j, F.Clear (B i ⊔ P j)) :
    F.Clear (s.sup fun i => B i ⊓ P i) := by
  induction s using Finset.induction_on_min with
  | empty => exact bot
  | @insert i s h ih =>
    rw [Finset.sup_insert]
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simpa using (b i).inf (p i)
    let j := s.min' hs
    have hj := s.min'_mem hs
    have hij := (h j hj).le
    let t := s.sup fun k => B k ⊓ P k
    have le : t ≤ P j :=
      Finset.sup_le fun k hk => inf_le_right.trans (hp (s.min'_le k hk))
    change F.Clear ((B i ⊓ P i) ⊔ t)
    apply split (y := P j)
    · rw [sup_comm, sup_inf_assoc_of_le _ le, inf_assoc,
        inf_eq_right.mpr (hp hij), sup_eq_left.mpr]
      · exact ih
      · exact (inf_le_inf (hb hij) le_rfl).trans (Finset.le_sup (f := fun k => B k ⊓ P k) hj)
    · rw [sup_assoc, sup_eq_right.mpr le, sup_comm,
        ← sup_inf_assoc_of_le _ (hp hij),sup_comm]
      exact (q i j).inf (p i)

end Clear

namespace Model

variable {ι : Type*} [Fintype ι]

/-- Raw staircase data computing charges and χ. -/
structure TraceClear (M : F.Model) (x : F) (p : ι → ℝ) (N : ι → F.Model) : Prop where
  close : F.bd x = M.val
  clear : F.Clear x
  large : F.Large x
  mass : ∑ i, p i = 1
  volume (w) : (F.ell w x ⊥).toReal = ∑ i, p i * (N i).volume w

namespace TraceClear

variable {M : F.Model} {x : F} {p : ι → ℝ} {N : ι → F.Model} (t : M.TraceClear x p N)

include t

lemma le : x ≤ M.val := (F.le_bd x).trans_eq t.close

lemma small : F.Small x := M.small.mono t.le

variable [AxisAPI] [BasicAPI] [F.Sound]

omit [AxisAPI] in
lemma band (i a) :
    (F.band i a x ⊥).toReal = ∑ j, p j * (F.band i a (N j).val ⊥).toReal := by
  apply tendsto_nhds_unique (F.basic.tendsto_band i a t.small ⊥)
  simp_rw [t.volume, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (F.basic.tendsto_band i a (N j).small ⊥).const_mul _

lemma charges (i) : M.charges i = ∑ j, p j * (N j).charges i := by
  have h := (M.charge_total_limit i).sub (F.basic.tendsto_beta i M.small t.large)
  rw [show F.beta i M.val x = 0 by rw [← t.close, beta_bd], ENNReal.toReal_zero, sub_zero] at h
  apply tendsto_nhds_unique h
  refine (tendsto_finsetSum _ (fun j _ => ((N j).charge_total_limit i).const_mul (p j))).congr fun a => ?_
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t.mass, one_mul]
  rw [← (F.band i a).add t.le bot_le, ENNReal.toReal_add
    (F.basic.band_finite i a M.small x).ne (F.basic.band_finite i a t.small ⊥).ne,t.band]
  abel

lemma remainder (w) :
    M.remainder w = (F.ell w M.val x).toReal + ∑ j, p j * (N j).remainder w := by
  unfold Model.remainder
  rw [Model.volume, ← (F.ell w).add t.le bot_le,
      ENNReal.toReal_add (M.small.finite ..).ne (t.small.finite ..).ne]
  simp_rw [t.volume, polar, t.charges,
    mul_sub, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, t.mass, one_mul, add_sub_assoc]

lemma chi (h : ∀ j, (N j).FiniteChi) :
    M.chi = ↑(∑ j, p j * (N j).chi.toReal) := by
  have diag : Tendsto (fun a : ℝ => fun _ : Bool => a) atTop atTop := by
    refine tendsto_atTop.2 fun w => (eventually_ge_atTop (max (w false) (w true))).mono fun a h => ?_
    simpa [Pi.le_def] using h
  apply tendsto_nhds_unique (M.tendsto_remainder.comp diag)
  refine EReal.tendsto_coe.mpr ?_
  have l := t.clear
  unfold Clear at l
  rw [t.close] at l
  have g := ((ENNReal.tendsto_toReal (by simp)).comp l).add
    (tendsto_finsetSum Finset.univ (fun j _ => ((h j).tendsto.comp diag).const_mul (p j)))
  rw [ENNReal.toReal_zero, zero_add] at g
  exact g.congr fun _ => (t.remainder _).symm

lemma finite (h : ∀ j, (N j).FiniteChi) : M.FiniteChi := by
  simp [FiniteChi,t.chi h]

end TraceClear
end Model
end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
