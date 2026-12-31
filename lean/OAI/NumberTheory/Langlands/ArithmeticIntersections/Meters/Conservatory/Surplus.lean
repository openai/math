module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.CashOut

/-!
# Proof: finite comparisons yield sky surplus
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Conservatory
open _root_.MeasureTheory

variable {c : Conservatory B} {p : Nat.Primes}

private lemma normalize (u v k b r J σ : ℝ) (hJ : 0 < J) (hs : 0 < σ)
    (h : r * u ≤ v + σ * (k / J * b + 1/J^2)) :
    r * (J/σ * u) ≤ J/σ * v + (k*b + 1/J) := by
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left h (div_pos hJ hs).le).trans
  apply le_of_eq
  field_simp

private lemma mass_ae {X : Type} {μ : Mean X} {P : X → Prop}
    (h : μ.mass {x | ¬ P x} = 0) : ∀ᶠ x in μ.ae, P x := by
  change μ.mass {x | P x}ᶜ = _ at h
  rw [μ.mass_compl, sub_eq_zero] at h
  exact h.symm

variable [VerticalSystem] {g : Show} {x : Story} {S : Story.Schedule}
variable {d d' : ∀ p : g.E, c.Sky p → ℝ} {w : c.Wires x}

variable {p : g.E} {l : ℝ → c.Sky p → ℝ} {r : ∀ q : g.E, ℝ → c.Sky q → ℝ}

private lemma steam (T : Theorem S) (hx : x.Valid S g.E haze.f g.e)
    (hw : c.Financed g w)
    (L : Cash (fun J s => left c.ap (w J s) (stretch g J) p) g.z (d p) l)
    (R : ∀ q : g.E, Cash (fun J s => right c.ap (w J s) (stretch g J) q) g.κ (d' q) (r q))
    {J : ℝ} (hJ : 0 < J) :
    ∀ᵐ i ∂c.law p, g.R / g.z * l J i ≤
      (∑ q : g.E, c.mean q (r q J)) + (g.K * x.bill S + 1 / J) := by
  let t := stretch g J
  let f s q i := (right c.ap (w J s) t q i).toReal
  let u s i := (left c.ap (w J s) t p i).toReal
  have ev : ∀ᶠ s in haze.f, ∀ᶠ i in (c.means p s).ae,
      g.R / g.z * (J / scale s * u s i) ≤
        J / scale s * ∑ q ∈ g.E, c.means q s (f s q) +
        (g.K * x.bill S + 1 / J) := by
    obtain ⟨C,ev⟩ := hw J hJ
    have pf := T t x haze.f haze_free hx C (1/J^2) (by positivity)
    filter_upwards [ev,pf,L.finite hJ,
      eventually_all.mpr fun q => (R q).finite hJ] with s m cmp hl hr

    obtain ⟨M,law,val⟩ := m
    have a := mass_ae (cmp _ c.ap c.three M _ val (f s)
      (fun q hq => (hr ⟨q,hq⟩).1)
      (fun q hq i => (hr ⟨q,hq⟩).2 i |>.symm.le) _ p.property)
    filter_upwards [a] with i h
    rw [← hl.2 i, ← EReal.coe_mul, EReal.coe_le_coe_iff, stretch_J g hJ] at h
    exact normalize _ _ _ _ _ J _ hJ (scale_pos s) h
  have lim : Tendsto (fun s => J / scale s * ∑ q ∈ g.E, c.means q s (f s q)) haze.f
      (𝓝 (∑ q : g.E, c.mean q (r q J))) := by
    apply (tendsto_finsetSum _ fun q _ => c.mean_lim ((R q).obs hJ)).congr
    intro s
    simp_rw [Mean.const_mul, ← Finset.mul_sum]
    rw [← Finset.sum_attach g.E]
    rfl
  filter_upwards [lift_ae ev] with i hi
  exact le_of_tendsto_of_tendsto
    (((L.obs hJ).tendsto_rep i).const_mul _) (lim.add_const _) hi

theorem Dividend.surplus (T : Theorem S) (hx : x.Valid S g.E haze.f g.e)
    (h : c.Dividend g x d d') : c.Surplus g d d' (x.bill S) := by
  obtain ⟨w,hw,A,B⟩ := h
  intro p
  obtain ⟨l,L⟩ := (A p).cash
  choose r R using fun q => (B q).cash
  apply to_mean
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    steam (d := d) T hx hw L R (J := n + 1) (by positivity)] with i hi
  have seq : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have a := le_of_tendsto_of_tendsto'
    (((L.lim i).comp seq).const_mul (g.R/g.z))
    ((tendsto_finsetSum Finset.univ fun q _ => (R q).mean_lim.comp seq).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop seq |>.const_add (g.K*x.bill S))) hi
  rw [← mul_assoc, show g.R/g.z * (1/(2*g.z)) = g.R/(2*g.z^2) by ring,
      ← Finset.mul_sum, add_zero, add_comm, ← sub_le_iff_le_add] at a
  exact a

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
