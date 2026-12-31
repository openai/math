module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyPull
public import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Interpolation is among the section operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny


open BT Filter
open scoped Topology

private def ridge (f : Ramp) (q : ℝ) : Ramp :=
  Ramp.const (f q) ⊓ Ramp.id.add (f q - q)

private def ridges (f : Ramp) (q : ℕ → ℝ) : ℕ → Ramp
  | 0 => ridge f (q 0)
  | n+1 => ridges f q n ⊔ ridge f (q (n+1))

private theorem approx (f : Ramp) (q : ℕ → ℝ) (hq : DenseRange q) (t : ℝ) :
    Tendsto (fun n => ridges f q n t) atTop (𝓝 (f t)) := by
  have hr (z : ℝ) : ridge f z t ≤ f t := by
    simp only [ridge, Ramp.inf_apply, Ramp.const_apply, Ramp.add_apply, Ramp.id_apply]
    rcases le_total z t with h|h
    · exact (min_le_left ..).trans (f.monotone h)
    · refine (min_le_right ..).trans ?_
      linarith [f.sub_le h]
  have hm : Monotone (fun n => ridges f q n t) :=
    monotone_nat_of_le_succ (by intro n; simp [ridges])
  refine tendsto_atTop_isLUB hm ⟨?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    induction n with
    | zero => simpa only [ridges] using hr _
    | succ n ih =>
      simpa only [ridges,Ramp.sup_apply] using max_le ih (hr (q _))

  · intro b hb
    have h : ridge f t t ≤ b := by
      refine hq.induction_on t (p := fun z => ridge f z t ≤ b) ?_ ?_
      · apply isClosed_le _ continuous_const
        simp only [ridge, Ramp.inf_apply, Ramp.const_apply, Ramp.add_apply, Ramp.id_apply]
        exact f.continuous.min (continuous_const.add (f.continuous.sub continuous_id'))
      · intro n
        refine le_trans ?_ (hb (Set.mem_range_self n))
        cases n <;> simp [ridges]
    simpa [ridge] using h

variable {C : Ac.{0}} [Tensor C] [Rows C] {Ω : Type} {S : Ω → LMS C}
variable {d : Dish S} (h : Semiplump d)
variable {A : Row C} {x y : ∀ i, S i A}
include h

theorem Semiplump.segment (hx : d.cooks.has x) (hy : d.cooks.has y) (t : ℝ) :
    d.cooks.has (fun i => interp (x i) (y i) t) := by
  have hrank (i) := BTMetric.rankCC (S i A)
  simp only [interp_eq_apt]
  let f := (0 : Ramp).mix .id t
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq ℝ
  refine h.closed (x := fun n i => apt (x i) (y i) (ridges f q n))
    ?_ (fun i => tendsto_apt (x i) (y i) (approx f q hq))

  have hr z : d.cooks.has (fun i => apt (x i) (y i) (ridge f z)) := by
    simp only [ridge, apt_inf, apt_const, apt_add, apt_id]
    exact h.full.inf (d.cooks.shift hx _) (d.cooks.shift hy _)
  intro n
  induction n with
  | zero => simp only [ridges]; exact hr _
  | succ n ih =>
    simp only [ridges, apt_sup]
    exact h.full.sup ih (hr _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
