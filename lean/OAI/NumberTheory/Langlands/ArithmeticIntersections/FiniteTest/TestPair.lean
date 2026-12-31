module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest.TestMerge

/-!
# Finite test simultaneous with a fixed head
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest

open scoped Ac


open TimeGroup Arith Filter
open scoped NNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith} {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  {k : KernelSource R G} {A : R.Bundle} {w : ℝ}

variable [R.Ambient] [T2Space G] [SecondCountableTopology G] [KernelAPI] (hk : k.Good s m) (ha : A.Neutral) (hw : 0 ≤ w) {q : Trial G A}
  {e : Request G A → ℝ} (h : Estimates k s A e)

/-- Upper expression. -/
def Trial.bound (q : Trial G A) (w : ℝ) (e : Request G A → ℝ) :=
  q.value w + q.error e + A.rank * √q.squares

include h hw

omit [T2Space G] [SecondCountableTopology G] [KernelAPI] in
private theorem plain_upper (hq : q.Valid s) (hk0 : 0 < k.mult) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Placement G A, p.trial = q ∧
      rk (p.cut k s w) < (q.bound w e + ε) * k.mult := by
  obtain ⟨p,hp,b⟩ := h.upper hw q hq (half_pos hε)
  exact ⟨p,hp,(div_lt_iff₀ hk0).mp <| b.trans_lt <| add_lt_add_right (half_lt_self hε) _⟩

include hk ha

private theorem head_upper (hq : q.Valid s) (i : Request G A) (hi : s.Core A i.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Placement G A, p.trial = q ∧
      rk (p.cut k s w ⊓ k.test s w A i.target i.f 1) <
        (Trial.bound (i :: q) w e + ε) * k.mult := by
  obtain ⟨p,hp,b⟩ := plain_upper hw h (Trial.Valid.cons_iff.mpr ⟨hi,hq⟩)
    hk.source.mult_pos hε
  match p with
  | [] => simp at hp
  | ⟨j,z⟩ :: p =>
    simp only [Placement.trial_cons,List.cons.injEq] at hp
    obtain ⟨e,hp⟩ := hp
    subst j q
    obtain ⟨r,hr,hc⟩ := Merge.act_cut hk ha hw hq z⁻¹
    refine ⟨r,hr,?_⟩
    have h₁ := Merge.core hk hw hi i.f z
    have h₂ := Merge.core_cut hk ha hw hq
    have hs := hk.sample.action
    have := hs.rk_act (hs.core_inf h₁ h₂) z⁻¹
    rw [hs.act_inf h₁ h₂, hc, Merge.act hk hw hi, mul_inv_cancel] at this
    rw [inf_comm, this]
    exact b

theorem Estimates.upper_pair (hq : q.Valid s) (i : Request G A) (hi : s.Core A i.target)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Placement G A, p.trial = q ∧
      rk (p.cut k s w) / k.mult < q.bound w e + ε ∧
      rk (p.cut k s w ⊓ k.test s w A i.target i.f 1) / k.mult <
        Trial.bound (i :: q) w e + ε := by
  have pos := hk.source.mult_pos
  obtain ⟨p,hp,b⟩ := plain_upper hw h hq pos hε
  obtain ⟨r,hr,c⟩ := head_upper hk ha hw h hq i hi hε
  have ht := Merge.core hk hw hi i.f 1
  obtain ⟨u,hu,hb,hc⟩ := Merge.merge hk ha hw
    (hk.sample.action.core_top ht.neutral) ht (p := p) (by rwa [hp])
    (hp.trans hr.symm) (by simpa only [inf_top_eq] using b) c
  rw [inf_top_eq] at hb
  exact ⟨u,hu.trans hp,(div_lt_iff₀ pos).mpr hb,(div_lt_iff₀ pos).mpr hc⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.FiniteTest
