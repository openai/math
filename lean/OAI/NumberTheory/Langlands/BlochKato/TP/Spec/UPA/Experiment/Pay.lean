module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment.Variables
import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Obligation

/-!
# Paying for trial requirements
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment

variable {ι T : Type} [Fintype ι] {b : T → Plain ι} {eqs : Set (Word T)}
    {O : Pre b eqs} {D : Test ι T True} {J : Finset (Request T D.s.index)}
    (p : Experiment O D J)

@[expose] def packet (O : Pre b eqs) (R : Rect ι) := O.M.B.wire R.band R.box
@[expose] def gapRect (r : J) := strip b D p.toWindow r (p.small r)
@[expose] def goalRect (j) := larger p.toWindow (D.Q j)

@[expose] def destination : ((↥J ⊕ D.t.index) ⊕ D.s.index) → AddSubgroup O.X
  | .inl (.inl r) => packet O (p.gapRect r)
  | .inl (.inr j) => packet O (p.goalRect j)
  | .inr i => target O.M.B p.toWindow (D.k i)

@[expose] def pay (s) := O.E.h (p.destination s : Set O.X) {0}

private def ok : ((↥J ⊕ D.t.index) ⊕ D.s.index) → p.Var → Prop
  | .inl (.inl r), y => EmptyGap O.M.B.toSpectrum r.val.b p.u (p.z y r.val.term r.val.k)
  | .inl (.inr j), y => ∀ k, 0 < k →
      OnTarget O.M.B (D.Q j) p.u (p.z y (D.term j) k) → p.z y (D.term j) k = 0
  | .inr i, y => p.resid i y = 0

private theorem oblige (s) (y) (hy : y ∈ p.domain) (bad : ¬p.ok s y) :
    ∃ t ∈ p.destination s, ∀ m : O.E.M, m • t = 0 → p.ok s (m • y) := by
  rcases s with (r|j)|i
  · refine ⟨O.M.B.slice (p.gapRect r).band (p.z y r.val.term r.val.k),
      O.M.B.slice_mem_wire _ (p.estimate hy _ _).2,?_⟩
    intro m hm
    rw [Spectrum.slice_apply,smul_sub] at hm
    rw [ok,EmptyGap,z_smul,O.cut_equivar _ m,O.cut_equivar _ m]
    exact sub_eq_zero.mp hm
  · rw [ok] at bad
    push Not at bad
    obtain ⟨k,_,ht,_⟩ := bad
    refine ⟨p.z y (D.term j) k,
      ⟨O.M.B.mem_part_iff.mpr ⟨ht.2.1,ht.1⟩,ht.2.2⟩,?_⟩
    intro m hm
    rw [← p.z_smul] at hm
    exact fun _ hl _ => num_zero O hm hl
  · exact ⟨p.resid i y,(p.prop hy i).mem,fun m hm => (p.resid_smul i m y).trans hm⟩

private theorem fix (s) (y) (hy : y ∈ p.domain) (bad : ¬p.ok s y) :
    O.E.cost {m | ∀ n : O.E.M, p.ok s (n • m • y)} ≤ p.pay s := by
  obtain ⟨t,ht,h⟩ := p.oblige s y hy bad
  refine le_trans (O.E.valid.anti ?_) (O.E.le_h ht _)
  intro m hm n
  change m • t = 0 at hm
  rw [← mul_smul]
  exact h _ (by rw [mul_smul,hm,smul_zero])

theorem play (stable : O.E.Stable p.domain)
    (high : ∑ s, p.pay s < O.E.h p.domain {0}) :
    ∃ t : Trial O.M D J, t.u = p.u := by
  have st : O.E.Stable ({0} : Set p.Var) := by
    intro m y h
    rw [show y = 0 from h,smul_zero]
    rfl
  obtain ⟨y,hy,ne,h⟩ := meet_tests stable st p.pay p.ok high p.fix
  have ok i : p.resid i y = 0 := h (.inr i)
  exact ⟨{
    u := p.u
    pos := p.pos
    d := p.d y
    x := p.x y
    low := (O.M.B.below_of_mem_part (p.d_mem hy).1).eq
    cheap := (p.d_mem hy).2
    d_pos := p.d_pos hy
    x_pos := fun i => (p.prop hy i).pos
    input := fun i => (p.prop hy i).input (ok i)
    box := fun i => by rw [p.slice hy]; exact (p.h_mem hy i).2
    active := by simpa only [p.slice hy] using p.active hy ne ok
    gap := fun r hr => h (.inl (.inl ⟨r,hr⟩))
    bounded := fun t k => (p.estimate hy t k).1
    target := fun j => h (.inl (.inr j))
  },rfl⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.UPA.Experiment
