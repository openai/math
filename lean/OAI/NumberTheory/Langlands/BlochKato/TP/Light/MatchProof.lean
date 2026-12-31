module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.CombPie
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Beam.Valid.Jaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Lace.AllLace

/-!
# Light: anchor and match proof

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light


section
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

variable (K) in
/-- Missing spot gives a cover. -/
def SpotLaw : Prop :=
  ∀ {F : Profile K} {a b : Anchor K}, Gentle F → 0 ≤ a → 0 ≤ b → ¬Spots a b F →
    ∃ c, Covered F (Pole.anchor a) c ∧ c ⊓ Pole.anchor b = 0

end

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}


namespace Lit
variable (l : p.Lit R)
include l

lemma wide_x {a'} (i : a ≤ a') (w : p.Wide r (d - p.x a')) :
    p.Wide r (d - p.x a) := by
  rw [Wide,l.u_x,l.v_x] at *
  exact ⟨w.1.trans_le (sub_le_sub le_rfl (Pole.width_mono i)),w.2⟩

lemma wide_xy {a' b'} (i : a ≤ a') (j : b ≤ b') (w : p.Wide r (d - p.x a' - p.y b')) :
    p.Wide r (d - p.x a - p.y b) := by
  rw [Wide,l.u_y,l.u_x,l.v_y,l.v_x] at *
  exact ⟨w.1.trans_le (sub_le_sub le_rfl (Pole.width_mono i)),
    w.2.trans_le (sub_le_sub le_rfl (Pole.width_mono j))⟩

variable {s t : Lace K} {x : A}

lemma lace_x (g : R.Rated F r) (hb : 0 ≤ b) (w : p.Wide r (d - p.x s.total))
    (hx : x ∈ p.w d) (h : ∀ i, x ∈ p.joint (s.pole i) b F d) :
    x ∈ p.joint s.total b F d := by
  classical
  suffices ∀ I : Finset s.I, x ∈ p.joint (∑ i ∈ I, s.pole i) b F d from this _
  intro I
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, joint, map_zero,sub_zero]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hx)
  | @insert i I n ih =>
    have m : s.pole i ⊓ (∑ j ∈ I, s.pole j) = 0 :=
      Beam.Valid.inf_sum_zero (s.pole_nonneg i) fun j hj =>
        s.pole_apart (by rintro rfl; exact n hj)
    have le : s.pole i + (∑ j ∈ I, s.pole j) ≤ s.total := by
      rw [← Finset.sum_insert n]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        s.pole_nonneg j
    rw [Finset.sum_insert n, ← l.joint_inf g m hb (l.wide_x le w)]
    exact ⟨h i,ih⟩

variable [R.Valid]

lemma lace_y (g : R.Rated F r) (ha : 0 ≤ a) (w : p.Wide r (d - p.y t.total))
    (hx : x ∈ p.w d) (h : ∀ i, x ∈ p.joint a (t.pole i) F d) :
    x ∈ p.joint a t.total F d := by
  rw [← turn_joint_dual]
  exact l.turn.lace_x g.dual ha (p.turn_wide.mpr w) hx (fun i => by rw [turn_joint_dual]; exact h i)

lemma lace_spot (law : SpotLaw K) (g : R.Rated F r)
    (w : p.Wide r (d - p.x s.total - p.y t.total))
    (hx : x ∈ p.w d)
    (h : ∀ i j, Spots (s.cell i) (t.cell j) F →
      x ∈ p.joint (s.pole i) (t.pole j) F d) :
    x ∈ p.joint s.total t.total F d := by
  have wx := l.widen_y t.total_nonneg w
  rw [sub_right_comm] at w
  have wy := l.widen_x s.total_nonneg w
  rw [sub_right_comm] at w
  refine l.lace_x g t.total_nonneg wx hx fun i => l.lace_y g (s.pole_nonneg i) wy hx fun j => ?_
  by_cases k : Spots (s.cell i) (t.cell j) F
  · exact h i j k
  obtain ⟨_,c,m⟩ := law g.gentle (s.nonneg i) (t.nonneg j) k
  exact l.valid.split g.gentle (s.pole_nonneg i) ⟨_,l.covers g.gentle c,m⟩
    ((l.wide_xy (s.pole_le i) (t.pole_le j) w).high g) hx

lemma toMatch (law : SpotLaw K) : p.Match R where
  stitch := l.stitch
  pie := l.pie
  anchor {c a b d x y z} g w v hz t := by
    have we := l.unslack g a.total_nonneg b.total_nonneg w
    have hy := (p.w d).sub_mem v.1 hz
    refine ⟨hy,(Submodule.mem_iInf _).mpr (fun i =>
      l.lace_spot law (g.small i) we hy (fun j k h => ?_))⟩
    rw [show y-z = (y-x i) - (z-x i) by abel]
    exact Submodule.sub_mem _ (z_le_joint (v.2 i)) (t i j k h)

end Lit
end Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K}

theorem matchAPI [R.Valid] (law : SpotLaw K) : MatchAPI R :=
  fun l => l.toMatch law

end OAI.NumberTheory.Langlands.BlochKato.TP.Light
