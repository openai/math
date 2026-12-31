module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Film.Joint
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.PieLen

/-!
# Light: packet gap estimate

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Light

namespace Film

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {E : Point} {A : Type} [AddCommGroup A] [Module E.R A]
  {D : Type} [AddCommGroup D] {p : Film K E A D}
  {d : D} {a b : Pole K} {F G : Profile K} {r : ℝ}

variable {I : Type}

/-- Tooth kernel meet inside W. -/
def holes (p : Film K E A D) (a b) (F : I → Profile K) (d) :=
  p.w d ⊓ ⨅ i, p.joint a b (F i) d

omit [Stabilizers K] [SecondCountableTopology K] [HasContact K] in
lemma holes_turn (F : I → Profile K) :
    p.turn.holes b a (fun i => (F i).dual) d = p.holes a b F d := by
  simp only [holes,turn_joint_dual,turn_w]

/-- The splits needed at x-marker a (or y-marker if side=true).
At each tooth, can charge a disjoint fee. -/
def Splits (p : Film K E A D) (side : Bool) (a : Pole K) (F : I → Profile K) (d : D) : Prop :=
  ∀ i, ∃ h, h ⊓ a = 0 ∧
    Pole.width h + Pole.width a ≤ (cond side p.v p.u) d ∧
    p.w (d - (cond side p.y p.x) h) ≤ p.z (F i) d ⊔ rest (p.w d) (fun j => p.z (F j) d) i

namespace Lit
variable (l : p.Lit R)
include l

variable {H : I → Profile K}

lemma peb_holes (g : ∀ i, Gentle (H i)) (a b d) : Peb (p.holes a b H d) :=
  have := l.clear
  (l.small d).inf_iInf (fun i => l.peb_joint (g i) a b d)

lemma le_holes (f : Gentle F) (g : ∀ i, Gentle (H i)) (k : ∀ i, H i ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (d) :
    p.joint a b F d ≤ p.holes a b H d :=
  le_inf (l.joint_le f ha hb _) (le_iInf fun i => l.joint_anti (g i) f (k i) _ _ _)

lemma epic_x (s : p.Splits false a H d) :
    Epic (p.w d) (fun i => p.marked (H i) a d) := by
  intro i
  obtain ⟨h,m,w,j⟩ := s i
  have eq : p.w (d - p.x h) ⊔ p.w (d - p.x a) = p.w d :=
    l.w_sup_x m (by rwa [l.u_x,l.u_x,sub_sub,sub_nonneg])
  refine eq.ge.trans (sup_le (j.trans (sup_le_sup le_sup_left
    (rest_mono le_rfl ?_ i))) (le_sup_right.trans le_sup_left))
  exact fun _ => le_sup_left

variable [Fintype I]

lemma holes_x (f : R.Rated F r) (g : ∀ i, R.Rated (H i) r) (k : ∀ i, H i ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : p.Wide r (d - p.x a - p.y b))
    (s : ∀ t, p.Wide r (t - p.x a) → p.Splits false a H t) :
    spanLen (p.holes a b H d) - spanLen (p.joint a b F d) ≤
      (F.moment - ∑ i, (H i).moment) * Pole.width a * p.f d := by
  have := l.clear
  have w' := l.widen_y hb w
  have t : Epic (p.w (d - p.y b)) (fun i => p.marked (H i) a d) :=
    (l.epic_x (s (d - p.y b) (by rwa [sub_right_comm]))).weaken
      (fun i => l.marked_y (g i).gentle hb a d)

  refine ((l.epic_x (s d w')).pie t (l.small _) (l.small _) (l.peb_marked f.gentle a d)
    (fun i => l.peb_marked (g i).gentle a d)
    (l.shrink_y hb d) (l.marked_le f.gentle ha d)
    (fun i => l.marked_le (g i).gentle ha d)
    (fun i => l.marked_anti (g i).gentle f.gentle (k i) a d)).trans ?_
  simp_rw [l.marked_len f ha w',fun i => l.marked_len (g i) ha w']
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact le_of_eq (by ring)

lemma holes_y [R.Valid] (f : R.Rated F r) (g : ∀ i, R.Rated (H i) r) (k : ∀ i, H i ≤ F)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : p.Wide r (d - p.x a - p.y b))
    (s : ∀ t, p.Wide r (t - p.y b) → p.Splits true b H t) :
    spanLen (p.holes a b H d) - spanLen (p.joint a b F d) ≤
      (F.mass - ∑ i, (H i).mass) * Pole.width b * p.f d := by
  have t := l.turn.holes_x f.dual (fun i => (g i).dual)
    (fun i => by simpa using k i) hb ha (d := d)
    (by rwa [turn_wide,turn_x,turn_y,sub_right_comm])
    (by
      intro u t
      simp only [Splits, turn_z, Profile.dual_dual]
      exact s u (p.turn_wide.mp t))
  simpa only [holes_turn,turn_joint_dual,Profile.moment_dual,turn_f] using t

end Lit
end Film
end OAI.NumberTheory.Langlands.BlochKato.TP.Light
