module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Body.Repr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Broad

/-!
# The raw score lift

Compatibility of the dyadic lift with cone recognition.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
open H2 CAT SharedCat P2 ProbabilityTheory
open scoped BigOperators

variable {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]
variable {V : Type} {wt : V → ℝ}
variable {A : Body X wt} {B : Body Y wt} (T : Twin A B)

/-- Score lift (on L²). -/
def G (f : Score X) : Score Y := B.score (T.lift (A.point f))

@[simp] theorem G_score (c) : T.G (A.score c) = B.score (T.lift c) := by
  rw [G,A.point_score]

@[simp] theorem G_zero : T.G 0 = 0 := by simp [G]

@[simp] theorem point_G (f) : B.point (T.G f) = T.lift (A.point f) :=
  B.point_score _

include T in
theorem size_target : size (⊤ : Y) = 1 := by rw [← B.mass_eq,T.mass]

variable [CompleteSpace Y]

@[simp] theorem G_l2 (f) : (T.G f).L2 := B.score_l2 _
@[simp] theorem G_l1 (f) : (T.G f).L1 := B.score_l1 _

variable [CompleteSpace X] {f g : Score X}

theorem law_G (hf : f.L2) :
    (T.G f).law = gaussianReal 0 (f.inner f).toNNReal := by
  rw [G,B.law_score,T.gaussian,A.norm_sq_point hf]

theorem G_add (hf : f.L2) (hg : g.L2) : T.G (f+g) = T.G f + T.G g := by
  simp [G,A.point_add hf hg,T.lift_plus]

omit [CompleteSpace Y] in
theorem G_scale (hf : f.L2) (t : ℝ) : T.G (f.scale t) = (T.G f).scale t := by
  simp [G,A.point_scale hf,T.lift_scale]

theorem d₂_G (hf : f.L2) (hg : g.L2) : (T.G f).d₂ (T.G g) = f.d₂ g := by
  rw [G,G,B.d₂_score,T.dist_lift, ← A.d₂_score,A.score_point hf,A.score_point hg]

theorem inner_G (hf : f.L2) (hg : g.L2) :
    (T.G f).inner (T.G g) = f.inner g := by
  obtain ⟨c,rfl⟩ := A.exists_score hf
  obtain ⟨d,rfl⟩ := A.exists_score hg
  simp [pair]

theorem broad : Prob.Broad T.G := by
  intro k
  obtain ⟨F⟩ := T.fan k
  refine ⟨fun f => B.score (F.g (fun i => A.point (f i))), ?_, ?_, ?_, ?_⟩
  · intro f _
    exact congrArg B.score (F.diag _)
  · intro f g hf hg
    rw [← B.score_plus, ← F.g_plus]
    exact congrArg (fun x => B.score (F.g x))
      (funext fun i => A.point_add (hf i) (hg i))
  · intro f t hf _
    rw [← B.score_scale, ← F.g_scale]
    exact congrArg (fun x => B.score (F.g x))
      (funext fun i => A.point_scale (hf i) t)
  · intro f hf
    rw [B.law_score,F.gaussian,F.norm_sq]
    simp only [A.norm_sq_point (hf _)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Twin
