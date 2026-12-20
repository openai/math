module

public import OAI.NumberTheory.HeckeWeil.Prism.Mask

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open T

variable {S : Type}

/-- Change intercept by `c`. -/
def Pair.lift (a : Pair S) (c : ℝ) : Pair S := ⟨a.site, a.b + c⟩

@[simp] lemma Pair.lift_site (a : Pair S) (c) : (a.lift c).site = a.site := rfl

@[simp] lemma Pair.lift_b (a : Pair S) (c) : (a.lift c).b = a.b + c := rfl

@[simp] lemma Pair.lift_apply [NormedAddCommGroup S] [InnerProductSpace ℝ S] (a : Pair S) (c x) :
    a.lift c x = a x + c := (add_assoc _ _ _).symm

namespace Mask

variable (m : Mask S)

/-- Change all intercepts by `c`. -/
def lift (c : ℝ) : Mask S :=
  ⟨m.n, m.main.lift c, fun i => (m.branch i).lift c⟩

lemma Good.lift {m : Mask S} (h : m.Good) (c : ℝ) : (m.lift c).Good :=
  fun i => add_lt_add_left (h i) c

lemma pair_lift (c : ℝ) (i : Option (Fin m.n)) :
    (m.lift c).pair i = (m.pair i).lift c := by cases i <;> rfl

lemma cellScore_lift (c : ℝ) (d : m.Data) :
    (m.lift c).cellScore d = m.cellScore d + d none * c := by
  change m.total d * (m.main.b + c) + ∑ i, d (some i) * (-( (m.branch i).b + c)) = _
  simp [cellScore, total, Fintype.sum_option, mul_add, add_mul, ← Finset.sum_mul, neg_add_rev,
    Finset.sum_add_distrib]
  ring

lemma profile_lift [NormedAddCommGroup S] [InnerProductSpace ℝ S] (c : ℝ) :
    (m.lift c).profile = m.profile + PL.const c := by
  ext p
  simp only [profile, PL.finInf_apply, PL.add_apply, PL.const_apply, Pair.pl_apply]
  rw [monotone_finInf (g := (· + c)) (fun _ _ h => add_le_add_left h _)]
  refine congrArg finInf (funext fun i => ?_)
  erw [pair_lift, Pair.lift_apply]

lemma normer_lift (m : Mask Site) (c : ℝ) : (m.lift c).normer = m.normer := by
  simp [normer, profile_lift, show (m.lift c).main = m.main.lift c from rfl]

lemma score_lift {A : Type} [CommRing A] (m : Mask Site) (y : A) (d : m.Data) (c : ℝ) :
    ((m.lift c).play y).s d = (m.play y).s d + d none * c := by
  change (m.lift c).cellScore d + -(m.lift c).normer = m.cellScore d + -m.normer + _
  rw [cellScore_lift, normer_lift, add_right_comm]

end Mask

end OAI.NumberTheory.HeckeWeil.Prism
