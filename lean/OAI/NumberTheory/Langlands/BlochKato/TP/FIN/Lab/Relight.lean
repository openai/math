module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Backstage
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.Counter

/-!
# Relating panel formulas to dials in a Torch action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open BKF Local Filter

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [Ring R]

variable {V : Type} [AddCommGroup V] [Module R V]
variable (d : Panel p) (K : Kit p ι)
variable {a : Act (Torch p) V} {b : Light p → Module.End R V}

namespace Fires

lemma restore (h : Fires a b) (v) :
    d.restore K b v = (d.display K).inc a v :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => (h _ _).symm

lemma next (h : Fires a b) (v) :
    d.next K b v = (d.display K).up a v :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => (h _ _).symm

lemma lines (h : Fires a b) : Lines R a :=
  Lines.of_torch fun g r v => by rw [h,h,map_smul]

lemma fast (h : Fires a b) :
    b d.beatZ = h.lines.endMap d.fast :=
  LinearMap.ext fun v => by rw [← h,d.ignite_beat]; rfl

omit [Fintype ι] [DecidableEq ι] in
lemma pow_range (h : Fires a b) (k : ℕ) {v : ι → V}
    (hv : v ∈ ran (col (a (d.fast ^ k)))) :
    v ∈ LinearMap.range (across (b d.beatZ) ^ k : Module.End R (ι → V)) := by
  obtain ⟨w,rfl⟩ := hv
  refine ⟨w,?_⟩
  induction k with
  | zero => rw [pow_zero,pow_zero,act_one]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,ih,col_mul,h.fast]
    rfl

end Fires

omit [Fintype ι] [DecidableEq ι] in
lemma low_range (line : Lines R a)
    {U : Type} [AddCommGroup U] [Module R U] (f : U →ₗ[R] V) (z : Module.End R U)
    (h : ∀ v, f (z v) = a d.fast (f v))
    (l) (v : ι → U) :
    across f (Gauge.low p (across z) l v) ∈
      ran (col (a (Panel.deepPoly p d.fast l))) := by
  refine ⟨across f v,funext fun i => ?_⟩
  change line.endMap _ (f (v i)) = _
  rw [Panel.map_deepPoly,Panel.deep_low]
  exact (Gauge.low_comm p (f ∘ₗ LinearMap.proj i) (z := across z) (w := line.endMap d.fast)
    (fun x => h (x i)) _ _).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
