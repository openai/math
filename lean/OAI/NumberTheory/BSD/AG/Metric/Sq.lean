module
public import OAI.NumberTheory.BSD.AG.Metric.Norm
import OAI.NumberTheory.BSD.AG.VB.LineSection

/-!
# The square isometry

Used for leading estimates on jets. We give the square identity
normalized on the first axis, then prove the metric assertion
as a special case of the general one on stages.

Also establishes an iso for doubling (independent of any metric results)
for use in the general proof.
-/

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits RankCircuits.EC ShaFiniteness
variable {S T : Space} {E : Geo}

noncomputable section
namespace MetSq

@[expose] public section

def src (p q : Hom S (Curve E)) (n : ℕ) : Line S :=
  n • (θ E).pull (p+q) + n • (θ E).pull (p-q)

def tgt (p q : Hom S (Curve E)) (n : ℕ) : Line S :=
  (2*n) • (θ E).pull p + (2*n) • (θ E).pull q

end

lemma src_pull (p q : Hom S (Curve E)) (n) (f : Hom T S) :
    (src p q n).pull f = src (p.comp f) (q.comp f) n := by
  simp [src]
  rfl

lemma tgt_pull (p q : Hom S (Curve E)) (n) (f : Hom T S) :
    (tgt p q n).pull f = tgt (p.comp f) (q.comp f) n := by
  simp [tgt]
  rfl

lemma square [CubeAPI] (p q : Hom S (Curve E)) (n : ℕ) :
    Nonempty ((src p q n).Iso (tgt p q n)) := by
  obtain ⟨c⟩ := CubeAPI.cube p q (-q)
  obtain ⟨e⟩ := CubeAPI.even q
  refine ⟨((c.symm.add e).nsmul n).copy ?_⟩
  rw [add_neg_cancel, θ_pull_zero, add_neg_cancel_right, src, tgt,
    sub_eq_add_neg p q, two_mul]
  simp only [smul_add, add_smul, smul_zero]
  abel

section
variable (E : Geo)
local notation "fst" => Hom.fst (Curve E) (Curve E)
local notation "snd" => Hom.snd (Curve E) (Curve E)

/-- The square isomorphism, normalized on `q = 0`. -/
public lemma univ [CubeAPI] (n : ℕ) :
    ∃ i : (src fst snd n).Iso (tgt fst snd n),
      ∀ (R : LR) (p : Curve E R), i.val (p, 0) = 1 := by
  obtain ⟨i⟩ := square fst snd n
  let g := (fst).pair (0 : Hom _ (Curve E))
  have ht : (tgt fst snd n).pull g = (src fst snd n).pull g := by
    rw [src_pull, tgt_pull]
    change tgt fst 0 n = src fst 0 n
    simp [src, tgt, two_mul, add_smul]
  refine ⟨(i.add (i.symm.pull g)).copy (by rw [ht]; abel), fun R p => ?_⟩
  rw [Line.Iso.copy_val, Line.Iso.add_val, Line.Iso.pull_val]
  exact congrArg (fun a => Val.app a (p,0)) i.val_mul_symm

public lemma double [CubeAPI] :
    ∃ i : ((θ E).pull ((2 : ℤ) • Hom.id _)).Iso ((4 : ℕ) • θ E),
      ∀ R : LR, i.val (0 : Curve E R) = 1 := by
  obtain ⟨i,hi⟩ := univ E 1
  let d := Hom.id (Curve E)
  refine ⟨(i.pull (d.pair d)).copy ?_, fun R => ?_⟩
  · rw [src_pull, tgt_pull]
    change tgt d d 1 - src d d 1 = _
    rw [tgt, src, sub_self, θ_pull_zero, smul_zero, add_zero, one_smul,
      ← add_smul, two_smul]
    rfl
  · exact hi R 0

end

lemma pull_univ {n : ℕ}
    (i : (src (Hom.fst (Curve E) (Curve E)) (Hom.snd _ _) n).Iso
      (tgt (Hom.fst _ _) (Hom.snd _ _) n))
    (p q : Hom S (Curve E)) :
    ∃ j : (src p q n).Iso (tgt p q n), ∀ (R : LR) (x : S R),
      j.val x = i.val (p x, q x) :=
  ⟨(i.pull (p.pair q)).copy (by rw [src_pull, tgt_pull]; rfl), fun _ _ => rfl⟩

open stage

variable [MetricAPI]

lemma metric_aux {J : Scope} {n : ℕ}
    (p q : Hom (stage E ℂ false J) (Curve E))
    (hp : p.comp (mul E ℂ false J 2) = (2 : ℤ) • p)
    (hq : q.comp (mul E ℂ false J 2) = (2 : ℤ) • q)
    (j : (src p q n).Iso (tgt p q n))
    (hj : (stage.origin E ℂ false J).val j.val = 1)
    (w : World) (x : stage E ℂ false J (.of ℂ)) :
    w.v (j.val x) *
       (green E w (toPt E (p x)) ^ (2*n) *
        green E w (toPt E (q x)) ^ (2*n)) =
      green E w (toPt E (p x + q x)) ^ n *
      green E w (toPt E (p x - q x)) ^ n := by
  have ha : (p+q).comp (mul E ℂ false J 2) = (2 : ℤ) • (p+q) := by
    rw [smul_add, ← hp, ← hq]
    rfl

  have hs : (p-q).comp (mul E ℂ false J 2) = (2 : ℤ) • (p-q) := by
    rw [smul_sub, ← hp, ← hq]
    rfl
  have h₁ := Thetalike.theta hp
  have h₂ := Thetalike.theta hq
  have h₃ := Thetalike.theta ha
  have h₄ := Thetalike.theta hs
  have h := metric_iso
    ((h₃.nsmul n).add (h₄.nsmul n))
    ((h₁.nsmul (2*n)).add (h₂.nsmul (2*n))) j hj w x
  rw [metric_add (h₁.nsmul _) (h₂.nsmul _), metric_add (h₃.nsmul _) (h₄.nsmul _),
      metric_nsmul h₁, metric_nsmul h₂, metric_nsmul h₃, metric_nsmul h₄,
      metric_theta hp, metric_theta hq, metric_theta ha, metric_theta hs] at h
  exact h

public lemma univ_metric {n : ℕ}
    (i : (src (Hom.fst (Curve E) (Curve E)) (Hom.snd _ _) n).Iso
      (tgt (Hom.fst _ _) (Hom.snd _ _) n))
    (hi : ∀ (R : LR), i.val ((0 : Curve E R), 0) = 1)
    (w : World) (P Q : Curve E (.of ℂ)) :
    w.v (i.val (P,Q)) *
       (green E w (toPt E P) ^ (2*n) *
        green E w (toPt E Q) ^ (2*n)) =
      green E w (toPt E (P + Q)) ^ n *
      green E w (toPt E (P - Q)) ^ n := by
  let a : Axis := ⟨.E, false, 0⟩
  let b : Axis := ⟨.E, false, 1⟩
  let J : Scope := {a,b}

  let p : Hom _ (Curve E) := stage.coord E ℂ false J a
  let q : Hom _ (Curve E) := stage.coord E ℂ false J b
  obtain ⟨j,hj⟩ := pull_univ i p q
  have ho : (stage.origin E ℂ false J).val j.val = 1 := by
    apply Val.ext
    intro R z
    rw [Hom.val_apply, hj]
    have hp : p (stage.origin E ℂ false J z) = 0 := coord_origin z
    have hq : q (stage.origin E ℂ false J z) = 0 := coord_origin z
    rw [hp,hq]
    exact hi R
  have ha : a ∈ J := by simp [J]
  have hb : b ∈ J := by simp [J]
  have hne : (⟨b,hb⟩ : ↥J) ≠ ⟨a,ha⟩ := by simp [a,b]
  let y : power E false J (.of ℂ) :=
    Function.update (Function.update 0 ⟨b,hb⟩ Q) ⟨a,ha⟩ P
  let x : stage E ℂ false J (.of ℂ) := (RingHom.id _, y)
  have hp : p x = P := (coord_false_apply x ha).trans (Function.update_self ..)
  have hq : q x = Q :=
    (coord_false_apply x hb).trans
      ((Function.update_of_ne hne ..).trans (Function.update_self ..))
  have h := metric_aux p q (coord_comp_mul _) (coord_comp_mul _) j ho w x
  rw [hj, hp, hq] at h
  exact h

end MetSq

open MetSq

/-- For jet estimates: restrict the square isometry with one point fixed. -/
public lemma theta_shift_square [CubeAPI] [stage.MetricAPI] (E : Geo)
    {K : Type} [Field K] (p : Hom (Spec K) (Curve E)) (n : ℕ) :
    let x := p.comp (Hom.fst _ (Curve E))
    let y := Hom.snd (Spec K) (Curve E)
    ∃ i : Line.Iso (n • (θ E).pull (x+y) + n • (θ E).pull (x-y))
        ((2*n) • θOver E (Spec K)),
      (origin E (Spec K)).val i.val = 1 ∧
      ∀ (w : World) (e : Spec K (.of ℂ)) (q : Curve E (.of ℂ)),
        w.v (i.val (e,q)) *
          green E w (toPt E q) ^ (2*n) *
          green E w (toPt E (p e)) ^ (2*n) =
        green E w (toPt E (p e + q)) ^ n *
        green E w (toPt E (p e - q)) ^ n := by
  intro x y
  obtain ⟨u,hu⟩ := MetSq.univ E n
  obtain ⟨j,hj⟩ := pull_univ u x y
  have ht : tgt x y n = (2*n) • θOver E (Spec K) := by
    simp only [tgt, x, Line.pull_comp, θ_pull_field p, Line.zero_pull, smul_zero, zero_add]
    rfl
  refine ⟨j.copy (by rw [ht]; rfl), ?_, ?_⟩
  · apply Val.ext
    intro R z
    rw [Hom.val_apply, Line.Iso.copy_val, hj]
    exact hu R _
  · intro w e q
    rw [Line.Iso.copy_val, hj, mul_assoc, mul_comm (green _ _ _ ^ _)]
    exact univ_metric u (fun R => hu R 0) w (p e) q

end
end OAI.NumberTheory.BSD.AG.Curve
