module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Packets
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Product

/-!
# Assembling PP systems
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

open CRT

variable {R : Realization}

def joint (P : Systems R) (m : ℕ) [NeZero m] : PPSystem (R.Wmod m) :=
  ⨅ p, checks m p (P p (height m p))

variable {m n : ℕ} [NeZero m] {I : Type} [Finite I] {A : Subobject (Power (R.Wmod m) I)}

lemma joint_good (P : Systems R) :
    (joint P m).Good A ↔ ∀ p : Nat.Primes, (P p (height m p)).Good (project p A) := by
  rw [joint, PPSystem.iInf_good]; rfl

lemma joint_maps (P : Systems R) (x : At R m) :
    x ∈ (joint P m).maps ↔ ∀ p, R.red (factor m p) x ∈ (P p (height m p)).maps := by
  change (joint P m).Good (picture x) ↔ _
  simp_rw [joint_good, project_picture]; rfl

lemma joint_prime (P : Systems R) (p : Nat.Primes) (j : ℕ) :
    joint P (p.val ^ j) = P p j := by
  have e {J : Type} [Finite J] (B : Panel R (p.val^j) J) :
      (P p (height (p.val^j) p)).Good (project p B) ↔ (P p j).Good B := by
    rw [project]
    have r : height (p.val^j) p = j := by simp [height,p.2.factorization_pow]
    suffices aux : ∀ (i : ℕ) (_ : i = j) (d : p.val ^ i ∣ p.val ^ j),
        (P p i).Good (B.push (powerMap _ (R.trans d))) ↔ (P p j).Good B from aux _ r _
    rintro _ rfl _
    rw [trans_rfl,powerMap_id,Subobject.push_id]
  apply le_antisymm
  · intro J _ B h; exact (e B).mp ((joint_good P).mp h p)
  intro J _ B h
  rw [joint_good]
  intro q
  by_cases z : p = q
  · subst q; exact (e B).mpr h
  have t : p.val ≠ q.val := fun eq => z (Subtype.ext eq)
  have k : part (p.val ^ j) q = 1 := by simp [part,height,p.2.factorization_pow,t]
  rw [trivial_relation _ k (project q B)]
  exact PPSystem.good_bot _

lemma project_inj {B : Subobject (Power (R.Wmod m) I)}
    (h : ∀ p, project p A = project p B) : A = B := by
  exact project_ext h

lemma preserves_of_projects (x : At R m)
    (h : ∀ p, Preserves (R.red (factor m p) x).asHom (project p A)) :
    Preserves x.asHom A := by
  exact (preserves_iff x).mpr h

lemma joint_paint (R : Realization) (m : ℕ) [NeZero m] :
    joint (R := R) (fun _ _ => Paint R _) m = Paint R m := by
  apply le_antisymm
  · intro I _ A h
    rw [← pull_join A]
    apply PPSystem.good_iInf
    intro p
    exact (R.paint.descends_trans _ _).mp ((joint_good _).mp h p)
  · intro I _ A h
    exact (joint_good _).mpr fun p => PPSystem.Descends.push (R.paint.descends_trans _) h

lemma joint_red (P : Systems R)
    (h : ∀ p, ∀ {i j : ℕ} (d : i ≤ j) {x}, x ∈ (P p j).maps →
      R.red (pow_dvd_pow _ d) x ∈ (P p i).maps)
    [NeZero n] (d : n ∣ m) (x : At R m) (hx : x ∈ (joint P m).maps) :
    R.red d x ∈ (joint P n).maps := by
  rw [joint_maps]
  intro p
  have k : height n p ≤ height m p :=
    (Nat.factorization_le_iff_dvd (NeZero.ne n) (NeZero.ne m)).mpr d _
  have t := h p k ((joint_maps _ _).mp hx p)
  rw [red_red] at t ⊢
  exact t

lemma Iron.project {S} (h : Iron S A) (p) : Iron S (project p A) := by
  refine ⟨PPSystem.Descends.push (R.paint.descends_trans _) h.paint, ?_, ?_⟩
  · intro g hg
    have e : moveSub g A = A := h.pinned g hg
    exact (move_push g _ A).trans (by rw [e])
  · intro T c d x q
    have e : Quiet T (post m p x) :=
      fun g a hg => by rw [post_move, q g a hg]
    have t := (preserves_iff _).mp (h.stable T c d _ e) p
    rwa [red_post] at t

lemma shadows_joint (P : Systems R) (f : Word R) (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    (td : Tendsto d atTop atTop) (a : ∀ i, Bin R (d i))
    (h : ∀ i, (joint P (d i)).Good (a i)) (c : CloseTo d (fun _ => snap _ f) a) :
    Shadows (fun p j => (P p j).Good) f := by
  exact extract (fun i _ => (joint_good _).mp (h i)) td c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
