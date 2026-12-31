module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Yoke
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Tuning

/-!
# Pairing up marker sources

* Arch columns. A roster (`H → Bard`) is said **played**
  if there is a joint wire map (`f`) on `H` copies of a source
  module producing solutions; it's injective; and on chords the
  formula takes some shape common to each marker label, with
  precisely the insertion coefficients (`Wired`). This abstracts
  what Palace needs from Banner's marker solutions.
* One can also check `Wired` by exhibiting single Bard wires
  (`wired_sum`).
* If a duet is played (`H` consists of pairs, with mated Bards),
  the joint wire map intertwines the respective i actions,
  that on each source pair being ordinary quarter-turn.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Palace

open Function

variable {R : Type} [Ring R]
  {X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {S : Type} {V : S → Type} [∀ s, AddCommGroup (V s)]
    [∀ s, Module ℝ (V s)] [∀ s, Module R (V s)]
  {K d J H : Type}

def melody (note : ∀ s, d → X →ₗ[R] V s) (s : S)
    (y : Bard K d J) (x : X) : J → V s :=
  mix y.ins (fun j ↦ note s (y.mark j) x)

lemma melody_neg (note : ∀ s, d → X →ₗ[R] V s) (s : S)
    (y : Bard K d J) (x : X) :
    melody note s y (-x) = -melody note s y x := by
  simp only [melody, map_neg]
  exact mix_neg _ _

lemma mated [Fintype J] (note : ∀ s, d → X →ₗ[R] V s) (s : S)
    {a b : Bard K d J} {M : Matrix J J ℝ} (mate : Bard.Mates M a b) (x : X) :
    melody note s b x = mix M (melody note s a x) := by
  obtain ⟨_,_,rfl⟩ := mate
  exact mul_mix M a.ins _

section
variable [Fintype H]

def Wired (q : Y →ₗ[R] ∀ s, J → V s) (y : H → Bard K d J)
    (f : (H → X) →ₗ[R] Y) : Prop :=
  ∃ note : ∀ s, d → X →ₗ[R] V s, ∀ x s, q (f x) s = ∑ i, melody note s (y i) (x i)

variable (X) in
def Played (q : Y →ₗ[R] ∀ s, J → V s) (y : H → Bard K d J) : Prop :=
  ∃ f : (H → X) →ₗ[R] Y, Injective f ∧ Wired q y f

theorem wired_sum {q : Y →ₗ[R] ∀ s, J → V s} {y : H → Bard K d J}
    (note : ∀ s, d → X →ₗ[R] V s) (c : H → X →ₗ[R] Y)
    (h : ∀ i x s, q (c i x) s = melody note s (y i) x) :
    Wired q y (∑ i, c i ∘ₗ LinearMap.proj i) :=
  ⟨note, fun x s ↦ by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      Finset.sum_apply, h]⟩

end

/-- Rotate each pair (false, true). -/
def quarter : (H × Bool → X) →ₗ[R] H × Bool → X where
  toFun v i := if i.2 then v (i.1, false) else -v (i.1, true)
  map_add' v w := by
    funext i; cases i with | mk i b => cases b <;> simp [add_comm]
  map_smul' r v := by
    funext i; cases i with | mk i b => cases b <;> simp

lemma quarter_left (x : H × Bool → X) (i : H) :
    quarter (R := R) x (i,false) = -x (i,true) := rfl

lemma quarter_right (x : H × Bool → X) (i : H) :
    quarter (R := R) x (i,true) = x (i,false) := rfl

lemma rotation_quarter : Rotation (quarter (R := R) (X := X) (H := H)) := by
  intro x
  funext i; rcases i with ⟨k,_|_⟩ <;> rfl

theorem Wired.rotates [Fintype H] [Fintype J] [DecidableEq J]
    {q : Y →ₗ[R] ∀ s, J → V s} (inj : Injective q)
    {M : Matrix J J ℝ} (sq : M * M = -1) {j : Y →ₗ[R] Y} (h : Tuning q q M j)
    {y : H × Bool → Bard K d J}
    (mates : ∀ i, Bard.Mates M (y (i,false)) (y (i,true)))
    {f : (H × Bool → X) →ₗ[R] Y} (w : Wired q y f) :
    Rotates quarter j f := by
  obtain ⟨note,mel⟩ := w
  refine fun x ↦ inj (funext fun s ↦ ?_)
  rw [h, mel, mel, mix_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, quarter_left, quarter_right]
  rw [melody_neg, mated note s (mates i), mated note s (mates i), mix_square sq, add_comm]

end OAI.NumberTheory.Langlands.BlochKato.TP.Palace
