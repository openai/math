module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Real
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Stone.Diagonal
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Taking marker amplitude to infinity

Limit of operators between archimedean carriers, controlling at once
all errors against fixed amplitudes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Banner

open Filter
open scoped NNReal ENNReal

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {Y : Type} [AddCommGroup Y] [Module E.R Y]
variable (A : ACloud E X) (B : ACloud E Y) (f : ℕ → X →ₗ[E.R] Y)

/-- At constants K,c, linear growth in amplitude, and discrepancy bounded
independently of the starting amplitude. -/
def Control (K : ℝ≥0) (c : ℝ≥0∞) : Prop :=
  ∀ (r : ℝ≥0) (x : X) (a : ℕ), 0 < a →
    B.fee (f a x) (a * (K*r)) ≤ A.fee x r + c ∧
      ∀ l : ℕ, 0 < l →
        B.fee (f (l*a) x - l • f a x) (l * (K*r)) ≤ A.fee x r + c

def Often : Prop := ∀ c : ℝ≥0∞, 0 < c → ∃ K, Control A B f K c

section
variable {A B f}

/-- The values are tame, so we can scale. -/
lemma Often.tame (ok : Often A B f) {a : ℕ} (ha : 0 < a) {x : X} (hx : x ∈ A.tame) :
    f a x ∈ B.tame := by
  intro c hc
  have := ENNReal.half_pos hc.ne'
  obtain ⟨r,hr⟩ := hx _ this
  obtain ⟨K,hK⟩ := ok _ this
  exact ⟨_, (hK r x a ha).1.trans ((add_le_add_left hr _).trans (ENNReal.add_halves _).le)⟩

private lemma often_div (ok : Often A B f) (x : A.tame) (a : ℕ) (ha : 0 < a) :
    ∃ y, a • y = f a x := by
  let := B.real
  let z : B.tame := ⟨_, ok.tame ha x.property⟩
  have ha' : (a : ℝ) ≠ 0 := by positivity
  have e := smul_inv_smul₀ ha' z
  rw [Nat.cast_smul_eq_nsmul] at e
  exact ⟨_, congrArg Subtype.val e⟩

end

def Tracks (x : X) (y : Y) : Prop :=
  ∀ (K c), Control A B f K c → ∀ r,
    B.fee y (K*r) ≤ A.fee x r + c ∧
      ∀ a : ℕ, 0 < a → B.fee (a • y - f a x) (K*r) ≤ A.fee x r + c

section
variable {A B f}

lemma Often.diagonal (ok : Often A B f) (x : A.tame) :
    ∃ y, Tracks A B f x y := by
  choose seq hseq using fun n : ℕ => often_div ok x n.factorial (Nat.factorial_pos n)
  obtain ⟨y,h⟩ := A.stone.diagonalCost B.stone x.val seq
  refine ⟨y, fun K c hc r => ?_⟩
  have test (d : X × Y → Y) (e : E.Equivar d) :
      (∀ᶠ n in atTop, B.fee (d (x,seq n)) (K*r) ≤ A.fee x r + c) →
      B.fee (d (x,y)) (K*r) ≤ A.fee x r + c := by
    specialize h _ ((A.stone.prod B.stone).preimage B.stone e (B.compact (K*r))) (A.fee x r+c)
    simp only [Set.mem_preimage, e _ _] at h
    exact h
  constructor
  · refine test Prod.snd Point.equivar_snd (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← B.fee_nsmul (Nat.factorial_pos n), hseq]
    exact (hc _ _ _ (Nat.factorial_pos n)).1
  intro a ha
  refine test (fun p => a • p.2 - f a p.1) ?_ ?_
  · intro m p
    dsimp only [Prod.smul_fst, Prod.smul_snd]
    rw [smul_comm a m, E.equivar_linearMap (f a) m p.1, smul_sub]
  · filter_upwards [eventually_ge_atTop a] with n hn
    obtain ⟨l,hfa⟩ := Nat.dvd_factorial ha hn
    rw [mul_comm] at hfa
    have hl : 0 < l := Nat.pos_of_ne_zero (by
      intro hl
      exact (Nat.factorial_pos n).ne' (by rw [hfa, hl, zero_mul]))
    rw [← B.fee_nsmul hl, smul_sub, ← mul_smul, ← hfa, hseq, hfa]
    exact (hc _ _ _ ha).2 l hl

end

/-- Uniqueness criterion more flexible than `Tracks`: thermal discrepancies. -/
def Tails (x : X) (y : Y) : Prop :=
  B.Thermal (fun a : {a : ℕ // 0 < a} => a.val • y - f a x)

section
variable {A B f} {x x' : X} {y y' : Y}

lemma Tracks.tame_tails (h : Tracks A B f x y) (ok : Often A B f) (hx : x ∈ A.tame) :
    y ∈ B.tame ∧ Tails B f x y := by
  constructor <;> intro c hc <;>
    have hc' := ENNReal.half_pos hc.ne' <;>
    obtain ⟨K,hK⟩ := ok _ hc' <;>
    obtain ⟨r,hr⟩ := hx _ hc' <;>
    have le : A.fee x r + c/2 ≤ c := (add_le_add_left hr _).trans (ENNReal.add_halves c).le
  · exact ⟨_, (h _ _ hK r).1.trans le⟩
  · exact ⟨_, fun a => ((h _ _ hK r).2 a a.property).trans le⟩

lemma Tails.unique (h : Tails B f x y) (h' : Tails B f x y') : y = y' := by
  rw [← sub_eq_zero, ← Set.mem_singleton_iff, ← B.sep]
  refine B.right (fun r hr => B.fee_zero_iff.mp ?_)
  refine nonpos_iff_eq_zero.mp (le_of_forall_pos_le_add fun c hc => ?_)
  rw [zero_add]
  obtain ⟨s,hs⟩ := ACloud.Thermal.sub h h' c hc
  obtain ⟨a,v⟩ := exists_nat_gt (s/r)
  have ha : 0 < a := by exact_mod_cast (zero_le.trans_lt v)
  specialize hs ⟨a,ha⟩
  dsimp only at hs
  rw [sub_sub_sub_cancel_right, ← smul_sub] at hs
  rw [← B.fee_nsmul ha]
  exact (B.fee_anti _ ((div_lt_iff₀ hr).mp v).le).trans hs

lemma Tails.add (h : Tails B f x y) (h' : Tails B f x' y') : Tails B f (x+x') (y+y') := by
  unfold Tails
  simp only [smul_add, map_add, add_sub_add_comm]
  exact ACloud.Thermal.add h h'

lemma Tails.smul (h : Tails B f x y) (m : E.M) : Tails B f (m • x) (m • y) := by
  unfold Tails
  simp only [smul_comm _ m, E.equivar_linearMap _ m _, ← smul_sub]
  exact ACloud.Thermal.smul h m

lemma Often.exists_map (ok : Often A B f) :
    ∃ g : A.tame →ₗ[E.R] B.tame, ∀ x : A.tame, Tracks A B f x (g x) := by
  choose z hz using ok.diagonal
  have hz' (x) := (hz x).tame_tails ok x.property
  let g := AddMonoidHom.mk' (fun x : A.tame => (⟨z x, (hz' x).1⟩ : B.tame))
    (fun x y => Subtype.ext <| (hz' (x+y)).2.unique ((hz' x).2.add (hz' y).2))
  have h : E.Equivar g :=
    fun m x => Subtype.ext <| (hz' (m • x)).2.unique ((hz' x).2.smul m)
  exact ⟨Point.Equivar.linear h, hz⟩
end

open scoped Classical in
/-- Homogenization as amplitude tends to infinity.
Junk unless `Often`. -/
def homogenize : A.tame →ₗ[E.R] B.tame :=
  if ok : Often A B f then ok.exists_map.choose else 0

variable {A B f}

lemma homogenize_tracks (ok : Often A B f) (x : A.tame) :
    Tracks A B f x (homogenize A B f x) := by
  unfold homogenize
  rw [dite_eq_left ok]
  exact ok.exists_map.choose_spec _

lemma Control.weaken {K : ℝ≥0} {c c' : ℝ≥0∞} (h : Control A B f K c) (le : c ≤ c') :
    Control A B f K c' := by
  intro r x a ha
  obtain ⟨h₁,h₂⟩ := h r x a ha
  exact ⟨h₁.trans (by gcongr), fun l hl => (h₂ l hl).trans (by gcongr)⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Banner
