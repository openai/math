module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Signed

/-!
# Ordered products with Koszul signs

We need to shuffle arithmetic classes, each homogeneous and
bearing its own twist. To simplify this we work here with an
unstructured monoid, no grading or addition required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Equiv

namespace BSD.P6.Spray

open Esis.Edge

namespace Drum

variable {n m : ℕ} {G H : Type*} [Monoid G] [Monoid H]

/-- Ordered product. -/
def beat (f : Fin n → G) := (List.ofFn f).prod

@[simp] lemma beat_zero (f : Fin 0 → G) : beat f = 1 := by
  simp [beat]

lemma beat_succ (f : Fin (n+1) → G) : beat f = f 0 * beat (fun i => f i.succ) := by
  rw [beat,List.ofFn_succ,List.prod_cons]; rfl

lemma beat_map (f : Fin n → G) (φ : G → H) (h₁ : φ 1 = 1)
    (h₂ : ∀ a b, φ (a*b) = φ a * φ b) :
    φ (beat f) = beat (fun i => φ (f i)) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [beat_succ,h₂,ih,beat_succ]

variable (pulse : ℤˣ → G → G)
variable (one : ∀ x, pulse 1 x = x)
variable (mul : ∀ a b x, pulse (a*b) x = pulse a (pulse b x))
variable (join : ∀ a b x y, pulse (a*b) (x*y) = pulse a x * pulse b y)

include one join

lemma beat_pulse (a : Fin n → ℤˣ) (f : Fin n → G) :
    beat (fun i => pulse (a i) (f i)) = pulse (∏ i, a i) (beat f) := by
  induction n with
  | zero => simp [one]
  | succ n ih => rw [beat_succ,Fin.prod_univ_succ,beat_succ,join,ih]

private lemma switch (i : Fin n) (f : Fin (n+1) → G)
    (h : ∀ j k, f j * f k = pulse (-1) (f k * f j)) :
    beat (fun j => f (swap i.castSucc i.succ j)) = pulse (-1) (beat f) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [beat_succ,beat_succ,beat_succ f,beat_succ (fun i => f i.succ),
        Fin.castSucc_zero, swap_apply_left, swap_apply_right]
      have stay (i : Fin n) :
          swap 0 (Fin.succ 0) i.succ.succ = i.succ.succ :=
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))
      simp only [stay]
      rw [← mul_assoc, h, ← mul_assoc (f 0)]
      simpa only [mul_one,one] using (join (-1) 1 (f 0 * f (Fin.succ 0))
        (beat fun i : Fin n => f i.succ.succ)).symm
    | succ i =>
      rw [beat_succ,beat_succ f, show i.succ.castSucc = i.castSucc.succ by rfl,
        swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm]
      simp only [← (Fin.succ_injective _).map_swap]
      rw [ih i (fun j => f j.succ) (fun _ _ => h _ _)]
      simpa only [one_mul,one] using (join 1 (-1) (f 0) (beat fun j => f j.succ)).symm

include mul

lemma beat_perm (σ : Perm (Fin n)) (f : Fin n → G)
    (h : ∀ j k, f j * f k = pulse (-1) (f k * f j)) :
    beat (fun i => f (σ i)) = pulse σ.sign (beat f) := by
  cases n with
  | zero => simp [Subsingleton.elim σ 1, one]
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hσ using Submonoid.closure_induction generalizing f with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [Perm.sign_swap (ne_of_lt i.castSucc_lt_succ)]
      exact switch pulse one join i f h
    | one => simp [one]
    | mul x y _ _ hx hy =>
      simp only [Perm.mul_apply]
      rw [hy (fun i => f (x i)) (fun _ _ => h _ _),hx f h,← mul,map_mul,mul_comm]

/-- Signed equivariance of the ordered product. -/
lemma beat_turn (σ : Signed n) (f : Fin n → G)
    (h : ∀ j k, f j * f k = pulse (-1) (f k * f j)) :
    beat (fun i => pulse (σ.sgn i) (f (σ.perm i))) = pulse σ.sign (beat f) := by
  rw [beat_pulse pulse one join,beat_perm pulse one mul join _ f h,
    ← mul,Signed.sign_apply,mul_comm]

end Drum

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
