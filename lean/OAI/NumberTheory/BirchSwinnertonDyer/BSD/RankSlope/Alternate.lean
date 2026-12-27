module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope.Word
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope

variable {X Y : Type*}

namespace Average

/-- Like δ, with coefficient allowed to depend on the removed letter. -/
def weight (a : X → List X → ℚ) : List X → ℚ
  | [] => 0
  | x :: w => a x w - weight (fun y u ↦ a y (x :: u)) w

section
variable (a b : X → List X → ℚ)

@[simp] lemma weight_nil : weight a [] = 0 := by rw [weight]

lemma weight_cons (x : X) (w : List X) :
    weight a (x :: w) = a x w - weight (fun y u ↦ a y (x :: u)) w := by rw [weight]

lemma weight_const (f : List X → ℚ) (w : List X) : weight (fun _ ↦ f) w = δ f w := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih => rw [weight_cons, δ_cons, ih]

lemma weight_sub (w : List X) :
    weight (fun y u ↦ a y u - b y u) w = weight a w - weight b w := by
  induction w generalizing a b with
  | nil => simp
  | cons x w ih =>
    rw [weight_cons, weight_cons, weight_cons, ih]; ring

lemma weight_neg (w : List X) :
    weight (fun y u ↦ -a y u) w = -weight a w := by
  simpa [weight_const] using weight_sub (fun _ _ ↦ 0) a w

lemma weight_map (e : Y → X) (w : List Y) :
    weight a (w.map e) = weight (fun y u ↦ a (e y) (u.map e)) w := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih => rw [List.map_cons, weight_cons, weight_cons, ih]; rfl

lemma weight_congr {a b : X → List X → ℚ} {w : List X}
    (h : ∀ x u, (x :: u).Perm w → a x u = b x u) : weight a w = weight b w := by
  induction w generalizing a b with
  | nil => simp
  | cons x w ih =>
    rw [weight_cons, weight_cons, h _ _ (.refl _)]
    exact congrArg _ (ih fun y u p ↦ h _ _ ((List.Perm.swap ..).trans (p.cons x)))

lemma weight_δ (w : List X) :
    weight (fun x ↦ δ (a x)) w = -δ (weight a) w := by
  induction w generalizing a with
  | nil => simp
  | cons x w ih =>
    simp only [weight_cons, δ_cons]
    rw [weight_sub, δ_sub, ih]
    ring

lemma weight_alt (h : ∀ x, Altern (a x)) : Altern (weight a) := by
  intro l x y r
  induction l generalizing a with
  | nil =>
    simp only [List.nil_append, weight_cons]
    have e : (fun z u ↦ a z (x :: y :: u)) = fun z u ↦ -a z (y :: x :: u) :=
      funext fun z ↦ funext ((h z).swap x y)
    rw [e, weight_neg]; ring
  | cons t l ih =>
    simp only [List.cons_append, weight_cons]
    rw [h t l x y, ih _ (fun z ↦ (h z).cons t)]
    ring

lemma weight_length {f : List X → ℚ} (h : Altern f) (w : List X) :
    weight (fun x u ↦ f (x :: u)) w = w.length * f w := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    have e : (fun y u ↦ f (y :: x :: u)) = _ := funext fun y ↦ funext (h.swap y x)
    rw [weight_cons, e, weight_neg, ih (h.cons x)]
    simp; ring
end

/-- Signed average restricted to words of length `n`. -/
def seq : ℕ → (List X → ℚ) → List X → ℚ
  | 0, f => fun w ↦ if w.length = 0 then f [] else 0
  | n+1, f => fun w ↦ ((↑n : ℚ)+1)⁻¹ * weight (fun x ↦ seq n (fun u ↦ f (x :: u))) w

section
variable (f g : List X → ℚ)

lemma seq_sub (n : ℕ) (w : List X) :
    seq n (fun u ↦ f u - g u) w = seq n f w - seq n g w := by
  induction n generalizing f g w with
  | zero => simp only [seq]; split <;> simp
  | succ n ih =>
    simp only [seq]
    conv_lhs =>
      arg 2; arg 1; ext x u
      rw [ih]
    rw [weight_sub]; ring

lemma seq_map (n : ℕ) (e : Y → X) (w : List Y) :
    seq n f (w.map e) = seq n (fun u ↦ f (u.map e)) w := by
  induction n generalizing f w with
  | zero => simp [seq]
  | succ n ih => simp [seq, weight_map, ih]

lemma seq_congr (n : ℕ) {f g : List X → ℚ} {w : List X} (h : ∀ u, u.Perm w → f u = g u) :
    seq n f w = seq n g w := by
  induction n generalizing f g w with
  | zero => cases w with
    | nil => simp [seq, h [] (.refl _)]
    | cons => simp [seq]
  | succ n ih =>
    simp only [seq]
    exact congrArg _ (weight_congr fun x u p ↦ ih fun v q ↦ h _ ((q.cons x).trans p))

lemma seq_alt (n : ℕ) : Altern (seq n f) := by
  induction n generalizing f with
  | zero =>
    intro l x y r
    simp [seq]
  | succ n ih =>
    rw [seq]
    exact Altern.mul (weight_alt _ fun _ ↦ ih _) _
end

end Average

open Average

/-- The alternating projector on word cochains. -/
def alt (f : List X → ℚ) (w : List X) : ℚ := seq w.length f w

section
variable (f g : List X → ℚ)

@[simp] lemma alt_nil : alt f [] = f [] := by simp [alt, seq]

lemma alt_sub (w : List X) :
    alt (fun u ↦ f u - g u) w = alt f w - alt g w := seq_sub ..

lemma alt_map (e : Y → X) (w : List Y) :
    alt f (w.map e) = alt (fun u ↦ f (u.map e)) w := by simp [alt, seq_map]

lemma alt_congr {f g : List X → ℚ} {w : List X} (h : ∀ u, u.Perm w → f u = g u) :
    alt f w = alt g w := seq_congr _ h

lemma altern_alt : Altern (alt f) := by
  intro l x y r
  simpa [alt] using seq_alt f (l ++ x :: y :: r).length l x y r

lemma alt_eqn (w : List X) :
    weight (fun x ↦ alt (fun u ↦ f (x :: u))) w = w.length * alt f w := by
  cases w with
  | nil => simp
  | cons x w =>
    simp only [alt, List.length_cons, seq, Nat.cast_add, Nat.cast_one]
    have h : (↑w.length:ℚ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero w.length)
    rw [mul_inv_cancel_left₀ h]
    apply weight_congr; intro y u p
    have el : u.length = w.length := by simpa using p.length_eq
    simp [alt, el]

lemma Altern.fixed {f : List X → ℚ} (h : Altern f) (w : List X) : alt f w = f w := by
  induction n : w.length generalizing f w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp n
    simp [this]
  | succ n' ih =>
    have hn : (w.length : ℚ) ≠ 0 := by rw [n]; exact_mod_cast Nat.succ_ne_zero n'
    apply mul_left_cancel₀ hn
    rw [← alt_eqn, ← weight_length h]
    apply weight_congr
    intro x u p
    exact ih (h.cons x) u (by simpa [n] using p.length_eq)

lemma alt_δ (w : List X) : alt (δ f) w = δ (alt f) w := by
  induction n : w.length generalizing f w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp n
    simp [this]
  | succ n' ih =>
    have hn : (w.length : ℚ) ≠ 0 := by rw [n]; exact_mod_cast Nat.succ_ne_zero n'
    apply mul_left_cancel₀ hn
    rw [← alt_eqn]
    trans weight (fun x u ↦ alt f u - δ (alt (fun v ↦ f (x :: v))) u) w
    · apply weight_congr
      intro x u p
      simp only [δ_cons, alt_sub]
      rw [ih _ u (by simpa [n] using p.length_eq)]
    rw [weight_sub, weight_const, weight_δ]
    have e : δ (weight (fun x ↦ alt (fun u ↦ f (x :: u)))) w = ↑n' * δ (alt f) w := by
      rw [← δ_mul]
      exact δ_congr fun u h ↦ by rw [alt_eqn, show u.length = n' by have := h.length; omega]
    rw [e, n, Nat.cast_succ]; ring
end

namespace Average

/-- Recursive acyclic-carrier homotopy, evaluated in degree n. -/
def hom : ℕ → (List X → ℚ) → List X → ℚ
  | 0, _, _ => 0
  | _+1, _, [] => 0
  | n+1, f, x :: w =>
    let g := fun u ↦ f (x :: u)
    g (x :: w) - alt g (x :: w) - δ (hom n g) (x :: w)

variable (f g : List X → ℚ)

lemma hom_sub (n : ℕ) (w : List X) :
    hom n (fun u ↦ f u - g u) w = hom n f w - hom n g w := by
  induction n generalizing f g w with
  | zero => simp [hom]
  | succ n ih =>
    cases w with
    | nil => simp [hom]
    | cons x w =>
      have t := fun a b ↦ funext (ih a b)
      simp only [hom, alt_sub]
      rw [t, δ_sub]; ring

lemma hom_map (n : ℕ) (e : Y → X) (w : List Y) :
    hom n f (w.map e) = hom n (fun u ↦ f (u.map e)) w := by
  induction n generalizing f w with
  | zero => simp [hom]
  | succ n ih =>
    cases w with
    | nil => simp [hom]
    | cons y w =>
      simp only [List.map_cons, hom]
      rw [← List.map_cons, alt_map, δ_map]
      simp [ih]

lemma hom_zero (n : ℕ) (w : List X)
    (h : ∀ u, u ⊆ w → u.length = w.length + 1 → f u = 0) :
    hom n f w = 0 := by
  induction n generalizing f w with
  | zero => simp [hom]
  | succ n ih =>
    cases w with
    | nil => simp [hom]
    | cons x w =>
      have h' : ∀ u : List X, u ⊆ x :: w → u.length = (x :: w).length → f (x :: u) = 0 :=
        fun u s l ↦ h _ (List.cons_subset.mpr ⟨List.mem_cons_self,s⟩) (by simp [l])
      simp only [hom]
      rw [h' _ (fun _ h ↦ h) rfl,
        alt_congr (g := fun _ ↦ 0) (fun u p ↦ h' u p.subset p.length_eq),
        Altern.zero.fixed, sub_zero, δ_eq_zero, sub_zero]
      intro u face
      exact ih _ u (fun v s l ↦ h' v (fun _ hx ↦ face.subset (s hx)) (l.trans face.length))

lemma hom_δ (n : ℕ) (w : List X) (l : w.length = n) :
    hom n (δ f) w = f w - alt f w - δ (hom (n-1) f) w := by
  induction n generalizing f w with
  | zero => simp [List.length_eq_zero_iff.mp l, hom]
  | succ n ih =>
    cases w with
    | nil => simp at l
    | cons x w =>
      let f' := fun u ↦ f (x :: u)
      have e : δ (hom n (δ f')) (x :: w) = δ f' (x :: w) - δ (alt f') (x :: w) := by
        rw [δ_congr (fun u hu ↦ ih f' u (by have := hu.length; omega)),
            δ_sub, δ_sub, δ_square, sub_zero]
      have t : (fun u ↦ δ f (x :: u)) = (fun u ↦ f u - δ f' u) := funext (δ_cons f x)
      rw [hom]
      rw [t]
      dsimp only
      rw [alt_sub, alt_δ, funext (hom_sub f (δ f') n), δ_sub, e, Nat.succ_sub_one]
      ring

end Average

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.RankSlope
