module

public import OAI.Geometry.Langlands.EF.Template.Digit
public import OAI.Geometry.Langlands.EF.Template.Layer

/-!
From dyadic approximate comparisons to exact packets.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

variable {V D S I : Type} {p : D → Bool → V} {q : S → Bool → V} {x : D → ℕ} {y : I → S → ℕ}
    {n P K U : ℕ}

/-- Normalized data for a single approximate tensor relation after unpacking the
supply-side direct sum and normalizing widths. -/
structure Sketch (p : D → Bool → V) (q : S → Bool → V)
    (x : D → ℕ) (y : I → S → ℕ) (n P K : ℕ) where
  Index : Type
  [finite : Finite Index]
  few : Nat.card Index ≤ 2 ^ (n / K)
  choice : Index → Fin n → I
  coeff : Index → ℚ
  gates (i : Index) : Gates p q x (fun e => ∑ j, y (choice i j) e)
  approx (a : Pegs x) : ∃ z : ℤ,
    |(wireId a : ℚ) - (∑ᶠ i, coeff i * (gates i).value a) - 2 ^ (P * n) * z| ≤
      2 ^ (-(↑(P * n) : ℤ))

attribute [instance] Sketch.finite

variable [Finite V] [Finite D] [Finite S]

private def Sketch.width (s : Sketch p q x y n P K) (i : s.Index) (e : S) : ℕ :=
  ∑ j, y (s.choice i j) e

omit [Finite V] [Finite D] in
private theorem Sketch.width_le (s : Sketch p q x y n P K)
    (h : ∀ i, (∑ᶠ e, y i e) ≤ U) (i : s.Index) :
    (∑ᶠ e, s.width i e) ≤ U * n := by
  let := Fintype.ofFinite S
  simp only [Sketch.width, finsum_eq_sum_of_fintype] at h ⊢
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, U := Finset.sum_le_sum fun _ _ => h _
    _ = _ := by simp [mul_comm]

omit [Finite D] in
private theorem Sketch.cost (s : Sketch p q x y n P K)
    (h : ∀ i, (∑ᶠ e, y i e) ≤ U) (hn : 2 ≤ n) (a : Pegs x) [Fintype s.Index] :
    2 + 2 * ∑ i, |(s.gates i).value a| ≤ 2 ^ ((U + 2) * n) := by
  have hsum : ∑ i, |(s.gates i).value a| ≤ 2 ^ (U * n + n) := calc
    _ ≤ ∑ _ : s.Index, (2 : ℤ) ^ (U * n) := Finset.sum_le_sum fun i _ =>
      ((s.gates i).abs_value_le a).trans (pow_le_pow_right₀ (by decide) (s.width_le h i))
    _ = (Nat.card s.Index : ℤ) * 2 ^ (U * n) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [mul_comm, pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : Nat.card s.Index ≤ 2 ^ n :=
        s.few.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self n K))
      exact_mod_cast this
  calc
    _ ≤ (2 : ℤ) ^ (U * n + n + 2) := by
      have : 1 ≤ (2 : ℤ) ^ (U * n + n) := one_le_pow₀ (by decide)
      rw [pow_add]
      linarith
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by rw [add_mul]; omega)

variable {L : Set S}

omit [Finite D] in
private theorem Sketch.good (s : Sketch p q x y n P K)
    (ne : L.Nonempty) (link : Linked q L)
    (h : ∀ i, (∑ᶠ e, y i e) ≤ U) (C : ℕ) (hC : U + 1 ≤ C)
    (k : ℤ) (hk : k.natAbs < P * n) [Fintype s.Index] :
    Layer p q (Bounds L y C P K n k)
      (fun a => ∑ i, digit (s.coeff i) k * (s.gates i).value a) := by
  have : Nonempty V := ⟨q ne.choose false⟩
  refine layer_sum ne link _ s.width _ (fun i => ?_) _ s.few ?_
  · exact Shapes.scale (p := p) (q := q) (y := s.width i)
      ⟨s.gates i, fun _ => rfl⟩ _ (abs_digit ..)
  · intro i z h1 h2
    have le (e) : z e ≤ s.width i e + n / K := by
      by_cases he : e ∈ L
      · rw [h1 e he]; omega
      · rw [h2 e he]; exact Nat.le_add_right ..
    refine ⟨hk.le, fun _ => ⟨s.choice i, le, fun e he => (h2 e he).le⟩,
      fun e => ?_, fun he => (hk.ne he).elim⟩
    let := Fintype.ofFinite S
    have hw : s.width i e ≤ U * n := le_trans (by
      rw [finsum_eq_sum_of_fintype]
      exact Finset.single_le_sum (by intros; omega) (Finset.mem_univ e)) (s.width_le h i)
    calc
      _ ≤ s.width i e + n / K := le e
      _ ≤ (U + 1) * n := by rw [add_mul, one_mul]; exact Nat.add_le_add hw (Nat.div_le_self ..)
      _ ≤ _ := Nat.mul_le_mul_right n hC

private theorem bad
    (ne : L.Nonempty) (link : Linked q L)
    (C U : ℕ) (hc : 2 * (∑ᶠ e, x e) + (U + 2) * n ≤ C * n)
    (t : Pegs x → ℤ) (ht : ∀ a, |t a| ≤ 2 ^ ((U + 2) * n))
    (k : ℤ) (hk : k.natAbs = P * n) :
    Layer p q (Bounds L y C P K n k) t := by
  classical
  let z e := if e ∈ L then C * n else 0
  have hs : Shapes p q z t := dense ne link _ (by intro e he; simpa [z, he] using hc) t ht
  exact hs.single ⟨hk.le, fun h => (h.ne hk).elim, by
    intro e; dsimp [z]; split <;> omega, by intro _ e he; simp [z, he]⟩

theorem Sketch.resolve (s : Sketch p q x y n P K)
    (ne : L.Nonempty) (link : Linked q L)
    (h : ∀ i, (∑ᶠ e, y i e) ≤ U) (hn : 2 ≤ n) (hp : 0 < P)
    (D₀ : ℕ) (dx : (∑ᶠ e, x e) ≤ D₀ * n) :
    ∃ t : Packet p q x, ∀ r ∈ t.records, Bounds L y (2 * D₀ + U + 2) P K n r.1 r.2 := by
  let := Fintype.ofFinite s.Index
  let M := P * n
  have hm : 0 < M := Nat.mul_pos hp (by omega)
  have ne' : (M : ℤ) ≠ -(M : ℤ) := by omega
  choose z hz using s.approx
  simp only [finsum_eq_sum_of_fintype] at hz
  choose lo hi hl hh he using fun a =>
    ends M hm s.coeff (fun i => (s.gates i).value a) (wireId a)
      (by rw [wireId]; split <;> simp) (z a) (hz a)
  let t (k : ℤ) : Pegs x → ℤ :=
    if k = -(M : ℤ) then lo
    else if k = M then hi
    else fun a => ∑ i, digit (s.coeff i) k * (s.gates i).value a
  apply assemble _ (insert (-(M : ℤ)) (insert (M : ℤ) (Finset.Ioo (-(M : ℤ)) M))) t
  · have hc : 2 * (∑ᶠ e, x e) + (U + 2) * n ≤ (2 * D₀ + U + 2) * n := by
      rw [add_assoc (2 * D₀), add_mul (2 * D₀), mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ dx) _
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_Ioo] at hk
    dsimp only [t]
    split
    · subst k
      exact bad ne link _ _ hc _ (fun a => (hl a).trans (s.cost h hn a)) _ (by omega)
    split
    · subst k
      exact bad ne link _ _ hc _ (fun a => (hh a).trans (s.cost h hn a)) _ (by omega)
    · exact s.good ne link h _ (by omega) _ (by change k.natAbs < M; omega)
  · intro a
    rw [Finset.sum_insert (by simp [Ne.symm ne']), Finset.sum_insert (by simp)]
    rw [show t (- (M : ℤ)) = lo by simp [t], show t M = hi by simp [t, ne'], zpow_natCast]
    rw [he, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k hk => ?_
    rcases Finset.mem_Ioo.mp hk with ⟨hk₁, hk₂⟩
    simp [t, Ne.symm hk₁.ne, hk₂.ne]

end OAI.Geometry.Langlands.EF.Template
