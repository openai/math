module

public import OAI.NumberTheory.EllipticRank.Star.Twist.Shift
public import OAI.NumberTheory.EllipticRank.Star.Twist.Batch
public import OAI.NumberTheory.EllipticRank.Star.Twist.Stage
public import OAI.NumberTheory.RankCircuits.Modular.Padding

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor
open Pump Filter

local notation "PureK" => OAI.NumberTheory.RankCircuits.Modular.Pure
local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

variable {S X Y Z A D : Type} {C : Cut S}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z} {O : Layout S D}
variable {F : Fork C L} {v : A → Y → ℚ} {s : D → ℚ}

/-- Product per symbol. -/
def many (v : A → Y → ℚ) (n : ℕ) (u : Fin n → A) (y : Fin n → Y) := ∏ i, v (u i) (y i)

/-- Controlled tensor with label on wall. -/
def Signal.play (T : Signal C O s A) (v : A → Y → ℚ) :=
  tag s (fun d => v (T.msg d))

private theorem pack (T : Signal C O s A) (v : A → Y → ℚ) (q n : ℕ) (M : Layout S Y) :
    ∃ e : (Fin (q*n) → Y × D) ≃ ((Fin n → Fin q → Y) × (Fin n → Fin q → D)),
      ((M.prod O).pow (q*n)).Local (((M.pow q).pow n).prod ((O.pow q).pow n)) e ∧
        ∀ x, tpow (T.play v) (q*n) x =
          ((T.pow q).pow n).play (many (many v q) n) (e x) := by
  obtain ⟨e,h,g⟩ := repack_mul (M.prod O) (T.play v) q n
  let split : (Fin n → Fin q → Y × D) ≃ ((Fin n → Fin q → Y) × (Fin n → Fin q → D)) :=
    { toFun := fun x => (fun i j => (x i j).1, fun i j => (x i j).2)
      invFun := fun p i j => (p.1 i j,p.2 i j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e.trans split, fun s _ _ hx => ⟨fun i j => (h s hx i j).1,
    fun i j => (h s hx i j).2⟩, fun x => ?_⟩
  rw [g]
  conv_lhs => simp only [tpow_apply, Signal.play, tag, Finset.prod_mul_distrib]
  rfl

variable [Fintype S] [Fintype X]

/-- Decode twist to played product, given menu. -/
private theorem decode [Fintype D] {t : X → ℚ}
    (P : Stage F t M v) (T : Signal C O s A)
    {n : ℕ} (m : Menu P.jump n) (prec : ℕ) :
    Approx prec (P.height * n) n
      ((M.pow n).prod (O.pow n)) ((T.pow n).play (many v n))
      ((L.pow n).prod (O.pow n)) (twist F t ((T.pow n).map m.perm)) := by
  let out (d) := many v n ((T.pow n).msg d)
  let src d x := tpow t n (F.rotate (m.perm ((T.pow n).msg d)) x)
  let K (a : m.Code) (p : ((Fin n → Y) × (Fin n → X)) × (Fin n → D)) :=
    ∏ i, P.sign (((T.pow n).msg p.2) i) (m.left a i) *
      P.mat (m.left a i) (m.right a i) (p.1.1 i,p.1.2 i)
  refine route (t := out) (u := src) (T.pow n).bit C.root
    (fun (_ : Unit) d => m.pick ((T.pow n).msg d))
    (fun _ _ _ h => congrArg m.pick ((T.pow n).at_root _ _ h))
    (fun _ => K) ?_ ?_ ?_
  · intro _ a
    unfold K
    apply pure_prod
    intro i
    rw [← zero_add P.height]
    apply OAI.NumberTheory.RankCircuits.Modular.Pure.mul
    · refine pure_at (s := C.root) ?_ (fun _ => P.sign_small ..)
      intro p p' h
      dsimp only
      rw [(T.pow n).at_root _ _ h.2]
    · exact (P.pure (m.left a i) (m.right a i)).pull
        (M := ((M.pow n).prod (L.pow n)).prod (O.pow n)) (a := fun p => (p.1.1 i,p.1.2 i))
        (fun _ _ _ h => ⟨h.1.1 i,h.1.2 i⟩)
  · simpa using m.small
  · intro d _ y
    simp only [K, src, tpow_apply, ← Finset.prod_mul_distrib, Fintype.sum_unique]
    rw [P.run n ((T.pow n).msg d) _ _ _ (m.symbol _) (m.pair _)]
    exact sub_self (out d y) ▸ Error.zero

variable [Fintype D] [Fintype Z]

/-- Slot transfer. `size` budgets joint format; power count multiples of `l`. -/
private theorem slot [Fintype A] {t : X → ℚ} {u : Z → ℤ} {prec0 : ℕ}
    (P : Stage F t M v) (T : Signal C O s A)
    (G : Fork C N) (fix : G.Fixed (fun i => (u i : ℚ)))
    (Q : Book L t N u prec0) (hu : ∃ i, u i = 1)
    {size prec : ℕ} (hc : Fintype.card X * Fintype.card D ≤ 2 ^ size)
    (hp : prec + 1 + size + (P.height * Fintype.card S + 1) ≤ prec0) :
    ∃ k l, 0 < l ∧ ∀ᶠ b : ℕ in atTop,
      let n := l*b
      Approx (prec*n) (k*n) (n + 2*(Q.bits*n))
        ((M.pow n).prod (O.pow n)) ((T.pow n).play (many v n))
        ((N.pow n).prod (O.pow n)) (tmul (tpow (fun i => (u i : ℚ)) n) (tpow s n)) := by
  obtain ⟨l,hl,hm⟩ := batch P.jump
  obtain ⟨k,hk⟩ := shift Q hu F G fix
  refine ⟨P.height+k+size,l,hl,?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with b hm hb
  obtain ⟨m⟩ := hm
  intro n
  have hn : 0 < n := Nat.mul_pos hl hb
  let : Nonempty S := ⟨C.root⟩
  rw [add_mul, add_mul]
  refine (decode P T m _).trans ((hk n _).mono ?_ le_rfl le_rfl) ?_
  · refine le_trans ?_ (Nat.mul_le_mul_right n hp)
    simp only [add_mul]
    rw [mul_right_comm P.height n]
    omega
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← mul_pow, pow_mul _ size]
    exact Nat.pow_le_pow_left hc _

/-- **Transfer.** From single comparison with invariant supply
(independent page tensors), get one with labels on joint sites and
the demand replaced by the controlled tensors of an extraction Stage. -/
theorem transfer [Fintype A] [Finite Y] {t : X → ℚ} {u : Z → ℚ}
    (cmp : Comparison L t N u) (ht : ∀ x, Whole (t x)) (hu : ∀ z, Whole (u z))
    (unit : ∃ z, u z = 1)
    (P : Stage F t M v) (hv : ∀ a y, Whole (v a y))
    (T : Signal C O s A) (hs : ∃ d, s d = 1)
    (G : Fork C N) (fix : G.Fixed u) :
    Comparison (M.prod O) (T.play v) (N.prod O) (tmul u s) := by
  let : Nonempty S := ⟨C.root⟩
  have sw d : Whole (s d) := by simpa using (T.bit d).whole
  have un : ∃ z, tmul u s z = 1 := by
    obtain ⟨z,hz⟩ := unit
    obtain ⟨d,hd⟩ := hs
    exact ⟨(z,d), by simp [hz,hd]⟩
  refine Comparison.of_blocks (fun p => (hv _ _).mul (sw _)) un ?_
  obtain ⟨t',rfl⟩ : ∃ t' : X → ℤ, t = fun x => (t' x : ℚ) := by
    choose t' e using ht
    exact ⟨t',funext e⟩
  obtain ⟨u',rfl⟩ : ∃ u' : Z → ℤ, u = fun z => (u' z : ℚ) := by
    choose u' e using hu
    exact ⟨u',funext e⟩
  intro c hc
  let D₀ := Fintype.card X + Fintype.card D
  let r := c + 1 + D₀ + (P.height * Fintype.card S + 1)
  obtain ⟨q,hq,Q,hQ⟩ := ((eventually_ge_atTop (2*c)).and (punch cmp r (4*c))).exists
  have pq : 0 < q := by omega
  have uq : ∃ z, tpow u' q z = 1 := by
    obtain ⟨z,hz⟩ := unit
    change (u' z : ℚ) = 1 at hz
    norm_cast at hz
    exact ⟨fun _ => z, by simp [hz]⟩
  have size : Fintype.card (Fin q → X) * Fintype.card (Fin q → D) ≤ 2 ^ (D₀*q) := by
    rw [show D₀*q = Fintype.card X*q + Fintype.card D*q from add_mul .., pow_add]
    exact Nat.mul_le_mul (card_words _ _) (card_words _ _)
  have hp : c*q + 1 + D₀*q + (P.height*q * Fintype.card S + 1) ≤ r*q := by
    simp only [r,add_mul, mul_right_comm P.height q]
    omega
  obtain ⟨k,l,hl,batch⟩ := slot (P.pow q) (T.pow q) (G.pow q)
    (u := tpow u' q) (by rw [cast_tpow]; exact fix.pow q) Q uq size hp
  refine ⟨k,q*l,mul_pos pq hl,?_⟩
  filter_upwards [batch] with b hb
  let n := l*b
  dsimp only at hb
  rw [cast_tpow] at hb
  rw [mul_assoc q]
  obtain ⟨e,he,e₁⟩ := pack T v q n M
  obtain ⟨f,hf,f₁⟩ := pack T (fun _ => fun z => (u' z : ℚ)) q n N
  refine (hb.pull_eq (u' := tpow (tmul (fun z => (u' z : ℚ)) s) (q*n)) e he f hf e₁ f₁).mono
    (by rw [mul_assoc]) ?_ ?_
  · exact Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left n pq)
  · apply (Nat.le_div_iff_mul_le hc).mpr
    change (n + 2*(Q.bits*n))*c ≤ q*n
    have h : c + 2*(c*Q.bits) ≤ q := by
      rw [mul_assoc] at hQ
      omega
    rw [show (n + 2*(Q.bits*n))*c = (c + 2*(c*Q.bits))*n by ring]
    exact Nat.mul_le_mul_right n h

end Twist
end OAI.NumberTheory.EllipticRank.Star
