module

public import OAI.NumberTheory.RankCircuits.Modular.Approx

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open Filter
open scoped Classical

variable {A M B : Type}

/-- Menu of left/right masks. For any word, some menu entry and some
lane permutation match symbols while transporting masks by prescribed
symbol-wise bijections. -/
structure Menu (τ : A → Equiv.Perm M) (n : ℕ) where
  Code : Type
  [fin : Fintype Code]
  small : Fintype.card Code ≤ 2 ^ n
  left : Code → Fin n → M
  right : Code → Fin n → M
  pick : (Fin n → A) → Code
  perm : (Fin n → A) → Equiv.Perm (Fin n)
  symbol (u : Fin n → A) (i) : u (perm u i) = u i
  pair (u i) : right (pick u) (perm u i) = τ (u i) (left (pick u) i)

attribute [instance] Menu.fin

private theorem groupBlocks [Fintype A] [Fintype B]
    (u : B → A) (M : Type) [Fintype M] [Nonempty M] :
    ∃ (G R : Type) (_ : Fintype R) (e : ((G × M) ⊕ R) ≃ B) (word : G → A),
      Fintype.card R ≤ Fintype.card A * Fintype.card M ∧
        ∀ g m, u (e (.inl (g,m))) = word g := by
  let c (a : A) := Fintype.card {b // u b = a}
  let k := Fintype.card M
  have hk : 0 < k := Fintype.card_pos
  let G a := Fin (c a / k)
  let R a := Fin (c a % k)
  let split (a) : ((G a × M) ⊕ R a) ≃ {b // u b = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        mul_comm, add_comm]
      exact Nat.mod_add_div ..)
  refine ⟨Sigma G, Sigma R, inferInstance,
    (Equiv.sumCongr (Equiv.sigmaProdDistrib G M) (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans
    ((Equiv.sigmaCongrRight split).trans (Equiv.sigmaFiberEquiv u))),
    Sigma.fst, ?_, ?_⟩
  · rw [Fintype.card_sigma, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => by
      rw [Fintype.card_fin]
      exact (Nat.mod_lt _ hk).le
  · rintro ⟨a,g⟩ m
    exact (split a (.inl (g,m))).property

section Matching

variable [Fintype B]

private abbrev Off (base : B → Option M) := {b // base b = none}

private abbrev Base (B M : Type) [Fintype B] (k : ℕ) :=
  {base : B → Option M // Fintype.card (Off base) ≤ k}

private abbrev Bundle (B J M : Type) [Fintype B] (k : ℕ) :=
  (b : Base B M k) × (Off b.val → J → M)

variable {J : Type} {k : ℕ}

private def leftMask (m : M) (c : Bundle B J M k) (p : J × B) : M :=
  (c.1.val p.2).getD m

private def rightMask (m : M) (c : Bundle B J M k) (p : J × B) : M :=
  if h : c.1.val p.2 = none then c.2 ⟨_,h⟩ p.1 else leftMask m c p

variable [Fintype J] [Fintype M] [Nonempty M]
variable [DecidableEq J]

private theorem matchBlocks [Fintype A] (τ : A → Equiv.Perm M) (m : M)
    (u : J × B → A) (hk : Fintype.card (J → A) * Fintype.card M ≤ k) :
    ∃ (c : Bundle B J M k) (σ : Equiv.Perm (J × B)), ∀ p,
      u (σ p) = u p ∧ rightMask m c (σ p) = τ (u p) (leftMask m c p) := by
  obtain ⟨G,R,_,e,w,hc,he⟩ := groupBlocks (fun b j => u (j,b)) M
  have hw j g x : u (j,e (.inl (g,x))) = w g j := congrFun (he g x) j
  let base (b : B) := Sum.elim (fun p : G × M => some p.2) (fun _ => none) (e.symm b)
  have l g x : base (e (.inl (g,x))) = some x := by simp [base]
  have r y : base (e (.inr y)) = none := by simp [base]
  have hbase : Fintype.card (Off base) ≤ k := by
    refine le_trans (Fintype.card_le_of_surjective
      (fun y : R => (⟨_,r y⟩ : Off base)) ?_) (hc.trans hk)
    rintro ⟨b,hb⟩
    obtain ⟨(⟨g,x⟩|y),rfl⟩ := e.surjective b
    · rw [l] at hb; cases hb
    · exact ⟨y,rfl⟩
  let c : Bundle B J M k :=
    ⟨⟨base,hbase⟩, fun b j => τ (u (j,b.val)) m⟩
  let bperm j : Equiv.Perm ((G × M) ⊕ R) :=
    Equiv.sumCongr ((Equiv.refl _).prodShear (fun g => τ (w g j))) (Equiv.refl _)
  refine ⟨c, (Equiv.refl _).prodShear (fun j => e.symm.trans ((bperm j).trans e)), ?_⟩
  rintro ⟨j,b⟩
  obtain ⟨(⟨g,x⟩|y),rfl⟩ := e.surjective b
  · simp [Equiv.prodShear_apply, bperm, hw, leftMask, rightMask, c, l]
  · simp [Equiv.prodShear_apply, bperm, leftMask, rightMask, c, r]

private theorem count :
    Fintype.card (Bundle B J M k) ≤
      Fintype.card (Option M) ^ Fintype.card B * (Fintype.card (J → M)) ^ k := by
  rw [Fintype.card_sigma]
  have hc : Fintype.card (Base B M k) ≤ _ := Fintype.card_subtype_le _
  rw [Fintype.card_fun] at hc
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Fintype.card_fun]
  exact pow_le_pow_right₀ Fintype.card_pos b.property

private theorem of_blocks [Fintype A] (τ : A → Equiv.Perm M)
    {n : ℕ} (e : J × B ≃ Fin n)
    (hk : Fintype.card (J → A) * Fintype.card M ≤ k)
    (small : Fintype.card (Option M) ^ Fintype.card B * (Fintype.card (J → M)) ^ k ≤ 2 ^ n) :
    Nonempty (Menu τ n) := by
  let m : M := Classical.ofNonempty
  choose pick σ h using fun (u : Fin n → A) =>
    matchBlocks τ m (u ∘ e) (k := k) hk
  refine ⟨{
    Code := Bundle B J M k
    small := count.trans small
    left := fun c i => leftMask m c (e.symm i)
    right := fun c i => rightMask m c (e.symm i)
    pick := pick
    perm := fun u => e.symm.trans ((σ u).trans e)
    symbol := ?_
    pair := ?_
  }⟩
  · intro u i
    simpa using (h u (e.symm i)).1
  · intro u i
    simpa using (h u (e.symm i)).2

end Matching

theorem batch [Fintype A] [Fintype M] [Nonempty M] (τ : A → Equiv.Perm M) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ b : ℕ in atTop, Nonempty (Menu τ (l*b)) := by
  let d := Fintype.card (Option M)
  let l := d + 1
  let k := Fintype.card (Fin l → A) * Fintype.card M
  refine ⟨l, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop ((Fintype.card (Fin l → M)) ^ k)] with b hb
  let e : Fin l × Fin b ≃ Fin (l*b) := Fintype.equivOfCardEq (by simp)
  apply of_blocks τ e (k := k) le_rfl
  rw [Fintype.card_fin, show l*b = d*b+b by simp [l,add_mul], pow_add, pow_mul _ d]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le _)
    (hb.trans (Nat.lt_two_pow_self).le)

end Twist
end OAI.NumberTheory.EllipticRank.Star
