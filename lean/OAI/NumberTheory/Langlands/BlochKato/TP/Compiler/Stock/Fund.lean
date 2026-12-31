module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.House

import Mathlib.Tactic.Linarith

/-!
# Criteria guaranteeing powered payments
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

namespace Speed
variable (g : Speed)

/-- Driver count (before a possible correction). -/
def drive : ℝ := (2*g.H+1)*g.spend

/-- Pay rate for a letter. -/
def charge : ℝ := g.H*(g.H*g.degree + g.degree)

/-- Degree penalty. -/
def penalty : ℝ := g.drive * (g.N:ℝ)^10

lemma drive_pos : 0 < g.drive :=
  mul_pos (add_pos (mul_pos (by norm_num) g.H_pos) zero_lt_one) g.spend_pos

lemma charge_pos : 0 < g.charge :=
  mul_pos g.H_pos (add_pos (mul_pos g.H_pos g.degree_pos) g.degree_pos)

lemma penalty_pos : 0 < g.penalty :=
  mul_pos g.drive_pos (pow_pos g.N_pos' _)

end Speed

variable {ι R : Type} [CommRing R] (g : Speed) (r : Reactor ι R g.N)

/-- A wallet usable to derive powered certificates. -/
structure Managed (W : Purse ι R) : Prop where
  base : ∃ G : Finset R, G.card ≤ g.drive ∧ (∀ y ∈ G, Small g r y) ∧
    (free g r G).Step W (count g.penalty)
  cap : W ≤ cap g r

/-- This actor has a managed payment up to a zero-shift correction. -/
def Funded (x : R) (b : Box ι) : Prop :=
  ∃ W, Managed g r W ∧
    ∃ y c t, W.has y (b,g.charge,t) ∧ r.shift c 0 ∧ x = y*c

lemma managed_empty : Managed g r (free g r ∅) :=
  ⟨⟨∅,by simpa using g.drive_pos.le,by simp,
    (Wallet.Step.refl _).mono (count_mono g.penalty_pos.le)⟩,
    free_cap _ _ _ (by simp)⟩

lemma funded_zero (b : Box ι) : Funded g r 0 b :=
  ⟨_,managed_empty _ _,0,1,0,Wallet.zero ..,r.laws.one,(zero_mul _).symm⟩

lemma funded_small {x : R} (hx : r.shift x 0) : Funded g r x 0 :=
  ⟨_,managed_empty _ _,1,x,0,Wallet.mono _ (Wallet.one _)
    (count_mono g.charge_pos.le),hx,(one_mul _).symm⟩

variable {g r} {x : R} {b b' : Box ι}

lemma Funded.mono (h : Funded g r x b) (hb : b ≤ b') : Funded g r x b' := by
  obtain ⟨W,m,y,c,t,hy,hc,h⟩ := h
  exact ⟨W,m,y,c,t,W.mono hy ⟨hb,le_rfl⟩,hc,h⟩

lemma Funded.shift (h : Funded g r x b) :
    r.shift x (b + pad (g.charge * g.err)) := by
  obtain ⟨W,m,y,c,t,hy,hc,rfl⟩ := h
  simpa only [add_zero] using r.laws.mul (m.cap hy).1 hc

lemma Funded.powers (h : Funded g r x b) :
    ∃ G : Finset R, G.card ≤ g.drive+1 ∧ (∀ y ∈ G, Small g r y) ∧
      ∀ k : ℕ, ∃ t, (free g r G).has (x^k)
        (k • b,k*(g.charge+1)+g.penalty,t) := by
  classical
  obtain ⟨W,m,y,c,t,hy,hc,rfl⟩ := h
  obtain ⟨G,hG,small,step⟩ := m.base
  refine ⟨insert c G,?_,?_,?_⟩
  · apply le_trans _ (add_le_add hG le_rfl)
    exact_mod_cast Finset.card_insert_le ..
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact small_of_zero _ _ hc
    · exact small _ hz
  · intro k
    refine ⟨k • t,?_⟩
    rw [mul_pow]
    have p := free_mono _ _ (Finset.subset_insert c G) (step.cover (W.pow hy k))
    have q := Wallet.pow _ (driver_free g r _ _ (Finset.mem_insert_self c G)) k
    have pq := Wallet.mul _ p q
    rw [add_right_comm, ← nsmul_add] at pq
    simpa [count,nsmul_eq_mul] using pq

variable {M : ℕ} {P Q : Goal ι R} {u v : ℝ}

/-- Running one program, then a second which we may need to repeat. -/
lemma practice
    (hM : (M:ℝ) ≤ (g.N:ℝ)^10)
    (h : (house g r M).Earn u ⊤ P.plain)
    (k : (house g r M).Earn v P Q)
    (hv : u + v ≤ g.drive) :
    ∃ W, Managed g r W ∧ P false W ∧ Q false W ∧
      ∀ U, W ≤ U → P true U →
        ∃ U', U.Step U' (debt (v * (g.pulse:ℝ))) ∧ Q true U' := by
  classical
  obtain ⟨G,hG,gs,h⟩ := h
  obtain ⟨J,hJ,js,k⟩ := k
  have small : ∀ x ∈ G ∪ J, Small g r x :=
    fun x hx => (Finset.mem_union.mp hx).elim (gs x) (js x)
  have hb := base_free g r M (G ∪ J)
  have hc := free_cap g r (G ∪ J) small
  have hi := driver_free g r (G ∪ J)
  obtain ⟨V,sV,cV,hp,_⟩ := h _ hb hc
    (fun x hx => hi _ (Finset.mem_union_left _ hx)) trivial
  obtain ⟨W,sW,cW,hq,rel⟩ := k _ (hb.trans sV.inc) cV
    (fun x hx => sV.inc (hi _ (Finset.mem_union_right _ hx))) hp
  refine ⟨W,⟨⟨G∪J,?_,small,?_⟩,cW⟩,P.keep hp sW.inc,hq,rel⟩
  · apply le_trans _ ((add_le_add hG hJ).trans hv)
    exact_mod_cast Finset.card_union_le ..
  · apply (sV.trans sW).mono
    rw [← count_add, ← add_mul]
    exact count_mono (mul_le_mul hv hM (Nat.cast_nonneg _) g.drive_pos.le)

lemma practice_once
    (hM : (M:ℝ) ≤ (g.N:ℝ)^10)
    (h : (house g r M).Earn u ⊤ P)
    (hv : u ≤ g.drive) :
    ∃ W, Managed g r W ∧ P false W := by
  obtain ⟨W,m,hp,_⟩ := practice hM h.plain (P := P) (Q := P)
    (Shop.earn_free (fun _ _ _ hp => hp)) (by simpa)
  exact ⟨W,m,hp⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
