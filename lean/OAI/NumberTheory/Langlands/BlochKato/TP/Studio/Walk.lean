module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Overcast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Shuttle
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.MVProd

/-!
# Walking a route

Each shuttle enables a move by one of three shifts, each costing at most
its debit; the resulting tree of displacements realizes a closure principle
for both upper and lower bounds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {R P S B : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} {l : Route P S}
  {d : Twist P S} {v : ℕ →₀ B}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma Route.Legal.cuts_card (h : l.Legal a) : l.cuts.ncard ≤ l.pay.card := by
  rw [h.pay_card]
  clear h
  induction l with
  | nil => simp
  | cons c l ih => exact (Set.ncard_insert_le ..).trans (Nat.succ_le_succ ih)

namespace Fabric

open DC

/-- Reduce the goal to the ends of a route. -/
lemma Deploy.walk (move : F.Deploy t l v)
    (Q : Twist P S → Prop)
    (step : ∀ c ∈ l.cuts, ∀ p q, F.Shuttle c p q →
      ∀ x, Q (x+p) → Q (x+q) → Q (x+p+q) → Q x)
    (base : ∀ x, x.2 = 0 → t.shift x ≤ v → Q x) : Q 0 := by
  induction l generalizing v with
  | nil =>
    obtain rfl : v = 0 := move
    exact base 0 rfl (by simp)
  | cons c l ih =>
    obtain ⟨u,w,⟨p,q,h,hp,hq,ep,eq,epq⟩,mv,rfl⟩ := move
    apply ih mv (fun b hb => step b (Set.mem_insert_of_mem _ hb))
    intro x hx ex
    have aux (s : Twist P S) (hs : s.2 = 0) (es : t.shift s ≤ u) : Q (x+s) := by
      apply base _ (by simp [hx,hs])
      rw [map_add, add_comm]
      exact add_le_add es ex
    apply step c.val (Set.mem_insert _ _) p q h x (aux p hp ep) (aux q hq eq)
    rw [add_assoc]
    exact aux _ (by simp [hp,hq]) epq

/-- Every corner enters a large cold region after the displacements. -/
def Chill (t : Bed P S B) (K : Set (Twist P S)) (d : Twist P S) (n : ℤ) (v : ℕ →₀ B) : Prop :=
  ∀ e ∈ corners K d,
    ∃ (I : Finset ℕ) (σ : Bills B), n ≤ I.card ∧
      t.Pays I e.2 σ ∧ ∀ i ∈ I, t.w e i + v i ≤ - t.due σ i

/-- Every corner enters the hot region. -/
def Bake (t : Bed P S B) (K : Set (Twist P S)) (d : Twist P S) (n : ℤ) (v : ℕ →₀ B) : Prop :=
  ∀ e ∈ corners K d,
    ∃ (I : Finset ℕ) (σ : Bills B), (I.card : ℤ) ≤ n ∧
      t.Pays (I : Set ℕ)ᶜ e.2 σ ∧ ∀ i ∉ I, t.due σ i ≤ t.w e i - v i

variable {K : Set (Twist P S)} {n : ℤ} {x e : Twist P S}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma Aligned.chill (h : F.Aligned t) (test : Chill t K d n v)
    (hx : x.2 = 0) (ex : t.shift x ≤ v)
    (he : e ∈ corners K (d+x)) : (F.w e).cx.AtLeast n := by
  obtain ⟨I,σ,hI,hσ,hc⟩ := test (e + -x) (by simpa using corners_add he (-x))
  refine AtLeast.mono (h.lower I ⟨σ, by simpa [hx] using hσ, ?_⟩) hI
  intro i hi
  have : t.w e i ≤ t.w (e + -x) i + v i :=
    calc t.w e i = t.w (e + -x) i + t.shift x i := by rw [← Bed.w_add]; simp
         _ ≤ _ := add_le_add le_rfl (ex i)
  exact this.trans (hc i hi)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma Aligned.bake (h : F.Aligned t) (test : Bake t K d n v)
    (hx : x.2 = 0) (ex : t.shift x ≤ v)
    (he : e ∈ corners K (d-x)) : (F.w e).cx.AtMost n := by
  obtain ⟨I,σ,hI,hσ,hc⟩ := test (e+x) (by simpa using corners_add he x)
  refine AtMost.mono (h.upper I ⟨σ, by simpa [hx] using hσ, ?_⟩) hI
  intro i hi
  exact (hc i hi).trans (sub_le_iff_le_add.mpr (by
    rw [Bed.w_add]; exact add_le_add le_rfl (ex i)))

lemma Loom.walk_lower (h : F.Loom t a) (hl : l.Legal a)
    (move : F.Deploy t l v) (test : Chill t l.cuts d (n + l.pay.card) v) :
    (F.slot l.cuts d).AtLeast n := by
  have hr := h.reg ⟨l,hl,rfl⟩
  rw [← add_zero d]
  apply move.walk (fun x => (F.slot l.cuts (d+x)).AtLeast n)
  · intro c hc p q sh x hp hq hpq
    obtain ⟨_,_,sq⟩ := sh.mv l.cuts_finite hr hc
    rw [← add_assoc] at hp hq
    rw [← add_assoc, ← add_assoc] at hpq
    intro i hi
    exact (sq (d+x)).prod_short.van_left i (hpq _ (by omega))
      (van_prod (hp i hi) (hq i hi))
  · intro x hx ex
    refine hr.lower l.cuts_finite fun _ he => (h.chill test hx ex he).mono ?_
    exact add_le_add le_rfl (Int.ofNat_le.mpr hl.cuts_card)

lemma Loom.walk_upper (h : F.Loom t a) (hl : l.Legal a)
    (move : F.Deploy t l v) (test : Bake t l.cuts d n v) :
    (F.slot l.cuts d).AtMost n := by
  have hr := h.reg ⟨l,hl,rfl⟩
  rw [← sub_zero d]
  apply move.walk (fun x => (F.slot l.cuts (d-x)).AtMost n)
  · intro c hc p q sh x hp hq hpq
    obtain ⟨_,_,sq⟩ := sh.mv l.cuts_finite hr hc
    intro i hi
    let y := d - (x+p+q)
    have u : y+q = d - (x+p) := by simp [y, ← sub_sub]
    have v : y+p = d - (x+q) := by unfold y; rw [add_right_comm]; simp [← sub_sub]
    have w : y+p+q = d-x := by simp [v, ← sub_sub]
    rw [← w]
    rw [← u] at hp
    rw [← v] at hq
    exact (sq y).prod_short.van_right i (van_prod (hq i hi) (hp i hi)) (hpq _ (by omega))
  · intro x hx ex
    exact hr.upper l.cuts_finite fun _ => h.bake test hx ex

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
