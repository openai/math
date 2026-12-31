module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Crossing

/-!
# Medium emissions by recurrence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

abbrev longPay := toLong home

lemma long_tiny (r : ℝ) : cheap r ≤ longPay := fun _ h => vanishing_long (small_vanishing h)

variable {μ : Mission} {F : Floor μ} {m n : ℕ}

/-- Erratic bar duos can be sent generically. -/
def Inflect (F : Floor μ) (x : Carton F.drum (pair μ.D m))
    (y : Carton F.drum (pair μ.D n)) :=
  ∀ X : Trail μ.D n m, Blank F.L 1 X → Sings longPay x y (fun k => play (X k))

variable {x : Carton F.drum (pair μ.D m)} {y z : Carton F.drum (pair μ.D n)}
  {b a : Bands F.drum}

/-- Covered after padding by earlier target. -/
abbrev Reprise (F : Floor μ) (x : Carton F.drum (pair μ.D m))
    (y z : Carton F.drum (pair μ.D n))
    {b a : Bands F.drum} (w : Belts b a) (X : BeamClip F n m) :=
  Covers longPay w x y z (fun k i => play (X k i))

namespace Reprise

variable {w : Belts b a} {X Y : BeamClip F n m}

lemma sum {J : Type} [Fintype J] {X : J → BeamClip F n m}
    (h : ∀ j, Reprise F x y z w (X j)) :
    Reprise F x y z w (fun k i => ∑ j, X j k i) :=
  (Covers.sum h).congr (.of_forall fun _ _ _ => (map_sum ..).symm)

lemma correct (g : Inflect F x y) (h : Reprise F x y z w Y)
    (e : ∀ i, Active w i → Blank F.L 1 (fun k => X k (i k) - Y k (i k))) :
    Reprise F x y z w X := by
  have v : Reprise F x y z w (fun k i => X k i - Y k i) :=
    Coupon.covers (.localizes fun i hi => g _ (e i hi))
  exact (Covers.add v h).congr (.of_forall fun _ _ _ => by rw [←map_add,sub_add_cancel])

lemma shift {I : Type} [Fintype I] (r : Recipe F I 1 n) {s t : Beat}
    (l : s.Step t)
    {o : Bands F.drum} {c} (q : Quotes w o c)
    {X : Staff F o n m} (h : Sounds longPay x (r.player s) o (fun k j => play (X k j)))
    {z : Prefactor F} (p : ∀ i, Active w i → Small F.L (fun k => z k (i k))) :
    Reprise F x (r.player t) (r.player s) w
      (fun k i => doubled μ.D k (z k i) • X k (c k i)) := by
  have v : Coupon longPay w (r.player s) (r.player t)
      (fun k i => play (twin μ.D n k (z k i))) :=
    .localizes fun i e => (r.scalar l (p i e)).weaken (long_tiny _)
  exact (Covers.chain (q h) v).congr (.of_forall fun _ _ _ => by rw [play_mul,twin,crest_mul])

private lemma spin (n k i : ℕ) (h : IsUnit (i : μ.D.W k)) :
    ∃ e : Equiv.Perm (pair μ.D n k), ∀ j, e j = i • j := by
  have p : Function.Injective (fun j : pair μ.D n k => i • j) := by
    intro x y e
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have r : i • x.1 j = i • y.1 j := congrArg (fun v => v.1 j) e
      rw [nsmul_eq_mul,nsmul_eq_mul] at r
      exact h.mul_right_inj.mp r
    · have r : i • x.2 j = i • y.2 j := congrArg (fun v => v.2 j) e
      rw [nsmul_eq_mul,nsmul_eq_mul] at r
      exact h.mul_right_inj.mp r
  exact ⟨Equiv.ofBijective _ ⟨p,Finite.surjective_of_injective p⟩,fun _ => rfl⟩

def Modest (w : Belts b a) (u : ∀ k, Rayset F.drum k → ℕ) :=
  ∀ i, Active w i → ∀ᶠ k in home.f,
    IsUnit (u k (i k) : μ.D.W k) ∧ (u k (i k) : ℝ) ≤ EE 0.4105 k

lemma descend (s : Stretches y) {u} (p : Modest w u)
    (h : Reprise F x y z w (fun k i => u k i • X k i)) :
    Reprise F x y z w X := by
  have e k i : ∃ g : Equiv.Perm (pair μ.D n k),
      IsUnit (u k i : μ.D.W k) → ∀ j, g j = u k i • j := by
    by_cases h : IsUnit (u k i : μ.D.W k)
    · obtain ⟨g,e⟩ := spin n _ _ h; exact ⟨g, fun _ => e⟩
    · exact ⟨.refl _,fun a => (h a).elim⟩
  choose g e using e
  refine Covers.conjugate h g (ev_live w _ fun i a =>
    (p i a).mono fun k b r t => ?_) (fun i a => s _ ((p i a).mono fun k b =>
      ⟨_,b.2,e k _ b.1⟩))
  rw [e k _ b.1,e k _ b.1,map_nsmul,smul_add]
  rfl

abbrev Mild (w : Belts b a) := Valid w (yard 0.405) ∧
  ∀ᶠ k in home.f, (w k).Reverse (yard 0.405 k)

lemma play_out (hw : Mild w)
    (hx : Thin (nodes x)) (hy : Thin (nodes y)) (hz : Thin (nodes z))
    {X : Staff F b n m} (h : Reprise F x y z w (fun k i => X k ((w k).l i))) :
    Sounds longPay x y b (fun k i => play (X k i)) :=
  Covers.sends h hx hy hz (by norm_num : (0.4031:ℝ) < 0.405) hw.1
    (long_tiny 0.39 (pays_small (.yardstick (by norm_num) (by norm_num) _))) hw.2

end Reprise

end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
