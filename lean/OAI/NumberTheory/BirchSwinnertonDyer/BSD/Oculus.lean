module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Glint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Scale

/-!
# Windows to test glints

A single pin of integral exponent. At such slots only shifts at the
pinned axis can be singular among the net directions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3.Patch
open SharedCat _root_.CategoryTheory CategoryTheory
variable {C T : Type} [Preorder C] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {D : Type*} [Category* D]
variable {F : T ⥤ C ⥤ D} {c : Cut T} {f : F ⟶ F}

/-- Factoring by forward shift and then an iso. -/
lemma NatDuration.trailing (h : NatDuration f c) (x y : T) (e : x + c.val = y) :
    ∃ u : F.obj y ≅ F.obj x,
      f.app x = F.map (homOfLE ((le_add_of_nonneg_right c.2).trans e.le)) ≫ u.hom := by
  obtain ⟨g,hg,rfl⟩ := h
  have e' : y + -c.val = x := by rw [← e, add_neg_cancel_right]
  have : IsIso (g.app y x e'.le) := by
    suffices ∀ z (eq : y + -c.val = z), IsIso (g.app y z eq.le) from this x e'
    rintro _ rfl
    change IsIso (g.asNat.app y)
    infer_instance
  exact ⟨asIso _, (g.pre _ e'.le).symm⟩

lemma NatDuration.trailing_pow {f : End F} (h : NatDuration f c) (d : ℕ)
    (x y : T) (e : x + (d • c).val = y) :
    ∃ u : F.obj y ≅ F.obj x, (f^d).app x =
      F.map (homOfLE ((le_add_of_nonneg_right (d • c).2).trans e.le)) ≫ u.hom := by
  induction d generalizing x with
  | zero =>
    have ex : x = y := by simpa using e
    cases ex
    exact ⟨Iso.refl _, by simp⟩
  | succ d ih =>
    obtain ⟨u,hu⟩ := h.trailing x (x+c.val) rfl
    have eq : x + c.val + (d • c).val = y := by
      rw [← e, add_assoc, succ_nsmul']
      rfl
    obtain ⟨v,hv⟩ := ih (x+c.val) eq
    refine ⟨v ≪≫ u, ?_⟩
    rw [pow_succ']
    change (f^d).app x ≫ f.app x = _
    rw [hu, ← NatTrans.naturality_assoc, hv, Category.assoc, ← Functor.map_comp_assoc]
    rfl
end BSD.P3.Patch

namespace BSD.P4.Sense
open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] {S : Sense R p I}
variable {ps : List (Cut (STw p I))}
variable {i : I}

open scoped SharedCat.Cut
variable {d : ℕ}

variable (S i d)

/-- Single pin of exponent d. -/
abbrev oculus : List (Cut (STw p I)) :=
  [d • S.net.c i]

lemma regular_oculus (x : Wrd I) :
    QSlot.Regular (S.X x) (S.oculus i d) :=
  QSlot.regular_singleton.mpr (((S.sky x).reg i).nsmul d)

lemma flood_oculus : S.Flood (S.oculus i d) i d :=
  (S.killed List.mem_cons_self).flood_net

lemma moored_oculus : S.Moored (S.oculus i d) i :=
  (S.flood_oculus i d).moored

lemma reg_off_oculus (x k) :
    QSlot.Reg (S.slot x (S.oculus i d)) (S.net.off {i} k) := by
  let := Fintype.ofFinite I
  rw [S.net.off_eq, Patch.Net.subcost]
  refine Finset.sum_induction _ (QSlot.Reg _) (fun _ _ => QSlot.Reg.add) (QSlot.reg_zero _) ?_
  intro j hj
  simp at hj
  exact ((S.sky x).box j [i] (by simp [hj]) (fun _ => d)).nsmul _

variable {S i d}

lemma Flood.oculus (h : S.Flood ps i d) :
    S.Restr (S.oculus i d) ps := by
  exact S.restr_iff.mpr (fun q hq => List.mem_singleton.mp hq ▸ h.net)

lemma lam_trailing (m : S.Moored ps i) (x : Wrd I) (n : ℕ) (t) :
    ∃ u : (S.slot x ps).obj (t+(n • S.net.c i).val) ≅ (S.slot x ps).obj t,
      (lam m x (S.per.z^n)).app t =
      (S.slot x ps).map (homOfLE (le_add_of_nonneg_right (n • S.net.c i).2)) ≫ u.hom := by
  have r := (S.sky x).reg i
  have l : ∃ n : ℕ, S.net.c i ≤ n • S.net.c i := ⟨1,(one_nsmul _).ge⟩
  have h : NatDuration (lampAct m x S.per.z) (S.net.c i) :=
    slot_duration_of_testTower r l (fun _ => testTower_duration _ r l ((S.sky x).dur i)) (m.live x)
  change ∃ _, (lampAct m x (S.per.z^n)).app t = _
  rw [map_pow]
  exact h.trailing_pow n t _ rfl

end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
