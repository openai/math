module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Cast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Generate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Seal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (X : Twist P S → Submodule R E)
variable (F : Fabric R (Twist P S)) (η : E →ₗ[R] F.A)

local notation "D" => Twist P S

variable {t X F η} {g : t.Wind}

lemma Cast.guard (k : t.Cast X F η) (h : t.Fueled X g)
    {a b c : D} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : t.Seal X a b c) : F.Guard {a,b} c := by
  refine ⟨hc, fun d => (k.start h).release c (fun z => (F.den {a,b} z).space)
      (fun _ _ l => F.den_mono _ l) ?_ d⟩
  intro c' l nc d nd
  rw [F.den_insert ha, F.den_singleton hb, DC.Sub.sup_space]
  obtain ⟨v, hv⟩ := hs
  specialize hv c' l nc
  intro x hx
  obtain ⟨s, hs, go⟩ := k.toLift.test_high h.ok hx d nd (v ⊔ 0) le_sup_right
  refine go _ _ (fun p hp => ?_)
  obtain ⟨hd, hw⟩ := hs p hp
  rw [h.toSeed.sat_eq hd, show d+c'-a+rect p=d+rect p+c'-a by abel,
    show d+c'-b+rect p=d+rect p+c'-b by abel]
  exact hv _ hd fun i => (show v ≤ v ⊔ 0 from le_sup_left) i |>.trans (hw i)

lemma Cast.covered (k : t.Cast X F η) (h : t.Fueled X g) : F.Covered := by
  intro i a b e
  have na : 0 ≤ a := e.ge.trans inf_le_left
  have nb : 0 ≤ b := e.ge.trans inf_le_right
  have ha : (0 : D) ≤ mark i a := mark_nonneg.mpr na
  have hb : (0 : D) ≤ mark i b := mark_nonneg.mpr nb
  refine ⟨ha, hb, ?_, ?_⟩
  · intro d
    have m := k.meets (h.toSeed.sat_mark_meet i na nb e)
    exact (m.eq F.mono ha hb d).symm
  · intro d
    refine le_antisymm (sup_le (F.mono (sub_le_self _ ha)) (F.mono (sub_le_self _ hb))) ?_
    change (F.w _).space ≤ (_ ⊔ _ : F.A.Sub).space
    rw [DC.Sub.sup_space]
    exact (k.start h).cover_mark i na nb e d

/-- The portal theorem: given a fabric cast from fueled input, conclude alignment;
moreover given forest bounds on such a loom, conclude boosted inertia. -/
class Portal : Prop where
  law
    {P S B : Type}
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {R E : Type} [Ring R] [AddCommGroup E] [Module R E]
    {t : Bar P S B} {X : Twist P S → Submodule R E}
    {F : Fabric R (Twist P S)} {η : E →ₗ[R] F.A} {g : t.Wind} :
    t.Cast X F η → t.Fueled X g →
      F.Aligned t.bed ∧ ∀ a, F.Loom t.bed a → F.Bounds t.bed a → F.Boost t.bed a

theorem Cast.aligned [Portal] (k : t.Cast X F η) (h : t.Fueled X g) : F.Aligned t.bed :=
  (Portal.law k h).1

theorem Cast.boost [Portal] (k : t.Cast X F η) (h : t.Fueled X g)
    {a} (l : F.Loom t.bed a) (b : F.Bounds t.bed a) : F.Boost t.bed a :=
  (Portal.law k h).2 _ l b

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
