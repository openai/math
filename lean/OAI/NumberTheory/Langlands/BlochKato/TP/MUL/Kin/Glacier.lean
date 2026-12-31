module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Melt

/-!
Gluing window operators on stamped slots via directed quoting on bare towers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Studio.Fabric

variable {R D : Type} [Ring R]
  [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D}

set_option backward.isDefEq.respectTransparency.types false in
structure Quote (F : Fabric R D) where
  K : Set D
  r : D
  nn : 0 ≤ r
  o : F.Op F K r

namespace Quote

variable {K L : Set D} {q q' : Quote F}

def Refines (q q' : Quote F) (h : F.Covers q.K q'.K) : Prop :=
  (q.o.restrict h).pay (le_add_of_nonneg_right q'.nn) = q'.o.pay (le_add_of_nonneg_left q.nn)

def take (q : Quote F) (h : F.Covers q.K K) (w : F.Waive K q.r) : F.Op F K 0 :=
  w.unpay (q.o.restrict h) (zero_add _).ge

lemma take_pay (q : Quote F) (h : F.Covers q.K K) (w : F.Waive K q.r) :
    (q.take h w).pay q.nn = q.o.restrict h :=
  w.unpay_pay ..

lemma take_restrict (q : Quote F) (h : F.Covers q.K K) (w : F.Waive K q.r)
    (k : F.Covers K L) :
    (q.take h w).restrict k = q.take (h.trans k) (w.restrict k) := by
  apply (w.restrict k).monic.pay_inj q.nn (zero_add _).ge
  dsimp only
  rw [← Op.restrict_pay, take_pay, take_pay, Op.restrict_restrict]

lemma Refines.take {i} (f : q.Refines q' i)
    {h : F.Covers q'.K K} {w : F.Waive K q.r} {w' : F.Waive K q'.r} :
    q.take (i.trans h) w = q'.take h w' := by
  have h₁ : q.r ≤ q.r + q'.r := le_add_of_nonneg_right q'.nn
  have h₂ : q'.r ≤ q.r + q'.r := le_add_of_nonneg_left q.nn
  apply (w.add w').monic.pay_inj (q.nn.trans h₁) (zero_add _).ge
  dsimp only
  rw [← Op.pay_pay _ q.nn h₁, q.take_pay,
    ← Op.pay_pay (q'.take ..) q'.nn h₂, q'.take_pay,
    ← Op.restrict_restrict _ i h, ← Op.restrict_pay, f, Op.restrict_pay]

end Quote

end Kin

namespace Kin

open Studio Studio.Fabric

variable {R P S C : Type} [Ring R]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
  {F : Fabric R (Twist P S)} {p : C → P} {x y : ℕ}

structure Glacier (p : C → P) (x y : ℕ) (Q : Quote F → Prop) : Prop where
  wide (a b : C) : ∃ q, Q q ∧ F.Covers q.K {mark x (p a), mark y (p b)}
  waive {q} : Q q → ∀ a b, F.Waive {mark x (p a), mark y (p b)} q.r
  directed {q q'} : Q q → Q q' → ∃ s, Q s ∧ F.Covers s.K q.K ∧ F.Covers s.K q'.K
  refines {q q'} : Q q → Q q' → ∀ h, q.Refines q' h

/-- The wanted characterization of the glued operator. -/
def Thaws (Q : Quote F → Prop) (σ : F.Melt p x y) : Prop :=
  ∀ ⦃q⦄, Q q → ∀ a b ⦃L⦄ (h : F.Covers q.K L) k,
    (Melt.slip a b k σ).pay q.nn = q.o.restrict h

theorem Glacier.thaw {Q : Quote F → Prop} (g : Glacier p x y Q) :
    ∃ σ : F.Melt p x y, Thaws Q σ := by
  choose u hu ku using g.wide
  let σ : F.StampOp p x y := fun a b => (u a b).take (ku a b) (g.waive (hu a b) ..)
  have agrees {q} (hq : Q q) (a b) {L} (h : F.Covers q.K L) (k) :
      (σ a b).restrict k = q.take h ((g.waive hq a b).restrict k) := by
    rw [show σ a b = (u a b).take .. from rfl, Quote.take_restrict]
    obtain ⟨s,hs,i,j⟩ := g.directed (hu a b) hq
    trans s.take (j.trans h) ((g.waive hs a b).restrict k)
    · exact (g.refines hs (hu a b) i).take.symm
    · exact (g.refines hs hq j).take
  have m : σ.Melts := fun a b c d _ _ k => agrees (hu a b) c d (ku a b) k
  refine ⟨⟨σ, m⟩, ?_⟩
  intro q hq a b L h k
  change ((σ a b).restrict k).pay _ = _
  rw [agrees hq a b h k, Quote.take_pay]

lemma Thaws.thin {Q : Quote F → Prop} {σ : F.Melt p x y} (t : Thaws Q σ)
    {q} (hq : Q q) (a b) (h : F.Covers q.K {mark x (p a), mark y (p b)}) :
    (Melt.thin a b σ).pay q.nn = q.o.restrict h := by
  rw [← Op.restrict_refl (Melt.thin a b σ) (.refl _ _)]
  exact t hq a b h (.refl _ _)

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
