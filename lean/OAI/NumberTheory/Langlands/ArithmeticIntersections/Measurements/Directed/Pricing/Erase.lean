module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.DeskBasic
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Desk permits for ticket erasure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

variable {I : Type} {L K S T : Label I}

namespace Info

/-- What the agent knows in running a test (including slack). -/
abbrev plus (p : Info L) (S : Label I) : Info (S ×ₗ L) :=
  ker (K := S) (fun _ => Prod.fst) ⊓ p.pull fun _ => Prod.snd

variable (p : Info L) (q : Info K)

/-- Can read old ticket (where requested), based on new ticket. -/
def Reads (R : ∀ i, L i → K i → Prop) :=
  ∀ ⦃i l k l' k'⦄, R i l k → R i l' k' → (p i).r l l' → (q i).r k k'

/-- Can tell no request is being made. -/
def Blank (R : ∀ i, L i → K i → Prop) (i) (l : L i) :=
  ∀ ⦃l' k⦄, (p i).r l l' → ¬ R i l' k

private theorem lift_rel {X Y Z : Type} [Zero Z] (p : Setoid X) (m : Y → Z)
    (r : X → Y → Prop)
    (h : ∀ ⦃x y x' y'⦄, r x y → r x' y' → p.r x x' → m y = m y') :
    ∃ n : X → Z,
      (∀ ⦃x x'⦄, p.r x x' → n x = n x') ∧ (∀ ⦃x y⦄, r x y → n x = m y) ∧
      (∀ x, (∀ ⦃x' y⦄, p.r x x' → ¬ r x' y) → n x = 0) := by
  classical
  let f (u : Quotient p) :=
    if h : ∃ y, ∃ x, u = Quotient.mk p x ∧ r x y then m h.choose else 0
  refine ⟨fun x => f (Quotient.mk p x), fun _ _ e => congrArg f (Quotient.sound e), ?_, ?_⟩
  · intro x y hr
    have e : ∃ y, ∃ x', Quotient.mk p x = Quotient.mk p x' ∧ r x' y := ⟨_,_,rfl,hr⟩
    obtain ⟨_,k,g⟩ := e.choose_spec
    exact (dite_eq_left e).trans (h g hr (Quotient.exact k.symm))
  · intro x hr
    apply dite_eq_right
    rintro ⟨_,_,e,g⟩
    exact hr (Quotient.exact e) g

end Info

variable {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H}

namespace Desk

abbrev reset (D : Desk (H × ℝ) K) (p : D.pos → Info L) : Desk (H × ℝ) L :=
  ⟨D.shape,D.site,p⟩

/-- Transfer permits under a partial reading; includes killing when a blank can be read. -/
theorem permits_rel (R : ∀ i, (S ×ₗ L) i → (T ×ₗ K) i → Prop)
    (D : Desk (H × ℝ) K) (p : D.pos → Info L)
    (h : ∀ j, ((p j).plus S).Reads ((D.see j).plus T) R)
    {x : Offer C H (T ×ₗ K)} (hx : (D.play w).permits x) :
    ∃ run,
      ((D.reset p).play w).permits (S := S) ⟨x.toTray,run⟩ ∧
      (∀ i l k, R i l k → run i l = x.run i k) ∧
      (∀ i l j, ((p j).plus S).Blank R i l → run i l = 0) := by
  induction D using Desk.induction generalizing x with
  | one =>
    cases hx
    exact ⟨_,rfl,fun _ _ _ _ => rfl,fun _ _ j => by cases j⟩
  | leaf y q =>
    obtain ⟨g,hg,hq,rfl⟩ := hx
    choose m hm he hz using fun i => Info.lift_rel ((p ()).plus S i)
      (fun k : (T ×ₗ K) i => g.m i k.1 k.2) (R i)
      (fun _ _ _ _ r r' e => by
        obtain ⟨a,b⟩ := h () r r' e
        exact (hq i _ b).trans (congrArg (fun t => g.m i t _) a))
    let g' : Gate S L := ⟨g.toFlow,fun i s l => m i (s,l)⟩
    refine ⟨(g'.offer C y).run, agent_permits (g := g') hg (fun i _ _ _ e => hm i ⟨rfl,e⟩),
      fun i _ _ r => congrArg (g.map C i) (he i r), ?_⟩
    intro i l _ b
    change (g.src.box i).matHom C _ (m i l) = 0
    rw [hz i l b,map_zero]
  | pair D E ih ik =>
    obtain ⟨x,y,hx,hy,rfl⟩ := hx
    obtain ⟨u,a,e,g⟩ := ih (fun j => p (.inl j)) (fun j => h (.inl j)) hx
    obtain ⟨v,b,f,k⟩ := ik (fun j => p (.inr j)) (fun j => h (.inr j)) hy
    refine ⟨fun i l => u i l ⊗ₐ v i l,a.mul b,
      fun i _ _ r => congrArg₂ tMap (e i _ _ r) (f i _ _ r),?_⟩
    rintro i l (j|j) z
    · simp [g i l j z]
    · simp [k i l j z]

theorem permits_change (f : (S ×ₗ L).Arr (T ×ₗ K))
    (D : Desk (H × ℝ) K) (p : D.pos → Info L)
    (h : ∀ j, (p j).plus S ≤ ((D.see j).plus T).pull f)
    {x : Offer C H (T ×ₗ K)} (hx : (D.play w).permits x) :
    ((D.reset p).play w).permits (S := S) (x.pull f) := by
  obtain ⟨u,a,e,_⟩ := permits_rel (S := S) (fun i l k => k = f i l) D p
    (by rintro j i _ _ _ _ rfl rfl g; exact h j i g) hx
  have eq : u = (x.pull f).run := funext fun i => funext fun l => e i l _ rfl
  subst u
  exact a

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
