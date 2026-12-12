module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.SampleChoices
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Admissibility
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index

/-!
# Buying countably many requests

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence

open PeriodBounds HodgeBounds DiagramBounds VolumeComparison PriceSelection Groups Grid Transport Filter Nonstandard

section
variable [M : World] [Arith M] (S : Scale)

abbrev PacketFields := ★(PacketField ⬡(S.L))
abbrev InternalChoices (d : PacketFields S) := ★(SampleChoice d ⬡(S.k))

variable {S} (d : PacketFields S)

def NegligibleCost (X : Set (InternalChoices S d)) :=
  ∃ (p : ★ ℝ) (E : ★(Set (SampleChoice d ⬡(S.k)))), Tiny p ∧ ☆(HasCostBound p E) ∧ X = {h : InternalChoices S d | ☆(h ∈ E)}

def costFilter : Filter (InternalChoices S d) := countableGenerate { X | NegligibleCost d X }
deriving CountableInterFilter

lemma negligibleCost_mem {p : ★ ℝ} (hp : Tiny p) {E : ★(Set (SampleChoice d ⬡(S.k)))}
    (he : ☆(HasCostBound p E)) :
    ∀ᶠ h : InternalChoices S d in costFilter d, ☆(h ∈ E) :=
  CountableGenerateSets.basic ⟨_,_,hp,he,rfl⟩

end

private lemma limit_ok : ∀ᵂ M, ∀ (S : Scale) (_ : S.Good),
    0 < st ☆(printLimit (⬡(S.I)).α (1/2)) := by
  let charge (n : ℕ) :=
    let s := 1 / (8 * (n + 1 : ℝ))
    min (1/2) s * s / 2
  have b : Budgeted charge := by unfold charge; fun_prop (disch := positivity)
  eventually M =>
  intro S h
  have := ‡indexWorld
  have c := ‡b _ ((Ix.finite_iff S.I).mp h.finite)

  apply SafeBill.st_pos
  · refine (congrArg SafeBill ?_).mp c
    transfer
    simp [printLimit,printShare,Nat.card_eq_fintype_card,charge]
  · transfer
    exact (printLimit_pos _ (by norm_num)).ne'

private lemma negligibleCost_props :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (d : PacketFields S),
      NegligibleCost d Set.univ ∧
      (∀ X Y, NegligibleCost d X → NegligibleCost d Y → NegligibleCost d (X ∩ Y)) ∧
      ∀ X, NegligibleCost d X → X.Nonempty := by
  eventually M =>
  intro S g d
  refine ⟨⟨0,☆(Set.univ),Tiny.zero, ?_, ?_⟩, ?_, ?_⟩
  · transfer
    exact HasCostBound.univ
  · ext
    simp only [Set.mem_univ,Set.mem_ofPred_eq,true_iff]
    transfer; trivial
  · rintro _ _ ⟨p,E,h,e,rfl⟩ ⟨q,F,j,f,rfl⟩
    refine ⟨p+q,☆(E ∩ F),h.add j,?_,?_⟩
    · transfer [e,f]
      exact e.inter f
    · ext
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
      transfer; rfl
  · rintro _ ⟨p,E,h,e,rfl⟩
    have l := ‡limit_ok S g
    have le := (h.lt_of_not_tiny (not_tiny_of_st_ne_zero l.ne') (pos_of_st_pos l).le).le
    have big : 2 ≤ S.k := by simpa using (g.k 2).le
    change ∃ x : InternalChoices S d, ☆(x ∈ E)
    transfer [e,le,big]
    exact e.nonempty big le

lemma proper_box :
    ∀ᵂ M, ∀ (S : Scale) (_ : S.Good) (d : PacketFields S), (costFilter d).NeBot := by
  eventually M =>
  intro S g d
  obtain ⟨u,i,n⟩ := ‡negligibleCost_props S g d
  constructor
  rw [Ne, ← empty_mem_iff_bot,costFilter,mem_countableGenerate_iff]
  rintro ⟨X,b,c,e⟩
  have b' (x : X) : NegligibleCost d x.val := b x.property
  choose p E _ _ eq using b'
  have := c.to_subtype
  have : ∃ h : InternalChoices S d, ∀ x : X, ☆(h ∈ ⬡(E x)) := by
    saturate
    intro s
    have fin : NegligibleCost d (⋂ x ∈ s, x.val) := by
      classical
      induction s using Finset.induction with
      | empty => simpa
      | insert x _ _ ih => rw [Finset.set_biInter_insert]; exact i _ _ (b x.property) ih
    obtain ⟨h,hh⟩ := n _ fin
    refine ⟨h,fun x hx => ?_⟩
    have := Set.mem_iInter₂.mp hh x hx
    rwa [eq x] at this
  obtain ⟨h,hh⟩ := this
  apply e (a := h)
  apply Set.mem_sInter.mpr
  intro x hx
  change h ∈ (⟨x,hx⟩ : X).val
  rw [eq]
  exact hh _

end OAI.AlgebraicGeometry.ZilberPink.Lengths
