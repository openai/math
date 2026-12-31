module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Terms
import Mathlib.Tactic.Linarith

/-!
# Continuous length lattices

Directed-meet and directed-join approximation. Propagate matches through infinitary lattice
operations. Use conditional completeness since the stages don't have one common top.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

class Valley (L : Type*) [ConditionallyCompleteLattice L] [OrderBot L] [Ranked L] :
    Prop where
  zero : rk (⊥ : L) = 0
  near_inf {S : Set L} {x} (ne : S.Nonempty) (h : IsGLB S x)
      (stable : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) :
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, rdist y x < ε
  near_sup {S : Set L} {x} (ne : S.Nonempty) (h : IsLUB S x)
      (stable : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) :
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, rdist y x < ε

variable {L M : Type*} [ConditionallyCompleteLattice L] [OrderBot L] [Ranked L] [Valley L]
  [ConditionallyCompleteLattice M] [OrderBot M] [Ranked M] [Valley M]

theorem rk_nn (x : L) : 0 ≤ rk x := Valley.zero (L := L) ▸ rk_mono bot_le

omit [Ranked L] [Valley L] in
theorem meet_le {ι : Sort*} (f : ι → L) (i : ι) : (⨅ j, f j) ≤ f i :=
  ciInf_le (OrderBot.bddBelow _) _

variable {ι : Sort*} [Nonempty ι] {f : ι → L}

theorem exists_near_inf (P : L → Prop) (stable : ∀ a b, P a → P b → P (a ⊓ b))
    (h : ∀ i, P (f i)) (ε : ℝ) (he : 0 < ε) :
    ∃ a, P a ∧ iInf f ≤ a ∧ rdist a (iInf f) < ε := by
  let S := {a | P a ∧ iInf f ≤ a}
  have sub i : f i ∈ S := ⟨h _, meet_le ..⟩
  have g : IsGLB S (iInf f) := ⟨fun _ z => z.2, fun _ z => le_ciInf fun i => z (sub i)⟩
  obtain ⟨a,⟨p,q⟩,r⟩ := Valley.near_inf
    ⟨_,sub (Classical.arbitrary _)⟩ g
    (fun _ ha _ hb => ⟨stable _ _ ha.1 hb.1, le_inf ha.2 hb.2⟩) ε he
  exact ⟨a,p,q,r⟩

theorem exists_near_sup (P : L → Prop) (stable : ∀ a b, P a → P b → P (a ⊔ b))
    (bf : BddAbove (Set.range f))
    (h : ∀ i, P (f i)) (ε : ℝ) (he : 0 < ε) :
    ∃ a, P a ∧ a ≤ iSup f ∧ rdist a (iSup f) < ε := by
  let S := {a | P a ∧ a ≤ iSup f}
  have sub i : f i ∈ S := ⟨h _, le_ciSup bf i⟩
  have g : IsLUB S (iSup f) := ⟨fun _ z => z.2, fun _ z => ciSup_le fun i => z (sub i)⟩
  obtain ⟨a,⟨p,q⟩,r⟩ := Valley.near_sup
    ⟨_,sub (Classical.arbitrary _)⟩ g
    (fun _ ha _ hb => ⟨stable _ _ ha.1 hb.1, sup_le ha.2 hb.2⟩) ε he
  exact ⟨a,p,q,r⟩

section
variable {g : ι → M} {R : L → M → Prop}

omit [OrderBot L] [Valley L] in
private theorem rdist_mono {x y z : L} (h : x ≤ y) (k : y ≤ z) :
    rdist y x ≤ rdist z x := by
  rw [rdist_comm y, rdist_comm z, rdist_of_le h, rdist_of_le (h.trans k)]
  exact sub_le_sub (rk_mono k) le_rfl

omit [OrderBot L] [Valley L] in
private theorem rdist_anti {x y z : L} (h : y ≤ x) (k : z ≤ y) :
    rdist y x ≤ rdist z x := by
  rw [rdist_of_le h, rdist_of_le (k.trans h)]
  exact sub_le_sub le_rfl (rk_mono k)

/-- Simultaneous approximants above the respective infima. -/
theorem near_inf_pair
    (st : ∀ ⦃a b c d⦄, R a b → R c d → R (a ⊓ c) (b ⊓ d))
    (h : ∀ i, R (f i) (g i))
    (ε : ℝ) (he : 0 < ε) :
    ∃ x y, R x y ∧ iInf f ≤ x ∧ iInf g ≤ y ∧
      rdist x (iInf f) < ε ∧ rdist y (iInf g) < ε := by
  obtain ⟨a,⟨b,p,q⟩,t,u⟩ := exists_near_inf (f := f)
    (fun x => ∃ y, R x y ∧ iInf g ≤ y)
    (by rintro _ _ ⟨_,r,s⟩ ⟨_,r',s'⟩; exact ⟨_,st r r',le_inf s s'⟩)
    (fun i => ⟨_,h i,meet_le g i⟩) ε he
  obtain ⟨d,⟨c,r,s⟩,v,w⟩ := exists_near_inf (f := g)
    (fun y => ∃ x, R x y ∧ iInf f ≤ x)
    (by rintro _ _ ⟨_,r,s⟩ ⟨_,r',s'⟩; exact ⟨_,st r r',le_inf s s'⟩)
    (fun i => ⟨_,h i,meet_le f i⟩) ε he
  refine ⟨_,_,st p r,le_inf t s,le_inf q v,?_,?_⟩
  · exact lt_of_le_of_lt (rdist_mono (le_inf t s) inf_le_left) u
  · exact lt_of_le_of_lt (rdist_mono (le_inf q v) inf_le_right) w

theorem near_sup_pair
    (st : ∀ ⦃a b c d⦄, R a b → R c d → R (a ⊔ c) (b ⊔ d))
    (bf : BddAbove (Set.range f)) (bg : BddAbove (Set.range g))
    (h : ∀ i, R (f i) (g i))
    (ε : ℝ) (he : 0 < ε) :
    ∃ x y, R x y ∧ iSup f ≥ x ∧ iSup g ≥ y ∧
      rdist x (iSup f) < ε ∧ rdist y (iSup g) < ε := by
  obtain ⟨a,⟨b,p,q⟩,t,u⟩ := exists_near_sup (f := f)
    (fun x => ∃ y, R x y ∧ iSup g ≥ y)
    (by rintro _ _ ⟨_,r,s⟩ ⟨_,r',s'⟩; exact ⟨_,st r r',sup_le s s'⟩)
    bf (fun i => ⟨_,h i,le_ciSup bg i⟩) ε he
  obtain ⟨d,⟨c,r,s⟩,v,w⟩ := exists_near_sup (f := g)
    (fun y => ∃ x, R x y ∧ iSup f ≥ x)
    (by rintro _ _ ⟨_,r,s⟩ ⟨_,r',s'⟩; exact ⟨_,st r r',sup_le s s'⟩)
    bg (fun i => ⟨_,h i,le_ciSup bf i⟩) ε he
  refine ⟨_,_,st p r,sup_le t s,sup_le q v,?_,?_⟩
  · exact lt_of_le_of_lt (rdist_anti (sup_le t s) le_sup_left) u
  · exact lt_of_le_of_lt (rdist_anti (sup_le q v) le_sup_right) w

variable {κ : Type*} {w : κ → L} {v : κ → M}

theorem Match.meet (h : ∀ i, Match w v (f i) (g i)) :
    Match w v (iInf f) (iInf g) := by
  refine Match.close fun ε he => ?_
  obtain ⟨x,y,r,-,-,a,b⟩ := near_inf_pair (fun _ _ _ _ => Match.inf) h ε he
  exact ⟨x,y,r,a,b⟩

theorem Match.join (bf : BddAbove (Set.range f)) (bg : BddAbove (Set.range g))
    (h : ∀ i, Match w v (f i) (g i)) :
    Match w v (iSup f) (iSup g) := by
  refine Match.close fun ε he => ?_
  obtain ⟨x,y,r,-,-,a,b⟩ := near_sup_pair (fun _ _ _ _ => Match.sup) bf bg h ε he
  exact ⟨x,y,r,a,b⟩

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
