module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeComplete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeIntervals

/-!
# Partial transfer across length lattices

A common larger rank lattice is not necessary. To transfer
`Law` and other rank identities it suffices to have a relation on the
two lattices matching all the basic cuts, closed under finite meets
and joins, and preserving length. Indeed one may close the relation;
also it is automatically one-to-one.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set

namespace BSD.P2
open SharedCat

variable {X : Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
variable {Y : Type*} [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y]

structure RoomLink (R : X → Y → Prop) : Prop where
  bot : R ⊥ ⊥
  inf : ∀ {a b c d}, R a b → R c d → R (a⊓c) (b⊓d)
  sup : ∀ {a b c d}, R a b → R c d → R (a⊔c) (b⊔d)
  size_eq : ∀ {a b}, R a b → size a = size b

namespace RoomLink

variable {R : X → Y → Prop} (h : RoomLink R) {a c : X} {b d : Y}

include h

lemma dist_eq (ha : R a b) (hc : R c d) : dist a c = dist b d := by
  rw [LengthLattice.dist_eq,LengthLattice.dist_eq,h.size_eq (h.inf ha hc),h.size_eq (h.sup ha hc)]

lemma eq_iff (ha : R a b) (hc : R c d) : a = c ↔ b = d := by
  rw [← dist_eq_zero, h.dist_eq ha hc, dist_eq_zero]

lemma le_iff (ha : R a b) (hc : R c d) : a ≤ c ↔ b ≤ d := by
  rw [← inf_eq_left, h.eq_iff (h.inf ha hc) ha, inf_eq_left]


lemma initial (a : X) (b : Y) :
    RoomLink (fun x : Iic a => fun y : Iic b => R x y) where
  bot := h.bot
  inf := h.inf
  sup := h.sup
  size_eq := h.size_eq

lemma symm : RoomLink (fun y x => R x y) where
  bot := h.bot
  inf := h.inf
  sup := h.sup
  size_eq _ := (h.size_eq ‹_›).symm

lemma comp {Z : Type*} [CompleteLattice Z] [MetricSpace Z] [LengthLattice Z]
    {S : Y → Z → Prop} (hs : RoomLink S) :
    RoomLink (fun x z => ∃ y, R x y ∧ S y z) where
  bot := ⟨_, h.bot, hs.bot⟩
  inf := by rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩; exact ⟨_, h.inf a c, hs.inf b d⟩
  sup := by rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩; exact ⟨_, h.sup a c, hs.sup b d⟩
  size_eq := by rintro _ _ ⟨_,a,b⟩; exact (h.size_eq a).trans (hs.size_eq b)

lemma closure_rel : RoomLink (fun x y => (x,y) ∈ closure {p : X × Y | R p.1 p.2}) where
  bot := subset_closure h.bot
  inf {_ _ _ _} h₁ h₂ := by
    let s := {p : X × Y | R p.1 p.2}
    have hm : MapsTo (fun p => p.1 ⊓ p.2) (s ×ˢ s) s :=
      fun _ h' => h.inf h'.1 h'.2
    have hh := hm.closure ((continuous_fst.fst.inf continuous_snd.fst).prodMk
      (continuous_fst.snd.inf continuous_snd.snd))
    rw [closure_prod_eq] at hh
    exact hh (mk_mem_prod h₁ h₂)
  sup {_ _ _ _} h₁ h₂ := by
    let s := {p : X × Y | R p.1 p.2}
    have hm : MapsTo (fun p => p.1 ⊔ p.2) (s ×ˢ s) s :=
      fun _ h' => h.sup h'.1 h'.2
    have hh := hm.closure ((continuous_fst.fst.sup continuous_snd.fst).prodMk
      (continuous_fst.snd.sup continuous_snd.snd))
    rw [closure_prod_eq] at hh
    exact hh (mk_mem_prod h₁ h₂)
  size_eq {x y} ha :=
    have hc : IsClosed {p : X × Y | size p.1 = size p.2} :=
      isClosed_eq (continuous_size.comp continuous_fst) (continuous_size.comp continuous_snd)
    closure_minimal (fun _ => h.size_eq) hc ha

lemma finset_inf {ι : Type*} (ht : R ⊤ ⊤) (s : Finset ι) {f : ι → X} {g : ι → Y}
    (hr : ∀ i, R (f i) (g i)) : R (s.inf f) (s.inf g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s _ ih => simp only [Finset.inf_insert]; exact h.inf (hr i) ih


variable [CompleteSpace X] [CompleteSpace Y]

lemma iInf {ι : Type*} (hc : IsClosed {p : X × Y | R p.1 p.2}) (ht : R ⊤ ⊤)
    {f : ι → X} {g : ι → Y} (hr : ∀ i, R (f i) (g i)) : R (⨅ i, f i) (⨅ i, g i) :=
  hc.mem_of_tendsto ((tendsto_finset_inf f).prodMk_nhds (tendsto_finset_inf g))
    (Filter.Eventually.of_forall fun s => h.finset_inf ht s hr)

end RoomLink
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
