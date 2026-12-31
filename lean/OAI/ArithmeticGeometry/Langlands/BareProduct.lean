module

import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Langlands.ScoreAction
public import OAI.NumberTheory.Langlands.Mark.Circuit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WireEmbedding.WireAct
public import OAI.NumberTheory.Langlands.IndepPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Fresh

/-!
# External product law via nominal supports
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open ArithmeticIntersections.Packet

open Cardinal

instance : ActsOnScores Sym := {}
instance : ActsOnScores Mark.Circuit := {}

section

variable {s t : Set Wire}

set_option backward.isDefEq.respectTransparency.types false in
/-- Two disjoint embeddings of wire pools fixing prescribed wires. -/
theorem exists_wire_split (hs : Local s) (ht : Local t) (hd : Disjoint s t) :
    ∃ e f : WireEmbedding, Disjoint (Set.range e) (Set.range f) ∧
      (∀ w ∈ s, e w = w) ∧ ∀ w ∈ t, f w = w := by
  classical
  have hc : #(Bool × Copy) ≤ #Copy := by
    rw [mk_prod, lift_id, lift_id]
    have h : ℵ₀ ≤ #Copy := aleph0_le_continuum.trans continuum_lt_copy.le
    exact mul_le_of_le h ((mk_lt_aleph0 (α := Bool)).le.trans h) le_rfl
  choose p pi pt pn using fun k : Tag => (hs.union ht).exists_fresh hc fun _ => k
  let u : Bool → Set Wire := fun i => if i then s else t
  have hu (i) : u i ⊆ s ∪ t := by cases i <;> simp [u]
  let P (i : Bool) (w : Wire) := if w ∈ u i then w else p w.tag (i,w.copy)
  have tag i w : (P i w).tag = w.tag := by unfold P; split <;> simp [pt]
  have inj {i j a b} (h : P i a = P j b) : i = j ∧ a = b := by
    obtain ⟨k,c⟩ := a; obtain ⟨l,d⟩ := b
    have : k = l := by simpa [tag] using congrArg Wire.tag h
    subst l
    unfold P at h
    split at h <;> split at h
    · rename_i ha hb
      rw [h] at ha
      refine ⟨?_, h⟩
      cases i <;> cases j
      · rfl
      · exact (Set.disjoint_left.mp hd hb ha).elim
      · exact (Set.disjoint_left.mp hd ha hb).elim
      · rfl
    · rename_i ha _; exact (pn _ _ (h ▸ hu _ ha)).elim
    · rename_i hb; exact (pn _ _ (h.symm ▸ hu _ hb)).elim
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pi k h)
      exact ⟨rfl,rfl⟩
  let e (i : Bool) := WireEmbedding.ofWire (P i) (fun _ _ h => (inj h).2) (tag i)
  refine ⟨e true, e false, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · rintro _ ⟨a,rfl⟩ ⟨b,h⟩
    simp only [e, WireEmbedding.ofWire_apply] at h
    cases (inj h).1
  · exact fun w hw => by simp [e, P, u, hw]
  · exact fun w hw => by simp [e, P, u, hw]

end

/-- Unit-normalized product law: every two cuts with disjoint supports are
rank-independent. -/
structure BareProduct (L : Type*) [CompleteLattice L] [Ranked L] [MulAction Sym L] : Prop where
  supported (x : L) : Supported x
  one : rk (⊤ : L) = 1
  rk_inf {x y : L} : Apart x y → rk (x ⊓ y) = rk x * rk y

namespace BareProduct

open Combinatorics.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L]
variable [MulAction Sym L] [RankAction Sym L]
variable (h : BareProduct L)
include h

def wire (e : WireEmbedding) : RankHom L L where
  toFun x := e.act x
  map_top' := by
    obtain ⟨g,hg⟩ := e.exists_act_eq (h.supported ⊤)
    exact hg.trans (RankAction.top ..)
  map_bot' := by
    obtain ⟨g,hg⟩ := e.exists_act_eq (h.supported ⊥)
    exact hg.trans (RankAction.bot ..)
  map_inf' x y := by
    have m := e.act_map ((h.supported x).prod (h.supported y))
      (fun p => p.1 ⊓ p.2) (fun g => (RankAction.inf g x y).symm)
    rw [e.act_prod (h.supported _) (h.supported _)] at m
    exact m
  map_sup' x y := by
    have m := e.act_map ((h.supported x).prod (h.supported y))
      (fun p => p.1 ⊔ p.2) (fun g => (RankAction.sup g x y).symm)
    rw [e.act_prod (h.supported _) (h.supported _)] at m
    exact m
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by
    obtain ⟨g,hg⟩ := e.exists_act_eq (h.supported x)
    rw [hg, RankAction.rk_smul, one_mul]

theorem fork {s t : Set Wire} (hs : Local s) (ht : Local t) (hd : Disjoint s t) :
    ∃ p : IndepPair L L L,
      (∀ x : L, Supports s x → p.left x = x) ∧
      ∀ x : L, Supports t x → p.right x = x := by
  obtain ⟨e,f,d,he,hf⟩ := exists_wire_split hs ht hd
  refine ⟨⟨(h.wire e).toBoundedLatticeHom,(h.wire f).toBoundedLatticeHom,?_⟩, ?_, ?_⟩
  rotate_left
  · intro x hx
    exact (e.act_eq hs hx (g := 1) (fun w hw => (one_smul _ w).trans (he w hw).symm)).trans
      (one_smul _ _)
  · intro x hx
    exact (f.act_eq ht hx (g := 1) (fun w hw => (one_smul _ w).trans (hf w hw).symm)).trans
      (one_smul _ _)
  · intro x y
    rw [h.rk_inf]
    · rw [(h.wire e).rk_apply, (h.wire f).rk_apply]
      simp only [wire, one_mul]
    · obtain ⟨u,hu,hx⟩ := h.supported x
      obtain ⟨v,hv,hy⟩ := h.supported y
      exact ⟨_,_,hu.image e, hv.image f, e.supports_act hu hx, f.supports_act hv hy,
        d.mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)⟩

variable [CutOK L]

theorem supported_score (x : Score L) : Supported x := by
  have s : Supported x.ge :=
    (supported_pi mk_real.le).mpr fun t => h.supported _
  obtain ⟨u,hu,hx⟩ := s
  refine ⟨u,hu,fun g hg => ?_⟩
  ext t
  exact congrFun (hx g hg) t

theorem supported_score2 (x : Score2 L) : Supported x := by
  obtain ⟨u,hu,hx⟩ := h.supported_score x.toScore
  exact ⟨u,hu,fun g hg => Score2.toScore_injective (hx g hg)⟩

theorem supported_centered (x : Centered L) : Supported x := by
  obtain ⟨u,hu,hx⟩ := h.supported_score2 x.val
  exact ⟨u,hu,fun g hg => Centered.val_injective (hx g hg)⟩

end BareProduct

end OAI.ArithmeticGeometry.Langlands
