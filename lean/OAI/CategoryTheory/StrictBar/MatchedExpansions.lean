import OAI.CategoryTheory.StrictBar.ColoredMatchings
import OAI.CategoryTheory.StrictBar.Subdivision

/-!
An expansion assigns a terminal actor to each paired or loose pin and extends compatible maps of
matchings.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable {x y : WeightedSites C true} {M : Matching x} {n : ℕ}

namespace Matching

def Owns (M : Matching x) (p : StrictBar.Pin x) : Prop :=
  M.peer p = p ∨ p.sign = true

structure Edge (M : Matching x) (p q : StrictBar.Pin x) : Prop where
  pos : p.sign = true
  neg : q.sign = false
  to_neg : M.peer p = q

namespace Edge

variable {p q : StrictBar.Pin x} (h : M.Edge p q)
include h

lemma to_pos : M.peer q = p := h.to_neg ▸ M.involutive p

lemma ne : p ≠ q := fun e => by have := h.pos; rw [e, h.neg] at this; cases this

lemma owns : M.Owns p := Or.inr h.pos

lemma not_owns : ¬ M.Owns q := by
  rw [Owns, h.to_pos, h.neg]
  simp [h.ne]

end Edge

lemma edge_cases (M : Matching x) (p) :
    M.peer p = p ∨ M.Edge p (M.peer p) ∨ M.Edge (M.peer p) p := by
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  have k := M.signs p h
  cases e : p.sign
  · rw [e] at k
    exact Or.inr ⟨Bool.eq_true_of_not_eq_false k, e, M.involutive p⟩
  · rw [e] at k
    exact Or.inl ⟨e, Bool.eq_false_iff.mpr k, rfl⟩

def cell (M : Matching x) (p : StrictBar.Pin x) : Set (StrictBar.Pin x) := {p, M.peer p}

lemma cell_peer (M : Matching x) (p) : M.cell (M.peer p) = M.cell p := by
  ext
  simp [cell, M.involutive, or_comm]

lemma cell_iff (M : Matching x) (p q) :
    M.cell p = M.cell q ↔ p = q ∨ M.peer p = q := by
  constructor
  · intro e
    have : q ∈ M.cell p := by rw [e]; exact Or.inl rfl
    rcases this with rfl|e'
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton_iff.mp e').symm
  · rintro (rfl|rfl)
    · rfl
    · exact (M.cell_peer p).symm

end Matching

structure MatchedExpansion (M : Matching x) (n : ℕ) extends SubdividedExtension x n where
  plug : StrictBar.Pin x → toStrandExtension.Extra
  same (p q) : plug p = plug q ↔ p = q ∨ M.peer p = q
  separate (p i q) : arm p i ≠ plug q
  all (u : toStrandExtension.Extra) : (∃ p i, arm p i = u) ∨ ∃ p, plug p = u

namespace MatchedExpansion

instance (M : Matching x) (n) : Nonempty (MatchedExpansion M n) := by
  obtain ⟨L, ⟨e⟩⟩ := StrandExtension.arrange x ((StrictBar.Pin x × Fin n) ⊕ Set.range M.cell)
  refine ⟨{ toStrandExtension := L
            arm := fun p i => e (.inl (p, i))
            inj := fun h => Prod.mk.inj (Sum.inl.inj (e.injective h))
            plug := fun p => e (.inr ⟨M.cell p, _, rfl⟩)
            same := fun p q => by simp only [e.apply_eq_iff_eq, Sum.inr.injEq,Subtype.mk.injEq,M.cell_iff]
            separate := fun _ _ _ h => by cases e.injective h
            all := ?_ }⟩

  intro u
  obtain ⟨⟨p,i⟩|⟨_,p,rfl⟩,rfl⟩ := e.surjective u
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

def std (M : Matching x) (n) : MatchedExpansion M n := Classical.ofNonempty

variable (A : MatchedExpansion M n)

lemma plug_peer (p) : A.plug (M.peer p) = A.plug p :=
  ((A.same ..).mpr (Or.inr rfl)).symm

lemma all_slots (s : Slot A.context) :
    (∃ i, s = A.baseSlot i) ∨ (∃ p i, s = (A.arm p i).val) ∨ ∃ p, s = (A.plug p).val := by
  rcases A.cases s with h|⟨u,rfl⟩
  · exact Or.inl h
  rcases A.all u with ⟨_,_,rfl⟩|⟨_,rfl⟩
  · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

lemma merge (α : Type*) (a : StrictBar.Pin x → Fin n → α) (b : StrictBar.Pin x → α)
    (hc : ∀ p, b (M.peer p) = b p) :
    ∃ F : A.Extra → α, (∀ p i, F (A.arm p i) = a p i) ∧ (∀ p, F (A.plug p) = b p) := by
  have each u : ∃ r, (∀ p i, A.arm p i = u → r = a p i) ∧ (∀ p, A.plug p = u → r = b p) := by
    rcases A.all u with ⟨p,i,rfl⟩|⟨p,rfl⟩
    · exact ⟨a p i, fun _ _ e => by obtain ⟨rfl,rfl⟩ := A.inj e; rfl,
        fun q e => (A.separate p i q e.symm).elim⟩
    · refine ⟨b p, fun q i e => (A.separate q i p e).elim, fun q e => ?_⟩
      rcases (A.same ..).mp e with rfl|rfl
      · rfl
      · exact hc q
  choose F s t using each
  exact ⟨F, fun p i => s _ p i rfl, fun p => t _ p rfl⟩

lemma no_step_plug (p q) : A.plug q ∉ A.steps p :=
  fun h => by obtain ⟨i,e⟩ := A.mem_steps.mp h; exact A.separate p i q e

open Classical in
def terminalPlug (p) := if M.Owns p then [A.plug p] else []

lemma terminalPlug_mem (p u) : u ∈ A.terminalPlug p ↔ M.Owns p ∧ u = A.plug p := by
  unfold terminalPlug; split <;> simp_all

def extendedArms : A.toSubdividedExtension.ExtendedArms where
  tail := A.terminalPlug
  disjointLists := by
    constructor
    · intro p
      rw [terminalPlug]
      split <;> simp [List.nodup_append', A.disjointLists_steps.nodup, A.no_step_plug]
    · intro p q u h k
      beta_reduce at h k
      rw [List.mem_append, terminalPlug_mem] at h k
      rcases h with h|⟨s,rfl⟩
      · rcases k with k|⟨_,rfl⟩
        · exact A.disjointLists_steps.single h k
        · exact (A.no_step_plug _ _ h).elim
      · rcases k with k|⟨t,e⟩
        · exact (A.no_step_plug _ _ k).elim
        rcases (A.same ..).mp e with e|rfl
        · exact e
        · rcases M.edge_cases p with h|h|h
          · exact h.symm
          · exact (h.not_owns t).elim
          · exact (h.not_owns s).elim

lemma tail_of_owns {p} (h : M.Owns p) : A.extendedArms.tail p = [A.plug p] :=
  ite_eq_left h

lemma trail_owner {p} (h : M.Owns p) :
    A.extendedArms.trail p = orientAppend p.sign (A.pinPrefix p (Fin.last n))
      [A.extraAtom (A.plug p)] := by
  rw [A.extendedArms.trail_eq p (Fin.last n), SubdividedExtension.ExtendedArms.extendedArms,
      A.extendedArms.remaining_top, A.tail_of_owns h]
  cases p.sign <;> rfl

lemma joined_edge {p q} (h : M.Edge p q) :
    A.extendedArms.joined p q =
      A.pinPrefix p (Fin.last n) ++ [A.extraAtom (A.plug p)] ++ A.pinPrefix q (Fin.last n) := by
  have t : A.extendedArms.tail q = [] := ite_eq_right h.not_owns
  rw [SubdividedExtension.ExtendedArms.joined, A.trail_owner h.owns, h.pos,
    SubdividedExtension.ExtendedArms.trail, SubdividedExtension.ExtendedArms.full, t, List.append_nil, A.pinPrefix_top q]
  rfl

end MatchedExpansion

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace MatchedExpansion

variable {x : WeightedSites C true} {M : Matching x} {n : ℕ} (A : MatchedExpansion M n)

open Classical in

def endpoints (M : Matching x) (p : StrictBar.Pin x) :=
  if M.peer p = p then [p] else if p.sign then [p, M.peer p] else [M.peer p, p]

lemma endpoints_loose {p} (h : M.peer p = p) : endpoints M p = [p] :=
  ite_eq_left h

lemma endpoints_edge {p q} (h : M.Edge p q) :
    endpoints M p = [p, q] ∧ endpoints M q = [p, q] := by
  simp [endpoints, h.to_neg, h.to_pos, h.pos, h.neg, h.ne, h.ne.symm]

lemma endpoints_peer (M : Matching x) (p) : endpoints M (M.peer p) = endpoints M p := by
  rcases M.edge_cases p with h|h|h
  · rw [h]
  · rw [(endpoints_edge h).1, (endpoints_edge h).2]
  · rw [(endpoints_edge h).1, (endpoints_edge h).2]

lemma endpoints_nodup (M : Matching x) (p) : (endpoints M p).Nodup := by
  unfold endpoints
  split
  · simp
  · rename_i h; split <;> simp [h, Ne.symm h]

lemma endpoints_mem (M : Matching x) (p q) :
    q ∈ endpoints M p ↔ p = q ∨ M.peer p = q := by
  unfold endpoints
  split
  · rename_i h; rw [h, List.mem_singleton, or_self, eq_comm]
  · split <;> rw [List.mem_cons, List.mem_singleton]
    · exact or_congr eq_comm eq_comm
    · exact or_comm.trans (or_congr eq_comm eq_comm)

lemma distribution_exists : ∃ D : A.toSubdividedExtension.Distribution,
    ∀ p, D.allocation (A.plug p) = (endpoints M p).map (fun q => (q, Fin.last n)) := by
  obtain ⟨t, harm, hplug⟩ := A.merge _ (fun p i => [(p, i.castSucc)])
    (fun p => (endpoints M p).map (fun q => (q, Fin.last n)))
    (fun p => by rw [endpoints_peer])
  have owner (u : A.Extra) (s) (h : s ∈ t u) :
      u = Fin.lastCases (A.plug s.1) (A.arm s.1) s.2 := by
    rcases A.all u with ⟨_,_,rfl⟩|⟨_,rfl⟩
    · rw [harm, List.mem_singleton] at h
      subst s; simp
    · rw [hplug] at h
      obtain ⟨q, m, rfl⟩ := List.mem_map.mp h
      rw [Fin.lastCases_last]
      exact (A.same ..).mpr ((endpoints_mem ..).mp m)
  refine ⟨⟨t, ⟨?_, fun h k => (owner _ _ h).trans (owner _ _ k).symm⟩, harm⟩, hplug⟩
  intro u
  rcases A.all u with ⟨_,_,rfl⟩|⟨_,rfl⟩
  · simp [harm]
  · rw [hplug]
    exact (endpoints_nodup ..).map (fun _ _ h => (Prod.mk.inj h).1)

def distribution := A.distribution_exists.choose

lemma allocation_plug (p) : A.distribution.allocation (A.plug p) =
    (endpoints M p).map (fun q => (q, Fin.last n)) :=
  A.distribution_exists.choose_spec p

lemma has_allocation (p) : (p, Fin.last n) ∈ A.distribution.allocation (A.plug p) := by
  rw [allocation_plug]
  exact List.mem_map.mpr ⟨p, (endpoints_mem ..).mpr (Or.inl rfl), rfl⟩

lemma ends {y : WeightedSites C true} {m} {S : SubdividedExtension y m} (F : S.ExtendedArms)
    (φ : Level n → Level m)
    (f : y ⟶ x) : A.distribution.Ends F φ f :=
  fun _ => Or.inl ⟨_, A.has_allocation _⟩

end MatchedExpansion

end

/-! Pathwise box arrow extension. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace MatchedExpansion

variable {x y : WeightedSites C true} {M : Matching x} {N : Matching y} {n m : ℕ}
  (A : MatchedExpansion M n) (B : MatchedExpansion N m)

open SubdividedExtension StrandExtension

/-- Path equations of an extension. -/
structure CompatibleExtension (f : x ⟶ y) (φ : Level m → Level n) (g : A.context ⟶ B.context) : Prop
    extends A.RespectsLevels B.toSubdividedExtension f φ g where
  preservesPairs : A.PreservesPairs B.toStrandExtension f g A.extendedArms.joined
  loose {p} (h : N.peer p = p) :
    expandForest g (B.extendedArms.trail p) = A.extendedArms.trail (pullPin f p)
  edge {p q} (h : N.Edge p q) :
    expandForest g (B.extendedArms.joined p q) = A.extendedArms.joined (pullPin f p) (pullPin f q)

lemma CompatibleExtension.id : A.CompatibleExtension A (𝟙 x) (fun i => i) (𝟙 A.context) where
  toRespectsLevels := .id _
  preservesPairs := .of_id (.id _)
  loose _ := by rw [back_id]; exact expandForest_id_orientArm ..
  edge _ := by
    rw [back_id, back_id]
    unfold ExtendedArms.joined ExtendedArms.trail
    rw [expandForest_append, expandForest_id_orientArm, expandForest_id_orientArm]

variable {A B} {φ : Level m → Level n} {f : x ⟶ y} {g g' : A.context ⟶ B.context}

lemma CompatibleExtension.unique (h : A.CompatibleExtension B f φ g)
    (k : A.CompatibleExtension B f φ g') :
    g = g' := by
  have paired {p q} (e : N.Edge p q) :
      expandForest g [B.extraAtom (B.plug p)] = expandForest g' [B.extraAtom (B.plug p)] := by
    have t := (h.edge e).trans (k.edge e).symm
    rw [B.joined_edge e] at t
    simp only [expandForest_append, h.expandForest_pinPrefix, k.expandForest_pinPrefix] at t
    rwa [List.append_cancel_right_eq, List.append_cancel_left_eq] at t
  refine h.square.eq k.square (h.preservesPairs.same k.preservesPairs)
    (h.toRespectsLevels.eq_pin k.toRespectsLevels) (fun u => ?_)
  rcases B.all u with ⟨p,i,rfl⟩|⟨p,rfl⟩
  · exact h.toRespectsLevels.eq_arm k.toRespectsLevels p i
  rcases N.edge_cases p with e|e|e
  · have t := (h.loose e).trans (k.loose e).symm
    rwa [B.trail_owner (Or.inl e), expandForest_orientAppend, expandForest_orientAppend,
        h.expandForest_pinPrefix, k.expandForest_pinPrefix, orientAppend_cancel] at t
  · exact paired e
  · rw [← B.plug_peer p]
    exact paired e

lemma compatibleExtension_of_sends (mono : Monotone φ)
    (h : B.distribution.Sends A.extendedArms φ f g) :
    A.CompatibleExtension B f φ g where
  toRespectsLevels := h.respectsLevels mono
  preservesPairs := h.path
  loose {p} e := by
    rw [B.trail_owner (Or.inl e), expandForest_orientAppend,
        (h.respectsLevels mono).expandForest_pinPrefix, h.letter,
      Distribution.assignedStrands, B.allocation_plug, endpoints_loose e,
      A.extendedArms.trail_eq _ (φ (Fin.last m)), back_sign]
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ExtendedArms.subinterval_top]
  edge {p q} e := by
    rw [B.joined_edge e, expandForest_append, expandForest_append,
        (h.respectsLevels mono).expandForest_pinPrefix,
      (h.respectsLevels mono).expandForest_pinPrefix, h.letter, Distribution.assignedStrands, B.allocation_plug, (endpoints_edge e).1,
      ExtendedArms.joined, A.extendedArms.trail_eq (pullPin f p) (φ (Fin.last m)),
      A.extendedArms.trail_eq (pullPin f q) (φ (Fin.last m))]
    simp [ExtendedArms.subinterval_top, back_sign, e.pos, e.neg, orientAppend]

lemma exists_compatibleExtension (A : MatchedExpansion M n) (B : MatchedExpansion N m) (f : x ⟶ y)
    (mono : Monotone φ) :
    ∃ g, A.CompatibleExtension B f φ g :=
  let ⟨_, h⟩ := B.distribution.sends A.extendedArms φ f mono
  ⟨_, compatibleExtension_of_sends mono h⟩

lemma CompatibleExtension.sends (h : A.CompatibleExtension B f φ g) (mono : Monotone φ) :
    B.distribution.Sends A.extendedArms φ f g :=
  let ⟨_, k⟩ := B.distribution.sends A.extendedArms φ f mono
  (compatibleExtension_of_sends mono k).unique h ▸ k

lemma CompatibleExtension.live_arm (h : A.CompatibleExtension B f φ g) (mono : Monotone φ) (p i) :
    (A.arm p i).val ∈ live g ↔ p.slot ∈ live f :=
  (h.sends mono).live_full mono (B.ends _ _ _)
    (List.mem_append_left _ (A.mem_steps.mpr ⟨i, rfl⟩))

lemma CompatibleExtension.live_owner (h : A.CompatibleExtension B f φ g) (mono : Monotone φ) {p}
    (hp : M.Owns p) :
    (A.plug p).val ∈ live g ↔ p.slot ∈ live f :=
  (h.sends mono).live_full mono (B.ends _ _ _)
    (List.mem_append_right _ ((A.terminalPlug_mem ..).mpr ⟨hp, rfl⟩))

lemma cases_owner (A : MatchedExpansion M n) (s : Slot A.context) :
    (∃ i, s = A.baseSlot i) ∨ (∃ p i, s = (A.arm p i).val) ∨
      ∃ p, M.Owns p ∧ s = (A.plug p).val := by
  refine (A.all_slots s).imp_right (fun k => k.imp_right ?_)
  rintro ⟨p, rfl⟩
  rcases M.edge_cases p with e|e|e
  · exact ⟨_, Or.inl e, rfl⟩
  · exact ⟨_, e.owns, rfl⟩
  · exact ⟨_, e.owns, by rw [A.plug_peer]⟩

lemma CompatibleExtension.active (h : A.CompatibleExtension B f φ g) (mono : Monotone φ)
    (a : Active f) :
    Active g := by
  intro s
  rcases A.cases_owner s with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,o,rfl⟩
  · exact (h.square.baseSlot_live _).mpr (a _)
  · exact (h.live_arm mono ..).mpr (a _)
  · exact (h.live_owner mono o).mpr (a _)

lemma CompatibleExtension.compl {z : WeightedSites C true} {R : Matching z} {k}
    {H : MatchedExpansion R k}
    {a : x ⟶ z} {ψ : Level k → Level n} {b : A.context ⟶ H.context}
    (h : A.CompatibleExtension B f φ g) (mono : Monotone φ)
    (hb : A.CompatibleExtension H a ψ b) (mon : Monotone ψ) (c : live a = (live f)ᶜ) :
    live b = (live g)ᶜ := by
  ext s
  rw [Set.mem_compl_iff]
  rcases A.cases_owner s with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,o,rfl⟩
  · rw [h.square.baseSlot_live, hb.square.baseSlot_live, c, Set.mem_compl_iff]
  · rw [h.live_arm mono, hb.live_arm mon, c, Set.mem_compl_iff]
  · rw [h.live_owner mono o, hb.live_owner mon o, c, Set.mem_compl_iff]

lemma CompatibleExtension.slotMap_owner (h : A.CompatibleExtension B f φ g) (mono : Monotone φ)
    {p} (hp : M.Owns (pullPin f p)) :
    slotMap g (A.plug (pullPin f p)).val = some (B.plug p).val :=
  (h.sends mono).tail_slotMap (B.has_allocation p)
    ((A.terminalPlug_mem ..).mpr ⟨hp, rfl⟩)

end MatchedExpansion

end

/-! Box transport on states. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

variable {x y z : WeightedSites C true} {M : State x} {N : State y} {R : State z}
  {n m k : ℕ} {f : x ⟶ y}

namespace CompatibleStates

lemma pairedAt_edge (h : CompatibleStates f M N) {j p q} (e : PairedAt f j p q) :
    M.toMatching.Edge p q :=
  ⟨e.signs.1, e.signs.2, (h.pairedAt e.pairedBy).1⟩

lemma edge_cases (h : CompatibleStates f M N) {p q} (e : N.toMatching.Edge p q) :
    M.toMatching.Edge (pullPin f p) (pullPin f q) ∨
      (M.peer (pullPin f p) = pullPin f p ∧ M.peer (pullPin f q) = pullPin f q) := by
  have mk : M.peer (pullPin f p) = pullPin f q → M.toMatching.Edge (pullPin f p) (pullPin f q) :=
    fun t => ⟨(back_sign ..).trans e.pos, (back_sign ..).trans e.neg, t⟩
  rcases h.peer_cases p with t|t
  · rcases h.peer_cases q with u|u
    · exact Or.inr ⟨t, u⟩
    · rw [e.to_pos] at u
      exact Or.inl (mk (by rw [← u, M.involutive]))
  · exact Or.inl (mk (by rw [t, e.to_neg]))

end CompatibleStates

abbrev State.MatchedExpansion (M : State x) (n) := StrictBar.MatchedExpansion M.toMatching n

namespace MatchedExpansion

open SubdividedExtension

variable {A : M.MatchedExpansion n} {B : N.MatchedExpansion m} {H : R.MatchedExpansion k}
  {φ : Level m → Level n} {g : A.context ⟶ B.context}

lemma CompatibleExtension.live_plug (h : A.CompatibleExtension B f φ g) (mono : Monotone φ)
    (fit : CompatibleStates f M N) (p) :
    (A.plug p).val ∈ live g ↔ p.slot ∈ live f := by
  rcases M.edge_cases p with e|e|e
  · exact h.live_owner mono (Or.inl e)
  · exact h.live_owner mono e.owns
  · rw [← A.plug_peer p, h.live_owner mono e.owns, fit.live_iff]

lemma CompatibleExtension.slotMap_plug (h : A.CompatibleExtension B f φ g) (mono : Monotone φ)
    (fit : CompatibleStates f M N) (p) :
    slotMap g (A.plug (pullPin f p)).val = some (B.plug p).val := by
  rcases M.edge_cases (pullPin f p) with e|e|e
  · exact h.slotMap_owner mono (Or.inl e)
  · exact h.slotMap_owner mono e.owns
  · have r := fit.stays p e.ne
    have u : M.Owns (pullPin f (N.peer p)) := r ▸ e.owns
    rw [← A.plug_peer (pullPin f p), r, h.slotMap_owner mono u, B.plug_peer]

lemma CompatibleExtension.comp {L : Matching x} {A : MatchedExpansion L n}
    {g : A.context ⟶ B.context}
    {ψ : Level k → Level m} {a : y ⟶ z} {b : B.context ⟶ H.context}
    (h : A.CompatibleExtension B f φ g) (j : B.CompatibleExtension H a ψ b)
      (fit : CompatibleStates a N R) :
    A.CompatibleExtension H (f ≫ a) (φ ∘ ψ) (g ≫ b) where
  toRespectsLevels := h.toRespectsLevels.comp j.toRespectsLevels
  preservesPairs := h.preservesPairs.comp j.preservesPairs j.square (fun u => h.edge (fit.pairedAt_edge u))

  loose e := by rw [expandForest_comp,j.loose e,h.loose (fit.loose e),back_comp]
  edge e := by
    rw [back_comp, back_comp, expandForest_comp, j.edge e]
    rcases fit.edge_cases e with u|⟨u,v⟩
    · exact h.edge u
    · unfold ExtendedArms.joined
      rw [expandForest_append, h.loose u, h.loose v]

end MatchedExpansion

variable {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)

namespace Matching

abbrev mirrorExtension (L : Matching x) := (L.unmarkedState.mirrorExtension s hs).toMatching

variable (L : Matching x)

lemma mirrorExtension_peer (p) :
    (L.mirrorExtension s hs).peer (mirrorPin s hs x p) = mirrorPin s hs x (L.peer p) := rfl

lemma mirrorExtension_free (p) :
    (L.mirrorExtension s hs).peer (mirrorPin s hs x p) = mirrorPin s hs x p ↔ L.peer p = p := by
  rw [mirrorExtension_peer, Equiv.apply_eq_iff_eq]

lemma mirrorExtension_edge (p q) :
    (L.mirrorExtension s hs).Edge (mirrorPin s hs x q) (mirrorPin s hs x p) ↔ L.Edge p q := by
  constructor
  · intro h
    refine ⟨?_, ?_, (mirrorPin s hs x).injective h.to_pos⟩
    · simpa only [mirror_sign, Bool.not_eq_false'] using h.neg
    · simpa only [mirror_sign, Bool.not_eq_true'] using h.pos
  · intro h
    exact ⟨by rw [mirror_sign, h.neg]; rfl, by rw [mirror_sign, h.pos]; rfl, by rw [mirrorExtension_peer, h.to_pos]⟩

end Matching

namespace MatchedExpansion
open SubdividedExtension

variable {L : Matching x}

abbrev mirrorExtension (A : MatchedExpansion L n) :
    MatchedExpansion (L.mirrorExtension s hs) n where
  toSubdividedExtension := A.toSubdividedExtension.mirrorExtension s hs
  plug p := A.plug ((mirrorPin s hs x).symm p)
  same p q := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
    obtain ⟨q, rfl⟩ := (mirrorPin s hs x).surjective q

    rw [L.mirrorExtension_peer, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    exact A.same p q
  separate _ _ _ := A.separate _ _ _
  all u := by
    rcases A.all u with ⟨p,i,rfl⟩|⟨p,rfl⟩
    · exact Or.inl ⟨mirrorPin s hs x p, i, rfl⟩
    · exact Or.inr ⟨mirrorPin s hs x p, rfl⟩

lemma mirrorExtension_pinPrefix (A : MatchedExpansion L n) (p i) :
    (A.mirrorExtension s hs).pinPrefix (mirrorPin s hs x p) i = (A.pinPrefix p i).reverse :=
  A.pinPrefix_mirrorExtension s hs p i

lemma mirrorExtension_trail (A : MatchedExpansion L n) {p} (u : L.peer p = p) :
    (A.mirrorExtension s hs).extendedArms.trail (mirrorPin s hs x p) =
      (A.extendedArms.trail p).reverse := by
  rw [trail_owner _ (Or.inl ((L.mirrorExtension_free ..).mpr u)), trail_owner _ (Or.inl u),
    mirrorExtension_pinPrefix, mirror_sign]
  cases p.sign <;> simp only [orientAppend, Bool.not_false, Bool.not_true, ite_true,
    Bool.false_eq_true, ite_false, List.reverse_append, List.reverse_singleton] <;> rfl

lemma mirrorExtension_joined (A : MatchedExpansion L n) {p q} (e : L.Edge p q) :
    (A.mirrorExtension s hs).extendedArms.joined (mirrorPin s hs x q) (mirrorPin s hs x p) =
      (A.extendedArms.joined p q).reverse := by
  rw [joined_edge _ ((L.mirrorExtension_edge ..).mpr e), A.joined_edge e, mirrorExtension_pinPrefix,
      mirrorExtension_pinPrefix,
    List.reverse_append, List.reverse_append, List.reverse_singleton, ← List.append_assoc,
    (A.same p q).mpr (Or.inr e.to_neg)]
  rfl

lemma CompatibleExtension.mirrorExtension {A : M.MatchedExpansion n} {B : N.MatchedExpansion m}
    {φ : Level m → Level n} {g : A.context ⟶ B.context}
    (h : A.CompatibleExtension B f φ g) (fit : CompatibleStates f M N) :
    (A.mirrorExtension s hs).CompatibleExtension (B.mirrorExtension s hs) ((flipped s hs).map f) φ
      (s.totalMap.map g) where
  toRespectsLevels := h.toRespectsLevels.mirrorExtension s hs
  preservesPairs := h.preservesPairs.mirrorExtension s hs (fun k => (A.mirrorExtension_joined s hs (fit.pairedAt_edge k)).symm)
  loose {p} u := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs y).surjective p
    have e := (N.mirrorExtension_free s hs p).mp u
    rw [mirrorExtension_trail s hs B e, expandForest_flip s hs, h.loose e, back_flip,
      mirrorExtension_trail s hs A (fit.loose e)]
  edge {p q} u := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs y).surjective p
    obtain ⟨q, rfl⟩ := (mirrorPin s hs y).surjective q
    have e := (N.mirrorExtension_edge s hs q p).mp u
    rw [mirrorExtension_joined s hs B e, expandForest_flip s hs, h.edge e, back_flip, back_flip]
    rcases fit.edge_cases e with k|⟨k,w⟩
    · exact (A.mirrorExtension_joined s hs k).symm
    · rw [ExtendedArms.joined, ExtendedArms.joined, List.reverse_append,
          mirrorExtension_trail s hs A w,
        mirrorExtension_trail s hs A k]

end MatchedExpansion

end

end OAI.CategoryTheory.StrictBar
