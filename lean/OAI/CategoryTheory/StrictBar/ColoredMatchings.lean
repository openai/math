import OAI.CategoryTheory.StrictBar.PinMatching

/-!
A state is a partial matching of pins with a distinguished subset of edges. Its pullback records
both surviving and paired pins.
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

structure Matching (x : WeightedSites C true) where
  peer : StrictBar.Pin x → StrictBar.Pin x
  involutive (p : StrictBar.Pin x) : peer (peer p) = p
  signs (p : StrictBar.Pin x) (edge : peer p ≠ p) : (peer p).sign ≠ p.sign
  weight_peer (p : StrictBar.Pin x) : (peer p).weight = p.weight

structure State (x : WeightedSites C true) extends Matching x where
  dark : Set (StrictBar.Pin x)
  edge {p} : p ∈ dark → peer p ≠ p
  close {p} : p ∈ dark → peer p ∈ dark

variable {x : WeightedSites C true}

lemma Matching.ext {M N : Matching x} (h : ∀ p, M.peer p = N.peer p) : M = N := by
  cases M; cases N; cases funext h; rfl

namespace State

variable {M N : State x}

lemma mk_ext (e : M.toMatching = N.toMatching) (t : M.dark = N.dark) : M = N := by
  cases M; cases N; cases e; cases t; rfl

lemma ext (h : ∀ p, M.peer p = N.peer p) (t : M.dark = N.dark) : M = N :=
  mk_ext (Matching.ext h) t

lemma dark_peer (M : State x) (p) : M.peer p ∈ M.dark ↔ p ∈ M.dark :=
  ⟨fun h => (M.involutive p) ▸ M.close h, M.close⟩

instance : Finite (State x) := by
  classical
  exact Finite.of_injective (fun M => (M.peer, M.dark)) (fun _ _ h =>
    ext (congrFun (Prod.mk.inj h).1) (Prod.mk.inj h).2)

structure Adds (M N : State x) : Prop where
  stays (p) : M.peer p ≠ p → M.peer p = N.peer p
  reflectsDark : N.dark ⊆ M.dark

instance : PartialOrder (State x) where
  le := Adds
  le_refl _ := ⟨fun _ _ => rfl, Set.Subset.rfl⟩
  le_trans M N R h k := by
    change Adds M N at h
    change Adds N R at k
    refine ⟨?_, k.reflectsDark.trans h.reflectsDark⟩
    intro p e
    exact (h.stays p e).trans (k.stays p (by rw [← h.stays p e]; exact e))
  le_antisymm M N h k := by
    change Adds M N at h
    change Adds N M at k
    refine ext ?_ (k.reflectsDark.antisymm h.reflectsDark)
    intro p
    by_cases e : M.peer p = p
    · by_cases t : N.peer p = p
      · exact e.trans t.symm
      · exact (k.stays p t).symm
    exact h.stays p e

lemma adds (h : M ≤ N) : Adds M N := h

lemma pairs (e : M.toMatching = N.toMatching) (h : N.dark ⊆ M.dark) : M ≤ N :=
  Adds.mk (fun _ _ => by rw [e]) h

lemma subsingleton (h : x.Portless) : Subsingleton (State x) :=
  ⟨fun _ _ => ext (fun p => ((Pin.empty h).false p).elim)
    (Set.ext fun p => ((Pin.empty h).false p).elim)⟩

end State

def Matching.unmarkedState (M : Matching x) : State x := ⟨M,∅, fun h => h.elim, fun h => h.elim⟩

abbrev loose (x : WeightedSites C true) :=
  Matching.unmarkedState (x := x) ⟨id, fun _ => rfl, fun _ h => False.elim (h rfl), fun _ => rfl⟩

lemma State.le_unmarked (M : State x) : M ≤ M.toMatching.unmarkedState :=
  pairs rfl (Set.empty_subset _)

lemma Matching.loose_le (M : Matching x) : loose x ≤ M.unmarkedState :=
  State.Adds.mk (fun _ h => False.elim (h rfl)) (Set.empty_subset _)

instance : Nonempty (State x) := ⟨loose x⟩

end

/-! Transport conditions for states along arbitrary sheet arrows. -/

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

variable {x y z : WeightedSites C true}

/-- Admissibility of the source state, given a target. -/
structure CompatibleStates (f : x ⟶ y) (M : State x) (N : State y) : Prop where
  pairedAt {p q} : PairedBy f p q → M.peer p = q ∧ p ∈ M.dark
  stays (p) : M.peer (pullPin f p) ≠ pullPin f p → M.peer (pullPin f p) = pullPin f (N.peer p)
  reflectsDark {p} : p ∈ N.dark → pullPin f p ∈ M.dark

/-- Exact on the live part. -/
structure ExactState (f : x ⟶ y) (M : State x) (N : State y) : Prop where
  pairedAt {p q} : PairedBy f p q → M.peer p = q ∧ p ∈ M.dark
  peer (p) : M.peer (pullPin f p) = pullPin f (N.peer p)
  dark (p) : pullPin f p ∈ M.dark ↔ p ∈ N.dark

variable {M M' : State x} {N N' : State y} {R : State z}
  {f : x ⟶ y} {g : y ⟶ z}

lemma compatibleStates_id : CompatibleStates (𝟙 x) M M' ↔ M ≤ M' := by
  constructor
  · intro h
    exact State.Adds.mk (fun p => by simpa only [back_id] using h.stays p)
      (fun _ t => by simpa only [back_id] using h.reflectsDark t)
  · intro h
    exact ⟨fun t => (not_pairedBy_id t).elim,
      fun p => by rw [back_id,back_id]; exact (State.adds h).stays p,
      fun t => by rw [back_id]; exact (State.adds h).reflectsDark t⟩

namespace CompatibleStates

lemma id (M : State x) : CompatibleStates (𝟙 x) M M := compatibleStates_id.mpr le_rfl

variable (h : CompatibleStates f M N)
include h

lemma loose {p} (e : N.peer p = p) : M.peer (pullPin f p) = pullPin f p := by
  by_contra k
  exact k ((h.stays p k).trans (congrArg (pullPin f) e))

lemma dark {p} (u : pullPin f p ∈ M.dark) :
    M.peer (pullPin f p) = pullPin f (N.peer p) :=
  h.stays p (M.edge u)

lemma pale {p} (e : (pullPin f p) ∉ M.dark) : p ∉ N.dark :=
  fun d => e (h.reflectsDark d)

lemma pale_live {p : StrictBar.Pin x} (e : p ∉ M.dark) (l : p.slot ∈ live f) :
    ∃ q, pullPin f q = p :=
  (lineSlot_cases l).resolve_right (by rintro ⟨_, t⟩; exact e (h.pairedAt t).2)

lemma peer_cases (p) :
    M.peer (pullPin f p) = pullPin f p ∨ M.peer (pullPin f p) = pullPin f (N.peer p) :=
  or_iff_not_imp_left.mpr (h.stays p)

lemma live_peer {p : StrictBar.Pin x} (l : p.slot ∈ live f) :
    (M.peer p).slot ∈ live f := by
  rcases lineSlot_cases l with ⟨q,rfl⟩ | ⟨_,t⟩
  · rcases h.peer_cases q with k|k <;> rw [k] <;> exact ⟨_,back_slotMap ..⟩
  · rw [(h.pairedAt t).1]
    exact t.flip.live

lemma live_iff (p : StrictBar.Pin x) : (M.peer p).slot ∈ live f ↔ p.slot ∈ live f :=
  ⟨fun l => M.involutive p ▸ h.live_peer l, h.live_peer⟩

lemma comp (k : CompatibleStates g N R) : CompatibleStates (f ≫ g) M R where
  pairedAt t := by
    rcases pairedBy_comp_cases f g t with t|⟨a,b,u,rfl,rfl⟩
    · exact h.pairedAt t
    · have d := h.reflectsDark (k.pairedAt u).2
      exact ⟨by rw [h.dark d, (k.pairedAt u).1], d⟩
  stays p := by
    rw [back_comp, back_comp]
    intro e
    rw [h.stays _ e, k.stays _ (fun t => e (h.loose t))]
  reflectsDark d := by rw [back_comp]; exact h.reflectsDark (k.reflectsDark d)

lemma up (k : N ≤ N') : CompatibleStates f M N' := by
  simpa using h.comp (compatibleStates_id.mpr k)

end CompatibleStates

namespace ExactState

variable (h : ExactState f M N)
include h

lemma compatibleStates : CompatibleStates f M N :=
  ⟨h.pairedAt, fun p _ => h.peer p, fun d => (h.dark _).mpr d⟩

lemma comp (k : ExactState g N R) : ExactState (f ≫ g) M R where
  pairedAt := (h.compatibleStates.comp k.compatibleStates).pairedAt
  peer p := by rw [back_comp,back_comp,h.peer,k.peer]
  dark p := by rw [back_comp,h.dark,k.dark]

end ExactState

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

variable {x y z : WeightedSites C true} {M M' : State x} {N : State y} {R : State z}
  {f : x ⟶ y} {g : x ⟶ z}

lemma ExactState.le_cover
    (h : ∀ i : Slot x, ∃ (y : WeightedSites C true) (f : x ⟶ y) (N : State y),
      i ∈ live f ∧ CompatibleStates f M' N ∧ ExactState f M N) : M' ≤ M := by
  refine State.Adds.mk ?_ ?_
  · intro p e
    obtain ⟨_, _, _, l, k, t⟩ := h p.slot
    rcases lineSlot_cases l with ⟨_,rfl⟩ | ⟨_,s⟩
    · rw [k.stays _ e, t.peer]
    · rw [(k.pairedAt s).1, (t.pairedAt s).1]
  · intro p d
    obtain ⟨_, _, _, l, k, t⟩ := h p.slot
    rcases lineSlot_cases l with ⟨_,rfl⟩ | ⟨_,s⟩
    · exact k.reflectsDark ((t.dark _).mp d)
    · exact (k.pairedAt s).2

lemma ExactState.eq_cover
    (h : ∀ i : Slot x, ∃ (y : WeightedSites C true) (f : x ⟶ y) (N : State y),
      i ∈ live f ∧ ExactState f M N ∧ ExactState f M' N) : M = M' := by
  apply le_antisymm <;> apply le_cover <;> intro i <;>
    obtain ⟨_, _, _, l, k, t⟩ := h i
  · exact ⟨_, _, _, l, k.compatibleStates, t⟩
  · exact ⟨_, _, _, l, t.compatibleStates, k⟩

namespace ExactState

lemma max_active (a : Active f) (t : ExactState f M N) (k : CompatibleStates f M' N) : M' ≤ M :=
  le_cover fun i => ⟨_, _, _, a i, k, t⟩

lemma max_pair (c : live g = (live f)ᶜ) (s : ExactState f M N) (t : ExactState g M R)
    (u : CompatibleStates f M' N) (v : CompatibleStates g M' R) : M' ≤ M := by
  apply le_cover
  intro i
  by_cases e : i ∈ live f
  · exact ⟨_, _, _, e, u, s⟩
  · exact ⟨_, _, _, show i ∈ live g from by rw [c]; exact e, v, t⟩

end ExactState

structure PairConstraints (x : WeightedSites C true) where
  reg : StrictBar.Pin x → StrictBar.Pin x → Prop → Prop
  dom : Set (StrictBar.Pin x)
  has (p) : p ∈ dom ↔ ∃ q d, reg p q d
  unique {p q q' d d'} : reg p q d → reg p q' d' → q = q' ∧ d = d'
  flip {p q d} : reg p q d → reg q p d
  law {p q d} : reg p q d →
    (d → q ≠ p) ∧ (q ≠ p → q.sign ≠ p.sign) ∧ q.weight = p.weight

namespace PairConstraints

def Reads (M : State x) (r : PairConstraints x) :=
  ∀ ⦃p q d⦄, r.reg p q d → M.peer p = q ∧ (p ∈ M.dark ↔ d)

lemma Reads.total (r : PairConstraints x) (h : ∀ p, p ∈ r.dom) :
    ∃ M, Reads M r := by
  choose b d t using fun p => (r.has p).mp (h p)
  refine ⟨{ peer := b
            involutive := fun p => (r.unique (t _) (r.flip (t p))).1
            signs := fun p => (r.law (t p)).2.1
            weight_peer := fun p => (r.law (t p)).2.2
            dark := {p | d p}
            edge := fun hp => (r.law (t _)).1 hp
            close := fun hp => (r.unique (r.flip (t _)) (t _)).2.mp hp }, ?_⟩
  intro p q e k
  exact ⟨(r.unique (t p) k).1, (r.unique (t p) k).2.to_iff⟩

lemma Reads.pair (r s : PairConstraints x) (c : s.dom = r.domᶜ) :
    ∃ M, Reads M r ∧ Reads M s := by
  have apart {p q q' d d'} (h : r.reg p q d) (k : s.reg p q' d') : False := by
    have w := (s.has p).mpr ⟨_, _, k⟩
    rw [c] at w
    exact w ((r.has p).mpr ⟨_, _, h⟩)
  let v : PairConstraints x := {
    reg := fun p q d => r.reg p q d ∨ s.reg p q d
    dom := r.dom ∪ s.dom
    has := by simp only [Set.mem_union,r.has,s.has,exists_or]; tauto
    unique := by
      rintro _ _ _ _ _ (h|h) (k|k)
      · exact r.unique h k
      · cases apart h k
      · cases apart k h
      · exact s.unique h k

    flip := Or.imp r.flip s.flip
    law := Or.rec (motive := fun _ => _) r.law s.law }
  obtain ⟨_, h⟩ := total v (fun p => by change _ ∈ r.dom ∪ s.dom; simp [c])
  exact ⟨_, fun _ _ _ k => h (Or.inl k), fun _ _ _ k => h (Or.inr k)⟩

def fromArrow (f : x ⟶ y) (N : State y) : PairConstraints x where
  reg p q d := (PairedBy f p q ∧ d) ∨ ∃ a,
    pullPin f a = p ∧ pullPin f (N.peer a) = q ∧ (a ∈ N.dark ↔ d)
  dom := {p | p.slot ∈ live f}
  has _ := by
    constructor
    · intro l
      rcases lineSlot_cases l with ⟨a,rfl⟩ | ⟨_,s⟩
      · exact ⟨_, _, Or.inr ⟨a, rfl, rfl, Iff.rfl⟩⟩
      · exact ⟨_, _, Or.inl ⟨s, trivial⟩⟩
    · rintro ⟨_,_,⟨h,-⟩ | ⟨_,rfl,_⟩⟩
      · exact h.live
      · exact ⟨_, back_slotMap ..⟩
  unique := by
    rintro _ _ _ _ _ (⟨h,d⟩ | ⟨a,rfl,rfl,t⟩) (⟨k,e⟩ | ⟨b,u,rfl,v⟩)
    · exact ⟨h.unique k, propext (iff_of_true d e)⟩
    · cases h.not_back b u
    · cases k.not_back a rfl
    · obtain rfl := back_injective f u
      exact ⟨rfl, propext (t.symm.trans v)⟩

  flip := by
    rintro _ _ _ (⟨h,d⟩ | ⟨a,rfl,rfl,t⟩)
    · exact Or.inl ⟨h.flip, d⟩
    · exact Or.inr ⟨_, rfl, congrArg _ (N.involutive a), (N.dark_peer a).trans t⟩
  law := by
    rintro _ _ _ (⟨h,-⟩ | ⟨a,rfl,rfl,t⟩)
    · exact ⟨fun _ => h.flip.ne, fun _ => h.flip.sign, h.flip.weight⟩
    · rw [back_sign, back_sign, ← back_same_weight, ne_eq, (back_injective f).eq_iff]
      exact ⟨fun d => N.edge (t.mpr d), N.signs _, N.weight_peer _⟩

lemma exactState (h : Reads M (fromArrow f N)) : ExactState f M N where
  pairedAt t :=
    let w := h (Or.inl ⟨t, trivial⟩)
    ⟨w.1, w.2.mpr trivial⟩
  peer p := (h (Or.inr ⟨p, rfl, rfl, Iff.rfl⟩)).1
  dark p := (h (Or.inr ⟨p, rfl, rfl, Iff.rfl⟩)).2

end PairConstraints

lemma exactState_active (a : Active f) (N : State y) : ∃ M, ExactState f M N := by
  obtain ⟨_, h⟩ := PairConstraints.Reads.total (.fromArrow f N) (fun p => a p.slot)
  exact ⟨_, PairConstraints.exactState h⟩

lemma exactState_pair (c : live g = (live f)ᶜ) (N : State y) (R : State z) :
    ∃ M, ExactState f M N ∧ ExactState g M R := by
  obtain ⟨_, h, k⟩ := PairConstraints.Reads.pair (.fromArrow f N) (.fromArrow g R)
    (congrArg (Pin.slot ⁻¹' ·) c)

  exact ⟨_, PairConstraints.exactState h, PairConstraints.exactState k⟩

end

/-! Reflection of states. -/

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

variable {x y : WeightedSites C true} {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
  (hs : PreservesWiring true s)

namespace State

def push (e : StrictBar.Pin x ≃ StrictBar.Pin y)
    (sign : ∀ p, (e p).sign = !p.sign)
    (pay : ∀ p, (e p).weight = p.weight) (M : State x) : State y where
  peer p := e (M.peer (e.symm p))
  involutive p := by rw [e.symm_apply_apply,M.involutive,e.apply_symm_apply]
  signs p := by
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [e.symm_apply_apply, sign, sign]
    simpa using M.signs p
  weight_peer p := by
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [pay, pay, e.symm_apply_apply, M.weight_peer]
  dark := e.symm ⁻¹' M.dark
  edge {p} h t := M.edge h ((e.symm_apply_apply _).symm.trans (congrArg _ t))
  close h := by
    change e.symm (e _) ∈ M.dark
    rw [e.symm_apply_apply]; exact M.close h

def mirrorExtension (M : State x) :=
  push (mirrorPin s hs x) (mirror_sign s hs) (fun _ => rfl) M

lemma mirrorExtension_peer (M : State x) (p : StrictBar.Pin x) :
    (M.mirrorExtension s hs).peer (mirrorPin s hs x p) = mirrorPin s hs x (M.peer p) := rfl

lemma mirrorExtension_dark (M : State x) (p : StrictBar.Pin x) :
    mirrorPin s hs x p ∈ (M.mirrorExtension s hs).dark ↔ p ∈ M.dark := Iff.rfl

lemma mirrorExtension_le {M N : State x} :
    M.mirrorExtension s hs ≤ N.mirrorExtension s hs ↔ M ≤ N := by
  constructor
  · intro h
    refine Adds.mk (fun p t => ?_) ?_
    · have k := (adds h).stays (mirrorPin s hs x p)
      rw [mirrorExtension_peer, mirrorExtension_peer, ne_eq, Equiv.apply_eq_iff_eq,
          Equiv.apply_eq_iff_eq] at k
      exact k t
    · intro p
      rw [← mirrorExtension_dark s hs N p, ← mirrorExtension_dark s hs M p]
      exact fun t => (adds h).reflectsDark t
  · intro h
    refine Adds.mk ?_ ?_
    · intro p
      obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
      rw [mirrorExtension_peer, mirrorExtension_peer, ne_eq, Equiv.apply_eq_iff_eq,
          Equiv.apply_eq_iff_eq]
      exact (adds h).stays p
    · intro p
      obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
      rw [mirrorExtension_dark, mirrorExtension_dark]
      exact fun t => (adds h).reflectsDark t

variable (x) in
def mirrorExtensionIso : State x ≃o State ((flipped s hs).obj x) where
  toFun := mirrorExtension s hs
  invFun := push (mirrorPin s hs x).symm
    (fun p => by
      obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
      rw [mirror_sign, Bool.not_not]
      rfl) (fun _ => rfl)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := mirrorExtension_le s hs

end State

lemma CompatibleStates.mirrorExtension {f : x ⟶ y} {M : State x} {N : State y}
    (h : CompatibleStates f M N) :
    CompatibleStates ((flipped s hs).map f) (M.mirrorExtension s hs) (N.mirrorExtension s hs) where
  pairedAt {p q} := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs x).surjective p
    obtain ⟨q, rfl⟩ := (mirrorPin s hs x).surjective q
    rw [pairedBy_flip, State.mirrorExtension_peer, Equiv.apply_eq_iff_eq,
        State.mirrorExtension_dark]
    exact h.pairedAt
  stays p := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs y).surjective p
    rw [back_flip, State.mirrorExtension_peer, State.mirrorExtension_peer, back_flip,
      ne_eq, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    exact h.stays p
  reflectsDark {p} := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs y).surjective p
    rw [back_flip, State.mirrorExtension_dark, State.mirrorExtension_dark]
    exact h.reflectsDark

end

end OAI.CategoryTheory.StrictBar
