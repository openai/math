import OAI.CategoryTheory.StrictBar.MatchedExpansions

/-!
Free expansions of pin arms admit monotone reindexing and the maps needed for an extra degeneracy.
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

variable {x : WeightedSites C true} {n m k : ℕ}

structure FreeExpansion (x : WeightedSites C true) (n : ℕ) extends SubdividedExtension x n where
  all (u : toStrandExtension.Extra) : ∃ p i, arm p i = u

namespace FreeExpansion

open SubdividedExtension StrandExtension
variable (A : FreeExpansion x n) (B : FreeExpansion x m) (H : FreeExpansion x k)

abbrev start (x : WeightedSites C true) : FreeExpansion x 0 where
  toStrandExtension := vacant x
  arm _ := Fin.elim0
  inj {_ _ i} := Fin.elim0 i
  all u := isEmptyElim u

lemma distribution_exists : Nonempty A.toSubdividedExtension.Distribution := by
  choose p i e using A.all
  refine ⟨⟨fun u => [(p u, (i u).castSucc)], ⟨by simp, ?_⟩, ?_⟩⟩
  · intro u v _ h k
    obtain ⟨hp, hi⟩ := Prod.mk.inj
      ((List.mem_singleton.mp h).symm.trans (List.mem_singleton.mp k))
    exact (e u).symm.trans ((congrArg₂ A.arm hp (Fin.castSucc_injective _ hi)).trans (e v))
  · intro q j
    obtain ⟨a, b⟩ := A.inj (e (A.arm q j))
    rw [a, b]

structure MonotoneRoute (m n : ℕ) where
  depth : Level m → Level n
  mono : Monotone depth
  top : depth (Fin.last m) = Fin.last n

lemma MonotoneRoute.ext {φ ψ : MonotoneRoute m n} (h : ∀ i, φ.depth i = ψ.depth i) : φ = ψ := by
  cases φ; cases ψ; cases funext h; rfl

abbrev MonotoneRoute.self (n) : MonotoneRoute n n := ⟨_, monotone_id, rfl⟩

abbrev MonotoneRoute.comp (φ : MonotoneRoute m n) (ψ : MonotoneRoute k m) : MonotoneRoute k n :=
  ⟨_, φ.mono.comp ψ.mono, by simp only [Function.comp_apply, ψ.top, φ.top]⟩

abbrev MonotoneRoute.end (m n) : MonotoneRoute m n :=
  ⟨fun _ => Fin.last n, monotone_const, rfl⟩

def MonotoneRoute.add (f : Level m → Level n) (mf : Monotone f) : MonotoneRoute (m+1) (n+1) where
  depth := Fin.lastCases (Fin.last _) (fun i => (f i).castSucc)
  mono := by
    intro i j h
    beta_reduce
    cases j using Fin.lastCases
    · rw [Fin.lastCases_last]
      exact Fin.le_last _
    cases i using Fin.lastCases
    · exact ((Fin.castSucc_lt_last _).not_ge h).elim
    · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact mf h
  top := Fin.lastCases_last

lemma MonotoneRoute.add_cast (f : Level m → Level n) (mf : Monotone f) (i) :
    (add f mf).depth i.castSucc = (f i).castSucc := by simp [add]

lemma existsExpansionMap (φ : MonotoneRoute m n) :
    ∃ g, A.RespectsLevels B.toSubdividedExtension (𝟙 x) φ.depth g ∧ Active g := by
  obtain ⟨D⟩ := B.distribution_exists
  obtain ⟨g, h⟩ := D.sends A.exactExtendedArms φ.depth (𝟙 x) φ.mono
  have e : D.Ends A.exactExtendedArms φ.depth (𝟙 x) := by
    intro b
    right
    rw [φ.top, ExtendedArms.extendedArms, A.exactExtendedArms.remaining_top]
    cases (pullPin _ b).sign <;> rfl
  refine ⟨g, h.respectsLevels φ.mono, fun s => ?_⟩
  have a := Active.id x
  rcases A.cases s with ⟨_,rfl⟩|⟨u,rfl⟩
  · exact (h.square.baseSlot_live _).mpr (a _)
  · obtain ⟨p, i, rfl⟩ := A.all u
    exact (h.live_full φ.mono e
      (List.mem_append_left _ (A.mem_steps.mpr ⟨i, rfl⟩))).mpr (a _)

def expansionMap (φ : MonotoneRoute m n) := (A.existsExpansionMap B φ).choose

lemma expansionMap_respectsLevels (φ : MonotoneRoute m n) :
    A.RespectsLevels B.toSubdividedExtension (𝟙 x) φ.depth (A.expansionMap B φ) :=
  (A.existsExpansionMap B φ).choose_spec.1

lemma expansionMap_active (φ : MonotoneRoute m n) : Active (A.expansionMap B φ) :=
  (A.existsExpansionMap B φ).choose_spec.2

lemma pinPrefix_ext {L : StrandExtension x} {g h : L.context ⟶ B.context}
    (sg : L.LiesOver B.toStrandExtension (𝟙 x) g) (sh : L.LiesOver B.toStrandExtension (𝟙 x) h)
    (w : ∀ p i, expandForest g (B.pinPrefix p i) = expandForest h (B.pinPrefix p i)) : g = h := by
  refine sg.eq_id sh (fun p => by rw [← B.pinPrefix_zero, w]) (fun u => ?_)
  obtain ⟨p, i, rfl⟩ := B.all u
  have t := w p i.succ
  rwa [B.pinPrefix_succ, expandForest_orientAppend, expandForest_orientAppend, w,
      orientAppend_cancel] at t

lemma eq_expansionMap (φ : MonotoneRoute m n) {g}
    (h : A.RespectsLevels B.toSubdividedExtension (𝟙 x) φ.depth g) : g = A.expansionMap B φ :=
  B.pinPrefix_ext h.square (A.expansionMap_respectsLevels B φ).square
    (fun p i => (h.expandForest_pinPrefix p i).trans
        ((A.expansionMap_respectsLevels ..).expandForest_pinPrefix p i).symm)

lemma expansionMap_fill (φ : MonotoneRoute m n) : A.fill ≫ A.expansionMap B φ = B.fill :=
  (A.expansionMap_respectsLevels B φ).square.trans (id_comp _)

lemma expansionMap_start (φ : MonotoneRoute m 0) : (start x).expansionMap B φ = B.fill :=
  (id_comp _).symm.trans ((start x).expansionMap_fill B φ)

lemma expansionMap_pinPrefix (φ : MonotoneRoute m n) (p i) :
    expandForest (A.expansionMap B φ) (B.pinPrefix p i) = A.pinPrefix p (φ.depth i) := by
  rw [(A.expansionMap_respectsLevels ..).expandForest_pinPrefix, back_id]

lemma expansionMap_id : A.expansionMap A (MonotoneRoute.self n) = 𝟙 A.context :=
  (A.eq_expansionMap _ _ (.id _)).symm

lemma expansionMap_comp (φ : MonotoneRoute m n) (ψ : MonotoneRoute k m) :
    A.expansionMap B φ ≫ B.expansionMap H ψ = A.expansionMap H (φ.comp ψ) := by
  have t := (A.expansionMap_respectsLevels B φ).comp (B.expansionMap_respectsLevels H ψ)
  rw [id_comp] at t
  exact A.eq_expansionMap _ _ t

end FreeExpansion

abbrev LooseExpansion (x : WeightedSites C true) (n : ℕ) := MatchedExpansion (loose x).toMatching n

namespace LooseExpansion

variable (A : LooseExpansion x n) (B : LooseExpansion x m)

open SubdividedExtension FreeExpansion

lemma plug_injective : Function.Injective A.plug := by
  intro p q e
  rcases (A.same ..).mp e with h|h <;> exact h

abbrev freeExpansion : FreeExpansion x (n+1) where
  toStrandExtension := A.toStrandExtension
  arm p := Fin.lastCases (A.plug p) (A.arm p)
  inj {p q i j} := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact fun h => ⟨A.plug_injective h, trivial⟩
    · exact fun h => (A.separate _ _ _ h.symm).elim
    · exact fun h => (A.separate _ _ _ h).elim
    · exact fun h => ⟨(A.inj h).1, congrArg _ (A.inj h).2⟩
  all u := by
    rcases A.all u with ⟨p,i,rfl⟩|⟨p,rfl⟩
    · exact ⟨p, i.castSucc, by simp⟩
    · exact ⟨p, Fin.last n, by simp⟩

lemma freeExpansion_cast (p) (i : Fin n) : A.freeExpansion.arm p i.castSucc = A.arm p i := by
  simp [freeExpansion]

lemma freeExpansion_plug (p) : A.freeExpansion.arm p (Fin.last n) = A.plug p := by
  simp [freeExpansion]

lemma pinPrefix_cast (p) (i : Level n) :
    A.freeExpansion.pinPrefix p i.castSucc = A.pinPrefix p i := by
  induction i using Fin.induction with
  | zero =>
    change A.freeExpansion.pinPrefix p 0 = _
    rw [pinPrefix_zero, pinPrefix_zero]
  | succ i ih =>
    rw [show i.succ.castSucc = i.castSucc.succ by rfl,
      pinPrefix_succ, A.pinPrefix_succ, ih, A.freeExpansion_cast]

lemma pinPrefix_last (p) :
    A.freeExpansion.pinPrefix p (Fin.last (n+1)) = A.extendedArms.trail p := by
  rw [show Fin.last (n+1) = (Fin.last n).succ by rfl,
    pinPrefix_succ, A.pinPrefix_cast, A.freeExpansion_plug, A.trail_owner (Or.inl rfl)]

lemma eq_expansionMap {φ : Level m → Level n} (mono : Monotone φ) {g}
    (h : A.CompatibleExtension B (𝟙 x) φ g) :
    g = A.freeExpansion.expansionMap B.freeExpansion (MonotoneRoute.add φ mono) := by
  refine A.freeExpansion.eq_expansionMap B.freeExpansion (MonotoneRoute.add φ mono) ⟨h.square,
      fun p i => ?_⟩
  cases i using Fin.lastCases
  · rw [MonotoneRoute.top, A.pinPrefix_last, B.pinPrefix_last]
    exact h.loose rfl
  · rw [MonotoneRoute.add_cast, A.pinPrefix_cast, B.pinPrefix_cast]
    exact h.expandForest_pinPrefix ..

end LooseExpansion

end

/-! Carrying a single-letter layout into loose boxes at level zero. -/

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

namespace WeightedInsertion

open StrandExtension SubdividedExtension FreeExpansion
variable {i : I} (d : Fin 2 → C i) (hs : shape (d 0) ≠ strand)
  (ha : shape (d 1) = strand) (price : ℕ → ℝ)

abbrev pinIndexPin : PinIndex d ≃ StrictBar.Pin (weightedSite d hs price) where
  toFun n := ⟨⟨(0 : Fin 1), n⟩, n.isLt⟩
  invFun p := ⟨p.index, p.lt_count⟩
  left_inv _ := rfl
  right_inv _ := Pin.ext (InputPort.ext (@Subsingleton.elim (Fin 1) _ _ _) rfl)

abbrev extraStrandInsertion : StrandExtension (weightedSite d hs price) where
  context := (StrandInsertion.unitAction d ha).pair
  drop := (StrandInsertion.unitAction d ha).toSite
  strandProjection := StrandProjection.of_cut (StrandInsertion.unitAction d ha).cuts (fun _ => ha)
  baseSlot _ := (0 : Fin 2)
  baseSlot_slotMap s := by
    obtain rfl := @Subsingleton.elim (Fin 1) _ s 0
    change slotMap ((fiberIncl C i).map (StrandInsertion.proj d 0)) _ = _
    rw [Grothendieck.slotMap_fiberInclusion, TermContext.slotMap_some_iff]
    rw [show (StrandInsertion.proj d 0).term (0 : Fin 1) =
      SubstitutionSystem.var (StrandInsertion.pair d) 0 by rfl, SubstitutionSystem.used_var]
    rfl
  fill := (StrandInsertion.unitAction d ha).fill
  ok := (StrandInsertion.unitAction d ha).fill_toSite

abbrev letter : (extraStrandInsertion d hs ha price).Extra :=
  ⟨(1 : Fin 2), fun ⟨_, h⟩ => (by decide : (0 : Fin 2) ≠ 1) h⟩

lemma unique_extra (u : (extraStrandInsertion d hs ha price).Extra) : u = letter d hs ha price := by
  refine Subtype.ext ?_
  have k : u.val ≠ (0 : Fin 2) := fun h => u.2 ⟨(0 : Fin 1), h.symm⟩
  exact (by decide : ∀ i : Fin 2, i ≠ 0 → i = 1) _ k

variable (n : PinIndex d)

abbrev insert :
    (extraStrandInsertion d hs ha price).context ⟶ (start (weightedSite d hs price)).context :=
  StrandInsertion.inducedOp d hs ha n n.isLt

lemma insert_square : (extraStrandInsertion d hs ha price).LiesOver
    (start (weightedSite d hs price)).toStrandExtension (𝟙 _) (insert d hs ha price n) :=
  (StrandInsertion.fill_inducedOp ..).trans (id_comp _).symm

lemma extraStrandInsertion_expandForest (m : PinIndex d) :
    let K := extraStrandInsertion d hs ha price
    let Z := start (weightedSite d hs price)
    let p := pinIndexPin d hs price m
    expandForest (insert d hs ha price n) [Z.pin p] =
      orientAppend p.sign [K.pin p] (if m = n then [K.extraAtom (letter d hs ha price)] else
          []) := by
  intro K Z p
  rw [expandForest_one]
  have f :
      forest (insert d hs ha price n) (0 : Fin 1) = StrandInsertion.inputSupport (shape (d 0)) n :=
    (forest_fiberIncl ..).trans (StrandInsertion.wiring_portInsertion d hs ha n n.isLt)
  change (forest (insert d hs ha price n) (0 : Fin 1)).root m =
    orientAppend ((shape (d 0)).outgoing m) _ _
  rw [f]

  simp only [StrandInsertion.inputSupport, ite_eq_left m.isLt, Fin.val_inj]
  cases (shape (d 0)).outgoing m <;> split <;> rfl

omit ha in
lemma last_zero (A : LooseExpansion (weightedSite d hs price) 0) (p) :
    expandForest (A.freeExpansion.expansionMap (start _) (MonotoneRoute.end 0 1))
      [(start _).pin p] =
      orientAppend p.sign [A.pin p] [A.extraAtom (A.plug p)] := by
  rw [← (start _).pinPrefix_zero, A.freeExpansion.expansionMap_pinPrefix]
  change A.freeExpansion.pinPrefix _ (Fin.last 1) = _
  rw [LooseExpansion.pinPrefix_last, A.trail_owner (Or.inl rfl), show Fin.last 0 = 0 from rfl,
      A.pinPrefix_zero]

lemma exists_expansion (A : LooseExpansion (weightedSite d hs price) 0) :
    ∃ g : (StrandInsertion.unitAction d ha).pair ⟶ A.context,
      Active g ∧ slotMap g (1 : Fin 2) = some (A.plug (pinIndexPin d hs price n)).val ∧
      (StrandInsertion.unitAction d ha).fill ≫ g = A.fill ∧
      g ≫ A.freeExpansion.expansionMap (start _) (MonotoneRoute.end 0 1) =
        StrandInsertion.inducedOp d hs ha n n.isLt := by
  classical
  let V := pinIndexPin d hs price
  let K := extraStrandInsertion d hs ha price
  let s := letter d hs ha price
  let read (u : A.Extra) : List K.Extra := if u = A.plug (V n) then [s] else []
  have mr (u v) : v ∈ read u ↔ u = A.plug (V n) := by
    unfold read; split
    · exact iff_of_true (List.mem_singleton.mpr (unique_extra ..)) (by assumption)
    · exact iff_of_false (by simp) (by assumption)

  have pack : DisjointLists read :=
    ⟨fun _ => by unfold read; split <;> simp,
      fun h k => ((mr ..).mp h).trans ((mr ..).mp k).symm⟩
  obtain ⟨g, h⟩ := install (𝟙 _) _ read DisjointLists.empty pack (by simp)
  refine ⟨g, ?_, (h.letter_slotMap _ s).mpr ((mr ..).mpr rfl),
    h.square.trans (id_comp _), ?_⟩
  · intro i
    rcases K.cases i with ⟨_,rfl⟩|⟨u,rfl⟩
    · exact (h.square.baseSlot_live _).mpr (Active.id _ _)
    · exact ⟨_, (h.letter_slotMap _ u).mpr ((mr ..).mpr rfl)⟩
  · let t := MonotoneRoute.end 0 1
    let Z := start (weightedSite d hs price)
    have sq := h.square.comp (A.freeExpansion.expansionMap_respectsLevels Z t).square
    rw [id_comp] at sq
    refine sq.eq_id (insert_square d hs ha price n) ?_ (fun u => (u.2 ⟨_, rfl⟩).elim)
    intro p
    obtain ⟨m, rfl⟩ := V.surjective p
    rw [extraStrandInsertion_expandForest, expandForest_comp, last_zero, expandForest_orientAppend, h.pin,
        h.letter, back_id, orientArm_nil]
    dsimp only [read]
    simp only [A.plug_injective.eq_iff, V.apply_eq_iff_eq]
    split <;> rfl

end WeightedInsertion

end

end OAI.CategoryTheory.StrictBar
