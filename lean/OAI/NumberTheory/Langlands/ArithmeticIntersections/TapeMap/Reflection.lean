module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.PhaseProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.SmallDescent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalCoordinates

/-!
# Reflecting phases through a captured hull
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open _root_.MeasureTheory Arith

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {m : Map R S}
variable {G : Type} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [T2Space G]

def Supports (Z : Set S.C) (d : PrimeMotion Q G) : Prop :=
  ∀ p ∈ d.retained, ∀ x y, (∀ X ∈ Z, x.len X = y.len X) → d.h p x = d.h p y

omit [BorelSpace G] [CompactSpace G] in
theorem exists_support {d : PrimeMotion Q G} (hd : d.Valid) :
    ∃ Z : Set S.C, Z.Countable ∧ Supports Z d := by
  choose z hz _ hz' using fun p : d.retained =>
    Place.exists_countable_eval _ (hd.continuous p.property)
  refine ⟨⋃ p, z p, Set.countable_iUnion hz, fun p hp x y h => ?_⟩
  exact hz' ⟨p,hp⟩ x y fun _ hx => h _ (Set.mem_iUnion.mpr ⟨_,hx⟩)

variable [Ambient R] [Ambient S] (E : EvalAssumption)
include E

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G] in
private theorem motion_reflect (hm : m.Matches P Q Set.univ)
    {d' : PrimeMotion Q G} (hd : d'.Valid) (hz : Supports (Set.range m.c.obj) d') :
    ∃ d : PrimeMotion P G, d.Valid ∧ d.retained = d'.retained ∧
      (∀ p ∈ d'.retained, d'.h p = d.h p ∘ m.eval _ _) ∧
      d.measure = d'.measure := by
  have aux (p : Nat.Primes) : ∃ f : P.Eval p → G, Continuous f ∧
      (p ∈ d'.retained → d'.h p = f ∘ m.eval _ _) := by
    by_cases hp : p ∈ d'.retained
    · have k := hm.eq (Set.mem_univ p)
      have e := E _ hm.strong k
      choose g hg using e.surjective
      have eh : d'.h p = (d'.h p ∘ g) ∘ m.eval _ _ := by
        funext x
        apply hz p hp x (g (m.eval _ _ x))
        rintro _ ⟨X,rfl⟩
        rw [← e.len k, ← e.len k, hg]
      have cf := m.continuous_eval (P.place p) (Q.place p)
      refine ⟨_, (cf.isClosedMap.isQuotientMap cf e.surjective).continuous_iff.mpr ?_,
        fun _ => eh⟩
      rw [← eh]
      exact hd.continuous hp
    · exact ⟨fun _ => 1, continuous_const, fun h => (hp h).elim⟩
  choose f hf eq using aux
  let d : PrimeMotion P G := ⟨d'.retained, f⟩
  have v : d.Valid :=
    ⟨(hm.mono (Set.subset_univ _)).source, hd.sparse, fun {_} _ => hf _, fun p => (hf p).measurable⟩
  refine ⟨d, v, rfl, eq, ?_⟩
  rw [← (motionProof E).measure (hm.mono (Set.subset_univ _)) v]
  classical
  funext p
  unfold PrimeMotion.measure
  change (if p ∈ d'.retained then _ else _) = _
  split_ifs with hp
  · unfold PrimeMotion.law
    rw [eq p hp]
    rfl
  · rfl

variable [SlotInput] {L} {t : Tape P L} {u : Tape Q L} {l : t.Label G} {l' : u.Label G}

theorem Change.reflect [IsDense R] (x : Change m.toAddMap 1 t u)
    (hm : m.Matches P Q Set.univ)
    (rat : ∀ B y X, (u.S B y).Rational (x.slot B y X) → (t.S B y).Rational X)
    (c : x.Cells l l') {d' : PrimeMotion Q G}
    (h : l'.Phase d') (hz : Supports (Set.range m.c.obj) d') :
    ∃ d : PrimeMotion P G, l.Phase d ∧ d.retained = d'.retained ∧
      ∀ p ∈ d'.retained, d'.h p = d.h p ∘ m.eval _ _ := by
  have ht := (x.valid_iff_matches (hm.mono (Set.subset_univ _))).mp h.tape
  have hl := c.valid_iff.mp h.label
  have s := SlotInput.slots x c ht h.tape hl h.label
  have hr (f) (k : l'.Regular f) : l.Regular f := by
    intro B y
    apply rat
    rw [← s]
    exact k ..
  obtain ⟨d, v, r, eq, w⟩ := motion_reflect E hm h.motion hz
  refine ⟨d, ⟨⟨ht, v, hl, s.of_separation hr h.separation, ?_, ?_⟩, ?_⟩, r, eq⟩
  · rw [r, ← x.uses]; exact h.subset
  · intro p hp
    have := v.places.spec hp
    rw [r] at hp
    have := h.motion.places.spec hp
    have e := E _ hm.strong (hm.eq (Set.mem_univ p))
    have hp' : p ∈ t.uses := x.uses ▸ h.subset hp
    have k := h.localAt hp
    rw [eq p hp] at k
    exact (c.localAt_iff CellsVisible.of_dense hp' _ _ e.surjective e.reads).mp k
  · rw [PrimeMotion.Horizon, w]; exact h.horizon

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
