module

public import OAI.NumberTheory.BSD.C14.Separate.Spec
public import OAI.NumberTheory.BSD.C14.Separate.ManyLights
public import OAI.NumberTheory.BSD.C14.Separate.Post

/-!
# Assembly from pricing and flag arguments

Apply the abstract target to the market from pricing, in the literal
system. Both applications of marker tests (within the abstract target,
including the enlargement, and for span bounds themselves)
use a single stage of archimedean places.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14.Separate
open ShaFiniteness Stage Obj HeckeWeil.AR C07 RankCircuits RankCircuits.EC Horiz AG
open scoped HeckeWeil.AR.DualLen

variable {s : Seed} {u : Param}

universe u'

/-- The remaining flags obligation: active parameters give a target
in a market where tests are available. -/
@[expose] def FlagGoal : Prop :=
  ∀ {α : Type u'} {B : Bank α} {V : Type} [Fintype V]
    (M : Market B V) (G : Gauge B) {s : Seed} {u : Param},
    s.Active u → Available M s u → ∃ e : Separator u B, Target M G s e

private theorem small
    {A : AC} [A.Tensor] {w : Word A} {R : Frames w}
    {V : Type} [Fintype V] {stage : StageLights A V} {σ : Shop stage}
    {G : Gauge R.B} {e : Separator u R.B}
    (ht : Target (σ.market R) G s e)
    {B : A.Bundle} (pkt : u.Γ → B.DCut)
    {l : Lighting stage B u 1 (2*s.C / Real.sqrt s.f)}
    (hl : l.Enough u.D (1/s.t) (fun g => pkt (g 0))) :
    e.Small s.m B pkt := by
  have span (b : Reg (Fin s.m)) : e.screen B pkt b =
      testedJoin (fun g : Site u 1 => pkt (g 0)) (fun g => e.shot b (g 0)) :=
    le_antisymm (iSup_le fun t => le_iSup_of_le (fun _ => t) le_rfl)
      (testedJoin_le fun g => le_iSup_of_le (g 0) le_rfl)
  constructor
  · intro b _
    rw [span]
    apply (σ.bargain_join (I := b.bits) (R.page (e.I ∪ b.bits)) ht hl.gen hl.hi
      (fun g a => (b a).val • g 0) ?_ Finset.Subset.rfl).fee_le
    exact fun g _ _ h => congrArg (fun k : Fin s.m => k.val • g 0) (b.dep h)
  · intro b hd
    rw [span]
    let f := R.page (e.I ∪ b.bits)
    have h := ht.small b hd (σ.test f Finset.Subset.rfl hl)
    rw [σ.test_mass, div_le_iff₀] at h
    · exact h
    · rw [AC.Bundle.rank_tens]; exact mul_pos hl.pos f.pos

variable [PktAPI] [PeakAPI] [JetMatAPI] [PktLawAPI] [AC.Coord.LocalAPI]

variable {S : ArithSys} {E : Geo} {F : Amb} [NumberField F]
  {σ : Shop (spots S E F)} {w : Word S.A} {R : Frames w}
  {G : Gauge R.B} {e : Separator u R.B}

private theorem many (tw : LampTwists S) (pr : StableProducts S.A)
    (beam : Beam s E F u) (hs : s.Active u) (ht : Target (σ.market R) G s e) :
    Many S E e := by
  intro c lo hi
  obtain ⟨l,hl,gen⟩ := array_enough S tw pr beam (w := c) (hs.large lo hi)
  constructor
  · intro x _ K T f hf v hv
    exact (σ.bargain_join f ht (gen v hv) hl.hi (fun g a => horiz g (x a))
      (fun g _ _ h => congrArg (horiz g) (x.dep h)) hf).fee_le
  · intro x hx K T f hf v hv
    have h := ht.many x hx c lo hi (σ.test f hf hl)
    rw [σ.test_mass, div_le_iff₀] at h
    · change len (testedJoin (packet S E c v) (fun z => f.back (e.translate
        (fun a => horiz z (x a))))) ≤ _
      exact (len_mono (Shop.join_mono (fun g => packet_mono S g hv) le_rfl)).trans h
    · rw [AC.Bundle.rank_tens]; exact mul_pos hl.pos f.pos

private theorem result (tw : LampTwists S) (pr : StableProducts S.A)
    (beam : Beam s E F u) (hs : s.Active u) (ht : Target (σ.market R) G s e) :
    Result S E s.sizes G e where
  cheap f hf := (σ.bargain f ht hf).fee_le
  absorbs := ht.absorbs
  detects := ht.detects
  small := small ht (fun t => lamp S E s.f t (2 * (s.h : ℝ)))
    (unary_enough S tw beam hs.small)
  many := many tw pr beam hs ht

theorem assemble (flags : FlagGoal.{2})
    (tw : ∀ S : ArithSys, LampTwists S)
    (pr : ∀ S : ArithSys, StableProducts S.A)
    (pricing : ∀ (S : ArithSys) {V : Type} [Fintype V] (s : StageLights S.A V),
      Nonempty (Shop s)) :
    Theorem where
  obtain_separator S E := by
    obtain ⟨s,h⟩ := beam_seed E
    refine ⟨s.sizes, ?_⟩
    filter_upwards [s.eventually_active] with u hs w R G
    obtain ⟨F,_,beam⟩ := h u
    obtain ⟨σ⟩ := pricing S (spots S E F)
    have ha : Available (σ.market R) s u := by
      intro I n d c a b r fit
      obtain ⟨l,hl,_⟩ := array_enough S (tw S) (pr S) beam fit
      exact ⟨σ.test (R.page I) Finset.Subset.rfl hl⟩
    obtain ⟨e,ht⟩ := flags _ G hs ha
    exact ⟨e, result (tw S) (pr S) beam hs ht⟩

end OAI.NumberTheory.BSD.C14.Separate
