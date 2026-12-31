module
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
public import OAI.NumberTheory.Langlands.BranchPlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under

/-!
# Seasonal duty at an appointment

Low-cost part of the angle criterion for horizontal or vertical
applications. `d` is any root deck; only the actual site of the scheduled
run is in play here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig

open LatticeModifications Supply Theme Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

structure Cordial (d : Deck U) (f : Face) (s : I → Schedule S.clock)
    (b : U.Branch V) (T : J → Terrain l y) (q : ℝ) : Prop where
  season : Terrain.Season V f T
  after : ∀ c ∈ d, Terrain.Season.After f b T c.tempo.regime.lo
  quotients : Schedule.Quotients s b.reindex (fun j => (T j).sched) f (fun _ => q)

variable {d : Deck U} {f : Face} {s : I → Schedule S.clock}
  {b : U.Branch V} {T : J → Terrain l y} {q : ℝ}

abbrev proceed (d : Deck U) (b : U.Branch V) : Deck V :=
  d.play b.playback

lemma proceed_sync (h : d.Valid) (b : U.Branch V) : Deck.Sync b.base d (proceed d b) :=
  h.sync_play b.playback

lemma proceed_under (h : d.Under f) (b : U.Branch V) : (proceed d b).Under f := by
  have e := proceed_sync h.valid b
  refine ⟨e.right,e.nonempty_iff.mp h.nonempty,?_,?_⟩
  · intro c hc
    obtain ⟨_,ha,rfl⟩ := (Deck.mem_play _).mp hc
    exact h.shape _ ha
  · intro c hc
    obtain ⟨_,ha,rfl⟩ := (Deck.mem_play _).mp hc
    exact h.sub _ ha

namespace Cordial

lemma cards (k : Cordial d f s b T q) :
    ∀ c ∈ proceed d b, Terrain.Season.In f T c.tempo.regime.lo := by
  intro c hc
  obtain ⟨_,ha,rfl⟩ := (Deck.mem_play _).mp hc
  exact b.tendsto.eventually (k.after _ ha)

lemma epoch (k : Cordial d f s b T q) (h : d.Under f) :
    Terrain.Season.In f T (proceed d b).epoch :=
  let e := proceed_under h b
  k.cards _ (e.valid.first_mem e.nonempty)

lemma sub (k : Cordial d f s b T q) {e : Deck U} (i : e ⊆ d) :
    Cordial e f s b T q :=
  ⟨k.season,fun _ hc => k.after _ (i hc),k.quotients⟩

lemma mono (k : Cordial d f s b T q) {g : Face} (i : g ⊆ f) :
    Cordial d g s b T q :=
  ⟨k.season.mono i,fun _ hc => Eventually.mono (k.after _ hc) fun _ x => x.mono i,
   k.quotients.sub i⟩

end Cordial

variable {K : Type} {W : UFrame K}

def Traces (b : U.Branch V) (c : U.Branch W) (g : K → J) : Prop :=
  ∀ i, Tendsto g (c.over i).f (b.over i).f

namespace Traces

lemma trans {K' : Type} {W' : UFrame K'} {c : U.Branch W} {c' : U.Branch W'}
    {g : K → J} {g' : K' → K}
    (h : Traces b c g) (h' : Traces c c' g') : Traces b c' (g ∘ g') :=
  fun i => (h i).comp (h' i)

lemma after {c : U.Branch W} {g : K → J} (h : Traces b c g) (D) :
    Tendsto g (c.after D).f (b.after D).f :=
  fun _ u => c.eventually_after_iff.mpr ((b.eventually_after_iff.mp u).mono fun i w => h i w)

lemma tends {c : U.Branch W} {g : K → J} (h : Traces b c g) : Tendsto g W.f V.f :=
  fun _ u => c.eventually_iff.mpr (h.after _ (b.eventually_iff.mp u))

lemma base {c : U.Branch W} {g : K → J} (h : Traces b c g) :
    ∀ᶠ x in W.f, b.base (g x) = c.base x := by
  refine c.eventually_iff.mpr (.of_forall fun i => ?_)
  filter_upwards [(h i).eventually (b.back i),c.back i] with x a d using a.trans d.symm

lemma extend (b : U.Branch V) (c : V.Branch W) :
    Traces b (b.trans c) c.base :=
  fun _ => c.tendsto_after _

lemma sigma (b : U.Branch V) :
    Traces b (.left U b.over) Sigma.snd :=
  fun _ _ u => u

lemma inverse (b : U.Branch V) :
    (UFrame.Branch.left U b.over).Bridges b id (fun j => ⟨b.base j,j⟩) where
  base _ := rfl
  traces i := by
    intro Z h
    change ∀ᶠ j in (b.over i).f, (⟨b.base j,j⟩ : Sigma _) ∈ Z
    change ∀ᶠ j in (b.over i).f, (⟨i,j⟩ : Sigma _) ∈ Z at h
    filter_upwards [h,b.back i] with j a e
    rwa [e]

end Traces

lemma Cordial.trace (k : Cordial d f s b T q) {c : U.Branch W} {g : K → J}
    (h : Traces b c g) :
    Cordial d f s c (T ∘ g) q where
  season := k.season.reindex ⟨g,h.tends⟩
  after _ hc := Eventually.mono (k.after _ hc) fun _ x =>
    x.reindex ⟨g,h.after _⟩
  quotients := {
    pos := k.quotients.pos
    lim a ha := by
      refine ((k.quotients.lim a ha).comp h.tends).congr' ?_
      filter_upwards [h.base] with x e
      change (s (b.base (g x))).pixel a / _ = _
      rw [e]
      rfl
  }

variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
variable {b' : U'.Branch V'} {d' : Deck U'}

/-- A sample match for an actual entry deck. -/
lemma proceed_bridges {f : I' → I} {g : J' → J}
    (k : b.Bridges b' f g) (s : Deck.Sync f d d') :
    Deck.Sync g (proceed d b) (proceed d' b') := by
  have h := proceed_sync s.left b
  have h' := proceed_sync s.right b'
  refine ⟨⟨h.right,h'.right,h.names.symm.trans (s.names.trans h'.names),?_⟩,?_⟩
  · intro a a' ha ha' e
    obtain ⟨_,hx,rfl⟩ := (Deck.mem_play _).mp ha
    obtain ⟨_,hx',rfl⟩ := (Deck.mem_play _).mp ha'
    obtain ⟨p,r,n⟩ := s.cards hx hx' e
    exact ⟨p.roll k,r,n⟩
  · intro a a' y y' ha ha' hy hy' e e'
    obtain ⟨_,w,rfl⟩ := (Deck.mem_play _).mp ha
    obtain ⟨_,w',rfl⟩ := (Deck.mem_play _).mp ha'
    obtain ⟨_,z,rfl⟩ := (Deck.mem_play _).mp hy
    obtain ⟨_,z',rfl⟩ := (Deck.mem_play _).mp hy'
    rw [← h.cmp w w' ha ha' rfl rfl, ← h'.cmp z z' hy hy' rfl rfl]
    exact s.cmp w w' z z' e e'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
