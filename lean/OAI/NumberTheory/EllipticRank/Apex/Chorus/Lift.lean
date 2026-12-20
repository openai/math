module
public import OAI.NumberTheory.EllipticRank.Apex.Chorus.Flash
public import OAI.NumberTheory.RankCircuits.Virtual.Quote

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

variable [Finite α] [Nonempty α] {v : K →+* L} {I : Type}

open Real (exp)

namespace Theater
variable (T : Theater S v α)
variable (ts : Multiset (Test S L α))

/-- Engine's price of tests plus background tests. -/
def endpoint (qs) := Virtual.quote T.E T.c (ts + qs)

/-- Anchor invariant: can install any tests at their usual price;
if one additionally reaches the flash targets, price goes up by
the Hydro credit. -/
structure Amplifies (D : F.Slot → Set C.M) (f : F.Slot → Row S L)
    (b : Log S L α) : Prop where
  finite : ⊥ < T.cost b.1
  start {qs} (g : Valid T.c (ts + qs)) (x : ℝ) (paid : T.endpoint ts qs ≤ x) :
    T.Reach b x (T.Passes qs)
  finish {qs} (g : Valid T.c (ts + qs)) (x : ℝ)
    {R q} (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ i, 0 ≤ h i)
    (win : T.Reach b x (fun u => T.Passes qs u ∧ T.Shines f a h u)) :
    T.endpoint ts qs + ↑((∑ s, a*C.mass (D s)) + F.payoff R q h) ≤ x

variable {T ts} {c : Cage D} {f : F.Slot → Row S L}

/-- Amplification invariant holds on a block seeded with
implementation of old tests and fresh slot installation.

To start, buy tests using `enter`. Strip off preparation
and slot installation to relate cost to endpoint.
To finish, use `exit` then strip prep; apply `Hydro.earn`
to slot installation + literal flash, with tests already installed. -/
theorem amplify (e : Hydro T.E)
    {t} (impl : Impl v ts t)
    (finite : ⊥ < T.cost t)
    (r : Cage.Ready f t)
    (R : T.Rehearsal) (B : Block R.J) (l : R.J.seed ≤ B.tape)
    (eq : R.J.seed = t + c.ignite f) :
    T.Amplifies ts D f ⟨_, B.physical⟩ := by
  let b : Log S L α := ⟨_, B.physical⟩
  have seed : Physical R.J.seed := eq ▸ impl.physical.add (r.physical c)
  have ign : c.ignite f ≤ R.J.seed := eq ▸ le_add_self
  have old : t ≤ B.tape := (show t ≤ R.J.seed by rw [eq]; exact le_self_add).trans l
  have ready {p} (d : Apart B.tape p) : Cage.Ready f (t+p) := by
    refine ⟨r.rows,r.inj,fun s => ?_⟩
    rw [used_add]
    refine not_or.mpr ⟨r.fresh s,disjoint_left.mp d
      (used_mono (ign.trans l) ?_)⟩
    rw [Cage.used_ignite]
    exact mem_range_self _
  constructor
  · have a := R.free B physical_zero (by simp [used_zero])
    rw [add_zero,add_zero,eq,r.free c T e] at a
    exact finite.trans_eq a.symm
  · intro qs g x paid
    obtain ⟨p,i,d⟩ := implement_fresh v qs (used_fin B.tape)
    refine T.enter b (fun _ m => g.held _ (Multiset.mem_add.mpr (.inr m))) i d x ?_
    change T.cost (B.tape+p) ≤ _
    rw [R.free B i.physical (d.symm.mono_left sdiff_subset),eq,
      add_right_comm,(ready d).free c T e,cost,
      ←(impl.add i (d.mono_left (used_mono old))).quote T.E g]
    exact paid
  · intro qs g x A q wet rate a ha h hn win
    have cmd := cmd_flash (T := T) (b := ⟨_,seed⟩) ign a h
    obtain ⟨p,i,d,paid⟩ := T.exit
      (fun _ m => g.held _ (Multiset.mem_add.mpr (.inr m))) win
      (cmd_flash (b := b) (ign.trans l) a h)
    change T.cost (B.tape + _) ≤ _ at paid
    rw [R.free B (i.physical.add cmd.physical) (by
      rw [used_add]
      refine disjoint_left.mpr fun _ hx => disjoint_right.mp d ?_
      exact Or.resolve_right hx.1 (fun m => hx.2 (cmd.footprint m))),
      eq,←add_assoc,add_right_comm t] at paid
    rw [endpoint,(impl.add i (d.mono_left (used_mono old))).quote T.E g]
    exact (e.earn wet rate ha hn _ _ c f r.inj (ready d).fresh).trans paid

/-- Start a compilation job (for `Reel.exist_rig`), retaining amplification. -/
theorem lift (e : Hydro T.E) (g : Valid T.c ts)
    (finite : ⊥ < T.cost 0)
    (c : Cage D)
    (w : Word S L α) (held : w.All (T.c.Holds (S.core 0))) :
    ∃ (R : T.Rehearsal) (f : F.Slot → Row S L),
      R.J.word = w ∧ R.J.center = 0 ∧ c.ignite f ≤ R.first.tape ∧
      ∀ᶠ B in R.stage, c.ignite f ≤ B.tape ∧
        T.Amplifies ts D f ⟨_,B.physical⟩ := by
  obtain ⟨t,i⟩ := implement v ts
  have m : ⊥ < T.cost t := by
    rw [cost,←i.quote T.E g]
    exact finite.trans_le (quote_lower _ g)
  obtain ⟨f,r⟩ := Cage.ready (F := F) t
  let J : Job S v α := ⟨w,0,∅,finite_empty,t+c.ignite f⟩
  let R : T.Rehearsal :=
    ⟨J,held,.first J (i.physical.add (r.physical c)) (disjoint_empty _).symm⟩
  have base : c.ignite f ≤ R.first.tape := le_add_self
  exact ⟨R,f,rfl,rfl,base,R.began.mono fun B l =>
    ⟨base.trans l,amplify e i m r R B l (c := c) rfl⟩⟩

end Theater
end OAI.NumberTheory.EllipticRank.Apex
