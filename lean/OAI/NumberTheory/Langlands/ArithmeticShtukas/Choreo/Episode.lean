module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Hall
public import OAI.NumberTheory.Langlands.LatticeModifications.RushWeather
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise

/-!
# Endpoint of a horizontal appointment

An Episode is the phase of a ceremony after it has reached a year
stage, with static ground rows. The season and climate at this
trajectory are recorded independent of deal and root, to aim for
the issuance of claims at all deployments here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Supply Rush Emission Oasis Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

section
variable {K : Ac.{0}} [Tensor K] {s : Script} {q : Film l K s}
  {g : Tune l a} {D : Daylight S} {f : Face}
  {T : I → Terrain l fun _ => a} {t : Terrain l fun _ => a}
  {β : TempoBand U} {d : Deck U} {m : (s.theme I).Records}

lemma Tune.Sky.pass (h : g.Sky D U f T t) (o : Hall β f g.pair.face d)
    (fair : Fair β f T) {j} (pos : 0 < j) : (g.dial j).Pass D d T t :=
  ⟨h.approval pos, o.covers, f, o.toUnder, h.season, fun _ m => fair.inside (o.all _ m)⟩

lemma Tune.Sky.licensed (h : g.Sky D U f T t)
    (o : Here β f g.pair.face (q.patch T) d m)
    (fair : Fair β f T) {j} (pos : 0 < j) :
    (Well.mk d T t m).Licensed D q.ask (g.dial j) :=
  ⟨h.pass o.toHall fair pos, o.ok⟩

end

structure Episode (l : S.Scope p) (a : S.QuakeShape) (V : UFrame J) where
  γ : TempoBand (stage V)
  f : Face
  T : J → Terrain l fun _ => a
  t : Terrain l fun _ => a
  W : J → ℝ

namespace Episode

variable (e : Episode l a V)

structure OnAir (D : Daylight S) (g : Tune l a) : Prop where
  sky : g.Sky D V e.f e.T e.t
  ci : V.CI
  time : e.γ.time (finalTempo V)
  valid : tempo.Valid
  good : GoodStage e.γ e.f e.T
  unbounded : Tendsto e.W V.f atTop

abbrev terrain : (StageIdx J) → Terrain l fun _ => a :=
  e.T ∘ Sigma.fst

abbrev width : (StageIdx J) → ℝ := e.W ∘ Sigma.fst

abbrev cap : TempoBand (stage V) :=
  ceiling e.γ (finalTempo V)

variable {K : Ac.{0}} [Tensor K] {s : Script}
variable {E : Costumer K}

abbrev well (d : Deck (stage V)) (m : (s.theme (StageIdx J)).Records) :
    Well l a (stage V) s := ⟨d, e.terrain, e.t, m⟩

abbrev Open (q : Film l K s) (g : Tune l a) :=
  Here e.cap e.f g.pair.face (q.finalPatch e.T)

abbrev canon (q : Film l K s) := q.finalPad V e.f e.T
abbrev pad (q : Film l K s) (j) := q.pad e.f (e.T j)

/-- In particular for Preview stutter rows (P4), the raw record of
the canonical take repeats unchanged along a fiber of e.T. -/
lemma canon_data (q : Film l K s) (j : J) (i : Rush.Index) :
    (e.canon q).data ⟨j, i⟩ = (e.pad q j).data i := rfl

variable {e} {D : Daylight S} {g : Tune l a}

namespace OnAir

variable (h : e.OnAir D g)
include h

lemma nonempty : e.f.Nonempty :=
  ⟨_, h.sky.sub g.left_mem⟩

lemma stage_sky : g.Sky D (stage V) e.f e.terrain e.t :=
  h.sky.reindex (stageStep V).reindex

lemma pos : ∀ᶠ j in V.f, 1 ≤ e.W j := h.unbounded.eventually (eventually_ge_atTop _)

lemma stage_unbounded : Tendsto e.width (stage V).f atTop :=
  h.unbounded.comp (stageStep V).reindex.tendsto

variable {P : Lander.Plate l E s} {q : Fuel}

lemma active (warm : P.Warm q) :
    P.film.Active e.γ P.dials (fun _ => q.d) e.f e.T e.W :=
  warm.active h.ci h.nonempty h.valid h.time h.good h.pos

lemma capped : e.cap.time (finalTempo V) := ⟨h.time, le_rfl⟩

lemma canon (warm : P.Warm q) :
    e.Open P.film g {(e.canon P.film).card} (e.canon P.film).data where
  toOver := TempoBand.singleton (a := (e.canon P.film).card) h.capped h.nonempty
  covers _ mem := by
    rw [Finset.mem_singleton.mp mem]
    exact h.sky.sub
  ok := ((h.active warm).pad h.sky.sub).2

lemma stage_pos : ∀ᶠ i in (stage V).f, 1 ≤ e.width i :=
  h.stage_unbounded.eventually (eventually_ge_atTop _)

lemma licensed {k : Film l K s} {d : Deck (stage V)} {m} (o : e.Open k g d m) {j} (pos : 0 < j) :
    (e.well d m).Licensed D k.ask (g.dial j) :=
  h.stage_sky.licensed (q := k) (Here.uncap o) h.good pos

end OnAir
end Episode

/-!
## Upgrading takes

Think of a station record at year stage as one possible take for
the stage. We can upgrade any take by inclusion. Here is the
principle of induction on takes: start at the canonical take and
transport a predicate through upgrades. Here we ask for transport both
ways. This is a specialization of `Uniform` to the episode.
-/

variable {K : Ac.{0}} [Tensor K] {s : Script}

section

variable {R : Theme I} {β : TempoBand U} {f g : Face} {A : R.Patch}

variable (β f g A) in
/-- Inclusion of takes under an agenda. -/
structure Upgrade (d : Deck U) (m : R.Records) (d' : Deck U) (n : R.Records) : Prop where
  src : Here β f g A d m
  tgt : Here β f g A d' n
  sub : d ⊆ d'
  agree : Theme.Agree d m n

variable {x : Years K R} {z : x.Buttons} {k : ℕ → ℕ}
  {d d' : Deck U} {m n : R.Records}

lemma Upgrade.augment
    (e : Upgrade β f g A d m d' n) (h : x.Sunrise β z k A f) (c : Face) :
    Theme.Records.Augment U c m c n 1 :=
  e.src.ok.augments e.tgt.ok e.tgt.valid le_rfl rfl e.sub e.agree one_pos
    (Theme.Rate.of_factors (h.flux e.src.toUnder e.tgt.toUnder e.sub))

lemma Here.age (t : Here β f g A d m) (h : x.Sunrise β z k A f)
    {c : Face} (ne : c.Nonempty) (sub : c ⊆ g) : x.Age U z k d c m :=
  h.age t.toOver t.ok ne (fun _ mem => sub.trans (t.covers _ mem))

lemma Upgrade.incl
    (e : Upgrade β f g A d m d' n) (h : x.Sunrise β z k A f)
    {c : Face} (ne : c.Nonempty) (sub : c ⊆ g) :
    x.Incl U z k c m n 1 :=
  ⟨⟨_, e.src.age h ne sub⟩, ⟨_, e.tgt.age h ne sub⟩, e.augment h c⟩

end

namespace Episode

abbrev Step (e : Episode l a V) (q : Film l K s) (g : Tune l a) :=
  Upgrade e.cap e.f g.pair.face (q.finalPatch e.T)

open Lander

variable {E : Costumer K} {P : Plate l E s} {q : Fuel}
  {D : Daylight S} {e : Episode l a V} {g : Tune l a}

namespace OnAir

variable (h : e.OnAir D g)
include h

lemma capped_sunrise (w : P.Warm q) :
    (P.film.finalYears e.W).Sunrise e.cap (P.buttons e.width)
      (fun _ => q.d) (P.film.finalPatch e.T) e.f :=
  w.sunrise h.nonempty ⟨h.good.season, fun time => h.good.inside time.1⟩ h.stage_pos

lemma uniform [Theme.GrowLaw] (w : P.Warm q)
    (A : Deck (stage V) → (s.theme (StageIdx J)).Records → Prop)
    (step : ∀ {d m d' n}, e.Step P.film g d m d' n → (A d m ↔ A d' n)) :
    ∀ {d m}, e.Open P.film g d m →
      (A d m ↔ A {(e.canon P.film).card} (e.canon P.film).data) := by
  have u : Uniform e.cap e.f g.pair.face (P.film.finalPatch e.T) A :=
    ⟨fun t => (h.capped_sunrise w).can t.toOver,
      fun a b s t => step ⟨a, b, s, t⟩⟩
  exact fun _ _ a => u.iff a rfl (h.canon w) fun _ ht => ht.2

end OnAir
end Episode
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
