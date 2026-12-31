module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paygrade.Downwind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Fixes.Match
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.ListsBasic

/-!
## Return to the lag slot

High folds at restoring turns. The two geometric incarnations, the site
and the plain lag, agree (`../Config/Fixes/Match`); refunding here gives exactly
the chamber evaluation of the initial cycle (the one at zero lag). We
state this also for families of salary stamps on such geometries, so it
applies directly to incomes at awards.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Wall

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes} {l : g.setup.Scope p}

open Supply FieldSetup Scope.Quake Sunset.Tables

namespace Paygrade

open AG AG.Space Cyclic MarkCH

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {d : Donor K} {k : g.d.High → ℤ}

lemma symbolLag (hθ : l.theta = g.frob d.F) (hk : g.Fixes (d.frobs k)) :
    symbolList l (g.d.highFold k) = g.d.low ++ g.d.high := by
  rw [symbolList, symbol, hk.turned l hθ]
  exact g.d.order_map_letter

variable {s : Sunset l} {b : s.Tables}
variable {c : Face} {X Y : Col → g.clock.Color} {j : ℕ}

/-- Arbitrary stamp family depending on the terrain at a slot. -/
abbrev Inkstone (b : s.Tables) (j : ℕ) (c : Face) :=
  ∀ {y} (a : Terrain l y) (h : (a.venue.quake j).SoundWave),
    (b.sunlit _ h c a.sched).book.Stamp

/-- Coupon for access to the unit-valuation desk in a terrain. -/
structure Coupon (s : Sunset l) {y} (a : Terrain l y) (j : ℕ) (c : Face)
    (h : (a.venue.quake j).SoundWave) : Prop where
  fits : a.Fits c
  sunset : s.Fits (a.venue.quake j)
  divided : (a.venue.quake j).Divided
  ordinary : (a.venue.quake j).shape.Ordinary
  valid : ((a.venue.quake j).wheelDial h c a.sched).Valid

lemma lagSound (l : g.setup.Scope p) (k Y j) :
    ((g.plainLag l k Y).venue.quake j).SoundWave :=
  g.shape_neutral l _ _

lemma lagCoupon (hθ : l.theta = g.frob d.F) (hk : g.Fixes (d.frobs k))
    (h : Eligible s (g.d.highFold k) (g.d.highFold k) X c)
    (e : g.clock.fold p (g.d.highFold k) ∘ X = Y) (j : ℕ) :
    Coupon s (g.plainLag l k Y) j c (lagSound l k Y j) := by
  subst Y
  have eq := hk.bankMatches l hθ X
  let P (t : Sigma (Terrain l)) := ∀ h, Coupon s t.2 j c h
  refine (show P ⟨_, _⟩ from (congrArg P eq).mpr ?_) _
  intro _
  exact ⟨h.fits, h.sunset, h.divided, rfl, h.valid⟩

section

variable [BM (Space l.ground.k)] [WTProgram (l.roster Unit)] (i : Inkstone b j c)

lemma Inkstone.transport {y y'} {a : Terrain l y} {a' : Terrain l y'}
    (eq : (⟨_, a⟩ : Sigma (Terrain l)) = ⟨_, a'⟩)
    (h : (a.venue.quake j).SoundWave) (h' : (a'.venue.quake j).SoundWave)
    (e) (v) :
    b.yieldOn _ h' c a'.sched (degree g) 0 (i a' h')
        (transfer (l.setting Unit).wtRep e v) =
      b.yieldOn _ h c a.sched (degree g) 0 (i a h) v := by
  cases eq
  rfl

end

variable [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
variable [Good (pt l.ground.k)] [MarkActionLaws p l.ground.k g.n g.setup.Emb]
variable [Crossing p l.ground.k g.n g.setup.Emb]
variable {roots : g.setup.Emb → Fin g.n → ℂˣ}

abbrev Ticket (l : g.setup.Scope p) [BM (Space l.ground.k)] :=
  MarkCH (l.setting Unit).wtRep ((g.slot l).profile false).word

/-- The initial cycle at the initial configuration. -/
def Voucher (t : States l roots) (v : Ticket l) : Prop :=
  ∃ e, transfer (l.setting Unit).wtRep e (t.state (g.d.initial l.perm) t.orbit.z) = v

lemma clew_refund (hθ : l.theta = g.frob d.F) (hk : g.Fixes (d.frobs k))
    {t : States l roots} {v : Ticket l} (hv : Voucher t v) :
    ∃ e, clew t (g.d.highFold k) (t.orbit.refund d k) =
      transfer (l.setting Unit).wtRep e v := by
  have turn : (g.d.highFold k).turn = 0 + g.d.fullTurns l.perm (g.lapsAt d k) := by
    rw [zero_add, Scope.perm, hθ]
    exact (g.fullTurns_lapsAt d hk).symm
  obtain ⟨e, rfl⟩ := hv
  have f := symbolLag hθ hk
  exact ⟨e.symm.trans (word_cast l _ f), by
    rw [clew_cast t f, ← stateAt_move t (g.d.initial l.perm)
      (figure l _ f) _ (g.lapsAt d k) rfl turn, DetOrbit.move_refund,
      transfer_twice]
    rfl⟩

variable [WTProgram (l.roster Unit)]

lemma salary_refund (i : Inkstone b j c) (r₀ : g.d.Leg → ℝ)
    (hθ : l.theta = g.frob d.F) (hk : g.Fixes (d.frobs k))
    (e : g.clock.fold p (g.d.highFold k) ∘ X = Y)
    {t : States l roots} {v : Ticket l} (hv : Voucher t v) :
    let f := g.d.highFold k
    salary b t r₀ f X c (i (site l f f X) (sound l f f)) (t.orbit.refund d k) =
      scale p r₀ f *
        b.yieldOn _ (lagSound l k Y j) c (g.plainLag l k Y).sched (degree g) 0
          (i (g.plainLag l k Y) (lagSound l k Y j)) v := by
  subst Y
  obtain ⟨e, hw⟩ := clew_refund hθ hk hv
  dsimp only
  erw [salary_apply, hw]
  congr 1
  exact i.transport (hk.bankMatches l hθ X)
    (lagSound l _ _ j) (sound l _ _) e v

end Paygrade
end OAI.NumberTheory.Langlands.ArithmeticShtukas
