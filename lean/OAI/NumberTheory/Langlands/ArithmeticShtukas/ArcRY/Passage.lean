module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Weather

/-!
# Disk corridors along a branch
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace ArcRY

open Supply Nub Filter

variable {I J N : Type}

structure Passage (p : Nat.Primes) (y : N) (U : UFrame I) (V : UFrame J) where
  leg : U.Branch V
  stride : J → Stride p y

namespace Passage

variable {p : Nat.Primes} {U : UFrame I} {V : UFrame J}

section any

variable {y : N} (r : Passage p y U V)

abbrev k := Stride.k ∘ r.stride
abbrev z (e : Bool) (j : J) := (r.stride j).z e
abbrev w := Stride.w ∘ r.stride
abbrev W := Widths.W ∘ r.w

variable [Fintype N] [DecidableEq N]

abbrev band := Stride.band ∘ r.stride
abbrev mine := Stride.mine ∘ r.stride

def Fine (j : J) : Prop :=
  (r.stride j).Thick ∧ (r.band j).Ready (r.w j)

structure Sprawls : Prop where
  escape : ∀ᶠ i in U.f, Pulse.PartialEscape (r.leg.over i) r.k y
  deep (e) : DeepOver r.leg y r.k (r.z e)
  pos (j) : 0 < r.W j
  wide : ∀ᶠ i in U.f, Tendsto r.W (r.leg.over i).f atTop

structure Valid : Prop extends r.Sprawls where
  ready : ∀ᶠ j in V.f, (r.band j).Ready (r.w j)
  smooth : Widths.Smooth V.f r.w

variable {r}

lemma Valid.mine (h : r.Valid) :
    ∀ᶠ i in U.f, Tendsto r.mine (r.leg.over i).f atTop :=
  (eventually_all.mpr h.deep).mono fun _ => Stride.tendsto_mine

lemma Valid.fine (h : r.Valid) : ∀ᶠ j in V.f, r.Fine j :=
  (Stride.thick (r.leg.limits h.mine)).and h.ready

end any

variable {F : Type} [Field F] [NumberField F] (g : Config F)
    (l : g.setup.Scope p) {s : Stage g.d.N} {y : s.Packet}
    (X : Col → g.clock.Color) (r : Passage p y U V)

abbrev isle := Stride.island g l X ∘ r.stride

def channel : Alps.Channel l (fun _ => g.slot l) U V :=
  ⟨r.isle g l X,r.leg,r.Fine⟩

open scoped _root_.Topology in
lemma ratio (h : r.Valid) :
    Tendsto (fun j => (r.isle g l X j).h₃ / (r.isle g l X j).h₁) V.f (𝓝 1) :=
  h.smooth.ratio _ (Stride.atlas g l X ∘ r.stride) _ h.ready

variable {r X g} {f : Face}

lemma Valid.weather (h : r.Valid)
    (hx : ∀ a ∈ f, g.d.Range g.clock (Real.log p) (X a)) :
    (r.channel g l X).Open f where
  filled := h.fine
  span _ hj := ArcBand.span _ _ _ hj.2
  descends := h.mine
  weather := by
    intro K W π a b
    rcases b with ⟨j,b⟩|b
    · have hj : (r.stride j).Thick := by
        obtain ⟨k,f,p⟩ := (a.and b).exists
        exact p ▸ f.1
      exact Stride.corner_stationary l hx hj (D:=r.stride ∘ π)
        (b.mono fun _ e => congrArg (r.isle g l X) e)
    · exact Stride.corner_deep l hx (D:=r.stride ∘ π) b

end Passage

namespace Passage

variable {p : Nat.Primes} {y : N} {U : UFrame I} {V : UFrame J}
    {K : Type} {T : UFrame K}

abbrev pre (r : Passage p y U V) (b : T.Branch U) : Passage p y T V :=
  ⟨b.trans r.leg, r.stride⟩

variable [Fintype N] [DecidableEq N]

lemma Valid.pre {r : Passage p y U V} (h : r.Valid) (b : T.Branch U) :
    (r.pre b).Valid where
  escape := by
    refine (b.eventually_iff.mp h.escape).mono fun υ hu =>
      let e : (b.over υ).Branch ((r.pre b).leg.over υ) :=
        ⟨r.leg.base,r.leg.over,r.leg.back,.rfl⟩
      ⟨fun j hj => e.limits (hu.mono fun _ hi => hi.high j hj),
        fun j j' hj hj' he => e.limits (hu.mono fun _ hi => hi.sep j j' hj hj' he)⟩
  deep e := (h.deep e).pre b
  pos := h.pos
  wide := (b.eventually_iff.mp h.wide).mono fun υ hu =>
    let e : (b.over υ).Branch ((r.pre b).leg.over υ) :=
      ⟨r.leg.base,r.leg.over,r.leg.back,.rfl⟩
    e.limits hu
  ready := h.ready
  smooth := h.smooth

variable {r : Passage p y U V}

lemma Sprawls.mines (h : r.Sprawls) : Tendsto r.mine V.f atTop :=
  Stride.tendsto_mine (fun e => (h.deep e).all)

lemma Sprawls.broad (h : r.Sprawls) (w : ∀ j, r.w j = .broad (r.W j)) :
    r.Valid :=
  have tw := r.leg.limits h.wide
  ⟨h,
    ((tendsto_atTop.mp h.mines 1).and (tendsto_atTop.mp tw 1)).mono fun j hj => by
      rw [w j]
      exact (r.band j).broad hj.1 hj.2,
    by rw [funext w]; exact Widths.smooth_broad tw⟩

end Passage
end ArcRY
end OAI.NumberTheory.Langlands.ArithmeticShtukas
