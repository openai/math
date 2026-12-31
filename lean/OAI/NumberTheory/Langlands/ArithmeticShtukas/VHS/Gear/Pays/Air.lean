module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Clip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Tune

/-!
# Vertical episode authorization: weather inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS

open ArithmeticIntersections

open FundamentalCurve LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [Arith.HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (e : Gear g) (b : Spark g) (W : Pallas g) (D : Daylight g.setup)
  {d : Donor W.T.K} (hd : d.p ∉ g.S₀)
  (ι : Bool)

open Regional

namespace Gear

open Nub

section

variable {s : Stage g.d.N} {y : s.Packet}
    {J : Type} {V : UFrame J} {k : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p}

variable {e b W D hd}

lemma Pays.sky (h : e.Pays b W D hd)
    (hx : Distant V y k z) :
    (e.tune b W hd ι).Sky D V b.union
      (program b (W.scope d hd) y k z) (still b (W.scope d hd)) where
  panels := ⟨.inl (.inr (g.pos 0))⟩
  dim
    | .inl _ => Nat.sub_pos_of_lt g.hn
    | .inr x => Fin.elim0 x
  ordinary := g.slot_ordinary _
  spun := h.spun
  pair := xy_good b ι
  sub := (xy_union b ι).subset
  fit := still_fits _ _ h.zone.short _
  climate := climate _ _ h.zone.short hx _
  fits := .of_forall fun _ => coast_fits _ _ h.zone.short _ _ _ _
  sync := .of_forall fun _ => ⟨rfl,rfl⟩
  mild := h.zone.xy_mild ι
  strict := h.zone.strict _
  velocity := Choreo.Tune.kinetic (h.zone.strict _) (h.zone.xy_mild ι) rfl
  order := h.ordered
  le := le_rfl
  day := h.horizon

lemma Pays.red (h : e.Pays b W D hd) :
    (e.tune b W hd ι).Red V (program b (W.scope d hd) y k z) (still b (W.scope d hd))
      (thermo b ι e.t).X.ray (thermo b ι e.t).Y.ray where
  left := h.zone.left ι e.t
  right := h.zone.right ι e.t
  rational := (h.zone.short.rat b.hub).speed
  copies := ⟨swap b ι, fun _ => rfl, .of_forall fun _ _ => ⟨rfl,rfl⟩⟩

end

open Rush

variable {s : Stage g.d.N} {y : s.Packet}
    {I J : Type} {U : UFrame I} {V : UFrame J} {r : U.Branch V}
    {k : J → s.Packet → ℤ} {z : J → Cyc.Pt d.p} {w : J → ℝ}

variable {e b W D hd}

lemma Pays.onAir (h : e.Pays b W D hd)
    (hx : Projects y r k z w) (hv : tempo.Valid) :
    (episode b (W.scope d hd) y r k z w).OnAir D (e.tune b W hd ι) where
  sky := h.sky ι hx.sound.deep.all
  ci := hx.ci
  time := fork_final hv
  valid := hv
  good := hx.good b _ h.zone.short _ _
  unbounded := hx.far.lim

variable {s₀ : Screening d.p s.Packet I} {S : Finset Nat.Primes}
    [(W.T.levelLock S).CanFold] (hs : d.p ∉ S)

lemma Pays.log (h : e.Pays b W D hd) (hw : s₀.Active U y) :
    (e.tune b W hd ι).Sky D ((clip W b hd hs y s₀).during U) b.union
      (clip W b hd hs y s₀).site (still b (W.scope d hd)) :=
  h.sky ι hw.overLog.deep.all

lemma Pays.cordial (h : e.Pays b W D hd) (hw : s₀.Active U y) (u) :
    Gig.Cordial u b.union (fun _ => duty b) (s₀.branch U) (clip W b hd hs y s₀).site 1 :=
  VHS.cordial b _ h.zone.short hw.overLog.deep _ _

end Gear
end OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS
