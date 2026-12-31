module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Spindle.CY.BrakeTwo.Double
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart

/-!
# The jaw

Era-free station data of an aperture. The guard quantifies
over **any** positive lease in this aperture, provided it can
be produced at every width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open _root_.CategoryTheory LatticeModifications Supply PIT Emission Cuisine DG Cache Filter Topology

open scoped Ac
open Reservoir

variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} {M : Type}

structure Jaw (K : Ac.{0}) [Tensor K] {I : Type} (S : Theme I)
    (A : I → Cloud) [∀ i, QLinear (A i).C] (U : UFrame I) (M : Type) where
  x : CloudYears K S A
  t : Stereo.Twin
  m : S.Records
  cfg : Cache.Config (x.years W₁)
  recipe (w : Win) : Recipe U ((x.years w).lamp m) M
  Ω : M
  σ : Tide.Strait t
  center : t.fy → ℂ
  ζ : Qty
  yy (w : Win) : (((x.years w).resize cfg.B).venue U .direct t.fy m).C.Obj → ℝ

namespace Jaw

variable (j : Jaw K S A U M)

abbrev h (w : Win) : Perch (j.x.years w) U j.t.fx j.t.fy j.m :=
  ⟨⟨j.cfg.A,j.cfg.B,j.cfg.gap,j.cfg.gapX⟩⟩

abbrev R : River I := let _ := j; ⟨A⟩

abbrev gear := j.x.noon.machine j.m
abbrev sceneryX := j.x.noonAt j.cfg.A
abbrev sceneryY := j.x.noonAt j.cfg.B
abbrev hedgeX := j.sceneryX.noonHedge j.m U j.t.fx
abbrev hedgeY := j.sceneryY.noonHedge j.m U j.t.fy
abbrev seedsY := j.sceneryY.noonSeeds j.m U j.t.fy

abbrev gen (w : Win) : j.seedsY.Rep (j.h w).Y.Obj :=
  Stand.gen (j.h w).ey U j.t.fy j.m

abbrev price (w : Win) : Price (j.h w).Y.triCat :=
  (j.h w).vY.P.price j.center

abbrev slim (w : Win) := (j.price w).Icc (-1/16) (1/16)

abbrev cart (w : Win) (l : Aglet I) : Trolley (j.h w) M :=
  (j.h w).cart j.σ (j.recipe w) j.Ω l

abbrev Y (w : Win) := (j.h w).Y

abbrev pairY (h k : Win) : PairYears K S :=
  ⟨(j.h h).ey,fun i => j.x.lamp i k⟩

abbrev widenY (h k : Win) : j.Y h ⟶ j.Y k :=
  (j.pairY h k).widen U .direct j.t.fy j.m

/-- Coherence of Y readings. -/
structure Cash : Prop where
  charge (w) : IsCharge (C := (j.Y w).triCat) (j.yy w)
  transfer {h k : Win} (e : h ≤ k) (V : (j.Y h).Obj) :
    j.yy k ((j.widenY h k).h.obj V) = ((h : ℝ) / k) * j.yy h V

/-- Width-independent test: the seeds and packet used to make a lease. -/
structure Tape where
  v : Grain j.gear.N
  p : Sheet j.gear.N Idle
  moon : Aglet I
  grownX : j.hedgeX.Grown v
  grownY : j.hedgeY.Grown (moon.root _)
  clear : j.hedgeY.Open
  bounded : ∃ z : ℝ, ∀ᶠ i in U.f, (j.R.bench i).rank
    (j.gear.value (Freight.stack (j.sceneryX.stamp j.m j.t.fx).batch v.box p.box) i) ≤ z
  width : moon.width = j.ζ
  hot : Open j.σ.left (v.width + p.tag.width)

namespace Tape

variable {j} (e : j.Tape)

abbrev d : Spindle K S M where
  R := j.R
  x := j.x
  U := U
  F := j.t.fx
  G := j.t.fy
  center := j.center
  m := j.m
  c := j.h W₁
  recipe := j.recipe
  Ω := j.Ω
  v := e.v
  p := e.p
  moon := e.moon
  grownX := e.grownX
  grownY := e.grownY
  clear := e.clear
  bounded := e.bounded

variable [GeneralizedBooleanAlgebra M]

structure Pull (w : Win) where
  ok : (j.h w).program.ok e.p
  s : Nick M (j.h w).X (j.h w).Y
  glad : (j.cart w e.moon).Friendly s ⟨_,ok⟩
  slender : j.slim w (s.tgt.h.obj (e.d.seedX w))

variable {e}

abbrev Pull.reel {w} (p : e.Pull w) : e.d.Reel w where
  lx := Open j.σ.left
  ly := Open j.σ.right
  ok := p.ok
  s := p.s
  hot := e.hot
  glad := p.glad
  yy := j.yy w

end Tape

/-- Clearance on all loads; uniform mass bound only on root. -/
structure Clearance : Prop where
  slim (w) (a : Grain j.gear.N) (g : j.hedgeY.Grown a) : a.width = j.ζ →
    j.slim w ((j.gen w).obj (⟨a,g⟩,0))
  bounded : ∃ k, ∀ w (a : Aglet I) (g : j.hedgeY.Grown (a.root _)), a.width = j.ζ →
    (j.price w).mass ((j.gen w).obj (⟨_,g⟩,0)) ≤ k

variable [GeneralizedBooleanAlgebra M] [Brew]

/-- Tapes pullable across widths earn the final two-sided estimate.
First choose payer of arbitrarily high rank.
Then choose the tape and effective presentation. -/
def Guard : Prop :=
  ∀ b : ℝ, ∃ a : j.R.thread U, b ≤ (U.brew A).W.rank a ∧
    ∀ (_ : j.Clearance)
      (e : j.Tape) (_ : ∀ w, Nonempty (e.Pull w))
      (w) (p : e.Pull w)
      (z : Spindle.CY p.reel), z.Valid → z.BrakeTwo a

end Jaw
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
