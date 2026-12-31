module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SparkClass
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.EscrowBanner
public import OAI.NumberTheory.Langlands.BlochKato.ReservoirSplit
import OAI.NumberTheory.Langlands.BlochKato.World.PoiseLaw

/-!
# Wind charge pays for the mask
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {stk : Stock E.R} {W : World C k B E r stk} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T


open Lab EN
variable {h : Heat W.Ext} {A : Lab finiteKit} {Y Z : ALab finiteKit}

local notation "Δ" => b.kit h

local notation "Small" => Kit.remote Δ
local notation "Big" j:arg => W.outer h (Subtype.val j)
local notation "Sky" j:arg => W.atmosphere h (Subtype.val j)

namespace Reservoir

variable (V : b.Reservoir h i)
variable {p : Pulse (C.G k) (C.A k) Y Z} {d : Kit.Dais Y Z}
  {q : Dial W.Ext} {x y : W.Pattern (C.A k)} {ε : ℝ}

local notation "Pair" => ALab.lab (ALab.prod Y Z)

def fuel (Y : ALab finiteKit) : V.Crew Y.lab :=
  fun j => V.fleet j.val Y

def drive (Y Z : ALab finiteKit) : V.Crew (Y.prod Z).lab :=
  V.pair (V.fuel Y) (0 : V.Crew Z.lab)

theorem land_drive [StabilizeAPI] (d : Kit.Dais Y Z) :
    V.land (V.drive Y Z) = (Small).tens (A':=Z.lab) (V.land (V.fuel Y)) 0 :=
  V.land_pass (A:=Y.lab) (Y:=Z.lab) d.d _

variable [Fintype T.Bad]

omit [BasicAPI] [LMS.CompletionTheory] in
theorem _root_.OAI.NumberTheory.Langlands.BlochKato.World.Booth.Lit.wind_factor (t : b.Lit h)
    (f : Nat.Primes → ℝ) :
    ∑ᶠ p ∈ C.goodᶜ, f p = ∑ p : T.Bad, f p.val := by
  rw [← t.good,← finsum_subtype_eq_finsum_cond]
  exact finsum_eq_sum_of_fintype (fun p : T.Bad => f p.val)

theorem charge [StabilizeAPI] (d : Kit.Dais Y Z) (key) (X) :
    W.windCharge h V.fleet Y d.y key X =
      W.poise (V.cash d.place (V.drive Y Z)) (.place (.single key) X) := by
  rw [windCharge,V.orchard.lit.wind_factor,poise]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [cash,drive,pair,Kit.Dais.place]
  rw [show ((0 : V.Crew Z.lab) j) = 0 from rfl,
    V.eval_pass_r (A:=Y.lab) (Y:=Z.lab)]
  rfl

variable {V} (t : b.Spark h V.fleet i p d q x y ε)
include t

omit [Fintype T.Bad] in
theorem bare : Banner x d.place.wires :=
  ⟨t.valid_x, .of_finite d.place.finite,t.based_x⟩

omit [Fintype T.Bad] in
theorem mask : Banner y d.place.wires :=
  ⟨t.valid_y, .of_finite d.place.finite,t.based_y⟩

omit [Fintype T.Bad] in
theorem span : y.span i y.lift = x.span i x.lift := by
  rw [t.lift]
  unfold Cloth.span
  rw [t.age_x,t.age_y]

def low (b : W.Booth T) (h : Heat W.Ext) (p : Pulse G (C.A k) Y Z) (d : Kit.Dais Y Z)
    (q : Dial W.Ext) (ε : ℝ) :=
  (b.kit h).reckoning d.place (Kit.groove p) (fun _ => (b.kit h).dubbed q) 0 - ε

variable [b.F.Sound] [AxisAPI] [Kit.SiteAPI] [StabilizeAPI] [E.Valid] [ClusterAPI] [LMS.JTheory.{0}]

theorem pay (e : b.Exchange h) :
    low b h p d q ε ≤ V.take (mask t) d.place (V.drive Y Z) := by
  obtain ⟨c,w⟩ := t.win
  let S := (bare t).bare b i
  let L := (mask t).bare b i
  obtain ⟨P,n,hp,_⟩ := pack_round (bare t).near
    ((S.nonneg.trans (le_max_left _ L.d)).trans (le_max_left _ c))
  rw [max_lt_iff,max_lt_iff] at hp
  have hx : S.Ok P.chart := ⟨n,by simpa using hp.1.1⟩
  have hy : L.Ok P.chart := ⟨n,by simpa using hp.1.2⟩
  have fresh Z := (V.cash_based d.place Z).fresh (bare t).near n
  rw [low,← t.age_x, ← funext t.temp_x,← V.take_board (bare t) _ e (z:=0) (fun _ => rfl)]
  rw [take,take,(bare t).slimProfit e hx _ (fresh _),(mask t).slimProfit e hy _ (fresh _),
    V.board_zero,V.cash_zero,poise_zero,span t]
  have m := (w P n hp.2).le 0
  rw [V.charge d] at m
  have ps := P.size_pos
  dsimp only [seed,slim]
  linear_combination P.size * m + mul_div_cancel₀ ε ps.ne'
end Reservoir
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
