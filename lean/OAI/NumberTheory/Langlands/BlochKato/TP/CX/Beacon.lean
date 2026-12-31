module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.BeaconSharpAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Hitch
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Dispatch
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Pipe
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Whistle

/-!
Supply the permit to dispatch tickets.

* Connections and fills: Mast by definition.
* Bills: Recoil applied after rewriting path witnesses.
* Pulls: Winding supplied by Whistle at mid-fee.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

namespace Beacon

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
variable {E : Point} {U P X : Hull E I G} {D ι : Type}
variable {x y z : ℕ} {K : Set (HD I G)} {d : HD I G}
variable {l : Lantern U P X D ι} {c : Cable I G}

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
private theorem output {J : Type} {a b : HD I G} {r : HD I G} {i : ℤ}
    {f : P.F.Op P.F ∅ r} {u : J → P.co K a i} {v : J → P.co K b i}
    (due : a + r ≤ b) (paid : Lands ((wire f K i).pow J) u v) :
    v = (((f.cut (Set.empty_subset K)).map due).H i) ∘ u :=
  paid.uniq (((op_runs _ _ due).pow J).lands u)

open HB
variable [Fintype ι]

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
private theorem contract {m : l.Bill (reward x)}
    (ok : m.OK S) (still : m.Still) (epic : Regen.Epic p X.spin x m.x)
    (reg : Regen.Regenerates p S π l.dock l.gP.r l.gX.r x m.p m.x) :
    Contract p S π x y m := by
  refine ⟨ok, still, epic, ?_⟩
  rintro z ⟨B, H, price⟩ T K d good fare
  change price = _ at fare
  subst price
  intro ne tree angle fit v w lit paid
  have due : (d - reward x) + reward x = d := sub_add_cancel ..
  have lock : Locks (l.clip K d2) w := lit.lock.forward paid rfl (still.bill_clip ..)
  obtain ⟨u, eu, fu⟩ := cargo (b := ⟨B, Regen.tax S x⟩) lit fit.p.b fit.x.b
  -- The bill output is locked, so is unchanged by τ.
  -- Expand as τ (paid mpop); this matches regeneration.
  rw [← cash_τ (l := l) tree.spread angle.laid lock,
    output due.le paid.fst, output due.le paid.snd, ← eu, ← fu]
  obtain ⟨_, broad⟩ := good.pigment
  dsimp only [Function.comp_def, charge, Trip.add, Trip.flag]
  exact reg (B := B) ne tree (angle.mono (Nano.of_le one_wide wide_nonneg)) broad due u

omit [Stabilizers G] [SecondCountableTopology G] [HasContact G] in
private theorem pays (h : Regen.Recoil p S π l.dock l.gP l.gX) :
    ∃ m : l.Bill (reward x), Contract p S π x y m := by
  obtain ⟨a, b, c, harm, epic, reg⟩ := h x
  exact ⟨⟨a, b, c⟩, contract ⟨harm.natural_p, harm.natural_x, harm.calm_p, harm.calm_x⟩
    ⟨harm.stirs_p _, harm.stirs_x _⟩ epic reg⟩

variable [Fintype D] [DecidableEq D] [DecidableEq ι]
variable {w : Wind ι} {wt : Wind Unit}

omit [Fintype D] [Fintype ι] [DecidableEq D] [DecidableEq ι] in
private theorem pullRim
    (gp : l.gP.t.Glides (Envoy S)) (gx : l.gX.t.Glides (Envoy S))
    (sing : Singing p S l.dock l.gP.t l.gX.t wt)
    {g : Trip I G z x} {h : Trip I G x z}
    (rim : Rim p S π z x g.line h.line g.fee h.fee g.fee K)
    (new : (g.plus g.fee).Ok (Envoy S))
    (ld : Laid π.ν d) :
    l.Pulls (g.plus g.fee) h K d := by
  let e := d - g.fee - (g.fee + h.fee)
  have paid : e + (g.fee + h.fee) + g.fee = d := by
    unfold e
    rw [sub_add_cancel, sub_add_cancel]
  have due : e + (g.fee + h.fee) ≤ d :=
    le_trans (le_add_of_nonneg_right rim.premium) paid.le
  have src : Laid π.ν e := (ld.sub rim.laidR).sub (rim.laidR.add rim.laidS)
  exact pulls gp gx rim.inG rim.inH rim.premium rim.gen new paid due
    (rim.whistle sing src ld paid.le due _)

private theorem pull
    (nat : Nation p l.dock) (ready : l.Ready S w wt) (breeze : Breeze S wt)
    {H : HS I G}
    (ne : x ≠ z) (trial : Trial p.P H) (ok : c.OK p)
    (rings : Rings π S p x z c H)
    (memH : seam x z H ∈ K) (memG : seam x z c.g ∈ K)
    (spread : Spread I.all K) (ld : Laid I.all d) :
    l.Pulls (c.fuse S x y z).g (inspect S x z H) K d := by
  have sing : Singing p S l.dock l.gP.t l.gX.t wt :=
    ⟨nat, breeze, ready.p.league_t.stirs, ready.x.league_t.stirs,
      ready.p.trace_t, ready.x.trace_t⟩
  have lg : Laid I.all (turn c.g) :=
    Laid.image ok.buzz.flat _ (draw c.g).turn
  have rim : Rim p S π z x (turn c.g) H (coin S z) (toll S x) (coin S z) K :=
    ⟨ok.cheapG S ne, inspect_ok ne trial, coin_nn .., rings, lg.of_all _,
      trial.flat.of_all _, (coin_laid ..).of_all _, (toll_laid ..).of_all _,
      by rw [seam_turn]; exact memG, memH, spread.of_all _⟩
  let g : Trip I G z x := ⟨turn c.g, coin S z⟩
  exact pullRim ready.p.league_t.glides ready.x.league_t.glides sing
    (g := g) rim (ok.thickG S ne y).ok (ld.of_all _)

open scoped Studio.RowGrowth Studio.Slices

private theorem mid_wide :
    (wide : HB I) ≪ₙ natScale ^ 20 :=
  Nano.of_le (by row_growth []) (pow_nonneg natScale_nonneg _)

private theorem issue
    (ok : p.OK) (nat : Nation p l.dock)
    (ready : l.Ready S w wt) (breeze : Breeze S wt)
    (mast : Mast p S π l.dock l.gP.r l.gX.r)
    (recoil : Regen.Recoil p S π l.dock l.gP l.gX)
    (broad : ∀ v, Place.infinite v ∈ S) (long : LongBlocks π)
    (eq : l.jump = leap p y) :
    Permit p S π y l := by
  refine ⟨ok, broad, long, eq, ⟨w, wt, ready⟩, nat, ?_, ?_, ?_, fun _ => pays recoil⟩
  · exact fun ne => mast.connect ne
  · exact fun ne fan angle rich => mast.gen ne fan (angle.mono mid_wide) rich.sample
  · exact fun ne => pull nat ready breeze ne

end Beacon

public theorem beaconSharp [Fabric.ForestTheorem] [PaletteAPI G] [HitchAPI G] :
    BeaconSharpAPI G := by
  constructor
  intro I E U P X D ι _ _ _ _ S p π m gp gx w wt active y z
    ok nat rp rx breeze mast recoil broad long yz ny nz
  let l : Lantern U P X D ι := ⟨m, gp, gx, Beacon.leap p y⟩
  have ready : l.Ready S w wt := ⟨rp, rx, nat.pStirs _, nat.xStirs _⟩
  have room (x : ℕ) (hx : active x) : Beacon.Room x y z :=
    ⟨fun e => ny (e ▸ hx), fun e => nz (e ▸ hx), yz⟩
  exact (Beacon.issue (l := l) (y := y) ok nat ready breeze mast recoil broad long rfl).sharp_ticket room

public theorem beaconOpen [Fabric.ForestTheorem] [PaletteAPI G] [HitchAPI G] :
    BeaconOpenAPI G := by
  let : BeaconSharpAPI G := beaconSharp
  exact BeaconSharpAPI.beaconOpenAPI

public theorem beacon [Fabric.ForestTheorem] [PaletteAPI G] [HitchAPI G] :
    BeaconAPI G := by
  let : BeaconOpenAPI G := beaconOpen
  exact BeaconOpenAPI.beaconAPI

end OAI.NumberTheory.Langlands.BlochKato.TP.CX
