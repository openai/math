module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RX.Wing
public import OAI.NumberTheory.Langlands.RXReading
public import OAI.NumberTheory.Langlands.BrewWire
public import OAI.NumberTheory.Langlands.WireSys.Spec.SpecJoint

/-!
Visibility of a generic mixed cut from detection of generators.
A `Spot` is a compatible film of all positive widths.
Its observed generic gap dominates the gap at **each** endpoint.
Thus if a binary product is echoed using such films on each axis,
the joined specialization is automatically an embedding.
Consequently all cuts specialize into the visible wing by attainment generation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RX

open scoped Ac
open Filter Topology WireSys Display Showroom Low

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} [B.Central] {D : DiskChart} {V : UFrame L}
variable {S : Slots B D V} {a : Band D} {U : UFrame I}
variable {R : Rig S a U} {P : Pod B D}
variable {r : Stage B} (T : Scene R r)
variable {K : Ac.{0}} [Tensor K] (G : TFun K B.N)
variable {d : ℝ}

local notation "DG" => diag U G
local notation "Here" => Drum r G
local notation "There" => Drum T.act DG

abbrev Bank (U : UFrame I) (G : TFun K B.N) (hd : 0 < d) :=
  Day (B := U.brew fun _ => B) (diag U G) hd

abbrev Eye (R : Rig S a U) (G : TFun K B.N) (hd : 0 < d) :=
  Day (B := R.actor) (diag U G) hd

variable (h : R.Holds P)

/-- Bank of raw cuts. -/
def samples (U : UFrame I) (G : TFun K B.N) (hd : 0 < d) :
    UL U (fun _ => Day G hd) (Bank U G hd) := U.brewUL B hd G

/-- Examine the eye at a family of endpoints. -/
def aim (h : R.Holds P) (G : TFun K B.N) (hd : 0 < d) (z : a.Ends I) :
    (Eye R G hd).Spec (Bank U G hd) :=
  (R.epSpec h hd z).onTF (diag U G)

variable [LengthComplete B.C] [LengthComplete R.actor.C]

/-- Detected at every endpoint. -/
structure Spot (h : R.Holds P) {X} (x : (There).pred X) (p : D.Pt → (Here).pred X) : Prop where
  mem : (visible T.act DG).mem x
  read {d'} (hd : 0 < d') (z : a.Ends I) :
    (aim h G hd z).sp (strike T.act DG hd x) =
      (samples U G hd).cls fun i => strike r G hd (p (z i).1)

variable {X : K} {T G h}

/-- Generic endpoint detection. -/
theorem Spot.dist_le (hf : r.Full) {x y : (There).pred X} {p q : D.Pt → (Here).pred X}
    (hx : Spot T G h x p) (hy : Spot T G h y q) (z : a.End) :
    dist (p z.1) (q z.1) ≤ dist x y := by
  apply le_of_strike _ _ (visible_all _ _ hf _) (visible_all _ _ hf _)
  intro d hd
  let zz : a.Ends I := fun _ => z
  calc
    _ = dist ((aim h G hd zz).sp (strike T.act DG hd x))
        ((aim h G hd zz).sp (strike T.act DG hd y)) := by
      rw [hx.read, hy.read]
      exact tendsto_nhds_unique tendsto_const_nhds ((samples U G hd).tendsto_dist ..)
    _ ≤ dist (strike T.act DG hd x) (strike T.act DG hd y) := (aim h G hd zz).dist_sp_le ..
    _ ≤ _ := dist_strike_le _ _ hd hx.mem hy.mem

variable (T G)
variable {F H : WireSys K} (axis : Bool → H.Emb F)
variable {Z : Type} {β : Filter Z} {edge : D.Pt → Z}
variable (hk : Tendsto edge a.g.f β) (e : F.Echo (Drum r G) β)

def play (hk : Tendsto edge a.g.f β) (e : F.Echo Here β) : F.Spec There :=
  (mixer T G).snare (edge ∘ Prod.snd)
    (hk.comp (fun _ hs => show ∀ᶠ _i in U.f, _ from Eventually.of_forall (fun _ => hs))) e

omit [LengthComplete B.C] [LengthComplete R.actor.C] in
theorem play_eq (x : F.pred X) {p : D.Pt → (Here).pred X}
    (h : e.rep x ∘ edge =ᶠ[a.g.f] p) :
    (play T G hk e).sp x = box T G (p ∘ Prod.snd) :=
  box_congr _ _ (show ∀ᶠ _i in U.f, _ from Eventually.of_forall (fun _ => h))

variable (h)

/-- Seen by a representing film. -/
def Seen (h : R.Holds P) (edge : D.Pt → Z) (e : F.Echo Here β) (x : F.pred X) : Prop :=
  ∃ p : D.Pt → (Here).pred X,
    e.rep x ∘ edge =ᶠ[a.g.f] p ∧ Spot T G h (box T G (p ∘ Prod.snd)) p

variable {T G h e}

theorem Seen.pair (hf : r.Full) {x y : F.pred X}
    (hx : Seen T G h edge e x) (hy : Seen T G h edge e y) :
    dist x y ≤ dist ((play T G hk e).sp x) ((play T G hk e).sp y) := by
  obtain ⟨p, he, hx⟩ := hx
  obtain ⟨q, he', hy⟩ := hy
  rw [play_eq _ _ _ _ _ he, play_eq _ _ _ _ _ he']
  have : ∀ᶠ z in a.g.f, dist (p z) (q z) = dist x y := by
    filter_upwards [he, he', hk.eventually ((e.cut _).rdist x y)] with z hx hy he
    rw [← hx, ← hy, dist_eq_rdist, dist_eq_rdist]
    exact he
  obtain ⟨z, hz, hd⟩ := (a.ae.and this).exists
  exact hd.ge.trans (Spot.dist_le hf hx hy ⟨z,hz⟩)

theorem visible_play
    (gen : (⨆ i, (axis i).range).attain = ⊤)
    (seen : ∀ i {X} (p : H.pred X), Seen T G h edge e (axis i p))
    (hf : r.Full) (hc : T.act.door.genSub.AttainClosed)
    (x : F.pred X) : (visible T.act DG).mem ((play T G hk e).sp x) := by
  obtain ⟨f, he⟩ := (play T G hk e).embedding_of_duo axis gen
    (fun i j _ p q => Seen.pair hk hf (seen i p) (seen j q))
  have hsub : (⨆ i, (axis i).range) ≤ f.comap (visible T.act DG) := by
    refine iSup_le fun i => Emb.range_le_iff.mpr fun p => ?_
    obtain ⟨q, hq, hq'⟩ := seen i p
    change (visible T.act DG).mem (f.spec.sp _)
    rw [← he, play_eq _ _ _ _ _ hq]
    exact hq'.mem
  rw [he]
  change (f.comap (visible T.act DG)).mem x
  exact Sub.attain_le hsub (f.attainClosed_comap (visible_closed _ _ hc)) (by rw [gen]; trivial)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RX
