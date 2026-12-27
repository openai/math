module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Project
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Tie
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Keel.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Taut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Guide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Shore.Seabed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Fluke

/-!
# Bearings at stars and at axes

For a puncture set S containing the coefficient prime, each `Slip` is
a raw node with station and a berth in the arithmetic recurrence. Here
we compare their axis complexes at each coefficient precision. This
constructs the axes that will go into Reverb.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite
namespace BSD.P4.Spiral.Slip

open Common P3.Raw SharedCat Reverb Shore

variable {S : Finset Nat.Primes} (s : Slip S)

/-- A seat with ambient group, and dial. -/
structure Lookout (S : Finset Nat.Primes) (N : Node) where
  {H Q : Type}
  [grpH : Group H]
  [topH : TopologicalSpace H]
  [grpQ : Group Q]
  [topQ : TopologicalSpace Q]
  {emb : H →ₜ* Q}
  seat : Seat N emb
  full : seat.full = true
  dial : Dial emb (GalS ℚ S)

attribute [instance] Lookout.grpH Lookout.topH Lookout.grpQ Lookout.topQ

abbrev laurLookout (S : Finset Nat.Primes) (v : Place ℚ) : Lookout S (.laur v) where
  seat := (rational S).laur v
  full := rfl
  dial := (rational S).locDial v

abbrev lookout : Lookout S s.node :=
  match s with
  | bay => { seat := (rational S).glob, full := rfl, dial := Atlas.globDial ℚ S }
  | betti => laurLookout S arch
  | place v => laurLookout S v
  | disc q h => { seat := ratDisc q, full := rfl, dial := rational.discDial h }

abbrev rat := s.lookout.seat.force s.lookout.full

abbrev station (M : FRep (GalS ℚ S)) : Station s.node :=
  s.rat.station s.lookout.dial M

lemma turn (M : FRep (GalS ℚ S)) {F : Finset ℝ} {i j : ℝ}
    (hi : i ∈ F) (hj : j ∈ F) (z : Paint) :
    (Route.refl (s.station M)).turn F i j z =
      M.spin (GalS.proj ℚ S (z j * (z i)⁻¹)) := by
  cases s with
  | bay => exact rational.glob_turn M hi hj z
  | betti => exact rational.laur_turn M arch hi hj z
  | place v => exact rational.laur_turn M v hi hj z
  | disc _ h => exact rational.disc_turn h M hi hj z

variable (B : Basin) (x : Guarded S)
  {p : Nat.Primes} (hp : p ∈ S)
  {Y : Primary} (y : Entry S Y) (n : ℕ)

include hp in
lemma open_of_mem : s.Open p := by
  cases s with
  | bay => exact hp
  | disc q h => exact fun e => h (e ▸ hp)
  | _ => trivial

abbrev course : ℕ ↪o ℝ := ⟨B.axis, B.mono.le_iff_le⟩

abbrev voyage : Keel.Voyage B.toContext :=
  ⟨P₀,course B,B.live,B.rudder.place,B.rudder.gap⟩

include x in
lemma room : (voyage B).Room s.node := by
  cases s with
  | bay =>
    exact (voyage B).glob (Node.le_reach fun q h => (x.spaced5 q h).le)
      (by change (Place.infinite ratInf : Place ℚ) ∈ Splaces ℚ S; simp)
  | disc q h => exact (voyage B).disc (x.spaced5 q h).le (fun e => by cases e)
  | _ => exact (voyage B).laur _

abbrev wheel (a : Rope.Test P₀) : P3.Raw.Wheel B.toContext s.node :=
  (s.room B x).ready.test a

abbrev paper := Sheet.base B.toContext

abbrev lattice := Y.obj.repS (Coeff.Small.of_good hp y)
abbrev pane := reduced (lattice hp y) n
abbrev stop := s.station (pane hp y n)
abbrev rx := (s.stop hp y n).system (paper B)

abbrev ship : Keel.Ship (voyage B) := ⟨s.node,s.room B x,s.stop hp y n,rfl⟩

section
variable (p)

abbrev atLevel := (s.berth B.R p) ⋙ (evaluation _ _).obj (op n)

abbrev mast := (B.rrope x y).map (s.atLevel B p n)

abbrev spars := (B.enter x y).map (s.atLevel B p n)

abbrev cables :
    Rope.Lines (s.mast B x p y n) (s.spars B x p y n).R :=
  (B.rlines x y).map (s.atLevel B p n)

end

abbrev beam (a : Rope.Test P₀) :
    (s.rx B hp y n).obj (s.wheel B x a) ⟶ (s.mast B x p y n).obj a :=
  s.tie (paper B) (s.wheel B x a) Y p n

section Flow

variable {B}
  (a b : P3.Raw.Wheel B.toContext s.node) (hab : a ≤ b)

/-- If an arrow is given by a change-of-stars passage at some cutoffs, then
the action after the tie equals station restriction. -/
lemma follow (g : s.post (paper B) a Y ⟶ s.post (paper B) b Y)
    {q r : ℝ} (c : a.val.CanSwitch b.val q r)
    (d : g.under.Dry
      (((paper B).valid a.valid).passage ((paper B).valid b.valid) Y q r)) :
    (s.rx B hp y n).map (homOfLE hab) ≫ s.tie (paper B) b Y p n =
      s.tie (paper B) a Y p n ≫ (s.atLevel B p n).map g := by
  have hi : a.val.root ∈ b.val.face := hab.1 a.val.root_mem
  have hj : b.val.root ∈ b.val.face := b.val.root_mem
  let z := Route.refl (s.stop hp y n)
  have eq : (s.rx B hp y n).map (homOfLE hab) =
      (move (le_refl (paper B)) le_rfl hab).app (Y.obj.floe p n) ≫
        (paper B).act b (z.turn b.val.face a.val.root b.val.root) :=
    (s.stop hp y n).system_map rfl (paper B) _ _ _
  rw [eq, Category.assoc]
  exact s.switch_tie a Y p le_rfl hab g c d.rep n
    (z.label_turn hi hj) (fun t _ => s.turn (pane hp y n) hi hj t)

end Flow

/-! ## All-operations identification -/

abbrev buoyPond : Pond (voyage B).tests (voyage B).W (Restrict B.R S) :=
  B.shortPond (fun _ : Unit => B.rudder) x.spaced5 (fun _ => B.rudder_allowed) y

variable (p) in
abbrev sparPond := (buoyPond B x y).map (s.atLevel B p n)

/-- The tie on the full short coast. -/
def hawk (a : (voyage B).Deck) :
    (s.ship B x hp y n).twist.obj a ≅ (s.sparPond B x p y n).obj a :=
  have := s.isIso_tie (paper B) ((s.room B x).cell a) Y p (s.open_of_mem hp) n
  let e := asIso (s.tie (paper B) ((s.room B x).cell a) Y p n)
  e

lemma flies :
    (s.ship B x hp y n).twist.Keeps (Y := s.sparPond B x p y n)
      (fun a => (s.hawk B x hp y n a).hom) where
  arr {a b} h := by
    let a' := (s.room B x).cell a
    let b' := (s.room B x).cell b
    have k : a' ≤ b' := (s.room B x).cell_mono h
    obtain ⟨r,c⟩ := (b'.valid.arithmetic.switch_eventually k 0).exists
    exact s.follow hp y n a' b' k ((buoyPond B x y).arr h) c
      (((paper B).valid a'.valid).dry_ferry ((paper B).valid b'.valid) ⟨k,le_rfl⟩
        (A := Y) (.inl c))
  remove _ a b _ _ h :=
    s.cast_tie (D := paper B) ((s.room B x).cell b) ((s.room B x).cell a)
      ((voyage B).applies h).fits Y p n ((buoyPond B x y).remove () h) 0
      ((((voyage B).run h).prune Y).rep 0)
      ((s.room B x).readyBlade _ h)

/-- The tie as a pondered isomorphism (sector projections by
focusing and absence of wall torsion in the raw). -/
def span : (s.ship B x hp y n).twist ≅ s.sparPond B x p y n :=
  Pond.focusedIso (s.ship B x hp y n).laws
    ((B.shortPond_laws _ x.spaced5 _ y).map _)
    (s.ship B x hp y n).epic (s.ship B x hp y n).free
    (s.hawk B x hp y n) (s.flies B x hp y n)

/-- The beams as a Rope isomorphism. -/
def brace : (s.ship B x hp y n).raw ≅ s.mast B x p y n where
  hom := ((s.span B x hp y n).hom.rename (voyage B).board).rope () rfl
  inv := ((s.span B x hp y n).inv.rename (voyage B).board).rope () rfl
  hom_inv_id := Rope.Sys.hom_ext (fun a =>
    (s.hawk B x hp y n (a.rename (voyage B).board)).hom_inv_id)
  inv_hom_id := Rope.Sys.hom_ext (fun a =>
    (s.hawk B x hp y n (a.rename (voyage B).board)).inv_hom_id)

/-! ## The pair is literally raw recurrence -/

/-- Choice of residual lanes: the primary lanes themselves. -/
abbrev bearing : (s.ship B x hp y n).Weave :=
  ((B.rcanon x y).map (s.atLevel B p n)).pull (s.brace B x hp y n)

lemma emits (j i) :
    (s.bearing B x hp y n).lines.give j i =
      s.beam B x hp y n _ ≫ (s.cables B x p y n).give j i := rfl

def scope :
    Axis Pro.const
      (coil (paper B) (course B) (s.stop hp y n))
      ((Splice.air _).obj (s.spars B x p y n)) :=
  (s.bearing B x hp y n).axis

variable {n} {t : Slip S} {Z : Primary} (z : Entry S Z) {m : ℕ}

/-- Axis compatibility as soon as the lane arrow is the induced map on residuals. -/
lemma scope_square {r : Route (s.stop hp y n) (t.stop hp z m)}
    {v : s.spars B x p y n ⟶ t.spars B x p z m}
    (e : (s.bearing B x hp y n).wire (t.bearing B x hp z m) r = v) :
    (s.scope B x hp y n).Square (t.scope B x hp z m)
      ((tower (course B) (-1)).map (r.faceMap (paper B)))
      ((Splice.air _).map v) := by
  rw [← e]
  exact (s.bearing B x hp y n).square (t.bearing B x hp z m) r

/-- Passage from a square of tests to lane compatibility. -/
lemma bearing_square (r : Route (s.stop hp y n) (t.stop hp z m))
    (f : ∀ a, (s.mast B x p y n).obj a ⟶ (t.mast B x p z m).obj a)
    (v : s.spars B x p y n ⟶ t.spars B x p z m)
    (hf : ∀ j i, (s.cables B x p y n).give j i ≫ v.f j =
      f _ ≫ (t.cables B x p z m).give j i)
    (w : ∀ a, (r.systemMap (paper B)).app (s.wheel B x a) ≫ t.beam B x hp z m a =
      s.beam B x hp y n a ≫ f a) :
    (s.bearing B x hp y n).wire (t.bearing B x hp z m) r = v := by
  refine (s.bearing B x hp y n).arrow_eq _ _ _ (fun j i => ?_)
  erw [emits,emits,Category.assoc,hf,← Category.assoc,← w,Category.assoc]

abbrev blown (f : pane hp y n ⟶ pane hp z m) :
    Route (s.stop hp y n) (s.stop hp z m) :=
  s.rat.coeff s.lookout.dial f

lemma blown_app (f : pane hp y n ⟶ pane hp z m) (a : P3.Raw.Wheel B.toContext s.node) :
    ((s.blown hp y z f).systemMap (paper B)).app a =
      ((paper B).V a).map ((FRep.forgetAb (GalS ℚ S)).map f) :=
  s.rat.system_map_app (paper B) s.lookout.dial rfl f a

open P3.Paired

abbrev swing (τ : s.atLevel B p n ⟶ t.atLevel B p m) :
    s.spars B x p y n ⟶ t.spars B x p y m :=
  (Pair.mapNatTrans ℤ τ).app (B.enter x y)

lemma bearing_mapped (r : Route (s.stop hp y n) (t.stop hp y m))
    (τ : s.atLevel B p n ⟶ t.atLevel B p m)
    (w : ∀ a, (r.systemMap (paper B)).app (s.wheel B x a) ≫ t.beam B x hp y m a =
      s.beam B x hp y n a ≫ τ.app ((B.rrope x y).obj a)) :
    (s.bearing B x hp y n).wire (t.bearing B x hp y m) r = s.swing B x y τ :=
  s.bearing_square B x hp y y r (fun _ => τ.app _) _
    (fun j i => τ.naturality ((B.rlines x y).give j i)) w

section
variable (p)

abbrev shift (f : op n ⟶ op m) : s.atLevel B p n ⟶ s.atLevel B p m :=
  Functor.whiskerLeft _ ((evaluation _ _).map f)
end

lemma bearing_precision (f : op n ⟶ op m) :
    (s.bearing B x hp y n).wire (s.bearing B x hp y m)
      (s.blown hp y y (descend (lattice hp y) f)) =
      s.swing B x y (s.shift B p f) := by
  refine s.bearing_mapped B x hp y _ _ (fun a => ?_)
  rw [blown_app]
  exact s.thaw_tie (paper B) (s.wheel B x a) Y p f

lemma scope_precision (f : op n ⟶ op m) :
    (s.scope B x hp y n).Square (s.scope B x hp y m)
      ((tower (course B) (-1)).map ((s.blown hp y y (descend (lattice hp y) f)).faceMap (paper B)))
      ((Splice.air _).map (s.swing B x y (s.shift B p f))) :=
  s.scope_square B x hp y y (s.bearing_precision B x hp y f)

abbrev enterMap (f : Y ⟶ Z) : B.enter x y ⟶ B.enter x z :=
  (B.enters x).map (X := ⟨Y,y⟩) (Y := ⟨Z,z⟩) ⟨f⟩

abbrev frost (f : Y ⟶ Z) : lattice hp y ⟶ lattice hp z :=
  f.hom.repS _ _

lemma scope_primary (f : Y ⟶ Z) (n : ℕ) :
    (s.scope B x hp y n).Square (s.scope B x hp z n)
      ((tower (course B) (-1)).map
        ((s.blown hp y z (reducedMap (frost hp y z f) n)).faceMap (paper B)))
      ((Splice.air _).map
        ((Pair.mapFunctor ℤ (s.atLevel B p n)).map (enterMap B x y z f))) := by
  apply s.scope_square
  refine s.bearing_square B x hp y z _
    (fun a => (s.atLevel B p n).map ((B.rropeCoeff x y z f).app a)) _
    (fun j i => ((s.atLevel B p n).map_comp ..).symm.trans
      (((s.atLevel B p n).congr_map ((B.rlines_inter x y z f).give j i)).trans
        ((s.atLevel B p n).map_comp ..))) (fun a => ?_)
  rw [blown_app]
  exact s.floe_tie (A := Y) (A' := Z) (paper B) (s.wheel B x a) p f.hom
    ((B.rropeCoeff x y z f).app a) 0
    ((((paper B).valid (s.wheel B x a).valid).coeff f).rep 0) n

variable (n)

abbrev flare (v : Place ℚ) :
    Route (bay.stop hp y n) ((place v).stop hp y n) :=
  (rational S).locRoute (pane hp y n) v

lemma flare_app (v : Place ℚ) (a : P3.Raw.Wheel B.toContext (.glob S)) :
    ((flare hp y n v).systemMap (paper B)).app a =
      ((paper B).jump a.val (Node.toLaur S v)).app (Y.obj.floe p n) := by
  refine (((rational S).locRoute_matched (pane hp y n) v).systemMap_jump
    rfl rfl (paper B) a).trans ?_
  exact (congrArg _ (((paper B).V (a.up (Node.toLaur S v))).map_id
    (pane hp y n).ab)).trans (Category.comp_id _)

-- Notes: betti = place on raw side.

section
variable (p)
abbrev swingArch :
    (bay (S := S)).atLevel B p n ⟶ betti.atLevel B p n :=
  Functor.whiskerRight (lantern B.R p S).arch _

abbrev swingFin (q : S) :
    (bay (S := S)).atLevel B p n ⟶ (place (.finite q)).atLevel B p n :=
  Functor.whiskerRight ((lantern B.R p S).fin q) _
end

lemma scope_betti :
    (bay.scope B x hp y n).Square (betti.scope B x hp y n)
      ((tower (course B) (-1)).map ((flare hp y n arch).faceMap (paper B)))
      ((Splice.air _).map (bay.swing B x y (swingArch B p n))) := by
  apply bay.scope_square
  refine bay.bearing_mapped B x hp y (t := betti) (flare hp y n arch) _ (fun a => ?_)
  erw [flare_app]
  exact jump_tie_betti (paper B) Y p (bay.wheel B x a) (Node.toLaur S arch) n

lemma scope_finite (q : S) :
    (bay.scope B x hp y n).Square ((place (.finite q)).scope B x hp y n)
      ((tower (course B) (-1)).map ((flare hp y n (.finite q)).faceMap (paper B)))
      ((Splice.air _).map (bay.swing B x y (swingFin B p n q))) := by
  apply bay.scope_square
  refine bay.bearing_mapped B x hp y _ _ (fun a => ?_)
  rw [flare_app]
  exact jump_tie (paper B) Y p (bay.wheel B x a) (.finite q) (Node.toLaur S _) n

section
variable (R : P2.Realization) (p)

lemma flat (a : Restrict R S) : Adic.FlatTower p ((s.berth R p).obj a) := by
  cases s with
  | bay => exact a.toShore.flat_bay p (Splaces ℚ S)
  | betti => exact flat_currents R p a.B
  | place v => exact a.toShore.flat_wave p v
  | disc q _ => exact a.toShore.flat_reef p (.finite q)

lemma epi (a : Restrict R S) {n m : ℕᵒᵖ} (f : n ⟶ m) :
    Epi (((s.berth R p).obj a).map f) :=
  (s.flat p R a).epi (leOfHom f.unop)

open Splice

variable {R} (P : Pair (Restrict R S) ℤ)

lemma converges :
    Converges (Sweep.cone (P.map (s.berth R p))) where
  limit := ⟨Sweep.isLimit _⟩
  epi _ := Sweep.epi_map _ _ (fun i => s.epi p R (P.R i) _)

lemma plumb_converges :
    PlumbConverges ((lantern R p S).cone P) :=
  Strict.conv_of_epi _ _
    (fun i => bay.epi p R (P.R i))
    (fun i => betti.epi p R (P.R i))
    (fun q i => (place (.finite q)).epi p R (P.R i))

end
end BSD.P4.Spiral.Slip

end OAI.NumberTheory.BirchSwinnertonDyer
