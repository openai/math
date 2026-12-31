module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Display.Shot
public import OAI.NumberTheory.Langlands.Cloud.Spree

/-!
# A disk display at a fixed ultrafilter

Only definitions. See `DisplayAPI` for statement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Display

open scoped Ac

open Cloud Wires

variable [Serre.Available.{0}] [Brew] [Blend]
variable {I L : Type} {B : Cloud} {D : DiskChart} {V : UFrame L}
variable (S : Slots B D V) (a : Band D) (U : UFrame I)

local notation "Sea" => V.brew fun _ => B
local notation "Low" => U.brew fun _ => B
local notation "SlotsU" => U.brew fun _ => Sea
local notation "Gauss" => U.brew fun _ => a.g.brew fun _ => B

structure Rig where
  screen : Screen (Low).N (Low).S (Low).W.rank
  central : screen.cloud.Central
  sta : EmbOver Low screen.cloud (.id _)
  realized : EmbOver screen.cloud Gauss (U.tint B a.g).F
  epData (z : a.Ends I) : Spree screen.cloud Low (.id _)
  slotData {K : I → (Sea).N} (s : Shot S a U K) : Spree screen.cloud SlotsU s.F

namespace Rig

variable {S a U}
variable (R : Rig S a U)

@[instance_reducible] def actor : Cloud := R.screen.cloud

instance : R.actor.Central := R.central

@[instance_reducible] def static : Emb Low R.actor := R.sta.emb

@[instance_reducible] def ambient : Emb R.actor Gauss := R.realized.emb

def ep (z : a.Ends I) : Spree R.actor Low (.id _) := R.epData z

def slot {K : I → (Sea).N} (s : Shot S a U K) : Spree R.actor SlotsU s.F :=
  R.slotData s

/-- A displayed arrow at width d. It suffices to check endpoints; see
`Slide` and the gap comparison principle. -/
def Displayed (d : ℝ) {X Y : R.actor.N}
    (f : Mor (R.actor.W.eval d X) (R.actor.W.eval d Y)) : Prop :=
  ∀ z : a.Ends I, (R.ep z).Print d f

/-- The through matrix x represents the script f at every window. -/
structure Acts {X Y : (Low).N} (f : Script B D U X Y) (x : R.actor.W.Mat X Y) : Prop where
  realize : R.ambient.mat x = f.ambient a
  endpoint (z : a.Ends I) (d : ℝ) :
    (R.ep z).Rel d (R.actor.W.coeff x d) ((Low).W.coeff (f.endpoint z) d)
  slot {K : I → (Sea).N} (s : Shot S a U K) (d : ℝ) :
    (R.slot s).Rel d (R.actor.W.coeff x d) ((SlotsU).W.coeff (f.slot s) d)

def Respect (d : ℝ) {K : I → (Sea).N} (s t : Shot S a U K)
    (u : (SlotsU).W.Mat s.wire t.wire) : Prop :=
  ∀ ⦃X : R.actor.N⦄ (p : Sb (R.actor.W.eval d X)),
    ((SlotsU).W.coeff ((SlotsU).R.active.wr u ((U.tint B V).F X)) d).push ((R.slot s).sp p)
      ≤ (R.slot t).sp p

variable [B.Central] [ExtensionKit.{0,0}]

structure Holds (P : Pod B D) : Prop where
  complete : LengthComplete R.actor.C
  static_central : R.static.Central
  ambient_central : R.ambient.Central
  static_move (m : (Low).S.Move) : R.static.Move m m
  ambient_move (m : I → B.S.Move) :
    R.ambient.Move (U.bmove _ m)
      (U.bmove _ fun i => a.g.bmove _ fun _ => m i)
  ambient_static {X Y : (Low).N} (f : (Low).W.Mat X Y) :
    R.ambient.mat (R.static.mat f) = (U.tint B a.g).mat f
  ep_scale (z : a.Ends I) : (R.ep z).scale = 1
  ep_scalar (z : a.Ends I) : (R.ep z).Scalar
  ep_move (z : a.Ends I) (m : (Low).S.Move) : (R.ep z).Move m m
  ep_whisk (z : a.Ends I) (Z : R.actor.N) :
    (R.ep z).Whisk Z Z (fun _ => IsoA.refl _)
  ep_static (z : a.Ends I) {X Y : (Low).N} (f : (Low).W.Mat X Y) (d : ℝ) :
    (R.ep z).Rel d (R.actor.W.coeff (R.static.mat f) d) ((Low).W.coeff f d)
  slot_scale {K} (s : Shot S a U K) : (R.slot s).scale = s.scale
  slot_scalar {K} (s : Shot S a U K) : (R.slot s).Scalar
  slot_move {K} (s : Shot S a U K) (m : I → B.S.Move) :
    (R.slot s).Move (U.bmove _ m)
      (U.bmove _ fun i => V.bmove _ fun _ => m i)
  slot_whisk {K} (s : Shot S a U K) (Z : R.actor.N) :
    (R.slot s).Whisk Z ((U.tint B V).F Z)
      (fun X => tAssoc s.wire ((U.tint B V).F X) ((U.tint B V).F Z))
  slot_static {K} (s : Shot S a U K) {X Y : (Low).N} (f : (Low).W.Mat X Y) (d : ℝ) :
    (R.slot s).Rel d (R.actor.W.coeff (R.static.mat f) d)
      ((SlotsU).W.coeff ((SlotsU).R.active.wl s.wire ((U.tint B V).mat f)) d)
  respect_cut (d : ℝ) {K} (s t : Shot S a U K) (h : s.Cross t d) :
    R.Respect d s t (s.cut t)
  respect_ins (d : ℝ) {K} (s t : Shot S a U K)
      (hz : s.z = t.z) (ht : ∀ i, s.t i < t.t i) :
    R.Respect d s t (s.ins t)
  acts {X Y : (Low).N} (f : Script B D U X Y) (hf : ∀ i, P.Poly (f i)) :
    ∃ x, R.Acts f x
  generator (d : ℝ) (X : R.actor.N) (p : Sb (R.actor.W.eval d X)) :
    ∃ f : Mor (R.actor.W.eval d X) (R.actor.W.eval d X),
      f.range = p ∧ ∀ z, (R.ep z).Covers d f

end Rig
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Display
