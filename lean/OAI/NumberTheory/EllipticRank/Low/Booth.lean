module
public import OAI.NumberTheory.EllipticRank.Low.Minted
public import OAI.NumberTheory.EllipticRank.Low.Spins
public import OAI.NumberTheory.EllipticRank.QBar.Flat
public import OAI.NumberTheory.RankCircuits.HX.BarProduct
public import OAI.NumberTheory.RankCircuits.HX.BarExact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open Obj Cable

structure Booth where
  G : Scale
  L : Scale
  le : L ≤ G
  K : Sig G
  P : NSA.Obj.{0}
  labels : HFinset P
  [high : G.Light labels]
  [light : L.Light labels]
  D : G.R
  d : L.R
  approx : D.val =ₐ[L.v] d.val
  Q : QGauge G P labels D K
  pair : Pairing Q.C Q.H Q.red Q.ht
  tape : Q.C.Obj
  floor : Q.ht tape.den = 0
  discount : L.Mod Q.δ.val
  shoot : Shoot (r := ⟨G,L,le,K,Q.C,tape⟩) pair.cold

namespace Booth

attribute [instance] high light

variable (b : Booth)

abbrev reel : Reel := ⟨b.G,b.L,b.le,b.K,b.Q.C,b.tape⟩
abbrev s : Shoot (r := b.reel) b.pair.cold := b.shoot
abbrev W := b.reel.sig.Wire
abbrev J := b.s.J
abbrev t := b.s.meter
abbrev cold := b.s.hall
abbrev C := b.s.ice

theorem money : b.t.Fix b.D b.d := b.approx

/-- Active labels. -/
abbrev I := ISub (HFinset.pred b.labels)
scoped instance (priority := low) big {T : NSA.Obj} [h : b.L.Small T] : b.G.Small T :=
  h.mono b.le

instance : b.L.Small b.I := Scale.light_small _ _

instance : b.G.Small b.J := b.s.small

section
private theorem oldTC {r : Reel} {q : Cold r.C} (s : Shoot q) :
    Sized s.hall s.meter ∧ s.spool.Ready s.meter ∧ s.ice.FullStock :=
  ⟨inferInstance,inferInstance,inferInstance⟩
end

instance : Sized b.cold b.t := (oldTC b.s).1
instance : b.s.spool.Ready b.t := (oldTC b.s).2.1
instance : b.C.FullStock := (oldTC b.s).2.2

abbrev Kicks := b.I ×ᵢ b.J

def label (k : b.Kicks) : b.P := ival (ifst k)

@[legal] theorem legal_label : Legal b.label := by unfold label; legal

theorem active (k) : b.label k ∈ b.labels := HFinset.mem_pred.mp (ival_mem _)

abbrev oven (p : b.P) (X : b.Q.C.Obj) : b.Q.H.Obj :=
  ⟨X.wire,b.Q.red p X.num,b.Q.red p X.den,b.Q.red_mono p X.le⟩

@[legal] theorem legal_oven : Legal b.oven := by unfold oven; legal

/-- Wall of reduced intervals. -/
abbrev redWall (w : Wall b.reel b.Q.C b.J) : Wall b.reel b.Q.H b.Kicks where
  get a k := b.Q.red (b.label k) (w.get a (isnd k))
  legal_get := by legal
  image f k := b.Q.red_carries _ _ _ _ (w.image f (isnd k))
  prod a z k := by rw [w.prod]; exact b.Q.red_prod ..
  pi k hA := by rw [w.pi _ hA]; exact b.Q.red_pi ..

abbrev hot : Hall b.reel where
  B := b.Q.H
  J := b.Kicks
  n := b.redWall b.cold.n
  d := b.redWall b.cold.d
  le a k := (b.oven (b.label k) (bay a)).le

theorem oven_free {p} (hp : p ∈ b.labels) (X : b.Q.C.Obj) :
    (b.oven p X).Free b.D X.dim :=
  let o := b.oven p X
  let V : o.num.obj.Sub := ⟨_, bot_le,o.le⟩
  have d : V.obj.Free b.D X.den.dim := b.Q.free_red hp _
  (Sub.free_obj.mp d).quo (b.Q.free_red hp _)

def mass (a : b.W) := b.G.res (hcard b.I) * (b.cold.box a).dim

theorem free (a : b.W) : (b.hot.box a).Free b.D (b.mass a) := by
  have plan (k : b.hot.J) : (b.hot.room a k).Free b.D (bay a).dim :=
    b.oven_free (b.active k) (bay a)
  have u := Obj.free_pi b.Q.depth_nonneg plan
  have e : Scale.sum (fun _ : b.hot.J => (bay a).dim) = b.mass a := by
    rw [Scale.sum_prod]
    unfold mass; rw [Hall.box,Obj.dim_pi (b.cold.room a)]
    exact Scale.sum_const _
    legal
  rwa [e] at u

theorem fits_mass (a : b.W) : b.t.Fits (b.mass a) :=
  ((b.t.fix_res (b.L.small_mod b.I)).times ((Sized.fits a).span)).fits

instance : Sized b.hot b.t where
  fits a := by
    rw [(b.free a).dim]
    exact (b.money.times (b.fits_mass a).span).fits

instance : Steady b.hot b.t where
  free a := ⟨_, _, b.free a, b.fits_mass a,
    mul_nonneg (by rtrop [b.G.small_mod b.I]) (b.cold.box a).dim_nonneg⟩

abbrev q : Hot b.hot.B := b.pair.hot

abbrev H := Hot.fire (h := b.hot) b.q b.t

instance : b.H.Wealth := Spool.wealth _ _ b.s.low

end Booth
