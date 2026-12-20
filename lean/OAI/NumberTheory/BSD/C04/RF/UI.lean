module

public import OAI.NumberTheory.BSD.C04.RF.Transport
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Transport.Place
public import OAI.NumberTheory.BSD.C04.Slot.API

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD
open AC

/-- The hypotheses for uniform integrability and fullness in replacement.
`X` tracks reference `x` with scaling `r`. -/
structure BDiag.Approx {ι : Type*} (u : Ultrafilter ι) {A : AC} [A.Tensor] {pr : Set Nat.Primes}
    (V : PlaceEnv A pr) (X : ι → RDiag A pr) (x : RDiag A pr) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  full : x.Full V
  law (i) : (X i).RLaw
  neutral (i) (w : ℝ) : ((X i).tape w).Neutral
  tape_rank (w : ℝ) : Tendsto (fun i => ((X i).tape w).rank) u (𝓝 (r * (x.tape w).rank))
  slot_rank (B : Box) (w : ℝ) :
    Tendsto (fun i => ((X i).slot B w).rank) u (𝓝 (r * (x.slot B w).rank))
  slot_mass (B : Box) (w : ℝ) :
    Tendsto (fun i => ((X i).slot B w).mass) u (𝓝 (r * (x.slot B w).mass))
  put (B : Box) (w : ℝ) : ∃ t, Tendsto (fun i => ((X i).slot B w).put t) u (𝓝 0)
  depth (i) (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
    ((X i).srad B p h).Depth (V.place p) (B.depthLo p (b-a)) (B.depthHi p (b-a))
  split {p q : pr} (hne : p ≠ q) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = w) :
    Tendsto (fun i => ((X i).tape w).rank -
      len (((X i).trad p (show a ≤ w by linarith)).fiber.desc
       ((X i).trad q (show b ≤ w by linarith)).fiber).range) u (𝓝 0)
  period (p : pr) {s : Finset Band} {a : ℝ} (hs : Band.Parts s a (a + logp p))
    {h : ℝ} (hh : 0 < h) (t : ℝ) :
    let B (b : s) : Box := ⟨b,h,hh⟩
    Tendsto (fun i =>
      A.degree (A.C.pi (fun b => (V.place p).R t ((X i).slot (B b) (h * logp p)))) -
      A.dlen ((X i).jointRed (V.place p) t B (h * logp p)).range) u (𝓝 0)
  crossing (i) (p : pr) {t : ℝ} {B C : Box} (h : CrossSpec p t B C) (w : ℝ) :
    (X i).CanCross (V.place p) t B C w

class RFUI : Prop where
  approx_ui {ι : Type} {u : Ultrafilter ι} {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ}
    (h : BDiag.Approx u V X x r) : BDiag.UI u X
  approx_transport {ι : Type} {u : Ultrafilter ι} {A B : AC}
    [A.Tensor] [B.Tensor] [A.Ambient] [B.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv B pr}
    {X : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ} {y : RDiag B pr}
    (h : BDiag.Approx u V X x r) {P : Transport u (fun _ => A) B}
    (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p))
    (l : P.DLink X y) : y.Full V'
  full_ui {ι : Type} {u : Ultrafilter ι} {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X : ι → RDiag A pr} (hx : ∀ i, (X i).Full V)
    (hb : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).rho ≤ r) : BDiag.UI u X
  rfProps {ι : Type} {u : Ultrafilter ι} {A B : AC}
    [A.Tensor] [B.Tensor] [A.Ambient] [B.Ambient]
    {pr : Set Nat.Primes} (P : Transport u (fun _ => A) B)
    (V : PlaceEnv A pr) (V' : PlaceEnv B pr)
    (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p)) :
    P.RFProps (fun _ => V) V'
  approx_ui_one {ι : Type 1} {u : Ultrafilter ι} {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ}
    (h : BDiag.Approx u V X x r) : BDiag.UI u X
  approx_transport_one {ι : Type 1} {u : Ultrafilter ι} {A B : AC}
    [A.Tensor] [B.Tensor] [A.Ambient] [B.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr} {V' : PlaceEnv B pr}
    {X : ι → RDiag A pr} {x : RDiag A pr} {r : ℝ} {y : RDiag B pr}
    (h : BDiag.Approx u V X x r) {P : Transport u (fun _ => A) B}
    (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p))
    (l : P.DLink X y) : y.Full V'
  full_ui_one {ι : Type 1} {u : Ultrafilter ι} {A : AC} [A.Tensor] [A.Ambient]
    {pr : Set Nat.Primes} {V : PlaceEnv A pr}
    {X : ι → RDiag A pr} (hx : ∀ i, (X i).Full V)
    (hb : ∃ r, ∀ᶠ i in (u : Filter ι), (X i).rho ≤ r) : BDiag.UI u X
  rfProps_one {ι : Type 1} {u : Ultrafilter ι} {A B : AC}
    [A.Tensor] [B.Tensor] [A.Ambient] [B.Ambient]
    {pr : Set Nat.Primes} (P : Transport u (fun _ => A) B)
    (V : PlaceEnv A pr) (V' : PlaceEnv B pr)
    (hv : ∀ p, P.BarePlaceLink (fun _ => V.place p) (V'.place p)) :
    P.RFProps (fun _ => V) V'

end OAI.NumberTheory.BSD

/-! ## Crossings under any transport -/

namespace OAI.NumberTheory.BSD.AC.Transport.DLink

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {D : AC}
variable [∀ i, (A i).Tensor] [D.Tensor] {pr : Set Nat.Primes}
variable {P : Transport u A D} {X : ∀ i, RDiag (A i) pr} {x : RDiag D pr}
variable (l : P.DLink X x) {v : ∀ i, (A i).BarePlace} {B C : Box} {s : ℝ}

section
variable {v' : D.BarePlace} (hv : P.BarePlaceLink v v')
include l hv

theorem isCross {f : ∀ i w, (v i).R s ((X i).slot B w) ⟶ₒ (v i).R s ((X i).slot C w)}
    (h : ∀ i, (X i).IsCross (v i) s B C (f i)) :
    x.IsCross v' s B C
      (fun w => ((l.slot B w).red hv s).map ((l.slot C w).red hv s) (fun i => f i w)) := by
  have hr (w) := ((l.slot B w).red hv s).rel_map ((l.slot C w).red hv s) (fun i => f i w)
  exact {
    eval w := ((hr w).comp ((l.rel_eval B w).red hv s)).congr_eq
      ((l.rel_eval C w).red hv s) (fun i => (h i).eval w)
    rad p a b hab := ((hr b).comp ((l.rel_srad B p hab).red hv s)).congr_eq
      (((l.rel_srad C p hab).red hv s).comp (hr a)) (fun i => (h i).rad p hab)
  }

theorem hasCross (h : ∀ i, (X i).HasCross (v i) s B C) : x.HasCross v' s B C :=
  (l.isCross hv h).has

end

variable [SlotAPI] {V : PlaceEnv D pr} {p : pr}
variable (hv : P.BarePlaceLink v (V.place p)) (hx : x.Pre V)
include hx

theorem rel_cross_of_isCross
    {f : ∀ i w, (v i).R s ((X i).slot B w) ⟶ₒ (v i).R s ((X i).slot C w)}
    (h : ∀ i, (X i).IsCross (v i) s B C (f i)) (w : ℝ) :
    ((l.slot B w).red hv s).relHom ((l.slot C w).red hv s)
      (fun i => f i w) (x.cross (V.place p) s B C w) :=
  (hx.cross_eq (l.isCross hv h) w).symm

theorem rel_cross (h : ∀ i, (X i).HasCross (v i) s B C) (w : ℝ) :
    ((l.slot B w).red hv s).relHom ((l.slot C w).red hv s)
      (fun i => (X i).cross (v i) s B C w) (x.cross (V.place p) s B C w) :=
  l.rel_cross_of_isCross hv hx h w

end OAI.NumberTheory.BSD.AC.Transport.DLink
