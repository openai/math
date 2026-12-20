module

public import OAI.NumberTheory.BSD.C04.Slot.Nodes

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

open Filter

class SharpAPI : Prop where
  drop_mono {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) : Monotone (f.drop v)

  drop_le {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) (t : ℝ) :
      f.drop v t ≤ D.mass - B.mass

  drop_eq_iff {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) (t : ℝ) :
      f.drop v t = D.mass - B.mass ↔ v.ideal t D.obj ≤ f.obj.range

  red_zero_iff {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (t : ℝ) :
      f.red v t = 0 ↔ f.obj.range ≤ v.ideal t D.obj

  /-- "Ideal sandwich" characterization of finite depths. -/
  depth_iff {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) (lo hi : ℝ) :
      f.Depth v lo hi ↔
        0 ≤ hi ∧ v.ideal hi D.obj ≤ f.obj.range ∧ f.obj.range ≤ v.ideal lo D.obj

  sharp_of_drop {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) {t : ℝ}
      (ht : f.drop v t = D.mass - B.mass) :
      f.Sharp v

  gain_sub_gain_ge {A : AC} {B D : A.Bundle} (f : B ⟶ᵦ D)
      (v : A.BarePlace)
      (hf : Bijective f.fiber) {lo : ℝ} (hl : f.red v lo = 0)
      {U W : B.Cut} (hu : B.Good U) (hw : B.Good W) (h : U ≤ W) :
      v.n * max lo 0 * (len W - len U) ≤ f.gain W - f.gain U

  sharp_pi {A : AC} {ι : Type} [Finite ι] {B D : ι → A.Bundle}
      (f : ∀ i, B i ⟶ᵦ D i) (v : A.BarePlace)
      (hf : ∀ i, (f i).Sharp v) :
      (Bundle.Hom.piMap f).Sharp v

  depth_pi {A : AC} {ι : Type} [Finite ι] {B D : ι → A.Bundle}
      (f : ∀ i, B i ⟶ᵦ D i) (v : A.BarePlace)
      {lo hi : ℝ} (hhi : 0 ≤ hi) (hf : ∀ i, (f i).Depth v lo hi) :
      (Bundle.Hom.piMap f).Depth v lo hi

  red_other {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {w : A.BarePlace} (hc : v.coprime w) (t : ℝ) :
      Bijective (f.red w t)

  bijective_of_sharp {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {w : A.BarePlace} (hw : f.Sharp w) (hc : v.coprime w) :
      Bijective f.obj

  integral_of_two {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {E K : A.Bundle} {g : B ⟶ᵦ E}
      {w : A.BarePlace} (hg : g.Sharp w) (hc : v.coprime w)
      {a : K.fiber ⟶ₒ B.fiber}
      (ha : K.Integral D (f.fiber.comp a))
      (hb : K.Integral E (g.fiber.comp a)) :
      K.Integral B a

  of_factor {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {E : A.Bundle} {i : B ⟶ᵦ E} {j : E ⟶ᵦ D}
      (hi : Bijective i.fiber) (hs : j ∘ᵦ i = f) :
      i.Sharp v ∧ j.Sharp v

  /-- Gain equals local loss on specialization, in the limit of long durations. -/
  tendsto_gain {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {U : B.Cut} (hu : B.Good U) :
      Tendsto (fun t => A.dlen (v.sp t B U ⊓ (f.red v t).ker)) atTop (nhds (f.gain U))

  sharp_sub {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B' ⟶ᵦ B} {j : D' ⟶ᵦ D}
      (hi : Injective i.obj) (his : i.IsStrict) (hj : Injective j.obj) (hjs : j.IsStrict)
      (hg : Bijective g.fiber) (sq : f ∘ᵦ i = j ∘ᵦ g) :
      g.Sharp v

  sharp_quot {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B ⟶ᵦ B'} {j : D ⟶ᵦ D'}
      (hi : Surjective i.obj) (hj : Surjective j.obj)
      (hg : Bijective g.fiber) (sq : g ∘ᵦ i = j ∘ᵦ f) :
      g.Sharp v

  sharp_prod {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} (hf : f.Sharp v)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} (hg : g.Sharp v) :
      (f.prodMap g).Sharp v

  depth_sub {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B' ⟶ᵦ B} {j : D' ⟶ᵦ D}
      (hi' : Injective i.obj) (his : i.IsStrict) (hj : Injective j.obj) (hjs : j.IsStrict)
      (hg : Bijective g.fiber) (sq : f ∘ᵦ i = j ∘ᵦ g) :
      g.Depth v lo hi

  depth_quot {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} {i : B ⟶ᵦ B'} {j : D ⟶ᵦ D'}
      (hi' : Surjective i.obj) (hj : Surjective j.obj)
      (hg : Bijective g.fiber) (sq : g ∘ᵦ i = j ∘ᵦ f) :
      g.Depth v lo hi

  depth_prod {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {B' D' : A.Bundle} {g : B' ⟶ᵦ D'} (hg : g.Depth v lo hi) :
      (f.prodMap g).Depth v lo hi

  red_zero {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {t : ℝ} (ht : t ≤ lo) : f.red v t = 0

  drop_eq {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {t : ℝ} (ht : hi ≤ t) : f.drop v t = D.mass - B.mass

  widen {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {l u : ℝ} (hl : l ≤ lo) (hu : hi ≤ u) : f.Depth v l u

  bounds {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi) :
      D.mass - B.mass ∈ Set.Icc
        (v.n * max lo 0 * B.rank)
        (v.n * hi * B.rank)

  gain_sub_gain_bounds {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {U W : B.Cut} (hu : B.Good U) (hw : B.Good W) (h : U ≤ W) :
      f.gain W - f.gain U ∈ Set.Icc
        (v.n * max lo 0 * (len W - len U))
        (v.n * hi * (len W - len U))

  gain_bounds {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {U : B.Cut} (hu : B.Good U) :
      f.gain U ∈ Set.Icc (v.n * max lo 0 * len U) (v.n * hi * len U)

  gain_eq {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {U : B.Cut} (hu : B.Good U) {t : ℝ} (ht : hi ≤ t) :
      f.gain U = A.dlen (v.sp t B U ⊓ (f.red v t).ker)

  comp {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi)
      {E : A.Bundle} {g : E ⟶ᵦ B} {l u : ℝ} (hg : g.Depth v l u) :
      (f ∘ᵦ g).Depth v (lo + l) (hi + u)

  integral_lo {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi) :
      ∃ g : B ⟶ᵦ v.tw (-max lo 0) D, g.fiber = f.fiber

  integral_hi {A : AC} {B D : A.Bundle} {f : B ⟶ᵦ D}
      {v : A.BarePlace} {lo hi : ℝ} (hf : f.Depth v lo hi) :
      ∃ g : v.tw (-hi) D ⟶ᵦ B, Bijective g.fiber ∧ f.fiber.comp g.fiber = D.fiber.id

  good_iff {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      {p : pr} {U : ∀ w, (T.obj w).Cut} (hp : T.Follows p U) (a b : ℝ) :
      (T.obj a).Good (U a) ↔ (T.obj b).Good (U b)

  len_eq {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      {p : pr} {U : ∀ w, (T.obj w).Cut} (hp : T.Follows p U) (a b : ℝ) :
      len (U a) = len (U b)

  /-- Affine degree on an invariant cut (two primes suffice). -/
  price_affine {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      {p q : pr} (hpq : p ≠ q) {U : ∀ w, (T.obj w).Cut}
      (hu : ∀ w, (T.obj w).Good (U w))
      (hp : T.Follows p U) (hq : T.Follows q U)
      (a b : ℝ) :
      (T.obj b).price (U b) - (T.obj a).price (U a) = (b - a) * T.rate U

  mass_affine {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      (a b : ℝ) :
      (T.obj b).mass - (T.obj a).mass =
        (b - a) * ((T.obj 1).mass - (T.obj 0).mass)

  /-- Invariant extension from a tail. -/
  extend_cut {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      (c : ℝ) (U : ∀ w : ℝ, c ≤ w → (T.obj w).Cut)
      (hu : ∀ p a b ha hb (h : a ≤ b), (T.rad p h).fiber.map (U a ha) = U b hb) :
      ∃ W : ∀ w, (T.obj w).Cut, (∀ p, T.Follows p W) ∧ (∀ w h, W w = U w h)

  /-- Equivariant extension of a generic morphism from a tail, into a sharp target. -/
  extend_generic {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      {S : RadDiag A pr} (hs : S.RadLaw)
      (c : ℝ) (f : ∀ w : ℝ, c ≤ w → (S.obj w).fiber ⟶ₒ (T.obj w).fiber)
      (hf : ∀ p a b ha hb (h : a ≤ b),
        (f b hb).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (f a ha)) :
      ∃ g : ∀ w, (S.obj w).fiber ⟶ₒ (T.obj w).fiber,
        (∀ p a b (h : a ≤ b),
          (g b).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (g a)) ∧
        ∀ w h, g w = f w h

  /-- Approximate integrality at some widths implies integrality everywhere. -/
  integral_of_approx {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {T : RadDiag A pr} (ht : T.IsSharp V)
      {S : RadDiag A pr} (hs : S.IsSharp V)
      (f : ∀ w, (S.obj w).fiber ⟶ₒ (T.obj w).fiber)
      (hf : ∀ p a b (h : a ≤ b),
        (f b).comp (S.rad p h).fiber = (T.rad p h).fiber.comp (f a))
      (hi : ∀ ε : ℝ, 0 < ε →
        ∃ (w : ℝ) (D : A.Bundle) (i : D ⟶ᵦ S.obj w), Bijective i.fiber ∧
          (S.obj w).mass - D.mass ≤ ε ∧ D.Integral (T.obj w) ((f w).comp i.fiber))
      (a : ℝ) : (S.obj a).Integral (T.obj a) (f a)

namespace AC.Bundle.Hom
export SharpAPI (
  drop_mono
  drop_le
  drop_eq_iff
  red_zero_iff
  depth_iff
  sharp_of_drop
  gain_sub_gain_ge
  sharp_pi
  depth_pi
)
end AC.Bundle.Hom

namespace AC.Bundle.Hom.Sharp
export SharpAPI (
  red_other
  bijective_of_sharp
  integral_of_two
  of_factor
  tendsto_gain
  sharp_sub
  sharp_quot
  sharp_prod
)
end AC.Bundle.Hom.Sharp

namespace AC.Bundle.Hom.Depth
export SharpAPI (
  depth_sub
  depth_quot
  depth_prod
  red_zero
  drop_eq
  widen
  bounds
  gain_sub_gain_bounds
  gain_bounds
  gain_eq
  comp
  integral_lo
  integral_hi
)
end AC.Bundle.Hom.Depth

namespace BDiag.IsSharp
export SharpAPI (
  good_iff
  len_eq
  price_affine
  mass_affine
  extend_cut
  extend_generic
  integral_of_approx
)
end BDiag.IsSharp

class SlotAPI : Prop where
  /-- Joint maximum rank. -/
  jointFiber_rk {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : ι → Box}
      (ha : Pairwise fun i j => (B i).Apart (B j)) (w : ℝ) :
      (X.jointFiber B w).rk = X.rho * min (max w 0) (∑ i, (B i).m)

  jointFiber_injective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : ι → Box}
      (ha : Pairwise fun i j => (B i).Apart (B j)) {w : ℝ} (hw : w ≤ ∑ i, (B i).m) :
      Injective (X.jointFiber B w)

  jointFiber_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : ι → Box}
      (ha : Pairwise fun i j => (B i).Apart (B j)) {w : ℝ} (hw : (∑ i, (B i).m) ≤ w) :
      Surjective (X.jointFiber B w)

  eval_rk {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (B : Box) (w : ℝ) :
      (X.eval B w).fiber.rk = X.rho * min (max w 0) B.m

  eval_fiber_injective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B : Box} {w : ℝ} (hw : w ≤ B.m) :
      Injective (X.eval B w).fiber

  eval_fiber_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B : Box} {w : ℝ} (hw : B.m ≤ w) :
      Surjective (X.eval B w).fiber

  /-- Joint local surjectivity for any selection in a period at sufficient width. -/
  jointRed_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {ι : Type} [Finite ι] {B : ι → Box}
      (ha : Pairwise fun i j => (B i).Apart (B j))
      (x : ℝ) (hx' : ∀ i, x ≤ (B i).band.lo ∧ (B i).band.hi ≤ x + logp p)
      {w : ℝ} (hw : ∀ i, (B i).h * logp p ≤ w) (t : ℝ) :
      Surjective (X.jointRed (V.place p) t B w)

  eval_red_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {B : Box} {w : ℝ} (hw : B.h * logp p ≤ w) (t : ℝ) :
      Surjective ((X.eval B w).red (V.place p) t)

  srad_red_bijective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (B : Box) {p q : pr} (hpq : p ≠ q) {a b : ℝ} (h : a ≤ b) (t : ℝ) :
      Bijective ((X.srad B p h).red (V.place q) t)

  res_fiber_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B C : Box} (h : C ≤ B) (w : ℝ) :
      Surjective (X.res h w).fiber

  res_red_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {B C : Box} (h : C ≤ B) (w t : ℝ) :
      Surjective ((X.res h w).red (V.place p) t)

  jointRes_fiber_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Finite ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j)) (w : ℝ) :
      Surjective (X.jointRes h w).fiber

  jointRes_red_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Finite ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j)) (p : pr) (w t : ℝ) :
      Surjective ((X.jointRes h w).red (V.place p) t)

  /-- Subdivision is an isogeny. -/
  jointRes_fiber_bijective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m) (w : ℝ) :
      Bijective (X.jointRes h w).fiber

  /-- Subdivision is a local isomorphism. -/
  jointRes_red_bijective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m) (p : pr) (w t : ℝ) :
      Bijective ((X.jointRes h w).red (V.place p) t)

  /-- Large-width kernel containment suffices to construct a crossing at all widths. -/
  hasCross_iff {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) (t : ℝ) (B C : Box) :
      X.HasCross (V.place p) t B C ↔ ∀ᶠ w in atTop, X.CanCross (V.place p) t B C w

  hasCross {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {t : ℝ} {B C : Box} (h : CrossSpec p t B C) :
      X.HasCross (V.place p) t B C

  hasCross_mono {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p : pr} {t : ℝ} {B C : Box}
      (h : X.HasCross (V.place p) t B C) {s : ℝ} (hle : s ≤ t) :
      X.HasCross (V.place p) s B C

  hasCross_res {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {B C : Box} (h : C ≤ B) (t : ℝ) :
      X.HasCross (V.place p) t B C

  cross_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p : pr} {t : ℝ} {B C : Box}
      (h : X.HasCross (V.place p) t B C) (w : ℝ) :
      Surjective (X.cross (V.place p) t B C w)

  cross_eq {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p : pr} {t : ℝ} {B C : Box} {f}
      (h : X.IsCross (V.place p) t B C f) (w : ℝ) :
      X.cross (V.place p) t B C w = f w

  cross_res {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {B C : Box} (h : C ≤ B) (t w : ℝ) :
      X.cross (V.place p) t B C w = (X.res h w).red (V.place p) t

  cross_comp {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p : pr} {t : ℝ} {B C : Box}
      (h : X.HasCross (V.place p) t B C) {D : Box}
      (g : X.HasCross (V.place p) t C D) (w : ℝ) :
      (X.cross (V.place p) t C D w).comp (X.cross (V.place p) t B C w) =
        X.cross (V.place p) t B D w

  shorter_cross {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p : pr} {t : ℝ} {B C : Box}
      (h : X.HasCross (V.place p) t B C) {s : ℝ} (hle : s ≤ t) (w : ℝ) :
      ((V.place p).shorter hle _).comp (X.cross (V.place p) t B C w) =
        (X.cross (V.place p) s B C w).comp ((V.place p).shorter hle _)

  /-- Naturality of crossing comparisons on their common domain. -/
  natural_cross {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {Y : RDiag A pr} (hy : Y.Pre V) (f : X ⟶ᴰ Y)
      {p : pr} {t : ℝ} {B C : Box}
      (h : X.HasCross (V.place p) t B C) (h' : Y.HasCross (V.place p) t B C)
      (w : ℝ) :
      ((f.slot C w).red (V.place p) t).comp (X.cross (V.place p) t B C w) =
        (Y.cross (V.place p) t B C w).comp ((f.slot B w).red (V.place p) t)

  slot_mass {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (B : Box) (a b : ℝ) :
      (X.slot B b).mass - (X.slot B a).mass = (b - a) * (X.rho * B.M)

  evalLoss_nonneg {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B : Box} {w : ℝ} (hw : B.m ≤ w) :
      0 ≤ X.evalLoss B w

  slot_price_le_mass {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B : Box} {w : ℝ} (hw : B.m ≤ w)
      {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
      (X.slot B w).price U ≤ (X.slot B w).mass

  slot_quot_lower {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      (p : pr) {B : Box} {w : ℝ} (hw : B.m ≤ w)
      {U : (X.slot B w).Cut} (hu : (X.slot B w).Good U) :
      B.depthLo p (w - B.m) * ((X.slot B w).rank - len U) ≤
        (X.slot B w).mass - (X.slot B w).price U

  /-- Finite upper depth. -/
  depth {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      [A.TorsionComplete] (B : Box) (p : pr) {a b : ℝ} (h : a ≤ b) :
      (X.srad B p h).Depth (V.place p) (B.depthLo p (b-a)) (B.depthHi p (b-a))

  /-- Two-band local overlap: the Hermite containment. On the joint kernel in a
  common slot, the shorter suffix vanishes into the indicated slot. -/
  hermite {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      [A.TorsionComplete] (p : pr) {B C : Box}
      (hs : C.band = B.band.shift (logp p))
      {D : ℝ} (hD : logp p * B.band.upper * (B.h + C.h) ≤ D)
      {Z : Box} (hz : Z.band = B.band ∨ Z.band = C.band)
      {t : ℝ} (ht : t ≤ logp p * B.band.lower * (B.h + C.h - Z.h)) (hle : t ≤ D)
      {W : Box} (hb : X.HasCross (V.place p) D W B) (hc : X.HasCross (V.place p) D W C)
      (hz' : X.HasCross (V.place p) t W Z)
      (w : ℝ) :
      (X.cross (V.place p) D W B w).ker ⊓ (X.cross (V.place p) D W C w).ker ≤
        ((X.cross (V.place p) t W Z w).comp ((V.place p).shorter hle _)).ker

  len_le_sum {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m)
      {a : ℝ} (U : (X.slot B a).Cut) :
      len U ≤ ∑ i, len ((X.res (h i) a).fiber.map U)

  /-- Price increment upper bound under subdivision (without splitting). -/
  gain_le_sum {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m)
      (p : pr) {a b : ℝ} (hab : a ≤ b)
      {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U) :
      (X.srad B p hab).gain U ≤ ∑ i, (X.srad (C i) p hab).gain ((X.res (h i) a).fiber.map U)

  /-- Additivity under subdivision. Only need splitting at the given width. -/
  gain_eq_sum {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m)
      (p : pr) {a b : ℝ} (hab : a ≤ b)
      {U : (X.slot B a).Cut} (hu : (X.slot B a).Good U)
      (he : len U = ∑ i, len ((X.res (h i) a).fiber.map U)) :
      (X.srad B p hab).gain U = ∑ i, (X.srad (C i) p hab).gain ((X.res (h i) a).fiber.map U)

  /-- Image under restriction also follows the given radix. -/
  follows_res {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {B C : Box} (h : C ≤ B) {p : pr} {U : ∀ w, (X.slot B w).Cut}
      (hp : (X.slotRad B).Follows p U) :
      (X.slotRad C).Follows p (fun w => (X.res h w).fiber.map (U w))

  /-- Rate additivity assuming splitting at one width. -/
  rate_eq_sum {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {ι : Type} [Fintype ι] {B : Box} {C : ι → Box}
      (h : ∀ i, C i ≤ B) (ha : Pairwise fun i j => (C i).Apart (C j))
      (hm : ∑ i, (C i).m = B.m)
      {p q : pr} (hpq : p ≠ q) {U : ∀ w, (X.slot B w).Cut}
      (hu : ∀ w, (X.slot B w).Good (U w))
      (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
      (a : ℝ) (he : len (U a) = ∑ i, len ((X.res (h i) a).fiber.map (U a))) :
      (X.slotRad B).rate U =
        ∑ i, (X.slotRad (C i)).rate (fun w => (X.res (h i) w).fiber.map (U w))

  rate_uniform {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {p q : pr} (hpq : p ≠ q) {B : Box} {U : ∀ w, (X.slot B w).Cut}
      (hu : ∀ w, (X.slot B w).Good (U w))
      (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
      (a k : ℝ)
      (he : ∀ (C : Box) (h : C ≤ B), C.h = B.h →
        len ((X.res h a).fiber.map (U a)) = k * C.band.ell) :
      (X.slotRad B).rate U = len (U a) * B.band.avg

  rate_sub_rate_bounds {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      [A.TorsionComplete]
      {p q : pr} (hpq : p ≠ q)
      {B : Box} {U W : ∀ w, (X.slot B w).Cut}
      (hu : ∀ w, (X.slot B w).Good (U w)) (hw : ∀ w, (X.slot B w).Good (W w))
      (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
      (hwp : (X.slotRad B).Follows p W) (hwq : (X.slotRad B).Follows q W)
      (a : ℝ) (h : U a ≤ W a) :
      (X.slotRad B).rate W - (X.slotRad B).rate U ∈
        Set.Icc ((len (W a) - len (U a)) * B.band.lower)
          ((len (W a) - len (U a)) * B.band.upper)

  rate_bounds {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      [A.TorsionComplete]
      {p q : pr} (hpq : p ≠ q)
      {B : Box} {U : ∀ w, (X.slot B w).Cut}
      (hu : ∀ w, (X.slot B w).Good (U w))
      (hp : (X.slotRad B).Follows p U) (hq : (X.slotRad B).Follows q U)
      (a : ℝ) :
      (X.slotRad B).rate U ∈
        Set.Icc (len (U a) * B.band.lower) (len (U a) * B.band.upper)

  hom_ext {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Pre V)
      {Y : RDiag A pr} (hy : Y.Pre V) {f g : X ⟶ᴰ Y}
      (h : ∀ w, f.tape w = g.tape w) : f = g

  /-- Saturated restriction. -/
  res_surjective {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Full V)
      {B C : Box} (h : C ≤ B) (w : ℝ) :
      Surjective (X.res h w).obj

  /-- Extend a morphism from the tapes, given generic kernel containment on tails. -/
  extend_tape {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Full V)
      {Y : RDiag A pr} (hy : Y.Pre V)
      (f : X.tapeRad ⟶ᴰ Y.tapeRad)
      (hf : ∀ B, ∀ᶠ w in atTop,
        (f.app w).fiber.map (X.eval B w).fiber.ker ≤ (Y.eval B w).fiber.ker) :
      ∃ g : X ⟶ᴰ Y, g.tapeRad = f

  /-- Integrality of morphisms, given the tape morphism and generic maps on slots. -/
  extend_tape_slot {A : AC} [A.Tensor] {pr} {V : PlaceEnv A pr}
      {X : RDiag A pr} (hx : X.Full V)
      {Y : RDiag A pr} (hy : Y.Pre V)
      (f : X.tapeRad ⟶ᴰ Y.tapeRad)
      (r : ∀ B w, (X.slot B w).fiber ⟶ₒ (Y.slot B w).fiber)
      (he : ∀ B w,
        (r B w).comp (X.eval B w).fiber = (Y.eval B w).fiber.comp (f.app w).fiber)
      (hr : ∀ B p a b (h : a ≤ b),
        (r B b).comp (X.srad B p h).fiber = (Y.srad B p h).fiber.comp (r B a)) :
      ∃ g : X ⟶ᴰ Y, g.tapeRad = f ∧ ∀ B w, (g.slot B w).fiber = r B w

namespace BDiag.Pre
export SlotAPI (
  jointFiber_rk
  jointFiber_injective
  jointFiber_surjective
  eval_rk
  eval_fiber_injective
  eval_fiber_surjective
  jointRed_surjective
  eval_red_surjective
  srad_red_bijective
  res_fiber_surjective
  res_red_surjective
  jointRes_fiber_surjective
  jointRes_red_surjective
  jointRes_fiber_bijective
  jointRes_red_bijective
  hasCross_iff
  hasCross
  hasCross_mono
  hasCross_res
  cross_surjective
  cross_eq
  cross_res
  cross_comp
  shorter_cross
  natural_cross
  slot_mass
  evalLoss_nonneg
  slot_price_le_mass
  slot_quot_lower
  depth
  hermite
  len_le_sum
  gain_le_sum
  gain_eq_sum
  follows_res
  rate_eq_sum
  rate_uniform
  rate_sub_rate_bounds
  rate_bounds
  hom_ext
)
end BDiag.Pre

namespace BDiag.Full
export SlotAPI (
  res_surjective
  extend_tape
  extend_tape_slot
)
end BDiag.Full

end OAI.NumberTheory.BSD
