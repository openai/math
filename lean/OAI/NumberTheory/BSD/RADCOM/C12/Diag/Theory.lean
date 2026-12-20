module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Shape
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrMetric
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.TensorDefs

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Diag.Pack
open Sheet Coh Filter Topology OAI.NumberTheory.HeckeWeil.AR
universe u
set_option autoImplicit false

variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W V D : Coh} [W.Here] [V.Here] [D.Here]
variable (F : W.Strong V) (L : Joint U V D)
local notation "Packs" => Pack F L

class Laws : Prop where
  ae (P : Packs) : ∀ᶠ i in U, W.Neutral (P.n i) ∧
    V.η.ob (P.src i) = F.g.ob (W.η.ob (P.n i))

  base_zero : (0 : Packs).base = 0
  base_one : (1 : Packs).base = 1
  base_plus (P Q : Packs) : (P + Q).base = P.base ⊞ Q.base
  base_mul (P Q : Packs) : (P * Q).base = P.base * Q.base
  base_line [Shifted L] (u) : (line F L u).base = 1
  base_shift [Shifted L] (P : Packs) (u) : (P.shift u).base = P.base

  line_zero [Shifted L] : line F L 0 = 1
  line_add [Shifted L] (u v) : line F L (u + v) = line F L u * line F L v
  shift_zero [Shifted L] (P : Packs) : P.shift 0 = P
  shift_add [Shifted L] (P : Packs) (u v) : P.shift (u + v) = (P.shift v).shift u

  wit_bot (P : Packs) : P.Wit ⊥
  wit_full (P : Packs) : P.Wit P.base.full
  price_bot (P : Packs) : P.Price ⊥ 0
  price_full (P : Packs) : P.Price P.base.full (D.d P.tgt)

  closed_price (P : Packs) : IsClosed {p : D.G.Cut × ℝ | P.Price p.1 p.2}

export Laws (ae base_zero base_one base_plus base_mul base_line base_shift line_zero line_add
  shift_zero shift_add wit_bot wit_full price_bot price_full closed_price)

namespace Price

class Laws : Prop where
  box {P Q : Packs} {x y s t} : P.Price x s → Q.Price y t →
    (P + Q).Price (P.base.box Q.base x y) (s + t)
  mul {P Q : Packs} {x y s t} : P.Price x s → Q.Price y t →
    (P * Q).Price (x * y) (s * len y + len x * t)
  inf_sup {P : Packs} {x y s t} : P.Price x s → P.Price y t →
    ∃ u v, P.Price (x ⊓ y) u ∧ P.Price (x ⊔ y) v ∧ s + t ≤ u + v
  project {P Q : Packs} {x s} : (P + Q).Price x s →
    ∃ u v, P.Price ((P.base.fst Q.base).map x) u ∧
      Q.Price ((P.base.inr Q.base).comap x) v ∧ s ≤ u + v
  shift [Shifted L] {P : Packs} {x s} : P.Price x s → ∀ u,
    (P.shift u).Price x (s + u * len x)

export Laws (box mul inf_sup project shift)

end Price

namespace Wit

class Laws : Prop where
  box {P Q : Packs} {x y} : P.Wit x → Q.Wit y →
    (P + Q).Wit (P.base.box Q.base x y)
  mul {P Q : Packs} {x y} : P.Wit x → Q.Wit y → (P * Q).Wit (x * y)
  inf_sup {P : Packs} {x y} : P.Wit x → P.Wit y →
    D.deg P.tgt (x ⊓ y) + D.deg P.tgt (x ⊔ y) ≤ D.deg P.tgt x + D.deg P.tgt y →
    P.Wit (x ⊓ y) ∧ P.Wit (x ⊔ y)
  project {P Q : Packs} {x} : (P + Q).Wit x →
    D.deg P.tgt ((P.base.fst Q.base).map x) + D.deg Q.tgt ((P.base.inr Q.base).comap x) ≤
      D.deg (P + Q).tgt x →
    P.Wit ((P.base.fst Q.base).map x) ∧ Q.Wit ((P.base.inr Q.base).comap x)
  box_iff {P Q : Packs} {x y} : x ≤ P.base.full → y ≤ Q.base.full →
    ((P + Q).Wit (P.base.box Q.base x y) ↔ P.Wit x ∧ Q.Wit y)
  shift [Shifted L] {P : Packs} {x} : P.Wit x → ∀ u, (P.shift u).Wit x
  shift_iff [Shifted L] {P : Packs} {u x} : (P.shift u).Wit x ↔ P.Wit x

export Laws (box mul inf_sup project box_iff shift shift_iff)

end Wit

namespace Graph

class Laws : Prop where
  price_iff {P Q : Packs} {f} :
    P.Graph Q f ↔ (f :ₒ P.base ⟶ Q.base) ∧ (P + Q).Price f.graph (D.d P.tgt)
  closed (P Q : Packs) : IsClosed {f | P.Graph Q f}

  of_link {P Q : Packs} {fs : ι → W.G.Arr} {f} :
    P.g.Arr Q.g (fun i => F.g.arr (fs i)) f →
    (∀ᶠ i in U, W.Integral (P.n i) (Q.n i) (fs i)) →
    (∀ᶠ i in U, V.Integral (P.src i) (Q.src i) (F.g.arr (fs i))) →
    P.Graph Q f

  price {P Q : Packs} {f x y s t} : P.Graph Q f → P.Price x s → Q.Price y t →
    ∃ u v, P.Price (x ⊓ f.comap y) u ∧ Q.Price (f.map x ⊔ y) v ∧ s + t ≤ u + v
  exchange {P Q : Packs} {f x y} : P.Graph Q f → P.Wit x → Q.Wit y →
    D.deg P.tgt (x ⊓ f.comap y) + D.deg Q.tgt (f.map x ⊔ y) ≤
      D.deg P.tgt x + D.deg Q.tgt y →
    P.Wit (x ⊓ f.comap y) ∧ Q.Wit (f.map x ⊔ y)

  id (P : Packs) : P.Graph P P.base.id
  zero (P Q : Packs) : P.Graph Q (P.base.zero Q.base)
  one : (1 : Packs).Graph 1 1
  fst (P Q : Packs) : (P + Q).Graph P (P.base.fst Q.base)
  snd (P Q : Packs) : (P + Q).Graph Q (P.base.snd Q.base)
  inl (P Q : Packs) : P.Graph (P + Q) (P.base.inl Q.base)
  inr (P Q : Packs) : Q.Graph (P + Q) (P.base.inr Q.base)
  comp {P Q R : Packs} {g f} : Q.Graph R g → P.Graph Q f → P.Graph R (g ⊚ f)
  plus {P Q R S : Packs} {f g} : P.Graph Q f → R.Graph S g →
    (P + R).Graph (Q + S) (f ⊞ g)
  mul {P Q R S : Packs} {f g} : P.Graph Q f → R.Graph S g →
    (P * R).Graph (Q * S) (f * g)
  add {P Q : Packs} {f g} : P.Graph Q f → P.Graph Q g → P.Graph Q (f + g)
  neg {P Q : Packs} {f} : P.Graph Q f → P.Graph Q (-f)
  sub {P Q : Packs} {f g} : P.Graph Q f → P.Graph Q g → P.Graph Q (f - g)
  pair {P Q R : Packs} {f g} : P.Graph Q f → P.Graph R g → P.Graph (Q + R) (f.pair g)
  copair {P Q R : Packs} {f g} : P.Graph R f → Q.Graph R g →
    (P + Q).Graph R (f.copair g)
  smul {K : Type} [Field K] [W.Linear K] [V.Linear K] [D.Linear K]
    [F.Linear K] [L.Linear K] {P Q : Packs} {f} :
    P.Graph Q f → ∀ k : K, P.Graph Q (k • f)
  shift [Shifted L] {P Q : Packs} {f} : P.Graph Q f → ∀ u, (P.shift u).Graph (Q.shift u) f
  line_mono [Shifted L] {u v} : u ≤ v → (line F L u).Graph (line F L v) 1

export Laws (price_iff closed of_link price exchange id zero one fst snd inl inr comp plus mul
  add neg sub pair copair smul shift line_mono)

end Graph

namespace Tight

class Laws : Prop where
  ker {P Q : Packs} {f} : P.Tight Q f → P.Wit f.ker
  im {P Q : Packs} {f} : P.Tight Q f → Q.Wit f.im
  price_map_iff {P Q : Packs} {f x t} : P.Tight Q f → f.Mono → x ≤ P.base.full →
    (Q.Price (f.map x) t ↔ P.Price x t)
  price_comap_iff {P Q : Packs} {f y t} : P.Tight Q f → f.Epi → y ≤ Q.base.full →
    (P.Price (f.comap y) (t + D.deg P.tgt f.ker) ↔ Q.Price y t)
  wit_map {P Q : Packs} {f x} : P.Tight Q f → f.Mono → P.Wit x → Q.Wit (f.map x)
  wit_comap {P Q : Packs} {f y} : P.Tight Q f → f.Epi → Q.Wit y → P.Wit (f.comap y)
  wit_map_iff {P Q : Packs} {f x} : P.Tight Q f → f.Mono → x ≤ P.base.full →
    (Q.Wit (f.map x) ↔ P.Wit x)
  wit_comap_iff {P Q : Packs} {f y} : P.Tight Q f → f.Epi → y ≤ Q.base.full →
    (P.Wit (f.comap y) ↔ Q.Wit y)

  cancel_mono {P Q R : Packs} {g f} : Q.Tight R g → g.Mono →
    (f :ₒ P.base ⟶ Q.base) → P.Graph R (g ⊚ f) → P.Graph Q f
  cancel_epi {P Q R : Packs} {f g} : P.Tight Q f → f.Epi →
    (g :ₒ Q.base ⟶ R.base) → P.Graph R (g ⊚ f) → Q.Graph R g

  id (P : Packs) : P.Tight P P.base.id
  plus {P Q R S : Packs} {f g} : P.Tight Q f → R.Tight S g →
    (P + R).Tight (Q + S) (f ⊞ g)
  mul {P Q R S : Packs} {f g} : P.Tight Q f → R.Tight S g →
    (P * R).Tight (Q * S) (f * g)
  shift [Shifted L] {P Q : Packs} {f} : P.Tight Q f → ∀ u, (P.shift u).Tight (Q.shift u) f
  comp_of_mono {P Q R : Packs} {g f} : Q.Tight R g → P.Tight Q f → g.Mono →
    P.Tight R (g ⊚ f)
  comp_of_epi {P Q R : Packs} {g f} : Q.Tight R g → P.Tight Q f → f.Epi →
    P.Tight R (g ⊚ f)
  of_split_mono {P Q : Packs} {f g} : P.Graph Q f → Q.Graph P g →
    g ⊚ f = P.base.id → P.Tight Q f
  of_split_epi {P Q : Packs} {f g} : P.Graph Q f → Q.Graph P g →
    f ⊚ g = Q.base.id → P.Tight Q f

export Laws (ker im price_map_iff price_comap_iff wit_map wit_comap wit_map_iff wit_comap_iff
  cancel_mono cancel_epi id plus mul shift comp_of_mono comp_of_epi of_split_mono of_split_epi)

end Tight

namespace Isom

class Laws : Prop where
  id (P : Packs) : P.Isom P P.base.id
  inv {P Q : Packs} {f} : P.Isom Q f → Q.Isom P f.inv
  comp {P Q R : Packs} {g f} : Q.Isom R g → P.Isom Q f → P.Isom R (g ⊚ f)
  plus {P Q R S : Packs} {f g} : P.Isom Q f → R.Isom S g →
    (P + R).Isom (Q + S) (f ⊞ g)
  mul {P Q R S : Packs} {f g} : P.Isom Q f → R.Isom S g →
    (P * R).Isom (Q * S) (f * g)
  shift [Shifted L] {P Q : Packs} {f} : P.Isom Q f → ∀ u, (P.shift u).Isom (Q.shift u) f
  of_le {P Q : Packs} {f} : P.Graph Q f → f.Iso →
    D.d Q.tgt ≤ D.d P.tgt → P.Isom Q f
  one : (1 : Packs).Isom 1 1
  swap (P Q : Packs) : (P * Q).Isom (Q * P) (P.base.swap Q.base)
  plusSwap (P Q : Packs) : (P + Q).Isom (Q + P) (P.base.plusSwap Q.base)
  plusAssoc (P Q R : Packs) :
    (P + Q + R).Isom (P + (Q + R)) (P.base.plusAssoc Q.base R.base)
  plusMul (P Q R : Packs) :
    ((P + Q) * R).Isom (P * R + Q * R) (P.base.plusMul Q.base R.base)
  mulPlus (P Q R : Packs) :
    (P * (Q + R)).Isom (P * Q + P * R) (P.base.mulPlus Q.base R.base)

  map_price {P Q : Packs} {f x t} : P.Isom Q f → P.Price x t → Q.Price (f.map x) t
  map_wit {P Q : Packs} {f x} : P.Isom Q f → P.Wit x → Q.Wit (f.map x)

export Laws (id inv comp plus mul shift of_le one swap plusSwap plusAssoc plusMul mulPlus
  map_price map_wit)

end Isom

namespace Same

class Laws : Prop where
  refl (P : Packs) : P.Same P
  symm {P Q : Packs} : P.Same Q → Q.Same P
  trans {P Q R : Packs} : P.Same Q → Q.Same R → P.Same R
  isom {P Q : Packs} : P.Same Q → P.Isom Q P.base.id
  of_isom {P Q : Packs} : P.Isom Q P.base.id → P.Same Q
  of_graph {P Q : Packs} : P.Graph Q P.base.id → Q.Graph P P.base.id → P.Same Q

  price {P Q : Packs} {x t} : P.Same Q → P.Price x t → Q.Price x t
  wit {P Q : Packs} {x} : P.Same Q → P.Wit x → Q.Wit x
  price_iff {P Q : Packs} {x t} : P.Same Q → (P.Price x t ↔ Q.Price x t)
  wit_iff {P Q : Packs} {x} : P.Same Q → (P.Wit x ↔ Q.Wit x)
  plus {P Q R S : Packs} : P.Same Q → R.Same S → (P + R).Same (Q + S)
  mul {P Q R S : Packs} : P.Same Q → R.Same S → (P * R).Same (Q * S)

  shift [Shifted L] {P Q : Packs} : P.Same Q → ∀ u, (P.shift u).Same (Q.shift u)
  shift_mul [Shifted L] (P Q : Packs) (u v) :
    ((P * Q).shift (u + v)).Same (P.shift u * Q.shift v)
  shift_plus [Shifted L] (P Q : Packs) (u) :
    ((P + Q).shift u).Same (P.shift u + Q.shift u)

  graph_congr {P Q R S : Packs} {f} : P.Same R → Q.Same S → P.Graph Q f → R.Graph S f
  arr_congr {P Q R S : Packs} {f} : P.Same R → Q.Same S → P.Arr Q f → R.Arr S f
  tight_congr {P Q R S : Packs} {f} : P.Same R → Q.Same S → P.Tight Q f → R.Tight S f
  isom_congr {P Q R S : Packs} {f} : P.Same R → Q.Same S → P.Isom Q f → R.Isom S f

export Laws (refl symm trans isom of_isom of_graph price wit price_iff wit_iff plus mul shift
  shift_mul shift_plus graph_congr arr_congr tight_congr isom_congr)

end Same

namespace NL

class Laws : Prop where
  zero : (0 : Packs).NL
  one : (1 : Packs).NL
  plus {P Q : Packs} : P.NL → Q.NL → (P + Q).NL
  mul {P Q : Packs} : P.NL → Q.NL → (P * Q).NL

  neutral {P : Packs} : P.NL → D.Neutral P.tgt
  wit_of_cut {P : Packs} {xs : ι → W.G.Cut} {x} : P.NL →
    P.g.Cut (fun i => F.g.cut (xs i)) x →
    (∀ᶠ i in U, W.Clear (P.n i) (xs i)) → P.Wit x
  wit_iff {P : Packs} {x} : P.NL →
    (P.Wit x ↔ ∃ xs : ι → W.G.Cut, P.g.Cut (fun i => F.g.cut (xs i)) x ∧
      (∀ᶠ i in U, W.Clear (P.n i) (xs i)))
  wit_iff_price {P : Packs} {x} : P.NL → (P.Wit x ↔ P.Price x 0)
  closed {P : Packs} : P.NL → IsClosed {x | P.Wit x}
  clear {P : Packs} {x} : P.NL → P.Wit x → D.Clear P.tgt x
  graph_iff {P Q : Packs} {f} : P.NL → Q.NL → (f :ₒ P.base ⟶ Q.base) →
    (P.Graph Q f ↔ (P + Q).Wit f.graph)
  tight {P Q : Packs} {f} : P.NL → Q.NL → P.Graph Q f → P.Tight Q f

  inf {P : Packs} {x y} : P.NL → P.Wit x → P.Wit y → P.Wit (x ⊓ y)
  sup {P : Packs} {x y} : P.NL → P.Wit x → P.Wit y → P.Wit (x ⊔ y)
  map {P Q : Packs} {f x} : P.NL → Q.NL → P.Graph Q f → P.Wit x → Q.Wit (f.map x)
  comap {P Q : Packs} {f x} : P.NL → Q.NL → P.Graph Q f → Q.Wit x → P.Wit (f.comap x)

export Laws (zero one plus mul neutral wit_of_cut wit_iff wit_iff_price closed clear graph_iff
  tight inf sup map comap)

end NL

namespace Sat

class Laws : Prop where
  pre_tgt {P : Packs} {x} : P.Wit x → (P.pre x).tgt = D.pre P.tgt x
  post_tgt {P : Packs} {x} : P.Wit x → (P.post x).tgt = D.post P.tgt x
  incl {P : Packs} {x} : P.Wit x → (P.pre x).Tight P (P.base.incl x)
  proj {P : Packs} {x} : P.Wit x → P.Tight (P.post x) (P.base.proj x)
  pre {P : Packs} {x} : P.NL → P.Wit x → (P.pre x).NL
  post {P : Packs} {x} : P.NL → P.Wit x → (P.post x).NL

  transport_tgt (P : Packs) {f : D.G.Arr} : f.src = P.base → f.Iso →
    (P.transport f).tgt = D.transport P.tgt f
  isom_transport (P : Packs) {f : D.G.Arr} : f.src = P.base → f.Iso →
    P.Isom (P.transport f) f
  transport {P : Packs} {f : D.G.Arr} : P.NL → f.src = P.base → f.Iso →
    (P.transport f).NL

  domain {P : Packs} {f : D.G.Arr} : P.Wit f.im → f.tgt = P.base → f.Mono →
    ∃ Q : Packs, Q.Tight P f ∧ (P.NL → Q.NL)
  range {P : Packs} {f : D.G.Arr} : P.Wit f.ker → f.src = P.base → f.Epi →
    ∃ Q : Packs, P.Tight Q f ∧ (P.NL → Q.NL)

export Laws (pre_tgt post_tgt incl proj pre post transport_tgt isom_transport transport domain
  range)

end Sat

namespace Sliced

class Laws : Prop where
  host {P Q : Packs} {s} : P.Sliced s Q → s.host = P.base
  obj {P Q : Packs} {s} : P.Sliced s Q → s.obj = Q.base
  ok {P Q : Packs} {s} : P.Sliced s Q → P.SliceOK s
  tgt {P Q : Packs} {s} : P.Sliced s Q → Q.tgt = D.shapes.slice P.tgt s
  price_pull_iff {P Q : Packs} {s x t} : P.Sliced s Q → x ≤ s.obj.full →
    (P.Price (s.pull x) (t + D.deg P.tgt s.lo) ↔ Q.Price x t)
  pull {P Q : Packs} {s x} : P.Sliced s Q → Q.Wit x → P.Wit (s.pull x)
  pull_iff {P Q : Packs} {s x} : P.Sliced s Q → x ≤ s.obj.full →
    (P.Wit (s.pull x) ↔ Q.Wit x)
  push {P Q : Packs} {s x} : P.Sliced s Q → s.lo ≤ x → x ≤ s.hi →
    P.Wit x → Q.Wit (s.push x)

  whole (P : Packs) : P.Sliced P.base.whole P
  plus {P Q R S : Packs} {s t} : P.Sliced s Q → R.Sliced t S →
    (P + R).Sliced (s ⊞ t) (Q + S)
  one : (1 : Packs).Sliced 1 1
  mul {P Q R S : Packs} {s t} : P.Sliced s Q → R.Sliced t S →
    (P * R).Sliced (s * t) (Q * S)
  shift [Shifted L] {P Q : Packs} {s} : P.Sliced s Q → ∀ u, (P.shift u).Sliced s (Q.shift u)

  over {P Q R S : Packs} {s t f g} : P.Sliced s Q → R.Sliced t S →
    s.Over t f g → P.Graph R f → Q.Graph S g
  unique {P Q Q' : Packs} {s} : P.Sliced s Q → P.Sliced s Q' → Q.Same Q'
  same {P Q : Packs} {s t} : P.Sliced s Q → s.Same t → P.Sliced t Q
  congr {P Q R S : Packs} {s} : P.Sliced s Q → P.Same R → Q.Same S → R.Sliced s S

export Laws (host obj ok tgt price_pull_iff pull pull_iff push whole plus one mul shift over
  unique same congr)

end Sliced

namespace SliceOK

class Laws : Prop where
  sliced {P : Packs} {s} : P.SliceOK s → P.Sliced s (P.slice s)
  tgt {P : Packs} {s} : P.SliceOK s → (P.slice s).tgt = D.shapes.slice P.tgt s
  nl {P : Packs} {s} : P.SliceOK s → P.NL → (P.slice s).NL
  exists_tight {P : Packs} {s} : P.SliceOK s →
    ∃ Q : Packs, Q.Tight P s.i ∧ Q.Tight (P.slice s) s.p ∧ (P.NL → Q.NL)
  mul {P Q : Packs} {s t} : P.SliceOK s → Q.SliceOK t → (P * Q).SliceOK (s * t)

export Laws (sliced tgt nl exists_tight mul)

end SliceOK

namespace Stable

class Laws : Prop where
  tgt {I : Type} [Finite I] {P : I → Packs} {t Q} : Stable t P Q →
    Q.tgt = D.total t (fun i => (P i).tgt)
  unique {I : Type} [Finite I] {P : I → Packs} {t Q R} :
    Stable t P Q → Stable t P R → Q.Same R
  congr {I : Type} [Finite I] {P P' : I → Packs} {t Q Q'} :
    Stable t P Q → (∀ i, (P i).Same (P' i)) → Q.Same Q' → Stable t P' Q'
  shift [Shifted L] {I : Type} [Finite I] {P : I → Packs} {t Q} :
    Stable t P Q → ∀ u, Stable t (fun i => (P i).shift u) (Q.shift u)

  tight_inc {I : Type} [Finite I] {P : I → Packs} {t Q} : Stable t P Q →
    ∀ i, (P i).Tight Q (t.inc i)
  tight_pr {I : Type} [Finite I] {P : I → Packs} {t Q} : Stable t P Q →
    ∀ i, Q.Tight (P i) (t.pr i)
  graph_of_inc {I : Type} [Finite I] {P : I → Packs} {Q R : Packs} {t f} :
    Stable t P Q → (f :ₒ t.total ⟶ R.base) →
    (∀ i, (P i).Graph R (f ⊚ t.inc i)) → Q.Graph R f
  graph_of_pr {I : Type} [Finite I] {P : I → Packs} {Q R : Packs} {t f} :
    Stable t P Q → (f :ₒ R.base ⟶ t.total) →
    (∀ i, R.Graph (P i) (t.pr i ⊚ f)) → R.Graph Q f
  lift {I : Type} [Finite I] {P : I → Packs} {Q R : Packs} {t} {f : I → D.G.Arr} :
    Stable t P Q → (∀ i, R.Graph (P i) (f i)) → R.Graph Q (t.lift R.base f)
  desc {I : Type} [Finite I] {P : I → Packs} {Q R : Packs} {t} {f : I → D.G.Arr} :
    Stable t P Q → (∀ i, (P i).Graph R (f i)) → Q.Graph R (t.desc R.base f)
  diag {I : Type} [Finite I] {P P' : I → Packs} {t t' Q Q'} {f : I → D.G.Arr} :
    Stable t P Q → Stable t' P' Q' → (∀ i, (P i).Graph (P' i) (f i)) →
    Q.Graph Q' (t.diag t' f)

  price_box {I : Type} [Fintype I] {P : I → Packs} {t Q} {x : I → D.G.Cut} {u : I → ℝ} :
    Stable t P Q → (∀ i, (P i).Price (x i) (u i)) → Q.Price (t.box x) (∑ i, u i)
  box {I : Type} [Finite I] {P : I → Packs} {t Q} {x : I → D.G.Cut} :
    Stable t P Q → (∀ i, (P i).Wit (x i)) → Q.Wit (t.box x)
  box_iff {I : Type} [Finite I] {P : I → Packs} {t Q} {x : I → D.G.Cut} :
    Stable t P Q → (∀ i, x i ≤ (t.part i).full) →
    (Q.Wit (t.box x) ↔ ∀ i, (P i).Wit (x i))

export Laws (tgt unique congr shift tight_inc tight_pr graph_of_inc graph_of_pr lift desc diag
  price_box box box_iff)

end Stable

namespace Total

class Laws : Prop where
  stable_total {I : Type} [Finite I] (t : D.G.Stack I) {P : I → Packs} :
    (∀ i, (P i).base = t.part i) → Stable t P (total t P)
  tgt_total {I : Type} [Finite I] (t : D.G.Stack I) {P : I → Packs} :
    (∀ i, (P i).base = t.part i) →
    (total t P).tgt = D.total t (fun i => (P i).tgt)
  nl_total {I : Type} [Finite I] (t : D.G.Stack I) {P : I → Packs} :
    (∀ i, (P i).base = t.part i) → (∀ i, (P i).NL) → (total t P).NL

  stable_amp (P : Packs) {X : D.G.Ob} (p : X.Col) : P.base = X →
    Stable p.stack (fun _ => P) (P.amp p)
  tgt_amp (P : Packs) {X : D.G.Ob} (p : X.Col) : P.base = X →
    (P.amp p).tgt = D.amp p P.tgt
  base_amp (P : Packs) {X : D.G.Ob} (p : X.Col) : P.base = X →
    (P.amp p).base = p.total
  amp {P : Packs} {X : D.G.Ob} : P.NL → ∀ p : X.Col, P.base = X → (P.amp p).NL

export Laws (stable_total tgt_total nl_total stable_amp tgt_amp base_amp amp)

end Total

namespace Arr

class Laws : Prop where
  lift {P Q : Packs} {f} : P.Graph Q f → P.Arr Q (D.lift P.tgt Q.tgt f)
  id (P : Packs) : P.Arr P P.tgt.id
  zero (P Q : Packs) : P.Arr Q (P.tgt.zero Q.tgt)
  one : (1 : Packs).Arr 1 1
  comp {P Q R : Packs} {g f} : Q.Arr R g → P.Arr Q f → P.Arr R (g ⊚ f)
  plus {P Q R S : Packs} {f g} : P.Arr Q f → R.Arr S g →
    (P + R).Arr (Q + S) (f ⊞ g)
  mul {P Q R S : Packs} {f g} : P.Arr Q f → R.Arr S g →
    (P * R).Arr (Q * S) (f * g)
  add {P Q : Packs} {f g} : P.Arr Q f → P.Arr Q g → P.Arr Q (f + g)
  neg {P Q : Packs} {f} : P.Arr Q f → P.Arr Q (-f)
  sub {P Q : Packs} {f g} : P.Arr Q f → P.Arr Q g → P.Arr Q (f - g)
  inv {P Q : Packs} {f} : P.Arr Q f → f.Iso → Q.Arr P f.inv
  smul {K : Type} [Field K] [W.Linear K] [V.Linear K] [D.Linear K]
    [F.Linear K] [L.Linear K] {P Q : Packs} {f} :
    P.Arr Q f → ∀ k : K, P.Arr Q (k • f)

export Laws (lift id zero one comp plus mul add neg sub inv smul)

end Arr

export Sat (transport_tgt isom_transport)
export Total (stable_total tgt_total nl_total stable_amp tgt_amp base_amp)

namespace Wit
export Sat (pre_tgt post_tgt incl proj domain range)
end Wit

namespace NL
export Sat (pre post transport)
export Total (amp)
end NL

namespace Graph
export Arr (lift)
end Graph

class Family : Prop where
  laws : Laws F L
  lawsPrice : Price.Laws F L
  lawsWit : Wit.Laws F L
  lawsGraph : Graph.Laws F L
  lawsTight : Tight.Laws F L
  lawsIsom : Isom.Laws F L
  lawsSame : Same.Laws F L
  lawsNL : NL.Laws F L
  lawsSat : Sat.Laws F L
  lawsSliced : Sliced.Laws F L
  lawsSliceOK : SliceOK.Laws F L
  lawsStable : Stable.Laws F L
  lawsTotal : Total.Laws F L
  lawsArr : Arr.Laws F L

attribute [instance]
  Family.laws
  Family.lawsPrice
  Family.lawsWit
  Family.lawsGraph
  Family.lawsTight
  Family.lawsIsom
  Family.lawsSame
  Family.lawsNL
  Family.lawsSat
  Family.lawsSliced
  Family.lawsSliceOK
  Family.lawsStable
  Family.lawsTotal
  Family.lawsArr

class Theory : Prop where
  family [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    (F : W.Strong V) (L : Joint U V D) : Family F L

attribute [instance] Theory.family


end OAI.NumberTheory.BSD.RADCOM.Diag.Pack
