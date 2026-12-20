module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Digits

/-!
# First-system component laws

`Act`, `Slots`, `Canvas`, `Local`, `Radices` together form `Valid`.
See also `Price` for height bounds. All widths nonnegative; a usable box
is one of mass ≤ width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits C04
open scoped ENNReal

variable (T : First)

class Act : Prop where
  total_L (d : Dim T.M) (w : ℝ) :
    total (T.L d w) = T.factor d * max w 0
  mat_congr {d e : Dim T.M} {A B : IMat d e} (h : ∀ᶠ i in limFilter, A i = B i)
      (w u) :
    T.mat A w u = T.mat B w u
  map_drop_same {d w} (x : T.L d w) : (T.drop d w w).map x = x
  map_drop_same_loc {d w} (v t x) : ((T.drop d w w).loc v t).map x = x
  map_zero_mat {d : Dim T.M} (e : Dim T.M) {w} (u) (x : T.L d w) :
    (T.mat (0 : IMat d e) w u).map x = ⊥
  map_zero_mat_loc {d : Dim T.M} (e : Dim T.M) {w} (u v t x) :
    ((T.mat (0 : IMat d e) w u).loc v t).map x = ⊥
  map_add_mat {d e : Dim T.M} {A B : IMat d e}
      (hA : A.Integral T.K) (hB : B.Integral T.K)
      {w} (u) (x : T.L d w) :
    (T.mat (A+B) w u).map x ≤ (T.mat A w u).map x ⊔ (T.mat B w u).map x
  map_add_mat_loc {d e : Dim T.M} {A B : IMat d e}
      (hA : A.Integral T.K) (hB : B.Integral T.K)
      {w} (u v t x) :
    ((T.mat (A+B) w u).loc v t).map x ≤
      ((T.mat A w u).loc v t).map x ⊔ ((T.mat B w u).loc v t).map x
  mat_neg {d e : Dim T.M} {A : IMat d e} (hA : A.Integral T.K) (w u) :
    T.mat (-A) w u = T.mat A w u
  mat_comp {d e f : Dim T.M} {A : IMat d e} {B : IMat e f}
      {w u r : ℝ} (hA : A.Integral T.K) (hB : B.Small T.K (u-r)) (hr : 0 ≤ r)
      (x : T.L d w) :
    (T.mat B u r).map ((T.mat A w u).map x) = (T.mat (A.mul B) w r).map x
  mat_comp_loc {d e f : Dim T.M} {A : IMat d e} {B : IMat e f}
      {w u r : ℝ} (hA : A.Integral T.K) (hB : B.Small T.K (u-r)) (hr : 0 ≤ r)
      (v t x) :
    ((T.mat B u r).loc v t).map (((T.mat A w u).loc v t).map x) =
      ((T.mat (A.mul B) w r).loc v t).map x


class Slots : Prop where
  slot_mono (d : Dim T.M) {w} (hw : 0 ≤ w) {A B : Box} (h : A ≤ B) (g) :
    T.slot d w A g ≤ T.slot d w B g
  len_slot (d : Dim T.M) {w} {B : Box} (hw : B.mass ≤ w) (g) :
    len (T.slot d w B g) = d.ratio * B.mass
  len_slots (d : Dim T.M) {w} (hw : 0 ≤ w)
      {ι : Type} [Fintype ι] (B : ι → Box) (g : ι → T.Color)
      (h : Pairwise (fun i j => g i = g j → (B i).band.Disj (B j).band)) :
    len (⨆ i, T.slot d w (B i) (g i)) =
      d.ratio * min (OAI.NumberTheory.HeckeWeil.absDeg T.K * w) (∑ i, (B i).mass)
  slot_subdivide (d : Dim T.M) {w} {B : Box} (hw : B.mass ≤ w) (g)
      {ι : Type} [Finite ι] {f : ι → Band} (hs : B.band.Subdivision f) :
    (⨆ i, T.slot d w (B.withBand (f i)) g) = T.slot d w B g

/-- Matrix transport and portraits. -/
class Drawing : Prop where
  epi_mat {d e : Dim T.M} {A : IMat d e} {w u}
      (hA : A.Small T.K (w-u)) (hfull : A.Full) (hu : 0 ≤ u) (hw : u ≤ w) :
    (T.mat A w u).Epi
  map_slot {d e : Dim T.M} {A : IMat d e} {w u} {B : Box}
      (hA : A.Small T.K (w-u)) (hu : B.mass ≤ u) (hw : u ≤ w) (g) :
    (T.mat A w u).map (T.slot d w B g) = T.cyl u B g A.row
  cyl_top (d : Dim T.M) {w} {B : Box} (hw : B.mass ≤ w) (g) :
    T.cyl (d := d) w B g ⊤ = T.slot d w B g
  paint_const {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S : Row d} (hS : S.Good T.K) :
    T.paint w B g (fun _ => S) = T.cyl w B g S

  len_paint {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S) :
    len (T.paint w B g S) =
      B.ell * ∫ u in Set.Ioc 0 B.h, (S u).ratio
  paint_mono {d : Dim T.M} {w} {A B : Box} (h : A ≤ B) (hw : B.mass ≤ w) (g)
      {S S' : ℝ → Row d}
      (hS : Portrait T.K A.h S) (hS' : Portrait T.K B.h S')
      (hle : ∀ u ∈ Set.Ioc 0 A.h, ∀ᶠ i in limFilter, S u i ≤ S' u i) :
    T.paint w A g S ≤ T.paint w B g S'
  paint_sup {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S S' : ℝ → Row d}
      (hS : Portrait T.K B.h S) (hS' : Portrait T.K B.h S') :
    T.paint w B g S ⊔ T.paint w B g S' = T.paint w B g (S ⊔ S')
  paint_inf {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S S' : ℝ → Row d}
      (hS : Portrait T.K B.h S) (hS' : Portrait T.K B.h S')
      (h : Portrait T.K B.h (S ⊓ S')) :
    T.paint w B g S ⊓ T.paint w B g S' = T.paint w B g (S ⊓ S')
  paint_restrict {d : Dim T.M} {w} {A B : Box} (h : A ≤ B) (hw : B.mass ≤ w) (g)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S) :
    T.paint w B g S ⊓ T.slot d w A g = T.paint w A g S
  paint_subdivide {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S)
      {ι : Type} [Finite ι] {f : ι → Band} (hs : B.band.Subdivision f) :
    (⨆ i, T.paint w (B.withBand (f i)) g S) = T.paint w B g S
  map_paint {d e : Dim T.M} {A : IMat d e} {w u} {B : Box}
      (hA : A.Small T.K (w-u)) (hu : B.mass ≤ u) (hw : u ≤ w) (g)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S) :
    (T.mat A w u).map (T.paint w B g S) =
      T.paint u B g (fun t => (S t).image A)

class Canvas : Prop extends Drawing T where
  complemented_paint {d : Dim T.M} {w} {B : Box} (hw : B.mass ≤ w) (g)
      {S : ℝ → Row d} (hS : Portrait T.K B.h S) :
    IsComplemented (T.paint w B g S)


/-- Extension of an embedding and color, for measuring depth. -/
def Extends (v : T.Place) (g : T.Color) (τ : FinEmb KB v.1) : Prop :=
  ∀ x : T.K, τ (x : KB) = T.emb v (g x)

/-- Local laws (used at primes unramified in the coefficient field). -/
class BetaData : Prop where
  beta_le [AngleAPI.{1,0}] (d : Dim T.M) {w} (hw : 0 ≤ w) (B g)
      (v : T.Place) (hp : Unram T.K v.1) (t) :
    T.beta d w B g v t ≤ (T.arith d w).red v t (T.slot d w B g)
  red_slot [AngleAPI.{1,0}] (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w} {B : Box} (hw : B.h * lg v.1 ≤ w) (g t) :
    (T.arith d w).red v t (T.slot d w B g) = T.beta d w B g v t
  beta_period (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w} (hw : 0 ≤ w) {x}
      {ι : Type} [Finite ι] {f : ι → Band} (hf : Band.Partition x (x + lg v.1) f) (t) :
    (⨆ i, ⨆ g, T.beta d w ((f i).box (w / lg v.1)) g v t) = ⊤
  map_beta_drop (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {u w} (hu : 0 ≤ u) (hw : u ≤ w) (B g t) :
    ((T.drop d w u).loc v t).map (T.beta d w B g v t) = T.beta d u B g v t
  beta_cross (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w} (hw : 0 ≤ w) (k : ℤ) {A B : Box}
      (hb : A.band.translate (-(k:ℝ) * lg v.1) ≤ B.band)
      (hh : A.h < B.h) (g : T.Color)
      {t} (hlt : t < (B.h - A.h) * lg v.1 * min A.nuLo (A.nuLo / (v.1.val : ℝ)^k)) :
    T.beta d w A g v t ≤ T.beta d w B (T.frob v ^ k * g) v t
  red_slot_kill [AngleAPI.{1,0}] (d : Dim T.M) (v : T.Place) (hp : Unram T.K v.1)
      {w u s} {B : Box} (hw : B.h * lg v.1 ≤ w) (hu : 0 ≤ u) (hs : 0 ≤ s) (hs' : u+s ≤ w) (g)
      {t} (hle : t ≤ (s - B.h * lg v.1) * B.nuLo) :
    ((T.rad d v.1 s w u).loc v t).map ((T.arith d w).red v t (T.slot d w B g)) = ⊥

  radial_congr {d e : Dim T.M} {A B : IMat d e} (h : ∀ᶠ i in limFilter, A i = B i) (w v t) :
    T.radial A w v t = T.radial B w v t
  radial_one (d : Dim T.M) (w v t x) :
    (T.radial (IMat.one d) w v t).map x = x
  radial_zero (d e : Dim T.M) (w v t x) :
    (T.radial (0 : IMat d e) w v t).map x = ⊥
  radial_mul {d e f : Dim T.M} (v : T.Place) {A : IMat d e} {B : IMat e f}
      (hA : A.IntegralAt T.K v.1) (hB : B.IntegralAt T.K v.1) (w t x) :
    (T.radial (A.mul B) w v t).map x = (T.radial B w v t).map ((T.radial A w v t).map x)
  radial_add {d e : Dim T.M} (v : T.Place) {A B : IMat d e}
      (hA : A.IntegralAt T.K v.1) (hB : B.IntegralAt T.K v.1) (w t x) :
    (T.radial (A+B) w v t).map x ≤ (T.radial A w v t).map x ⊔ (T.radial B w v t).map x
  radial_beta {d e : Dim T.M} (v : T.Place) (hp : Unram T.K v.1)
      {w t} {B : Box} (hw : B.h * lg v.1 + t / B.nuLo < w)
      {A : IMat d e} (hA : A.IntegralAt T.K v.1) (g) :
    (T.radial A w v t).map (T.beta d w B g v t) ≤ T.beta e w B g v t
  radial_beta_deep {d e : Dim T.M} (v : T.Place) (hp : Unram T.K v.1)
      {w t} {B B' : Box} (hw : B.h * lg v.1 + t / B.nuLo < w)
      (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
      {A : IMat d e} (hA : A.IntegralAt T.K v.1)
      {g τ} (hτ : T.Extends v g τ) {s : ℝ}
      (hdeep : ∀ᶠ i in limFilter, ∀ j k, ‖τ (A i j k)‖ ≤ Real.exp (-s * n i))
      (ht : t < B.nuLo * (s - lg v.1 * (B.h - B'.h))) :
    (T.radial A w v t).map (T.beta d w B g v t) ≤ T.beta e w B' g v t
  radial_mat {d e : Dim T.M} (v : T.Place) (hp : Unram T.K v.1)
      {u w t} {B : Box} (hu : B.h * lg v.1 + t / B.nuLo < u)
      (hw : u ≤ w) {A : IMat d e} (hA : A.Small T.K (w-u)) (g) :
    (T.radial A u v t).map (T.beta d u B g v t) =
      ((T.mat A w u).loc v t).map (T.beta d w B g v t)

class Local : Prop extends BetaData T where
  /-- The local packet deficit is uniformly bounded in fixed components. -/
  beta_deficit (d : Dim T.M)
      {w} {B : Box} (hw : B.mass ≤ w) (g) :
    ∃ C : ℝ, ∀ (v : T.Place), Unram T.K v.1 → ∀ t,
      t * (d.ratio * B.mass) - len (T.beta d w B g v t) ≤ C
  beta_joint_deficit (d : Dim T.M)
      {w} {B : Box} (hw : B.mass ≤ w) :
    ∃ C : ℝ, ∀ (v : T.Place), Unram T.K v.1 → ∀ t,
      t * (T.factor d * B.mass) - len (⨆ g, T.beta d w B g v t) ≤ C

class RadixLaws : Prop where
  disjoint_pcut (d : Dim T.M) {p q : Nat.Primes} (h : p ≠ q)
      {s t w} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : s+t ≤ w) :
    Disjoint (T.pcut d p s w) (T.pcut d q t w)
  dcut_kernel (d : Dim T.M) {x : DI} (hx : 0 ≤ x)
      {w u} (hu : 0 ≤ u) (hw : u + DI.wt x = w) :
    T.dcut d x w = (T.dig d x w u).ker
  dcut_top (d : Dim T.M) {x : DI} (hx : 0 ≤ x)
      {w} (hw : 0 ≤ w) (h : w ≤ DI.wt x) :
    T.dcut d x w = ⊤
  dcut_sup (d : Dim T.M) {x y : DI} (hx : 0 ≤ x) (hy : 0 ≤ y)
      {w} (hw : 0 ≤ w) :
    T.dcut d (x ⊔ y) w = T.dcut d x w ⊔ T.dcut d y w
  map_dcut (d : Dim T.M) {x y : DI} (hx : 0 ≤ x) (hy : 0 ≤ y)
      {w u} (hu : 0 ≤ u) (hw : u + DI.wt x = w) :
    (T.dig d x w u).map (T.dcut d (x+y) w) = T.dcut d y u

class Radices : Prop extends RadixLaws T where
  cut_digit (d : Dim T.M) (p : Nat.Primes) {w} (hw : 0 ≤ w) (t) :
    cut (T.digit d p w) t =
      if t ≤ 0 then ⊤ else if t ≤ 1 then T.pcut d p ((1-t)*w) w else ⊥
  len_cut_digit (d : Dim T.M) (p : Nat.Primes) {w} (hw : 0 ≤ w) (t) :
    len (cut (T.digit d p w) t) =
      T.factor d * w * min 1 (max (1-t) 0)
  complemented_cut_digit (d : Dim T.M) (p : Nat.Primes) {w} (hw : 0 ≤ w) (t) :
    IsComplemented (cut (T.digit d p w) t)
  height_digit (d : Dim T.M) (p : Nat.Primes) {w} (hw : 0 ≤ w) :
    (T.arith d w).h (T.digit d p w) = 0
  digit_witness (d : Dim T.M) (p : Nat.Primes) (hp : Unram T.K p)
      {w} (hw : 0 ≤ w) (I : Band) :
    ∃ f : (T.arith d w).X, InCap 0 1 f ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ g, T.slot d w (I.box ((1-t)*(w/lg p))) g ≤ cut f t) ∧
      ∀ v : FinEmb T.big p,
        (T.arith d w).R ⟨p,v⟩ (dil (w * I.nuLo) (T.digit d p w)) =
        (T.arith d w).R ⟨p,v⟩ (dil (w * I.nuLo) f)

class Valid : Prop extends Act T, Slots T, Canvas T, Local T, Radices T

export Act (total_L mat_congr map_drop_same map_drop_same_loc map_zero_mat map_zero_mat_loc
  map_add_mat map_add_mat_loc mat_neg mat_comp mat_comp_loc)
export Slots (slot_mono len_slot len_slots slot_subdivide)
export Drawing (epi_mat map_slot cyl_top paint_const len_paint paint_mono paint_sup paint_inf
  paint_restrict paint_subdivide map_paint)
export Canvas (complemented_paint)
export BetaData (beta_le red_slot beta_period map_beta_drop beta_cross red_slot_kill radial_congr
  radial_one radial_zero radial_mul radial_add radial_beta radial_beta_deep radial_mat)
export Local (beta_deficit
  beta_joint_deficit)
export RadixLaws (disjoint_pcut dcut_kernel dcut_top dcut_sup map_dcut)
export Radices (cut_digit len_cut_digit
  complemented_cut_digit height_digit digit_witness)

end OAI.NumberTheory.BSD.RADCOM.First
