module

public import OAI.NumberTheory.BSD.C02.Entropy.FullPages
public import OAI.NumberTheory.BSD.C02.Model.Enough
public import OAI.NumberTheory.BSD.C02.Tape.Radix
public import OAI.NumberTheory.BSD.C02.Tape.Tint
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.BSD

def Box.tax (B : Box) (C : ℝ) (F : C02.NF) : ℝ :=
  B.h * (C * (F.R + Real.log (2 / B.band.ell)))

namespace C02

section

variable {s : Scale}

def Coord.vol (X : Coord s) (K : NF) : ℝ := X.mult * K.deg

def Coord.mass (X : Coord s) (K : NF) (B : Box) (c : Tint) : ℝ :=
  X.vol K / c.F.deg * B.m

def Tbl.DefinedAt {K : NF} (v : K.Pl) (A : Finset K.Gal)
    {X Y : Coord s} (a : Tbl X Y ℂ) : Prop :=
  ∀ g ∈ A, a.Local (v.twist g)

end

/-- Raw local data. -/
structure Faceplate (s : Scale) (K : NF) extends FullPages s.ent K where
  slot (v : K.Pl) (d : ℝ) (k : ℕ) (X : Coord s) (B : Box)
      (A : Finset K.Gal) : (L v d).Cut (X.digit K v.1 k)
  onD (v : K.Pl) (d : ℝ) (k : ℕ) {X Y : Coord s} (a : Tbl X Y ℂ) :
    (L v d).ob (X.digit K v.1 k) ⟶ₒ (L v d).ob (Y.digit K v.1 k)

namespace Faceplate

variable {s : Scale} {K : NF} (H : Faceplate s K)
  (v : K.Pl) (d : ℝ) (k : ℕ) (X : Coord s) (w w' : ℝ)

/-- Tape in the generic category. -/
abbrev T := H.G.ob (X.tape K w)

/-- Canonical arithmetic lattice of the tape. -/
abbrev tapeCA := H.ca (X.tape K w)

/-- Tape in the local category. -/
abbrev TL := (H.L v d).ob (X.tape K w)

/-- Ambient digit object for slots. -/
abbrev D := (H.L v d).ob (X.digit K v.1 k)

/-- Send digits to any width. -/
abbrev send : H.D v d k X ⟶ₒ H.TL v d X w :=
  (H.L v d).map ((X.base K).read _ _)

variable {X} {Y : Coord s}

/-- Action of a table on tapes. -/
abbrev act (a : Tbl X Y ℂ) : H.T X w ⟶ₒ H.T Y w' :=
  H.G.map (a.write K w w')

/-- Action on local tapes. -/
abbrev actL (a : Tbl X Y ℂ) : H.TL v d X w ⟶ₒ H.TL v d Y w' :=
  (H.L v d).map (a.write K w w')

variable (X)

/-- Projection using the radix at p. -/
abbrev rad (p : Nat.Primes) : H.T X w ⟶ₒ H.T X w' :=
  H.act w w' (Tbl.radix X ℂ p (w - w'))

abbrev radL (p : Nat.Primes) : H.TL v d X w ⟶ₒ H.TL v d X w' :=
  H.actL v d w w' (Tbl.radix X ℂ p (w - w'))

/-- Kernel of projection shortening by `t` at p. -/
def prim (p : Nat.Primes) (t : ℝ) : (H.T X w).Cut :=
  (H.rad X w (w - max t 0) p).ker

end Faceplate

open Classical

structure Hub (C : ℝ) (s : Scale) (K : NF) extends Faceplate s K where
  quasi_write (w w' : ℝ) {X Y : Coord s} (a : Tbl X Y ℂ) :
    HeckeWeil.Ent.Quasi (a.write K w w')

  act_ident (X : Coord s) (w : ℝ) :
    toFaceplate.act w w (Tbl.ident X ℂ) = (toFaceplate.T X w).id
  act_congr (w w' : ℝ) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (h : ∀ᶠ n in divF, a n = b n) :
    toFaceplate.act w w' a = toFaceplate.act w w' b
  act_add (w w' : ℝ) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (ha : a.Intg K) (hb : b.Intg K) :
    toFaceplate.act w w' (a + b) =
      toFaceplate.act w w' a + toFaceplate.act w w' b
  act_mul (w : ℝ) {w' w'' : ℝ} {X Y Z : Coord s}
      {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ}
      (ha : a.Intg K) (hb : b.Price K (w' - w'')) :
    toFaceplate.act w w'' (a.mul b) =
      (toFaceplate.act w' w'' b).comp (toFaceplate.act w w' a)
  rad_crt (X : Coord s) {p q : Nat.Primes} {w u t : ℝ}
      (hpq : p ≠ q) (hu : 0 ≤ u) (ht : 0 ≤ t) (hw : w = u + t) :
    (toFaceplate.rad X w u p).ker ⊓ (toFaceplate.rad X w t q).ker = ⊥

  actL_ident (v : K.Pl) (d : ℝ) (X : Coord s) (w : ℝ) :
    toFaceplate.actL v d w w (Tbl.ident X ℂ) = (toFaceplate.TL v d X w).id
  actL_congr (v : K.Pl) (d : ℝ) (w w' : ℝ) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (h : ∀ᶠ n in divF, a n = b n) :
    toFaceplate.actL v d w w' a = toFaceplate.actL v d w w' b
  actL_add (v : K.Pl) (d : ℝ) (w w' : ℝ) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (ha : a.Intg K) (hb : b.Intg K) :
    toFaceplate.actL v d w w' (a + b) =
      toFaceplate.actL v d w w' a + toFaceplate.actL v d w w' b
  actL_mul (v : K.Pl) (d : ℝ) (w : ℝ) {w' w'' : ℝ} {X Y Z : Coord s}
      {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ}
      (ha : a.Intg K) (hb : b.Price K (w' - w'')) :
    toFaceplate.actL v d w w'' (a.mul b) =
      (toFaceplate.actL v d w' w'' b).comp (toFaceplate.actL v d w w' a)
  radL_crt (v : K.Pl) (d : ℝ) (X : Coord s) {p q : Nat.Primes} {w u t : ℝ}
      (hpq : p ≠ q) (hu : 0 ≤ u) (ht : 0 ≤ t) (hw : w = u + t) :
    (toFaceplate.radL v d X w u p).ker ⊓ (toFaceplate.radL v d X w t q).ker = ⊥

  onD_ident (v d k X) :
    onD v d k (Tbl.ident X ℂ) = (toFaceplate.D v d k X).id
  onD_congr (v d k) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (h : ∀ᶠ n in divF, a n = b n) :
    onD v d k a = onD v d k b
  onD_add (v d k) {X Y : Coord s} {a b : Tbl X Y ℂ}
      (ha : a.Intg K) (hb : b.Intg K) :
    onD v d k (a + b) = onD v d k a + onD v d k b
  onD_mul (v d k) {X Y Z : Coord s} {a : Tbl X Y ℂ} {b : Tbl Y Z ℂ}
      (ha : a.Intg K) (hb : b.Intg K) :
    onD v d k (a.mul b) = (onD v d k b).comp (onD v d k a)
  onD_radix_inj {v : K.Pl} (d k X) {p : Nat.Primes} (hp : p ≠ v.1) (t : ℝ) :
    Function.Injective (onD v d k (Tbl.radix X ℂ p t))
  send_comp_onD (v d k) {w w' : ℝ} {X Y : Coord s} {a : Tbl X Y ℂ}
      (h : a.Price K (w - w')) :
    (toFaceplate.send v d k Y w').comp (onD v d k a) =
      (toFaceplate.actL v d w w' a).comp (toFaceplate.send v d k X w)

  len_slot {v : K.Pl} {d k} (X) {B} (A)
      (he : Enough v.1 k B d) :
    len (slot v d k X B A) = max d 0 * (X.mult * A.card * B.m)
  slot_mono {v : K.Pl} {d k} (X) {B B' A A'}
      (he : Enough v.1 k B' d) (hB : B ≤ B') (hA : A ⊆ A') :
    slot v d k X B A ≤ slot v d k X B' A'
  maps_slot {v : K.Pl} {d k} {X Y : Coord s} {B} (A) (a : Tbl X Y ℂ)
      (he : Enough v.1 k B d) :
    (onD v d k a).map (slot v d k X B A) ≤ slot v d k Y B A
  onD_add_slot {v : K.Pl} {d k B A} {X Y : Coord s} {a b : Tbl X Y ℂ}
      (he : Enough v.1 k B d) (ha : a.DefinedAt v A) (hb : b.DefinedAt v A)
      {x} (hx : x ∈ slot v d k X B A) :
    onD v d k (a + b) x = onD v d k a x + onD v d k b x
  onD_mul_slot {v : K.Pl} {d k B A} {X Y Z : Coord s} {a : Tbl X Y ℂ}
      {b : Tbl Y Z ℂ}
      (he : Enough v.1 k B d) (ha : a.DefinedAt v A) (hb : b.DefinedAt v A)
      {x} (hx : x ∈ slot v d k X B A) :
    onD v d k (a.mul b) x = onD v d k b (onD v d k a x)

  slot_split {v : K.Pl} {d k} (X) {B} {F : NF}
      (he : Enough v.1 k B d) (hF : F ≤ K) (hu : Unram F v.1) :
    slot v d k X B Finset.univ =
      ⨆ g : F.Gal, slot v d k X B ((Tint.mk F g).colors hF)
  slot_cross {v : K.Pl} {d k} (X) {B B'} {F : NF}
      (he : Enough v.1 k B d) (he' : Enough v.1 k B' d)
      (hF : F ≤ K) (hu : Unram F v.1)
      (g : F.Gal) (i : ℤ)
      (hb : B'.band = B.band.shift (i * logp v.1))
      (hd : d ≤ logp v.1 * min B.band.lower B'.band.lower * (B'.h - B.h)) :
    slot v d k X B ((Tint.mk F g).colors hF) ≤
      slot v d k X B'
        ((Tint.mk F (frobeniusAt (v.restrict hF).2 ^ (-i) * g)).colors hF)
  slot_radix_null {v : K.Pl} {d k} (X) {B} (A) {t : ℝ}
      (he : Enough v.1 k B d)
      (hd : d < (t - B.h * logp v.1) * B.band.lower) :
    slot v d k X B A ≤ (onD v d k (Tbl.radix X ℂ v.1 t)).ker
  slot_radix_le {v : K.Pl} {d k} (X) {B B' : Box} (A) {t : ℝ}
      (he : Enough v.1 k B d)
      (hb : B'.band = B.band) (hh : B'.h ≤ B.h)
      (hd : d < (t - (B.h - B'.h) * logp v.1) * B.band.lower) :
    (onD v d k (Tbl.radix X ℂ v.1 t)).map (slot v d k X B A) ≤
      slot v d k X B' A
  len_slot_radix_loss {v : K.Pl} {d k} (X) {B} (A) {t : ℝ}
      (he : Enough v.1 k B d) (ht : 0 ≤ t)
      (hd : (t + B.h * logp v.1) * B.band.upper < d) :
    len (slot v d k X B A ⊓ (onD v d k (Tbl.radix X ℂ v.1 t)).ker) =
      X.mult * A.card * B.M * t
  send_slot_inj {v : K.Pl} {d k} (X) {B} (A) {w : ℝ}
      (he : Enough v.1 k B d)
      (ha : B.h * logp v.1 ≤ w) :
    slot v d k X B A ⊓ (toFaceplate.send v d k X w).ker = ⊥

  send_period {v : K.Pl} {d k} (X) {s : Finset Band} {x h w : ℝ}
      (hp : Band.Parts s x (x + logp v.1))
      (hh : 0 < h) (hw : h * logp v.1 = w)
      (he : ∀ I ∈ s, Enough v.1 k ⟨I,h,hh⟩ d) :
    (⨆ I ∈ s, (toFaceplate.send v d k X w).map (slot v d k X ⟨I,h,hh⟩ Finset.univ)) = ⊤

  exists_cell (X : Coord s) {w : ℝ} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.h * Real.log 2 < w) :
    ∃ U : (toFaceplate.T X w).Cut, len U = X.mass K B c ∧
      cost U ≤ ((X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ) : WithTop ℝ) ∧
      ∀ (v : K.Pl) d k, Enough v.1 k B d →
        (toFaceplate.send v d k X w).map (slot v d k X B (c.colors hc)) ≤ spec v d U

end C02
end OAI.NumberTheory.BSD
