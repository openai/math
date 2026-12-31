module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bay
public import OAI.NumberTheory.Langlands.LatticeModifications.GalleyLatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture

/-!
# A wind to another layout

Effect on arrow syntax. Seeds at L go to seeds at N by
enlargement, with an optional extra payload, possibly even inserting
a fresh word. Arrows move to the new storage *before* insertion.
If the wind only has to keep the storage or enlarge it, the optional
movement can be left blank so this step becomes the literal identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

set_option backward.isDefEq.lazyProjDelta false

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {x : Brine K S U} {z : Bow x} {F : Face} {L : Layout S} {A : Dock z F L}

variable {N : Layout S} {D : Dock z F N}

structure Wind (L N : Layout S) where
  motion : Option S.Move
  roles : L.rolesSeed ⊆ N.rolesSeed
  holds : S.act (motion.getD 1) L.regionSeed ≤ N.regionSeed

namespace Wind

@[instance_reducible] def byMove (m : S.Move) (r : L.rolesSeed ⊆ N.rolesSeed)
    (h : S.act m L.regionSeed ≤ N.regionSeed) : Wind L N :=
  ⟨some m, r, h⟩

@[instance_reducible] def byLe (r : L.rolesSeed ⊆ N.rolesSeed)
    (h : L.regionSeed ≤ N.regionSeed) : Wind L N :=
  ⟨none, r, (S.one_act _).le.trans h⟩

@[instance_reducible] def id (L : Layout S) : Wind L L :=
  byLe .rfl le_rfl

variable (k : Wind L N)

abbrev ν := k.motion.getD 1

def blow (m : Option S.Move) {a b} (f : Shoot z.M a b) : Shoot z.M a b :=
  match m with
  | none => f
  | some n => fun i => (x.B i).blowCar n (f.val i)

theorem blow_arr (m : Option S.Move) {a b} (f : Shoot z.M a b) (i) :
    ((blow m f).val i).arr = (x.B i).s.move (m.getD 1) (f.val i).arr := by
  cases m with
  | none => exact (Stored.move_one ..).symm
  | some => rfl

@[instance_reducible] def drift {v w X Y} (f : z.Arrow F L ⟨v, X⟩ ⟨w, Y⟩) :
    z.Arrow F N ⟨v.enlarge k.roles, X⟩ ⟨w.enlarge k.roles, Y⟩ where
  shoot := blow k.motion f.shoot
  legal := {
    width := f.legal.width
    supports := f.legal.supports.mono fun i h => by
      erw [blow_arr]
      exact (h.move k.ν).mono k.holds
    accepts := .of_forall fun _ => trivial }

@[instance_reducible] def lay {v w X Y} (P : x.Spool) (f : z.Arrow F L ⟨v, X⟩ ⟨w, Y⟩) :
    z.Arrow F L ⟨v, X ⊗ₒ P⟩ ⟨w, Y ⊗ₒ P⟩ where
  shoot i := (f.atYear i).whiskR (P.1 i)
  legal := {
    width := f.legal.width
    supports := f.legal.supports.mono fun i h =>
      (Bench.Zone.placed _ _).whiskR (t := f.atYear i) h _
    accepts := .of_forall fun _ => trivial }

end Wind

set_option backward.isDefEq.respectTransparency.types false in
/-- A word to be inserted. -/
structure Oar (z : Bow x) (F : Face) (L N : Layout S) where
  r : Set ℕ
  apart : Disjoint L.rolesSeed r
  roles : r ⊆ N.rolesSeed
  v : z.Lad F r

namespace Oar

variable (d : Oar z F L N) (k : Wind L N)

abbrev label (v : z.Y F L) : z.Y F N :=
  v.plus d.v d.apart k.roles d.roles

theorem free (v : z.Y F L) : ∀ᶠ i in U.f, Disjoint (v.w i) (d.v.w i) :=
  v.apart_roles d.v d.apart

abbrev unpack (P : x.Spool) (v : z.Y F L) (X : x.Spool) :=
  Latch.unpack (M := z.M) (z.grain v X) (z.grain d.v P)
    (z.grain (d.label k v) (X ⊗ₒ P)) (fun _ => IsoA.refl _)

theorem inverts (P : x.Spool) (v : z.Y F L) (X : x.Spool) :
    (d.unpack k P v X).Inverts U :=
  Latch.unpack_inverts _ _ _ _ ((d.free v).mono fun _ => deg_union)

@[instance_reducible] def row {v w X Y} (P : x.Spool)
    (f : z.Arrow F L ⟨v, X⟩ ⟨w, Y⟩) :
    z.Arrow F N ⟨d.label k v, X ⊗ₒ P⟩ ⟨d.label k w, Y ⊗ₒ P⟩ where
  shoot := (d.unpack k P v X).castShot (d.unpack k P w Y)
    ((k.drift f).shoot.tape.wr (z.grain d.v P).box)
  legal := {
    width := by
      filter_upwards [f.legal.width, d.free v, d.free w] with i h p q
      change (v.w i ∪ d.v.w i).width ≤ (w.w i ∪ d.v.w i).width
      rw [Tokens.width_union p, Tokens.width_union q]
      exact add_le_add_left h _
    supports := by
      have u : (k.drift f).shoot.tape.Uses U (fun _ => N.regionSeed) :=
        (k.drift f).legal.supports.mono fun _ h _ _ => h
      exact Eventually.mono ((d.unpack k P v X).cast_uses (d.unpack k P w Y)
        (u.wr (z.grain d.v P).box)) fun _ h => h () ()
    accepts := .of_forall fun _ => trivial }

end Oar

inductive Winch (z : Bow x) (F : Face) (L N : Layout S)
  | boost (k : Wind L N)
  | lay (k : Wind L N) (P : x.Spool)
  | insert (k : Wind L N) (d : Oar z F L N) (P : x.Spool)

namespace Winch

variable (w : Winch z F L N)

@[instance_reducible] def wind : Wind L N :=
  match w with
  | .boost k | .lay k _ | .insert k _ _ => k

@[instance_reducible] def word (v : z.Y F L) : z.Y F N :=
  match w with
  | .boost k | .lay k _ => v.enlarge k.roles
  | .insert k d _ => d.label k v

@[instance_reducible] def wire (X : x.Spool) : x.Spool :=
  match w with
  | .boost _ => X
  | .lay _ P | .insert _ _ P => X ⊗ₒ P

@[instance_reducible] def weight : ℝ :=
  match w with
  | .boost _ => 1
  | .lay _ P | .insert _ _ P => x.Ws.rank P

@[instance_reducible] def turn {v u X Y} (f : z.Arrow F L ⟨v, X⟩ ⟨u, Y⟩) :
    z.Arrow F N ⟨w.word v, w.wire X⟩ ⟨w.word u, w.wire Y⟩ :=
  match w with
  | .boost k => k.drift f
  | .lay k P => Wind.lay P (k.drift f)
  | .insert k d P => d.row k P f

variable {σ : Type} {D₀ : σ → ℕ}

@[instance_reducible] def inlet (a : Aperture z F D₀) : Aperture z F D₀ :=
  match w with
  | .insert _ d _ => a.shift d.v
  | .boost .. | .lay .. => a

theorem sees [Fintype σ] (a : Aperture z F D₀) (v : z.Y F L) (t) :
    (w.inlet a).Sees v t ↔ a.Sees (w.word v) t := by
  cases w with
  | boost | lay => exact Iff.rfl
  | insert k d _ => exact a.sees_shift v d.v d.apart k.roles d.roles t

open Lab

@[instance_reducible] def forward (a : F → ℂ) : F → ℂ :=
  match w with
  | .insert _ d _ => a + rc (qr (F.pack d.v.width))
  | .boost .. | .lay .. => a

theorem weight_nonneg : 0 ≤ w.weight := by
  cases w with
  | boost => exact zero_le_one
  | lay | insert => exact x.Ws.rank_nonneg _

theorem height (a) : im (w.forward a) = im a := by
  cases w with
  | boost | lay => rfl
  | insert =>
    ext i
    exact (Complex.add_im (a i) _).trans (add_zero _)

theorem safe {a} (h : a ∈ (orthant F).tube) :
    w.forward a ∈ (orthant F).tube := by
  change (orthant F).Pos (im _)
  rw [height]
  exact h

theorem forward_route [Finite σ] (a : Aperture z F D₀) (t) :
    w.forward ((w.inlet a).stencil.route t) = a.stencil.route t := by
  cases w with
  | boost | lay => rfl
  | insert _ d =>
    let y := (Route.ofRat a.stencil.mat) t
    let b := F.pack d.v.width
    let x := a.stencil.origin
    change y + -(rc (qr (b+x))) + rc (qr b) = y + -(rc (qr x))
    rw [map_add, map_add]; abel

end Winch
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
