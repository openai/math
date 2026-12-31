module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Garb.GarbOps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.LoomFrocks

/-!
# Loom: material for raw charts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom


variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable {A A' : Row L.cat}

variable (c p L) in
abbrev Bolt (A : Row L.cat) (K : Type) :=
  ∀ s, Garb ((c.X s).localD p) ((screen p L s).space A) K

namespace Bolt

variable {K J : Type}

structure Used (x : Bolt c p L A K) (a : c.Cloud p L A) : Prop where
  raw (s u) : (x s).raw (c.ceiling s) u = a.patch s u
  fits : ∀ᶠ s in haze.f, (x s).Fits (c.ceiling s)

variable (c p L) in
@[implicit_reducible] def origin (A : Row L.cat) : Bolt c p L A Unit :=
  fun _ => .origin ..

variable (x : Bolt c p L A K) (y : Bolt c p L A' J)

@[implicit_reducible] def act (g : A.Iso A') : Bolt c p L A' K :=
  fun s => (x s).act ((screen p L s).map _ _ g.hom) ((screen p L s).map _ _ g.inv)

@[implicit_reducible] def shift (t : ℝ) : Bolt c p L A K :=
  fun s => (x s).shift (scale s * t)

@[implicit_reducible] def sum (h : A.Same A') : Bolt c p L h.sum (K ⊕ J) :=
  fun s =>
    let g := screen p L s
    (x s).sum (c.ceiling s) (y s) (g.map _ _ bip.inl) (g.map _ _ bip.inr)
      (g.map _ _ bip.fst) (g.map _ _ bip.snd)

@[implicit_reducible] def mul : Bolt c p L (A*A') (K × J) :=
  fun s =>
    let g := (screen p L s).mul A A'
    ((x s).tensor (y s)).act g.hom g.inv


variable {x y} {a : c.Cloud p L A} {b : c.Cloud p L A'}

lemma used_origin :
    (origin c p L A).Used (Cloud.zero c p L A) where
  raw _ _ := rfl
  fits := .of_forall fun _ => ⟨Fabric.plain_tight,Fabric.plain_tight⟩

lemma Used.act (hx : x.Used a) (g : A.Iso A') : (x.act g).Used (a.act g) where
  raw s u := by
    simp only [Cloud.act]
    rw [← hx.raw]
    rfl
  fits := hx.fits

lemma Used.shift (hx : x.Used a) (t : ℝ) : (x.shift t).Used (a.shift t) where
  raw s u := by
    simp only [Cloud.shift]
    rw [← hx.raw]
    rfl
  fits := hx.fits

lemma Used.sum (hx : x.Used a) (hy : y.Used b) (h : A.Same A') :
    (x.sum y h).Used (a.sum h b) where
  raw s u := by
    simp only [Cloud.sum]
    rw [← hx.raw,← hy.raw]
    apply Garb.raw_sum
  fits := (hx.fits.and hy.fits).mono fun _ h => h.1.sum h.2 ..

lemma Used.mul (hx : x.Used a) (hy : y.Used b) :
    (x.mul y).Used (a.mul b) where
  raw s u := by
    simp only [Cloud.mul]
    erw [← hx.raw,← hy.raw,← Garb.raw_tensor]
    rfl
  fits := (hx.fits.and hy.fits).mono fun _ h => h.1.tensor h.2

end Bolt
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
