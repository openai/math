module

public import OAI.NumberTheory.BSD.C04.RDiag
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.C03.Place.Bare
public import OAI.NumberTheory.BSD.LogPrime

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD
open AC

variable {A : AC} {pr : Set Nat.Primes}

namespace Box

/-- Lower depth (negative duration is treated as zero). -/
def depthLo (B : Box) (p : Nat.Primes) (s : ℝ) : ℝ :=
  (s - B.h * logp p) * B.band.lower

def depthHi (B : Box) (p : Nat.Primes) (s : ℝ) : ℝ :=
  (s + B.h * logp p) * B.band.upper

theorem depthHi_pos (B : Box) (p : Nat.Primes) {s : ℝ} (hs : 0 ≤ s) :
    0 < B.depthHi p s :=
  mul_pos (add_pos_of_nonneg_of_pos hs (mul_pos B.pos (logp_pos p))) B.band.upper_pos

end Box

structure CrossAt (p : Nat.Primes) (i : ℤ) (t : ℝ) (B C : Box) : Prop where
  band : C.band = B.band.shift (i * logp p)
  lt : C.h < B.h
  le : t ≤ logp p * min B.band.lower C.band.lower * (B.h - C.h)

def CrossSpec (p : Nat.Primes) (t : ℝ) (B C : Box) : Prop :=
  ∃ i, CrossAt p i t B C

section

variable {p : Nat.Primes} {i : ℤ} {s t : ℝ} {B C : Box}

theorem CrossAt.spec (h : CrossAt p i t B C) : CrossSpec p t B C := ⟨i, h⟩

theorem CrossAt.mono (h : CrossAt p i t B C) (hst : s ≤ t) : CrossAt p i s B C :=
  ⟨h.band, h.lt, hst.trans h.le⟩

theorem CrossSpec.mono (h : CrossSpec p t B C) (hst : s ≤ t) : CrossSpec p s B C := by
  obtain ⟨_, hi⟩ := h
  exact (hi.mono hst).spec

end

namespace BDiag

structure RadLaw (T : RadDiag A pr) : Prop where
  rad_id (p : pr) (a : ℝ) :
    T.rad p (le_refl a) = (T.obj a).id
  rad_comp (p : pr) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    T.rad p hbc ∘ᵦ T.rad p hab = T.rad p (hab.trans hbc)
  rad_comm (p q : pr) {a b c d : ℝ} (hab : a ≤ b) (hbd : b ≤ d)
      (hac : a ≤ c) (hcd : c ≤ d) (he : b - a = d - c) :
    T.rad q hbd ∘ᵦ T.rad p hab = T.rad p hcd ∘ᵦ T.rad q hac

structure IsTape (T : RadDiag A pr) : Prop extends RadLaw T where
  neutral (a : ℝ) : (T.obj a).Neutral
  rank (a : ℝ) : (T.obj a).rank = (T.obj 1).rank * max a 0
  split {p q : pr} (hne : p ≠ q) {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (he : a + b = w) :
    Bijective ((T.rad p (show a ≤ w by linarith)).obj.desc
      (T.rad q (show b ≤ w by linarith)).obj)

end BDiag

namespace AC.Bundle.Hom

variable {B D E K : A.Bundle}

/-- The arrow on reductions. -/
abbrev red (f : B ⟶ᵦ D) (v : A.BarePlace) (t : ℝ) : v.R t B ⟶ₒ v.R t D :=
  (v.red t).map f.obj

variable (v : A.BarePlace) (t : ℝ)

@[simp] theorem red_id (B : A.Bundle) : B.id.red v t = (v.R t B).id :=
  (v.red t).map_id B.obj

@[simp] theorem red_comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (g ∘ᵦ f).red v t = (g.red v t).comp (f.red v t) :=
  (v.red t).map_comp _ _

theorem red_sq {f : B ⟶ᵦ D} {g : D ⟶ᵦ K} {f' : B ⟶ᵦ E} {g' : E ⟶ᵦ K}
    (h : g ∘ᵦ f = g' ∘ᵦ f') :
    (g.red v t).comp (f.red v t) = (g'.red v t).comp (f'.red v t) := by
  rw [← red_comp, ← red_comp, h]

/-- Reduced kernel length (absolute degree). -/
def drop (f : B ⟶ᵦ D) (v : A.BarePlace) (t : ℝ) : ℝ :=
  A.dlen (f.red v t).ker

open Filter Topology

/-- An isogeny, sharp at the place `v`. -/
structure Sharp (f : B ⟶ᵦ D) (v : A.BarePlace) : Prop where
  bijective : Bijective f.fiber
  tendsto : Tendsto (f.drop v) atTop (𝓝 (D.mass - B.mass))

/-- Sharp with the stated depths. We take upper depths finite and nonnegative,
and treat negative lower depth as zero. -/
structure Depth (f : B ⟶ᵦ D) (v : A.BarePlace) (lo hi : ℝ) : Prop extends Sharp f v where
  hi_nonneg : 0 ≤ hi
  lo_zero : f.red v lo = 0
  drop_hi : f.drop v hi = D.mass - B.mass

end AC.Bundle.Hom

namespace BDiag

variable (X : RDiag A pr) (v : A.BarePlace) (t : ℝ)

structure IsCross (B C : Box) (f : ∀ w, v.R t (X.slot B w) ⟶ₒ v.R t (X.slot C w)) : Prop where
  eval (w : ℝ) : (f w).comp ((X.eval B w).red v t) = (X.eval C w).red v t
  rad (p : pr) {a b : ℝ} (h : a ≤ b) :
    (f b).comp ((X.srad B p h).red v t) = ((X.srad C p h).red v t).comp (f a)

def cross (B C : Box) : ∀ w, v.R t (X.slot B w) ⟶ₒ v.R t (X.slot C w) :=
  Classical.epsilon (X.IsCross v t B C)

/-- The crossing works. -/
abbrev HasCross (B C : Box) := X.IsCross v t B C (X.cross v t B C)

variable {X v t} {B C D : Box}

theorem IsCross.has {f} (hf : X.IsCross v t B C f) : X.HasCross v t B C :=
  Classical.epsilon_spec ⟨_, hf⟩

theorem IsCross.comp {f g} (hg : X.IsCross v t C D g) (hf : X.IsCross v t B C f) :
    X.IsCross v t B D (fun w => (g w).comp (f w)) where
  eval w := by
    rw [Obj.Hom.assoc, hf.eval, hg.eval]
  rad p a b h := by
    rw [Obj.Hom.assoc, hf.rad, ← Obj.Hom.assoc, hg.rad, Obj.Hom.assoc]

theorem HasCross.trans (h₁ : X.HasCross v t B C) (h₂ : X.HasCross v t C D) :
    X.HasCross v t B D := (h₂.comp h₁).has

end BDiag

end OAI.NumberTheory.BSD
