module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.MumfordTate
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumCentral

/-!
# Synchronizing pings
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set QGrp

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G H : QGrp} {h : Hodge G}

open scoped Pointwise in
lemma Hodge.pigment_stable {C : Set G} (z : ZClosed C)
    (gal : ∀ σ, MapsTo (G.gal σ) C C)
    (step : ∀ s g, g ∈ C → h s * g ∈ C) (base : 1 ∈ C) {g}
    (m : g ∈ h.mumfordTate.inside) : g ∈ C := by
  let K := MulAction.stabilizer G C
  let L := K.map G.sub.subtype
  have r : DefinedOver ℚ (SetLike.coe L) := by
    rintro σ - _ ⟨x,hx,rfl⟩
    refine ⟨G.gal σ x,(z.mem_stabilizer_left _).mpr (fun y hy => ?_),rfl⟩
    have b := gal σ ((z.mem_stabilizer_left _).mp hx (gal σ.symm hy))
    rwa [G.gal_mul,show G.gal σ (G.gal σ.symm y) = y from
      Subtype.ext (twist_twist_symm ..)] at b
  have b : h.mt ≤ L := OAI.NumberTheory.Transcendence.MixedTate.Jets.mt_le (G.closed.map_subtype z.stabilizer_left)
    r (fun s => ⟨h s,(z.mem_stabilizer_left _).mpr (fun _ hg => step _ _ hg),rfl⟩)
  obtain ⟨x,hx,t⟩ := b (show g.val ∈ h.mt from m)
  rw [← show x = g from Subtype.ext t, ← mul_one x]
  exact (z.mem_stabilizer_left _).mp hx base

variable {n : Type} [Fintype n] [DecidableEq n]

def beat (s : SDel) := (s.1 : ℂ) * s.2

def riff (ψ : Matrix n n ℂ) (v : n → ℂ) := Matrix.toBilin' ψ v

lemma riff_sub (ψ β : Matrix n n ℂ) (v w) :
    riff (ψ-β) v w = riff ψ v w - riff β v w := by
  unfold riff; rw [map_sub]; rfl

def solo (ψ : Matrix n n ℂ) (v : n → ℂ) (c : ℂ) (w : n → ℂ) (d : ℂ) :=
  d - c - riff ψ v (w - v)

/--
Rational coordinates on a group equipped with h. After a shear
the left h-action has two simple transformation laws (middle and Tate).
-/
structure ShearCoordinates (h : Hodge G) (k : Hodge (gl n)) (ψ : Matrix n n ℂ) (v : n → ℂ) (c : ℂ) where
  w : G → n → ℂ
  d : G → ℂ
  w_reg : Regular w
  d_reg : Regular d
  w_gal (σ g) : w (G.gal σ g) = twist σ (w g)
  d_gal (σ g) : d (G.gal σ g) = σ (d g)
  w_one : w 1 = 0
  d_one : d 1 = 0
  w_step (s : SDel) {g} : g ∈ h.mumfordTate.inside →
    w (h s * g) - v = (k.rep s).val *ᵥ (w g - v)
  d_step (s : SDel) {g} : g ∈ h.mumfordTate.inside →
    solo ψ v c (w (h s * g)) (d (h s * g)) = beat s * solo ψ v c (w g) (d g)

lemma Hodge.pigment_stable' {C : Set G} (z : ZClosed C)
    (gal : ∀ σ, MapsTo (G.gal σ) C C) (base : 1 ∈ C)
    (step : ∀ s g, g ∈ h.mumfordTate.inside → g ∈ C → h s * g ∈ C) {g}
    (m : g ∈ h.mumfordTate.inside) : g ∈ C :=
  let z' : ZClosed (SetLike.coe h.mumfordTate.inside) :=
    h.mumfordTate.closed.preimage regular_subtype_val
  (pigment_stable (z'.inter z)
    (fun σ _ hx => ⟨(h.mumfordTate.gal_mem σ _).mpr hx.1, gal σ hx.2⟩)
    (fun s g hx => ⟨h.mumfordTate.inside.mul_mem (h.mem_mt s) hx.1, step s g hx.1 hx.2⟩)
    ⟨h.mumfordTate.inside.one_mem,base⟩ m).2

lemma Hodge.pigment_mem (h : Hodge G) (f : G.Hom H) (j : Hodge H)
    (e : ∀ s, j s = f (h s)) {g} (m : g ∈ h.mumfordTate.inside) :
    f g ∈ j.mumfordTate.inside := by
  rw [← h.pigment_push f j e,f.inside_push]
  exact ⟨_,m,rfl⟩

namespace ShearCoordinates

variable {k : Hodge (gl n)} {ψ α β : Matrix n n ℂ} {v : n → ℂ} {a b c : ℂ} {g : G}

def pull {j : Hodge H} (p : ShearCoordinates j k ψ v c) (h : Hodge G) (f : G.Hom H)
    (e : ∀ s, j s = f (h s)) : ShearCoordinates h k ψ v c where
  w g := p.w (f g)
  d g := p.d (f g)
  w_reg := p.w_reg.comp f.regular
  d_reg := p.d_reg.comp f.regular
  w_gal σ g := by rw [f.gal,p.w_gal]
  d_gal σ g := by rw [f.gal,p.d_gal]
  w_one := by rw [map_one,p.w_one]
  d_one := by rw [map_one,p.d_one]
  w_step s g m := by rw [map_mul,← e,p.w_step s (h.pigment_mem f j e m)]
  d_step s g m := by rw [map_mul,← e,p.d_step s (h.pigment_mem f j e m)]

variable (r : ShearCoordinates h k ψ v c) (p : ShearCoordinates h k α v a) (q : ShearCoordinates h k β v b)

lemma sync_w (m : g ∈ h.mumfordTate.inside) : r.w g = p.w g := by
  apply Hodge.pigment_stable' (r.w_reg.zClosed_eq p.w_reg) _ _ _ m
  · intro σ x hx
    rw [mem_ofPred] at hx ⊢
    rw [r.w_gal,p.w_gal,hx]
  · rw [mem_ofPred,r.w_one,p.w_one]
  · intro s x mx hx
    rw [mem_ofPred] at hx ⊢
    rw [← sub_left_inj (a := v),r.w_step s mx,p.w_step s mx,hx]

lemma sync_d (t : α-β=ψ) (u : a-b=c) (m : g ∈ h.mumfordTate.inside) :
    r.d g = p.d g - q.d g := by
  subst ψ; subst c
  have iff (x) (mx : x ∈ h.mumfordTate.inside) :
      r.d x = p.d x - q.d x ↔
      solo (α-β) v (a-b) (r.w x) (r.d x) =
        solo α v a (p.w x) (p.d x) - solo β v b (q.w x) (q.d x) := by
    unfold solo
    rw [p.sync_w r mx,q.sync_w r mx,riff_sub]
    constructor <;> intro e <;> linear_combination e
  apply Hodge.pigment_stable' (r.d_reg.zClosed_eq (p.d_reg.sub q.d_reg)) _ _ _ m
  · intro σ x hx
    rw [mem_ofPred] at hx ⊢
    rw [r.d_gal,p.d_gal,q.d_gal,hx,map_sub]
  · rw [mem_ofPred,r.d_one,p.d_one,q.d_one,sub_zero]
  · intro s x mx hx
    rw [mem_ofPred,iff _ (h.mumfordTate.inside.mul_mem (h.mem_mt s) mx),
      r.d_step s mx,p.d_step s mx,q.d_step s mx,(iff x mx).mp hx,mul_sub]
