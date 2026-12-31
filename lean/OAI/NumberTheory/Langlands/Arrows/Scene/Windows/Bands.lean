module

public import OAI.NumberTheory.Langlands.HorizontalCategory
public import OAI.NumberTheory.Langlands.AbelEnd
public import Mathlib.Algebra.Ring.Pi
import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Pasting horizontal arrows along bands

We use this for finite measurable partitions of the radial shell.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows)

/-- A partition of the dual of a row, with coherent pieces. -/
public structure Bands (X : C) (I : Type*) where
  piece : I → ∀ h, Sb (W.dual h X)
  other : I → ∀ h, Sb (W.dual h X)
  coherent_piece (i) : W.Coherent (piece i)
  coherent_other (i) : W.Coherent (other i)
  isCompl (i h) : IsCompl (piece i h) (other i h)
  piece_le {i j} (ne : i ≠ j) (h) : piece i h ≤ other j h
  cover (h) (u : Sb (W.dual h X)) : (∀ i, piece i h ≤ u) → ⊤ ≤ u

namespace Bands

variable {W} {X Y : C} {I : Type*} (B : W.Bands X I)

public theorem hom_ext {h : ℝ} {Z : W.D} {f g : Mor (W.dual h X) Z}
    (agree : ∀ i, ∀ x ∈ B.piece i h, f x = g x) : f = g := by
  have hp : ⊤ ≤ (f-g).ker := B.cover h _ (fun i x hx => by
    rw [Mor.mem_ker, Mor.sub_apply, sub_eq_zero]
    exact agree i x hx)
  exact Mor.ext fun x => by
    have := hp (Sb.mem_top x)
    rwa [Mor.mem_ker, Mor.sub_apply, sub_eq_zero] at this

public theorem ext_arrow {f g : Mor (W.inc X) (W.inc Y)}
    (agree : ∀ i h, ∀ x ∈ B.piece i h,
      (W.eval h).map f x = (W.eval h).map g x) : f = g :=
  W.mor_ext fun h => B.hom_ext fun i => agree i h

def project (i : I) : Mor (W.inc X) (W.inc X) := by
  refine W.mkMor (fun h => Sb.project _ _ (B.isCompl i h)) ?_
  have p := W.gp.pull (W.gp.map (bip.snd (X := X))) (B.coherent_piece i)
  have q := W.gp.pull (W.gp.map (bip.fst - bip.snd)) (B.coherent_other i)
  refine W.gp.congr (W.gp.inf p q) fun h v => ?_
  rw [Sb.mem_inf, Mor.mem_pull, Mor.mem_pull, AF.map_sub, Mor.sub_apply,
    AF.mem_graphSb, Sb.project_eq_iff]

theorem project_self (i : I) {h x} (hx : x ∈ B.piece i h) :
    (W.eval h).map (B.project i) x = x :=
  (Sb.project_eq_self (B.isCompl i h)).mpr hx

theorem project_ne {i j : I} (ne : i ≠ j) {h x} (hx : x ∈ B.piece i h) :
    (W.eval h).map (B.project j) x = 0 :=
  (Sb.project_eq_zero (B.isCompl j h)).mpr (B.piece_le ne h hx)

variable [Finite I]

/-- Paste a horizontal arrow using its prescription on each piece. -/
public def paste (f : I → Mor (W.inc X) (W.inc Y)) : Mor (W.inc X) (W.inc Y) :=
  letI := Fintype.ofFinite I
  ∑ i, B.project i ≫ₐ f i

public theorem paste_apply (f : I → Mor (W.inc X) (W.inc Y))
    (i : I) {h x} (hx : x ∈ B.piece i h) :
    (W.eval h).map (B.paste f) x = (W.eval h).map (f i) x := by
  let := Fintype.ofFinite I
  let v := AddMonoidHom.mk' (fun g : Mor (W.inc X) (W.inc Y) => (W.eval h).map g x) (by simp)
  have eqn (j : I) :
      v (B.project j ≫ₐ f j) =
        (W.eval h).map (f j) ((W.eval h).map (B.project j) x) := by
    change (W.eval h).map _ x = _
    erw [AF.map_seq, Mor.seq_apply]
  change v (∑ j, B.project j ≫ₐ f j) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [eqn, B.project_self i hx]
  · intro j _ ne
    rw [eqn, B.project_ne (Ne.symm ne) hx, Mor.map_zero]
  · simp

variable {R : Type*} [Semiring R] (φ : R →+* Mor (W.inc X) (W.inc X))

/-- A horizontal ring action that preserves the bands. -/
@[expose] public def Stable : Prop :=
  ∀ i h r, ((W.eval h).map (φ r)).push (B.piece i h) ≤ B.piece i h

/-- Extend the ring action to piecewise coefficients. -/
public def extend (hs : B.Stable φ) : (I → R) →+* Mor (W.inc X) (W.inc X) where
  toFun f := B.paste (fun i => φ (f i))
  map_one' := B.ext_arrow (fun i _ _ hx => by
    rw [B.paste_apply _ i hx, Pi.one_apply, map_one])
  map_zero' := B.ext_arrow (fun i _ _ hx => by
    rw [B.paste_apply _ i hx, Pi.zero_apply, map_zero])
  map_add' f g := B.ext_arrow (fun i _ _ hx => by
    rw [B.paste_apply _ i hx, AF.map_add, Mor.add_apply, B.paste_apply _ i hx,
      B.paste_apply _ i hx, Pi.add_apply, map_add, AF.map_add, Mor.add_apply])
  map_mul' f g := B.ext_arrow (fun i h x hx => by
    have hx' : (W.eval h).map (φ (g i)) x ∈ B.piece i h := hs i h _ ⟨_, hx, rfl⟩
    rw [B.paste_apply _ i hx, AF.map_mul, Mor.mul_apply, B.paste_apply _ i hx,
      B.paste_apply _ i hx', Pi.mul_apply, map_mul, AF.map_mul, Mor.mul_apply])

variable (hs : B.Stable φ)

public theorem extend_apply (f : I → R) (i : I) {h x} (hx : x ∈ B.piece i h) :
    (W.eval h).map (B.extend φ hs f) x = (W.eval h).map (φ (f i)) x :=
  B.paste_apply _ i hx

public theorem extend_const (r : R) : B.extend φ hs (fun _ => r) = φ r :=
  B.ext_arrow (fun i _ _ hx => B.extend_apply φ hs _ i hx)

end Bands
end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
