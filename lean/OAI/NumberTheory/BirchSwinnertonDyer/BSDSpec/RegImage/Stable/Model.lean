module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Stable.Stable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.Slat.Level

/-!
Proof of the projection theorem.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Stable

open Slat

variable (R : Type) [CommRing R] [Algebra ℚ R] (d : ℕ)

def object : RationalK R d where
  toOperations := PolyRep.operations R
  K := K R d
  cls n := ι n ∘ₗ pcl d
  cls_pad h β :=
    ⟨push_primitive (SquareGL.pad R h) β.prop, compat h (pcl d β)⟩
  kernel β := by
    rw [LinearMap.comp_apply, ker]
    simp only [pfwd_pcl, pcl_zero]
    rfl
  cover r x := by
    obtain ⟨n,hn,y,rfl⟩ := cover r x
    obtain ⟨z,rfl⟩ := pcl_surj d y
    exact ⟨n,hn,z,rfl⟩
  ψ := adams R d
  ψ_cls β :=
    ⟨push_primitive _ β.prop, push_primitive _ β.prop, adams_ι (pcl d β)⟩

universe u

variable {R d} {m : ℕ}

section

variable {T : Type u} [AddCommGroup T] [Module ℚ T]
  (D : Detector (object R d) m T)

def read (r : ℕ) : Hom (SquareGL R r) d →ₗ[ℚ] T :=
  (Reln _ d).liftQ (D.eval r) fun z hz =>
    LinearMap.mem_ker.mpr (D.boundary z hz)

theorem read_cl {r : ℕ} (z) : read D r (cl d z) = D.eval r z := rfl

theorem read_pad {r s : ℕ} (h : r ≤ s) (y) :
    read D s (fwd d (SquareGL.pad R h) y) = read D r y := by
  obtain ⟨z,rfl⟩ := cl_surj d y
  exact D.pad h z

theorem read_double {r : ℕ} (y) :
    read D _ (fwd d (SquareGL.twice R r) y) = (2:ℚ) • read D r y := by
  obtain ⟨z,rfl⟩ := cl_surj d y
  exact D.double z

/-- Extend a detector to a functional on stable primitives. -/
def Fits (f : K R d →ₗ[ℚ] T) : Prop :=
  ∀ r y, f (ι r y) = read D r y

theorem fits : ∃ f, Fits D f :=
  lift (fun n => read D n ∘ₗ (Prim _ d).subtype) (fun _ _ h y => read_pad D h y.val)

theorem eigen {f : K R d →ₗ[ℚ] T} (hf : Fits D f) (x) :
    f (adams R d x) = ((2:ℚ)^m) • f x := by
  obtain ⟨r,_,y,rfl⟩ := cover 0 x
  rw [adams_ι, square, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    test, test, LinearMap.comp_apply, LinearMap.comp_apply, hf, hf, hf]
  obtain ⟨z,rfl⟩ := pcl_surj d y
  exact D.adams (primitiveCycle d z) z.prop

end

/-- Simulate an arbitrary homology class by an element of K-theory,
as seen by all detectors simultaneously, by reducing length. -/
theorem simulate (m : ℕ) {k r : ℕ} (y : Hom (SquareGL R r) d) (hy : y ∈ level (k+1)) :
    ∃ x : K R d, ∀ (T : Type u) [AddCommGroup T] [Module ℚ T]
      (D : Detector (object R d) m T) f, Fits D f → f x = read D r y := by
  induction k generalizing r with
  | zero =>
    exact ⟨ι r ⟨y, prim_level_one y hy⟩, fun _ _ _ _ _ hf => hf _ _⟩
  | succ k ih =>
    obtain ⟨b,hb⟩ := PolyRep.right R r r
    have hb' (g) :
        b * SquareGL.block R r r (g,1) = SquareGL.block R r r (1,g) * b := by
      rw [← hb, SquareGL.pad_add]
    have hl : Length.left (SquareGL.block R r r) =
        SquareGL.pad R (Nat.le_add_right r r) :=
      MonoidHom.ext fun g => (SquareGL.pad_add g r).symm
    have hd := level_double _ ⟨b, hb'⟩ (k+1) y hy
    rw [hl, show Length.both (SquareGL.block R r r) = SquareGL.twice R r from rfl] at hd
    obtain ⟨x, hx⟩ := ih _ hd
    refine ⟨((2:ℚ) - 2^(k+1+1))⁻¹ • x, fun T _ _ D f hf => ?_⟩
    rw [map_smul, hx T D f hf, map_sub, map_smul, read_pad, read_double, ← sub_smul,
      inv_smul_smul₀]
    rw [sub_ne_zero]
    simpa only [pow_one] using
      (pow_right_strictMono₀ (show (1:ℚ)<2 by decide)).injective.ne
        (show 1 ≠ k+1+1 by omega)

/-- Project the simulating element to Adams weight m; detector values
are unchanged. -/
theorem reach (hd : 0 < d) (m r : ℕ) (z : Cycle (SquareGL R r) d) :
    ∃ x : (object R d).motivic m, ∀ (T : Type u) [AddCommGroup T] [Module ℚ T]
      (D : Detector (object R d) m T) f, Fits D f → f x.val = D.eval r z := by
  have hy := level_all hd (cl d z)
  obtain ⟨x,hx⟩ := simulate.{u} m (cl d z) (k := d-1)
    (by rwa [Nat.sub_add_cancel hd])
  obtain ⟨n,_,v,rfl⟩ := cover 0 x
  obtain ⟨p,hp,_,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp ((law v).project m)
  refine ⟨⟨p,hp⟩, fun T _ _ D f hf => ?_⟩
  rw [← read_cl, ← hx T D f hf, ← he, map_add, Spectral.op, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, eigen D hf,
    sub_self, add_zero]

theorem projection (hd : 0 < d) (m : ℕ) :
    Nonempty (Projection.{u} (object R d) m) := by
  choose p hp using reach.{u} (R := R) hd m
  refine ⟨⟨p, fun T _ _ D => ?_⟩⟩
  obtain ⟨f,hf⟩ := fits D
  exact ⟨f, fun r β => hf r (pcl d β), fun r z => hp r z T D f hf⟩

end Stable
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
