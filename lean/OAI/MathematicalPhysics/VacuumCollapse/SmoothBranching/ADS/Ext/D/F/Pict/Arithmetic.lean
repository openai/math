module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.PictRenewal

/-!
# Line arithmetic
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open scoped ComplexConjugate

variable [Zoom] {σ τ : Type} {f g f' g' : Line τ}

theorem Symm.zero : Symm (0 : Line τ) := fun _ _ => Matrix.isSymm_zero
theorem Symm.add (a : Symm f) (b : Symm g) : Symm (f+g) := fun _ _ => (a ..).add (b ..)
theorem Symm.sub (a : Symm f) (b : Symm g) : Symm (f-g) := fun _ _ => (a ..).sub (b ..)

theorem Pair.zero : Pair (0 : Line τ) 0 := fun _ _ _ _ => map_zero _
theorem Pair.add (a : Pair f f') (b : Pair g g') : Pair (f+g) (f'+g') := by
  intro k x i j
  simp only [Pi.add_apply, Matrix.add_apply, map_add, a k x i j, b k x i j]
theorem Pair.sub (a : Pair f f') (b : Pair g g') : Pair (f-g) (f'-g') := by
  intro k x i j
  simp only [Pi.sub_apply, Matrix.sub_apply, map_sub, a k x i j, b k x i j]

namespace Width

variable [Finite τ] [RawTheory] {w v : ℝ}

theorem zero : Width w (0 : Line τ) := UniformZ.zero

theorem mono (a : Width w f) (h : w ≤ v) : Width v f := UniformZ.mono a h
theorem add (a : Width w f) (b : Width w g) : Width w (f+g) := UniformZ.add a b
theorem sub (a : Width w f) (b : Width w g) : Width w (f-g) := UniformZ.sub a b

theorem freeze (a : Width w f) (k) : UniformZ w (f k) := UniformZ.freeze a k

end Width

namespace Taped

variable {P : Cloth σ τ} {d : MI σ} (h : Hull.Stable (P d))
include h

theorem zero : Taped P d 0 := fun _ _ => h.zero
theorem add (a : Taped P d f) (b : Taped P d g) : Taped P d (f+g) :=
  fun _ _ => h.add (a ..) (b ..)
theorem sub (a : Taped P d f) (b : Taped P d g) : Taped P d (f-g) :=
  fun _ _ => h.sub (a ..) (b ..)

end Taped

variable [Request] [Design] [Forecast] {p : Frame}

namespace Fresh

theorem out (a : Fresh p f) (k) {x} (hx : x ∉ p.work) : f k x = 0 := by
  by_contra h
  exact hx (a k h)

theorem of_out (a : ∀ k {x}, x ∉ p.work → f k x = 0) : Fresh p f := by
  intro k x hx
  by_contra h
  exact hx (a k h)

theorem zero : Fresh p (0 : Line τ) := of_out (fun _ _ _ => rfl)

theorem add (a : Fresh p f) (b : Fresh p g) : Fresh p (f+g) := by
  refine of_out fun k x hx => ?_
  rw [Pi.add_apply, Pi.add_apply, a.out k hx, b.out k hx, add_zero]

theorem sub (a : Fresh p f) (b : Fresh p g) : Fresh p (f-g) := by
  refine of_out fun k x hx => ?_
  rw [Pi.sub_apply, Pi.sub_apply, a.out k hx, b.out k hx, sub_self]

end Fresh

namespace Sync

open Rotate

theorem zero : Sync p (0 : Line τ) where
  turn _ a _ := by
    funext X
    exact a.turn.symm.mat_zero.symm
  beat _ _ _ := rfl

theorem add (a : Sync p f) (b : Sync p g) : Sync p (f+g) where
  turn _ c _ := by
    rw [Pi.add_apply, a.turn, b.turn]
    funext X
    exact (c.turn.symm.mat_add _ _).symm
  beat h _ _ := by rw [Pi.add_apply, Pi.add_apply, a.beat h, b.beat h]

theorem sub (a : Sync p f) (b : Sync p g) : Sync p (f-g) where
  turn _ c _ := by
    rw [Pi.sub_apply, a.turn, b.turn]
    funext X
    simp only [Iso.pull, Iso.unmat, Pi.sub_apply, sub_mul, mul_sub]
  beat h _ _ := by rw [Pi.sub_apply, Pi.sub_apply, a.beat h, b.beat h]

end Sync

/-! ## Stub -/

theorem Symm.stub (a : Symm f) : Symm (stub p f) :=
  fun _ _ => (a ..).smul _

theorem Pair.stub (a : Pair f f') : Pair (stub p f) (stub p f') := by
  intro k x i j
  simp only [Pict.stub, Matrix.smul_apply, Algebra.smul_def, map_mul]
  exact congrArg₂ (· * ·) (KC.conj_ofK _) (a k x i j)

theorem Sync.stub (a : Sync p f) (th : ∀ (b : Sky) X, p.hook (b.turn.pos X) = p.hook X) :
    Sync p (stub p f) where
  turn _ _ _ := by
    funext X
    simp only [Pict.stub, Rotate.Iso.pull, a.turn, th, Rotate.Iso.unmat,
      Matrix.smul_mul, Matrix.mul_smul]
  beat h _ _ := by
    funext X
    simp only [Pict.stub, a.beat h]

theorem price_stub {v} (a : Price v f) (hh : Price 0 p.hook) : Price v (stub p f) := by
  intro k X
  have e := (Price.one.sub (hh X)).smul (a k X)
  rw [zero_add] at e
  exact e

variable [Finite τ]

omit [Finite τ] in
private theorem stub_entry (k X i j) :
    stub p f k X i j = (1 - (p.hook X : KC)) * f k X i j := by
  rw [stub, Matrix.smul_apply, Algebra.smul_def, map_sub, map_one]
  rfl

theorem Width.stub [RawTheory] {w} (a : Width w f)
    (hh : UniformZ w (fun X => (p.hook X : KC))) :
    Width w (stub p f) := by
  refine uniform_matrix.mpr fun i j => ?_
  simp only [Function.uncurry, stub_entry]
  exact (UniformZ.sub (UniformZ.of_const 1) hh.inert).mul (uniform_matrix.mp a i j)

omit [Finite τ] in
theorem Taped.stub [Finite σ] {P : Cloth σ τ} {d : MI σ} {D : Set (MI σ)}
    (a : DSL.Alg D P) (hd : d ∈ D) (hh : Hook p P) (b : Taped P d f) :
    Taped P d (stub p f) := by
  intro i j
  simp only [stub_entry]
  exact a.coeff_mul hd ((a.stable a.down.zero).sub a.one hh) (b i j)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
