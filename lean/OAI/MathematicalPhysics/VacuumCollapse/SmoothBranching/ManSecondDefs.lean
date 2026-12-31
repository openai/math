module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric

/-!
# Second form and constraint expressions

Our signs are as in Za2.1: for a spacelike slice and its **future** unit
normal, the second fundamental form is half the Lie derivative used there,
so equivalently it is *minus* the pairing of the normal with the ambient
covariant second derivatives of the parametrization. We use that sign also
for more general submanifolds; e.g. expansion along a null normal is plus
the trace of `second` with that normal.

We give formulas on coordinate space.
All derivatives in these definitions are ordinary (open-set)
derivatives; as with the curvature formulas, use them where the required
regularity holds. The coordinate matrix of the induced metric uses the
existing `pullback` operation.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section

open scoped Matrix Matrix.Norms.Elementwise

variable {m n : ℕ}

namespace Coord

/-- Hamiltonian constraint: `scalar h + (tr k)^2 - tr(k²)`, raising with `h`. -/
def ham (h k : V n → Mat n n) (x : V n) : ℝ :=
  let A := (h x)⁻¹ * k x
  scalar h x + A.trace ^ 2 - (A * A).trace

/-- Momentum constraint (as covector): divergence minus derivative of trace. -/
def mom (h k : V n → Mat n n) (x : V n) : V n :=
  fun i => ∑ a, ∑ b, (h x)⁻¹ a b *
    (nabla h k x a b i - nabla h k x i a b)

variable (g : V n → Mat n n) (f : V m → V n)

/-- Coordinate covariant derivative along the map `f`. -/
def along (v : V m → V n) (x : V m) (i : Fin m) : V n :=
  pd i v x + christApply g (f x) (pd i f x) (v x)

/-- Coordinate second derivative of map using ambient connection only. -/
def acc (x : V m) (i j : Fin m) : V n :=
  along g f (pd j f) x i

/-- Second form for a normal vector `ν`. -/
def second (x : V m) (ν : V n) : Mat m m :=
  Matrix.of fun i j => -bil (g (f x)) ν (acc g f x i j)

end Coord

end

/-!
## Coordinate API

For proofs see `Man.Second.Assembly` and its imports.
-/

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Filter Coord

namespace Coord

/-- Hypotheses at a spacelike slice used to compute the constraints. -/
structure SpacelikeAt {m : ℕ}
    (g : V (m + 1) → Mat (m + 1) (m + 1)) (f : V m → V (m + 1))
    (ν : V m → V (m + 1)) (h k : V m → Mat m m) (x : V m) : Prop where
  metric : IsMetricAt 2 g (f x)
  cd : ContDiffAt ℝ 3 f x
  cd_normal : ContDiffAt ℝ 1 ν x
  unit : ∀ᶠ y in 𝓝 x, bil (g (f y)) (ν y) (ν y) = -1
  orth : ∀ᶠ y in 𝓝 x, (jacmat f y)ᵀ *ᵥ (g (f y) *ᵥ ν y) = 0
  first : h =ᶠ[𝓝 x] pullback f g
  second_eq : k =ᶠ[𝓝 x] fun y => second g f y (ν y)
  pos : (h x).PosDef

end Coord

class SecondAPI : Prop where
  ham_congr {n : ℕ} {h h' k k' : V n → Mat n n} {x : V n}
      (hh : h =ᶠ[𝓝 x] h') (hk : k =ᶠ[𝓝 x] k') :
      ham h k x = ham h' k' x
  mom_congr {n : ℕ} {h h' k k' : V n → Mat n n} {x : V n}
      (hh : h =ᶠ[𝓝 x] h') (hk : k =ᶠ[𝓝 x] k') :
      mom h k x = mom h' k' x
  ham_comp_add_right {n : ℕ} (h k : V n → Mat n n) (a x : V n) :
      ham (fun y => h (y + a)) (fun y => k (y + a)) x = ham h k (x + a)
  mom_comp_add_right {n : ℕ} (h k : V n → Mat n n) (a x : V n) :
      mom (fun y => h (y + a)) (fun y => k (y + a)) x = mom h k (x + a)

  acc_symm {m n : ℕ} {g : V n → Mat n n} {f : V m → V n} {x : V m}
      (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x)
      (i j : Fin m) :
      acc g f x i j = acc g f x j i
  /-- Curvature commutator along a two- or multi-parameter family. -/
  along_comm {m n : ℕ} {g : V n → Mat n n} {f v : V m → V n} {x : V m}
      (hg : IsMetricAt 2 g (f x)) (hf : ContDiffAt ℝ 2 f x)
      (hv : ContDiffAt ℝ 2 v x) (i j : Fin m) :
      along g f (fun y => along g f v y j) x i -
        along g f (fun y => along g f v y i) x j =
      riemannOp g (f x) (v x) (pd i f x) (pd j f x)
  pd_bil_along {m n : ℕ} {g : V n → Mat n n} {f u v : V m → V n} {x : V m}
      (hg : IsMetricAt 1 g (f x)) (hf : DifferentiableAt ℝ f x)
      (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin m) :
      pd i (fun y => bil (g (f y)) (u y) (v y)) x =
        bil (g (f x)) (along g f u x i) (v x) + bil (g (f x)) (u x) (along g f v x i)

  second_congr {m n : ℕ} {g g' : V n → Mat n n} {f f' : V m → V n} {x : V m}
      (hg : g =ᶠ[𝓝 (f x)] g') (hf : f =ᶠ[𝓝 x] f') :
      second g f x = second g' f' x
  second_symm {m n : ℕ} {g : V n → Mat n n} {f : V m → V n} {x : V m}
      (hg : IsMetricAt 1 g (f x)) (hf : ContDiffAt ℝ 2 f x) (ν : V n) :
      (second g f x ν).IsSymm
  contDiffAt_second {m n : ℕ} {g : V n → Mat n n} {f ν : V m → V n}
      {x : V m} {k : ℕ∞ω}
      (hg : IsMetricAt (k + 1) g (f x)) (hf : ContDiffAt ℝ (k + 1 + 1) f x)
      (hn : ContDiffAt ℝ k ν x) :
      ContDiffAt ℝ k (fun y => second g f y (ν y)) x
  bil_second {m n : ℕ} (g : V n → Mat n n)
      {f : V m → V n} {x : V m} (hf : ContDiffAt ℝ 2 f x)
      (ν : V n) (u v : V m) :
      bil (second g f x ν) u v = -bil (g (f x)) ν
        (fderiv ℝ (fderiv ℝ f) x u v +
          christApply g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v))
  second_precomp {l m n : ℕ} {g : V n → Mat n n} {f : V m → V n}
      {e : V l → V m} {x : V l} {ν : V n}
      (hg : IsMetricAt 1 g (f (e x))) (hf : ContDiffAt ℝ 2 f (e x))
      (he : ContDiffAt ℝ 2 e x)
      (hn : (jacmat f (e x))ᵀ *ᵥ (g (f (e x)) *ᵥ ν) = 0) :
      second g (f ∘ e) x ν = pull (second g f (e x) ν) (jacmat e x)
  second_postcomp {m n : ℕ} {g g' : V n → Mat n n}
      {Φ : V n → V n} {f : V m → V n} {x : V m}
      (hg' : IsMetricAt 1 g' (Φ (f x))) (hf : ContDiffAt ℝ 2 f x)
      (hΦ : ContDiffAt ℝ 2 Φ (f x)) (hd : (jacmat Φ (f x)).det ≠ 0)
      (h : g =ᶠ[𝓝 (f x)] pullback Φ g') (ν : V n) :
      second g' (Φ ∘ f) x (jacmat Φ (f x) *ᵥ ν) = second g f x ν

  /-- Contracted Gauss-Codazzi equations. -/
  gc {m : ℕ} {g : V (m + 1) → Mat (m + 1) (m + 1)}
      {f ν : V m → V (m + 1)} {h k : V m → Mat m m} {x : V m}
      (hs : SpacelikeAt g f ν h k x) :
      ham h k x = 2 * bil (einstein g (f x)) (ν x) (ν x) ∧
      ∀ i, mom h k x i = bil (einstein g (f x)) (ν x) (pd i f x)

  acc_tx {m : ℕ} (g : V (m + 1) → Mat (m + 1) (m + 1)) (t : ℝ) (x : V m) (i j : Fin m) :
      acc g (tx t) x i j = fun a => christ g (tx t x) a i.succ j.succ
  slice_pullback {m : ℕ} (g : V (m + 1) → Mat (m + 1) (m + 1)) (t : ℝ) (x : V m) :
      pullback (tx t) g x = sliceMetric (g (tx t x))
  slice_gc {m : ℕ} {g : V (m + 1) → Mat (m + 1) (m + 1)} {t : ℝ}
      {h k : V m → Mat m m} {x : V m}
      (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
      (hh : ∀ᶠ y in 𝓝 x, h y = sliceMetric (g (tx t y)))
      (hk : ∀ᶠ y in 𝓝 x, k y = second g (tx t) y (sliceNormal (g (tx t y)))) :
      let G := einstein g (tx t x)
      let ν := sliceNormal (g (tx t x))
      ham h k x = 2 * bil G ν ν ∧
      ∀ i, mom h k x i = bil G ν (Pi.single i.succ 1)
  slice_vac_iff {m : ℕ} {g : V (m + 1) → Mat (m + 1) (m + 1)} {t : ℝ}
      {h k : V m → Mat m m} {x : V m}
      (hg : IsMetricAt 2 g (tx t x)) (hs : Sliced (g (tx t x)))
      (hh : ∀ᶠ y in 𝓝 x, h y = sliceMetric (g (tx t y)))
      (hk : ∀ᶠ y in 𝓝 x, k y = second g (tx t) y (sliceNormal (g (tx t y)))) :
      ham h k x = 0 ∧ mom h k x = 0 ↔
      einstein g (tx t x) *ᵥ sliceNormal (g (tx t x)) = 0

namespace Coord
export SecondAPI
  (ham_congr mom_congr ham_comp_add_right mom_comp_add_right acc_symm along_comm
    pd_bil_along second_congr second_symm contDiffAt_second
    bil_second second_precomp second_postcomp gc acc_tx slice_pullback slice_gc slice_vac_iff)
end Coord

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
