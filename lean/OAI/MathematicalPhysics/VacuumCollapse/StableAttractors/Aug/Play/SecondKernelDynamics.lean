module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelForce
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelEvolution

-- internal

/-!
# Whole-line augmented evolution and unstable projection

We work here at any host (in particular either full or restricted).
See `Dynamics` below for basic spectral and retarded properties.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

public section
noncomputable section

open Kernel Set Filter Topology

variable {c : Source.Config}

/-- Convenience API shared between controller, rank/restriction arguments,
and kernel internals. The grouping as a structure isn't needed mathematically.
It provides a self-contained catalogue here while keeping imports light;
the corresponding individual proofs (and some additional results) are in
`Spectral` and `Evolution`.

Dictionary:

* `act`: advance by one echo on the finite-dimensional unstable space;
* `continued`: extend from that space to a whole-line solution;
* `ret`: respond from zero in the past (input is **lab acceleration**);
* `seamU`: unstable coordinate *at* a seam, not translated back to zero;
* `kick`: increment in this coordinate (vector-space difference from
  the unforced evolution) on **one** echo block;
* `retU`: eventual unstable output, translated back to zero.

In particular `seam` is the recurrent law, `seam_late` says that
`retU` determines all the post-input seams, and `retU_bound`
is continuity with a fixed time support. `During` controls temporal
support only. For longer-time response estimates see `Memory`. -/
structure Dynamics (p : Play c) : Prop where
  finite : FiniteDimensional ℝ p.Unstable
  act (b) : (p.act b).val = p.mono (work c) b.val
  take (x) :
    (p.take x).val =
      ((level c).reality (work c)).reEnd (outerProj (p.mono (work c)) 1 x)
  left (b : p.Unstable) : p.take b.val = b
  commute (x) : p.take (p.mono (work c) x) = p.act (p.take x)
  /-- No unstable observable exhibits nontrivial decay. -/
  observe (T : p.Unstable →ₗ[ℝ] ℝ) (b) :
    Tendsto (fun n : ℕ => T ((p.act ^ n) b)) atTop (𝓝 0) → T b = 0
  /-- Backward growth controlled by arbitrarily slow exponential. -/
  backward : ∀ ε > 0, ∃ M : ℝ, ∀ n : ℕ, ∀ b,
    ‖(p.act.symm ^ n) b‖ ≤ M * Real.exp (ε*n) * ‖b‖
  /-- Every dual eigenvalue has modulus at least one. -/
  eigen (T : p.Unstable →ₗ[ℝ] ℂ) (z) :
    T ≠ 0 → (∀ b, T (p.act b) = z * T b) → 1 ≤ ‖z‖
  /-- Unstable vectors have the upper working regularity. -/
  high (b : p.Unstable) : b.val.val.Has (workHi c)
  continued (b) : p.IsRun 0 (p.continued b)
  continued_state (b) (i : ℤ) :
    p.linState 0 (p.continued b) (i * p.L) = ((p.act ^ i) b).val.val
  continued_echo (b) (i : ℤ) :
    p.Same univ ((p.continued b).shift (i*p.L)) (p.continued ((p.act ^ i) b))
  continued_add (a b) :
    p.Same univ (p.continued (a + b)) (p.continued a + p.continued b)
  continued_smul (r : ℝ) (b) :
    p.Same univ (p.continued (r • b)) (r • p.continued b)
  ret {f} : Retarded c f → p.IsRun (.ofForce f) (p.ret f)
  ret_start {f a} : Retarded c f → During (Ici a) f → p.Same (Iic a) (p.ret f) 0
  ret_congr {f g a} : Retarded c f → Retarded c g →
    EqOn f g (p.lab (Iic a)) → p.Same (Iic a) (p.ret f) (p.ret g)
  ret_unique {f x} : Retarded c f → p.Lin univ (.ofForce f) x →
    (∃ a, p.Same (Iic a) x 0) → p.Same univ (p.ret f) x
  ret_echo {f} : Retarded c f → ∀ i : ℤ,
    p.Same univ ((p.ret f).shift (i*p.L)) (p.ret (ER.shift (i*p.L) f))
  ret_add {f g} : Retarded c f → Retarded c g →
    p.Same univ (p.ret (f + g)) (p.ret f + p.ret g)
  ret_smul {f} : Retarded c f → ∀ r : ℝ,
    p.Same univ (p.ret (r • f)) (r • p.ret f)
  seam {f} : Retarded c f → ∀ i : ℤ,
    p.seamU (p.ret f) (i+1) =
      p.act (p.seamU (p.ret f) i) + p.kick (ER.shift (i*p.L) f)
  kick_block {f x} : Retarded c f →
    p.Lin p.block (.ofForce f) x →
    (p.linSnap 0 x 0).Has (p.slice 0) (work c) →
    p.seamU x 1 = p.act (p.seamU x 0) + p.kick f
  kick_congr {f g} : Retarded c f → Retarded c g →
    EqOn f g (p.lab p.block) → p.kick f = p.kick g
  kick_add {f g} : Retarded c f → Retarded c g → p.kick (f + g) = p.kick f + p.kick g
  kick_smul {f} : Retarded c f → ∀ r : ℝ, p.kick (r • f) = r • p.kick f
  kick_bound : ∃ C : ℝ, ∀ {f M}, CBd (c.r + 1000) f M → ‖p.kick f‖ ≤ C * M
  seam_congr {f g} {i : ℤ} : Retarded c f → Retarded c g →
    EqOn f g (p.lab (Iic (i*p.L))) →
    p.seamU (p.ret f) i = p.seamU (p.ret g) i
  seam_add {f g} : Retarded c f → Retarded c g → ∀ i,
    p.seamU (p.ret (f + g)) i = p.seamU (p.ret f) i + p.seamU (p.ret g) i
  seam_late {f} {i : ℤ} : Retarded c f → During (Iic (i*p.L)) f →
    p.seamU (p.ret f) i = (p.act ^ i) (p.retU f)
  seam_early {f} {i : ℤ} : Retarded c f → During (Ici (i*p.L)) f →
    p.seamU (p.ret f) i = 0
  retU_echo {f} : Transient c f → ∀ i : ℤ,
    p.retU (ER.shift (i*p.L) f) = (p.act ^ i) (p.retU f)
  retU_add {f g} : Transient c f → Transient c g → p.retU (f + g) = p.retU f + p.retU g
  retU_smul {f} : Transient c f → ∀ r : ℝ, p.retU (r • f) = r • p.retU f
  retU_congr {f g} : Transient c f → Transient c g →
    EqOn f g p.domain → p.retU f = p.retU g
  retU_bound (a b : ℝ) : ∃ C : ℝ, ∀ {f M}, CBd (c.r + 1000) f M →
    During (Icc a b) f → ‖p.retU f‖ ≤ C * M

/-- The dynamics at a good host satisfy this API. -/
theorem Host.dynamics [c.Ready] {p : Play c} (h : p.Host) : p.Dynamics := /-impl-/
  {
    observe := fun T b => h.nodecay b T
    continued := fun b => (h.continued_spec b).1
    continued_state := fun b => (h.continued_spec b).2
    finite := h.unstable_finite
    act := h.act_val
    take := h.take_val
    left := h.take_unstable
    commute := h.take_mono
    backward := h.backward
    eigen := h.eigen
    high := h.unstable_has
    continued_echo := h.continued_echo
    continued_add := h.continued_add
    continued_smul := h.continued_smul
    ret := h.ret_run
    ret_start := h.ret_start
    ret_congr := h.ret_congr
    ret_unique := h.ret_unique
    ret_echo := h.ret_echo
    ret_add := h.ret_add
    ret_smul := h.ret_smul
    seam := h.seam
    kick_block := h.kick_block
    kick_congr := h.kick_congr
    kick_add := h.kick_add
    kick_smul := h.kick_smul
    kick_bound := h.kick_bound
    seam_congr := h.seam_congr
    seam_add := h.seam_add
    seam_late := h.seam_late
    seam_early := h.seam_early
    retU_echo := h.retU_echo
    retU_add := h.retU_add
    retU_smul := h.retU_smul
    retU_congr := h.retU_congr
    retU_bound := h.retU_bound
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
