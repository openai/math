module

public import OAI.NumberTheory.BSD.C08.RotGerm
public import OAI.NumberTheory.BSD.C08.KernelBase

@[expose] public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.BSD

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} {V : PlaceEnv A pr} {G : PhaseGroup}

namespace Kernel

variable (T : Kernel A G)

def crossGap (w : ℝ) {b c : ℝ} (hcb : c ≤ b) (P Q S : Profile G)
    (s : V.Sample) (z : Z G) : ℝ :=
  s.gap (T.tape w) c
    (s.proj (T.tape w) hcb
      (s.red _ b (T.K w P) ⊓ s.red _ b (T.K w (Q.tr z))))
    (s.red _ c (T.K w S) ⊓ s.red _ c (T.K w (S.tr z)))

structure Good (R : Rot V G) : Prop extends T.Base where
  eqDist : R.EqDist
  cheap (w : ℝ) (P : Profile G) :
    (T.tape w).Cheap (fun n => T.K w (P.tr (Rot.τ n)))
  seed (g : R.Germ) (w : ℝ) (hw : 0 < w) (b c : ℝ) (hc : 0 < c) (hcb : c ≤ b)
    (x y a t u : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : 0 < u)
    (hxy : x < y) (hshort : y - x < 0.54) (hfit : (a + t) * (y - x) < w)
    (hb : Real.exp y * (a + t) < b) (hc' : c < Real.exp x * (a + t - u))
    (U : Set (Z G)) (hm : MeasurableSet U) (hbd : Bornology.IsBounded U)
    (hband : ∀ z ∈ U, z.t ∈ Set.Ioo x y) :
    Tendsto (fun s : V.Sample =>
      T.crossGap w hcb (Profile.box U a) (Profile.box U t) (Profile.box U u)
        s (g.θ⁻¹ * Rot.τ s.n)) g.u (𝓝 0)

end Kernel

/-- A rotation admitting at least one good kernel. -/
class Rot.Rich (R : Rot V G) : Prop extends R.EqDist where
  kernel : ∃ T : Kernel A G, T.Good R

theorem Kernel.Good.rich {T : Kernel A G} {R : Rot V G}
    (h : T.Good R) : R.Rich :=
  { toEqDist := h.eqDist
    kernel := ⟨T, h⟩ }

end OAI.NumberTheory.BSD
