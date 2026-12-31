module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCountable
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Header: construction and complements

An explicit constructor, further consequences, countability reminders.
-/

set_option autoImplicit false
@[expose] public section

open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar Branching.Cyl SmoothBranching.Cyl SmoothBranching.World
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Complement to the strong transfer

No countability assumption needed.
-/

section
open SmoothBranching.Extensions

variable {ι : Type*} {l : Filter ι} {φ : Farm} {s : ι → Shell} {s₀ : Shell}

lemma StrongShell.coarsen (h : StrongShell φ l s s₀) :
    Coarsens l (fun L => StrongShell φ L s s₀) :=
  ((h.same.coarsen.and h.coated.coarsen).and (h.tends.coarsen.and h.tends_f.coarsen)).mono
    fun _ ⟨⟨a,b⟩,c,d⟩ => ⟨a,b,c,d⟩

lemma FaceConvergence.reindex {ι' : Type*} {L : Filter ι'} {f : ι' → ι}
    (h : FaceConvergence φ l s s₀) (hf : Tendsto f L l) :
    FaceConvergence φ L (s ∘ f) s₀ where
  sheet x hx := (h.sheet x hx).reindex hf
  src x hx := (h.src x hx).reindex hf
  sink x hx := (h.sink x hx).reindex hf
  red x hx := (h.red x hx).reindex hf
  rates := h.rates.comp hf
  κ := h.κ.comp hf
  k := h.k.comp hf

end

section
variable [SiteCore]

namespace Header

variable [HeaderStrong] {ι : Type} {l : Filter ι} {φ : Farm} {r : ℝ} {s : ι → Shell} {s₀ : Shell}
    (h : Header φ r s₀) (ht : StrongShell φ l s s₀)
include h ht

lemma strong' : ∀ᶠ i in l, Header φ r (s i) := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  exact (h.strong ht).filter_mono hle

lemma faceConvergence' : FaceConvergence φ l s s₀ := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  exact (h.faceConvergence ht).reindex (tendsto_id'.mpr hle)

end Header

/-! ## Constructor -/

/-- Raw one-sided inputs. Pair with the same on the reversed shell. -/
structure HostSide (φ : Farm) (s : Shell) : Prop where
  base : Base s.g
  base_f : Base s.f
  ma : Damping.Ma (1.0001 / φ.θ.S) s.g
  front : ∃ h src sink κ b k, IFront φ s h src sink κ b k
  track (x) : rad x ≤ φ.rho → PRS.Flight.Track s.f false x

class HeaderIntro : Prop where
  of_front {φ : Farm} {r : ℝ} {s : Shell}
    (farm : φ.Valid) (r_lo : 0.193 ≤ r) (r_hi : r ≤ 0.202) (p_pos : 0 < s.p)
    (coat : Coated φ s) (prism : PrismWard s.g)
    (side : HostSide φ s) (side_rev : HostSide φ s.rev) : Header φ r s
  identify {φ : Farm} {r : ℝ} {s : Shell} : Header φ r s →
    ∀ {h src sink κ b k}, IFront φ s h src sink κ b k →
    s.sheet = h ∧ s.src = src ∧ s.sink = sink ∧ s.κ = κ ∧ (s.rates φ.θ.a).b = b ∧ s.k = k

namespace Header

export HeaderIntro (of_front identify)
end Header

end

/-! ## Sheet steps -/

variable [SiteCore]

class HeaderPast : Prop where
  step_eq {φ : Farm} {r : ℝ} {s : Shell} :
    Header φ r s → s.sheet.step s.i = s.sheet.step s.fi

namespace Header

export HeaderPast (step_eq)
end Header

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
