module

public import OAI.NumberTheory.Langlands.BlochKato.Section.GenericScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.RoomAction

/-!
# Specialization covariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

variable {L W : Type} [Lattice W]

structure ShiftLaw (R : Scope L W) (f : L → L) (g : W → W) : Prop where
  good {x} : R.Good x → R.Good (f x)
  sees {u} : R.Sees u → R.Sees (g u)
  height {u} : R.Sees u → R.height (g u) = R.height u
  base (t) : g (R.base t) = R.base t
  slide (u t) : g (R.slide u t) = R.slide (g u) t
  strip (a b x) : g (R.strip a b x) = R.strip a b (f x)
  inf (u v) : g (u ⊓ v) = g u ⊓ g v

def Covariant (R : Scope L W) (G : Type) [SMul G L] [SMul G W] : Prop :=
  ∀ g : G, R.ShiftLaw (g • ·) (g • ·)

theorem Covariant.invariant {R : Scope L W} {G : Type} [SMul G L]
    [Group G] [MulAction G W] (c : R.Covariant G) : R.Invariant G where
  sees_smul g := (c g).sees
  height_smul g := (c g).height
  smul_base g t := by
    have h : g • R.base t = R.base t := (c g).base _
    simp [Same, gapAt, h]
  smul_slide g {u} _ {t} _ := by
    have h : g • R.slide u t = R.slide (g • u) t := (c g).slide ..
    simp [Same, gapAt, h]
  smul_inf g := (c g).inf

end Scope

variable {D : DivSys} {F : Fam D}

namespace FamSym

variable (σ : F.Aut)

theorem totalLaw (d H) (h : ∀ M, H (σ.model M) = H M) :
    (F.totalScope d F.free H).ShiftLaw σ.generic σ.model where
  good := (σ.actual_generic _).mpr
  sees _ := trivial
  height _ := h _
  base t := by simp [Fam.totalScope, Fam.ordinary]
  slide := fun _ _ => σ.twist_model ..
  strip a b x := by simp [Fam.totalScope, Fam.ordinary]
  inf := map_inf σ.model

theorem axisLaw (d i) : (F.axisScope d F.free i).ShiftLaw σ.generic σ.model := by
  have h (M) : F.axisHeight d F.free i (σ.model M) = F.axisHeight d F.free i M := by
    simp [Fam.axisHeight]
  have c := σ.totalLaw d _ h
  refine ⟨c.good, ?_, fun _ => h _, c.base, c.slide, c.strip, c.inf⟩
  have mono {M N} : LeOff d M N → LeOff d (σ.model M) (σ.model N) := by
    rintro ⟨a,ha,e⟩
    exact ⟨a,ha,by rw [← σ.twist_model]; exact σ.model.monotone e⟩
  intro M hm
  change Near d F.free (σ.model M)
  rw [← σ.model_free]
  exact ⟨mono hm.1, mono hm.2⟩

end FamSym

open ArithmeticIntersections.Packet Mark

variable (F) [Scene F]

theorem Fam.axis_ren (d i) : (F.axisScope d F.free i).Covariant Sym :=
  fun g => (F.ren g).axisLaw d i

theorem Fam.axis_gate [Gates F] (d i) : (F.axisScope d F.free i).Covariant Circuit :=
  fun g => (F.gate g).axisLaw d i

end OAI.NumberTheory.Langlands.BlochKato.Section
