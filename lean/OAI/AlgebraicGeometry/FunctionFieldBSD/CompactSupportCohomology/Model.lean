module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Coast
import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Normalization
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Lifting covers to the coast
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast

variable {k : Type} [Field k] {U V : Scheme.{0}}

/-- Model for a finite étale cover, extending over the two points. -/
structure Model (C : Coast k U) (g : V ⟶ U) where
  X : Scheme.{0}
  f : X ⟶ C.P
  i : V ⟶ X
  pb : IsPullback i g f C.j
  [dom : IsDominant i]
  [fin : IsFinite f]
  dim : SmoothOfRelativeDimension 1 (f ≫ C.π)

attribute [instance] Model.dom Model.fin

/-- Lift of a motion via a map on V. -/
structure Sail {C : Coast k U} {g : V ⟶ U} (M : C.Model g)
    {σ : k →+* k} (m : C.Motion σ) where
  main : V ⟶ V
  total : M.X ⟶ M.X
  sq : M.i ≫ total = main ≫ M.i
  main_comm : g ≫ m.main = main ≫ g
  total_comm : M.f ≫ m.total = total ≫ M.f


variable {C : Coast k U} {g : V ⟶ U} (M : C.Model g)
variable {σ : k →+* k} {m : C.Motion σ}

namespace Model

abbrev base := M.f ≫ C.π

instance : IsOpenImmersion M.i :=
  MorphismProperty.of_isPullback M.pb.flip inferInstance

lemma projective (h : IsProjective C.π) : IsProjective M.base := by
  have := IsProjective.isProper C.π
  obtain ⟨L,e⟩ := IsProjective.exists_isAmple C.π
  exact (e.pull_affine M.f).isProjective _

instance : CompactSpace M.X := QuasiCompact.compactSpace_of_compactSpace M.f

lemma affine (h : IsAffine C.P) : IsAffine M.X := isAffine_of_isAffineHom M.f

lemma connected [ConnectedSpace V] : ConnectedSpace M.X := by
  rw [connectedSpace_iff_univ, ← M.i.denseRange.closure_range]
  exact (isConnected_range M.i.continuous).closure

instance : Smooth M.base := (Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp M.dim).1

end Model


variable {M}

lemma Sail.semi (s : Sail M m) : s.total ≫ M.base = M.base ≫ Sp.map σ := by
  rw [Model.base, ← Category.assoc, ← s.total_comm, Category.assoc, m.semi, Category.assoc]

def plain (C : Coast k U) : C.Model (𝟙 _) where
  X := C.P
  f := 𝟙 _
  i := C.j
  pb := .of_vert_isIso ⟨by simp⟩
  dom := by
    have := C.connected
    exact ⟨C.j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  dim := by rw [Category.id_comp]; exact C.dim


def Motion.sail (m : C.Motion σ) : Sail C.plain m where
  main := m.main
  total := m.total
  sq := m.sq
  main_comm := by simp
  total_comm := by simp [plain]

variable (C g) [PerfectField k] [IsFinite g] [Etale g]

lemma model : Nonempty (C.Model g) := by
  obtain ⟨X,i,f,pb,d,fin,dim,-⟩ := cover_model C.π C.dim C.j g
  exact ⟨⟨X,f,i,pb,dim⟩⟩

variable {C g}

lemma Motion.lift (m : C.Motion σ) (v : V ⟶ V) (h : g ≫ m.main = v ≫ g) :
    ∃ (M : C.Model g) (s : Sail M m), s.main = v := by
  obtain ⟨X,i,f,pb,d,fin,dim,llp⟩ := cover_model C.π C.dim C.j g
  obtain ⟨r,r₁,r₂⟩ := llp.lift (show (v ≫ i) ≫ f = i ≫ f ≫ m.total by
    rw [pb.w_assoc, Category.assoc, pb.w, m.sq, ← Category.assoc,
      ← h, Category.assoc])
  exact ⟨⟨X,f,i,pb,dim⟩, ⟨v,r,r₁,h,r₂.symm⟩,rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle.Coast
