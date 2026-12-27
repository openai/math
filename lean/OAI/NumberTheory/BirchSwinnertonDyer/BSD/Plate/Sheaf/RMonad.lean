module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RGlobal

/-!
# Monad

Multiplication from the universal property and composite deformation retraction.
No compatibility with pairing asserted for the multiplication.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology
namespace Sheaf

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K L : Type} [CommRing K] [CommRing L] {i j : ℤ}
  {A : Sheaf X} {x : X}
  {A' D D' E : Sheaf X} {B B' : Sheaf Y} {C C' : Sheaf Z}
  {f : CMap Y X} {g : CMap Z Y}

def μ (A : Sheaf X) : A.R.R.Hom A.R :=
  A.box.lift (A.dr.trans A.R.dr) A.id

theorem μ_linear (A : Sheaf X) (K : Type) [CommRing K]
    [∀ x, Module K (A.stalk x)] [A.Linear K] :
    A.μ.Linear K :=
  A.box.lift_semilinear ((A.scalarR K).trans (A.R.scalarR K)) (A.scalarR K)
    (A.id_linear K)

section
variable (A)

@[simp] theorem projR_μ (x b) :
    A.projR x (A.μ.here x b) = A.projR x (A.R.projR x b) :=
  A.box.p_lift _ _ _ _

theorem hR_μ_raw (x b) :
    A.hR x (A.μ x b) = A.μ x (A.R.hR x b + A.R.η x (A.hR x (A.R.projR x b))) :=
  A.box.h_lift _ _ _ _

@[simp] theorem μ_η : ∀ x b, A.μ.here x (A.R.η.here x b) = b := by
  refine A.box.sameUnary A.R (.id X) (fun g => A.μ.good (A.R.η.good g)) (fun g => g) ?_ ?_
  · intro x b; rw [projR_μ,projR_η]
  · intro x r ih b
    rw [hR_μ_raw,DR.hη,projR_η,zero_add]
    exact ih _

@[simp] theorem hR_μ (x b) :
    A.hR x (A.μ.here x b) = A.μ x (A.R.hR x b) + A.hR x (A.R.projR x b) := by
  rw [hR_μ_raw,map_add,μ_η]

@[simp] theorem μ_Rη : ∀ x b, A.μ.here x (A.η.R.here x b) = b := by
  refine A.box.sameUnary A.R (.id X) (fun g => A.μ.good (A.η.R.good g)) (fun g => g) ?_ ?_
  · intro x b; simp
  · intro x r ih b; simp [ih]

@[simp] theorem μ_comp_η : A.μ.comp A.R.η = A.R.id :=
  Map.ext fun x => DG.Hom.ext (A.μ_η x)

@[simp] theorem μ_comp_Rη : A.μ.comp A.η.R = A.R.id :=
  Map.ext fun x => DG.Hom.ext (A.μ_Rη x)

theorem surjective_μ : A.μ.Surjective := fun x b => ⟨_,A.μ_η x b⟩

theorem μ_assoc : ∀ x b, A.μ x (A.R.μ x b) = A.μ x (A.μ.R x b) := by
  refine A.box.sameUnary A.R.R.R (.id X)
    (fun g => A.μ.good (A.R.μ.good g)) (fun g => A.μ.good (A.μ.R.good g)) ?_ ?_
  · intro x b; simp
  · intro x r ih b
    simp [add_assoc,ih]

theorem μ_comp_μ : A.μ.comp A.R.μ = A.μ.comp A.μ.R :=
  Map.ext fun x => DG.Hom.ext (A.μ_assoc x)

end

namespace Map

theorem μ_natural (u : A.Map f B i) :
    ∀ y b, B.μ y (u.R.R y b) = u.R y (A.μ (f y) b) := by
  refine B.box.sameUnary A.R.R f
    (fun g => B.μ.good (u.R.R.good g)) (fun g => u.R.good (A.μ.good g)) ?_ ?_
  · intro y b; simp
  · intro y r ih b; simp [ih]

theorem μ_RR (u : A.Map f B i) :
    B.μ.composeLeft u.R.R = u.R.composeRight A.μ :=
  ext fun y => DG.Hom.ext (u.μ_natural y)

/-- Extension in the monad. -/
@[expose] def extendR (u : A.Map f B.R i) : A.R.Map f B.R i :=
  B.μ.composeLeft u.R

theorem extendR_apply (u : A.Map f B.R i) (y b) :
    u.extendR.getHere y b = B.μ y (u.R y b) := rfl

@[simp] theorem extendR_η (u : A.Map f B.R i) (y b) :
    u.extendR.getHere y (A.η.here (no_index (f y)) b) = u y b := by
  rw [extendR_apply,R_η,μ_η]

@[simp] theorem projR_extendR (u : A.Map f B.R i) (y b) :
    B.projR y (u.extendR.getHere y b) =
      B.projR y (u y (A.projR (f y) b)) := by
  simp [extendR_apply]

@[simp] theorem hR_extendR (u : A.Map f B.R i) (y b) :
    B.hR y (u.extendR.getHere y b) =
      tw i (u.extendR y (A.hR (f y) b)) + B.hR y (u y (A.projR (f y) b)) := by
  simp [extendR_apply]

@[simp] theorem η_extendR : A.η.extendR = A.R.id := A.μ_comp_Rη

@[simp] theorem id_extendR : A.R.id.extendR = A.μ := by ext; simp [extendR_apply]

theorem extendR_compose (v : B.Map g C.R j) (u : A.Map f B i) :
    (v.compose u).extendR = v.extendR.compose u.R := by
  rw [extendR, R_compose]; rfl

@[simp] theorem extendR_unit (u : A.Map f B i) :
    (B.η.composeLeft u).extendR = u.R := by
  ext y a
  simp [extendR_apply]

theorem extendR_natural (v : B.Map g C j) (u : A.Map f B.R i) :
    (v.R.compose u).extendR = v.R.compose u.extendR := by
  ext z a
  rw [extendR,R_compose]
  exact v.μ_natural z (u.R (g z) a)

theorem extendR_extendR (u : A.Map f B.R i) :
    u.extendR.extendR = u.extendR.composeRight A.μ := by
  rw [extendR,extendR,R_composeLeft]
  ext y a
  change B.μ y (B.μ.R y (u.R.R y a)) = B.μ y (u.R y (A.μ _ a))
  rw [← μ_assoc,μ_natural]

theorem extendR_assoc (v : B.Map g C.R j) (u : A.Map f B.R i) :
    (v.extendR.compose u).extendR = v.extendR.compose u.extendR := by
  rw [extendR_compose,extendR_extendR]; rfl

theorem Semilinear.extendR [∀ x, Module K (A.stalk x)] [A.Linear K]
    [∀ y, Module L (B.stalk y)] [B.Linear L]
    {u : A.Map f B.R i} {σ : K →+* L} (hu : u.Semilinear σ) :
    u.extendR.Semilinear σ := by
  intro y r b
  rw [extendR_apply,extendR_apply,hu.R.map_smul,(B.μ_linear L).map_smul]

@[simp] theorem extendR_zero : (0 : A.Map f B.R i).extendR = 0 := by
  ext; simp [extendR_apply]

@[simp] theorem extendR_add (u v : A.Map f B.R i) :
    (u+v).extendR = u.extendR + v.extendR := by ext; simp [extendR_apply]

@[simp] theorem extendR_smul [∀ y, Module K (B.stalk y)] [B.Linear K]
    (r : K) (u : A.Map f B.R i) :
    (r • u).extendR = r • u.extendR := by
  ext
  simp [extendR_apply,(B.μ_linear K).map_smul]

end Map

section
variable (A)

@[simp] theorem μΓ_η (s) : A.μ.Γ (A.R.η.Γ s) = s := Γ.ext fun x => A.μ_η x _
@[simp] theorem μΓ_Rη (s) : A.μ.Γ (A.η.RΓ s) = s := Γ.ext fun x => A.μ_Rη x _

@[simp] theorem μon_η (U) (s) : A.μ.on U (A.R.η.on U s) = s := Γ.ext fun x => A.μ_η x _
@[simp] theorem μon_Rη (U) (s) : A.μ.on U (A.η.Ron U s) = s := Γ.ext fun x => A.μ_Rη x _

variable {A}

theorem Map.μΓ_natural (u : A.Map f B i) (s) :
    B.μ.Γ (u.R.RΓ s) = u.RΓ (A.μ.Γ s) :=
  Γ.ext fun y => u.μ_natural y _

theorem Map.μon_natural (u : A.Map f B i) {U V} (h : Set.MapsTo f V U) (s) :
    B.μ.on V (u.R.RΓOn h s) = u.RΓOn h (A.μ.on U s) :=
  Γ.ext fun y => u.μ_natural y _

end

end Sheaf
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
