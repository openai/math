module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Metric
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Quotient


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol

open Probe Probe.RAb

variable {𝕜 : Type} [RCLike 𝕜] {P : Probe} [P.Saturated]

/-- Flag on a Ban object. -/
structure FlagOn (X : Ban 𝕜 P) where
  A : Ban 𝕜 P
  Y : Ban 𝕜 P
  ι : A ⟶ X
  π : A ⟶ Y
  isometric : Ban.Isometric ι
  ocost_π : ocost π 0 = 0
  fills : Ban.Fills π (1 + ‖(RCLike.I : 𝕜)‖)

namespace FlagOn

variable {X : Ban 𝕜 P} (M : FlagOn X)

instance : Mono M.ι := M.isometric.mono
instance : Epi M.π.hom := M.fills.epi_hom
instance : Epi M.π := (Ban.forget _ _).epi_of_epi_map (show Epi M.π.hom from inferInstance)

end FlagOn

/-- Object of the category of flags. -/
structure FlagBan (𝕜 : Type) [RCLike 𝕜] (P : Probe) [P.Saturated] where
  obj : Ban 𝕜 P
  flag : FlagOn obj

abbrev FlagOn.bundle {X : Ban 𝕜 P} (M : FlagOn X) : FlagBan 𝕜 P :=
  ⟨X, M⟩

namespace FlagBan

variable (X : FlagBan 𝕜 P)

abbrev A := X.flag.A
abbrev Y := X.flag.Y
abbrev ι : X.A ⟶ X.obj := X.flag.ι
abbrev π : X.A ⟶ X.Y := X.flag.π

theorem isometric : Ban.Isometric X.ι := X.flag.isometric

@[simp] theorem ocost_ι : ocost X.ι 0 = 0 := X.isometric.ocost

@[simp] theorem ocost_π : ocost X.π 0 = 0 := X.flag.ocost_π

theorem fills : Ban.Fills X.π (1 + ‖(RCLike.I : 𝕜)‖) := X.flag.fills

def Tight : Prop := Ban.Fills X.π 1

theorem tight_real (X : FlagBan ℝ P) : X.Tight := by simpa [Tight] using X.fills

open Ban Limits

/-- Upper subspace. -/
def hi : X.obj.Space := range X.ι

/-- Lower subspace. -/
def lo : X.obj.Space := (ker X.π).push X.ι

theorem hi_sub : X.hi.sub = imageSubobject X.ι.hom :=
  X.isometric.range_sub

theorem lo_sub : X.lo.sub = (kernelSubobject X.π.hom).push X.ι.hom :=
  X.isometric.push_sub _

@[simp] theorem range_ι : range X.ι = X.hi := rfl

@[simp] theorem pull_lo : X.lo.pull X.ι = ker X.π :=
  X.isometric.pull_push _

theorem lo_hi : X.lo ≤ X.hi :=
  Space.push_le_range _ _

/-- Trivial flag on W: top modulo bottom, identity maps. -/
def trivFlag (W : Ban 𝕜 P) : FlagOn W where
  A := W
  Y := W
  ι := 𝟙 _
  π := 𝟙 _
  isometric := .id W
  ocost_π := ocost_id _ le_rfl
  fills := (Fills.id _).mono (le_add_of_nonneg_right (norm_nonneg _))

@[simp] theorem hi_trivFlag (W : Ban 𝕜 P) :
    (trivFlag W).bundle.hi = ⊤ :=
  range_eq_top_of_epi (𝟙 W)

@[simp] theorem lo_trivFlag (W : Ban 𝕜 P) :
    (trivFlag W).bundle.lo = ⊥ := by
  change (ker (𝟙 W)).push (𝟙 W) = ⊥
  rw [Space.push_id, ker_eq_bot_iff]
  infer_instance

variable {W : Ban 𝕜 P}

theorem fills_one_π (S : W.Space) : Fills S.π 1 := by
  intro _ _ _ h; exact S.quot_le_image (by simpa using h)

/-- Standard presentation of a closed subquotient. -/
def standard (lo hi : W.Space) : FlagOn W where
  A := hi.obj
  Y := (lo.pull hi.ι).quot
  ι := hi.ι
  π := (lo.pull hi.ι).π
  isometric := hi.isometric_ι
  ocost_π := Space.ocost_π _
  fills := (fills_one_π _).mono (le_add_of_nonneg_right (norm_nonneg _))

@[simp] theorem hi_standard (L H : W.Space) : (standard L H).bundle.hi = H :=
  H.range_ι

theorem tight_standard (L H : W.Space) : (standard L H).bundle.Tight :=
  fills_one_π _

theorem lo_standard {L H : W.Space} (h : L ≤ H) : (standard L H).bundle.lo = L := by
  change (ker (L.pull H.ι).π).push H.ι = L
  rw [Space.ker_π]
  exact H.isometric_ι.push_pull (by simpa)

end FlagBan

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
