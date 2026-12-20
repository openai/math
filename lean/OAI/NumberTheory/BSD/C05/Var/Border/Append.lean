module
public import OAI.NumberTheory.BSD.C05.Var.Border.Pair
public import OAI.NumberTheory.BSD.C05.Var.Border.Curve
public import OAI.NumberTheory.BSD.C05.Var.Term

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05.Plot.Lot

open Filter HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage Term
open scoped Matrix Topology

variable {M : MarkAlg} {C : Stage} [C.Tensor] {W : Ground M C} {X : Bundle W}
variable {κ : Bool → Type} [∀ b, Fintype (κ b)] {P : Plot κ} (s : P.Lot)

/-- World on the lot. -/
@[implicit_reducible] def world (A : DWidth s.ax) : World :=
  ⟨.own s.scope, vx ⊥ A⟩

theorem world_valid (A) : (s.world A).Valid s.scope :=
  ⟨(Site.own_via s.scope).on, fun _ => by change Disjoint (⊥ : Face _ ℝ).span _; simp⟩

/-- Term length as a function of width, scaled by multiplier. -/
def mass (U : X.Cut) (A : DWidth s.ax) : ℝ :=
  s.μ * len (U (s.world A))

/-- Mass at center. -/
def center (U : X.Cut) := s.mass U s.B.A

theorem mass_bot (A) : s.mass (⊥ : X.Cut) A = 0 := by
  rw [mass, Pi.bot_apply, Obj.Cut.len_bot, mul_zero]

theorem mass_top (A) : s.mass (⊤ : X.Cut) A = s.μ * (X.obj (s.world A)).vol := rfl

theorem mass_le {U V : X.Cut} (h : U ≤ V) (A) : s.mass U A ≤ s.mass V A :=
  mul_le_mul_of_nonneg_left (len_mono (h _)) s.μ_pos.le

theorem mass_nonneg (U : X.Cut) (A) : 0 ≤ s.mass U A :=
  le_trans (s.mass_bot A).ge (s.mass_le bot_le A)

theorem mass_val (U V : X.Cut) (A) :
    s.mass (U ⊓ V) A + s.mass (U ⊔ V) A = s.mass U A + s.mass V A := by
  simp only [mass, Pi.inf_apply, Pi.sup_apply, ← mul_add, len_val]

theorem center_bot : s.center (⊥ : X.Cut) = 0 := s.mass_bot _

theorem center_le {U V : X.Cut} (h : U ≤ V) : s.center U ≤ s.center V := s.mass_le h _

theorem center_nonneg (U : X.Cut) : 0 ≤ s.center U := s.mass_nonneg U _

theorem center_val (U V : X.Cut) :
    s.center (U ⊓ V) + s.center (U ⊔ V) = s.center U + s.center V := s.mass_val ..

section Profile

variable (U V : X.Cut) (b : Bool) (q : κ b → ℝ) (t : ℝ)

/-- Effective cross column for an appended direction. -/
def cross : s.ax b → ℝ := s.B.C b *ᵥ q

/-- Effective scalar for an appended direction. -/
def tail : ℝ := t + (s.B.D b).quad q

def profile :=
  curve (s.mass U) s.B.A b (s.cross b q) (s.tail b q t)

def intercept :=
  chi (s.mass U) s.B.A b (s.cross b q) (s.tail b q t)

theorem tail_add (r) : s.tail b q (t+r) = s.tail b q t + r := add_right_comm ..

theorem profile_bot : s.profile (⊥ : X.Cut) b q t = 0 := by
  simp [profile, curve, mass_bot]

theorem profile_le {U V : X.Cut} (h : U ≤ V) :
    s.profile U b q t ≤ s.profile V b q t := by
  unfold profile curve
  split
  · exact mul_le_mul_of_nonneg_left (s.mass_le h _) ‹0 < s.tail b q t›.le
  · exact le_rfl

theorem profile_nonneg : 0 ≤ s.profile U b q t :=
  le_trans (s.profile_bot b q t).ge (s.profile_le b q t bot_le)

theorem profile_val :
    s.profile (U ⊓ V) b q t + s.profile (U ⊔ V) b q t =
      s.profile U b q t + s.profile V b q t := by
  unfold profile curve
  split
  · simp only [← mul_add, mass_val]
  · rfl

theorem cross_zero : s.cross b 0 = 0 := Matrix.mulVec_zero _

theorem tail_zero : s.tail b 0 t = t := by simp [tail, Herm.quad_eq]

theorem profile_zero : s.profile U b 0 t = max t 0 * s.center U := by
  rw [profile, cross_zero, tail_zero, curve_flat]; rfl

theorem intercept_zero : s.intercept U b 0 t = t * s.center U := by
  rw [intercept, cross_zero, tail_zero, chi_flat]; rfl

theorem intercept_add (r) :
    s.intercept U b q (t+r) = s.intercept U b q t + r * s.center U := by
  rw [intercept, tail_add, chi_add]; rfl

theorem tendsto_profile (hd : DifferentiableWithinAt ℝ (s.mass U) (Set.Iic s.B.A) s.B.A) :
    Tendsto (fun r => s.profile U b q (t+r) - r * s.center U)
      atTop (𝓝 (s.intercept U b q t)) := by
  simp only [profile, tail_add]
  exact tendsto_curve b _ _ hd

end Profile

variable (ι : Bool → Type) [∀ b, Finite (ι b)]

/-- Site with appended axes. -/
@[implicit_reducible] def site : Site :=
  Site.along s.scope (DInc.inl : DInc s.ax (DSum s.ax ι))

theorem site_via : (s.site ι).Via s.scope DInc.inl := Site.along_via _ _

variable {ι}

theorem site_ok (f : DFace ι) :
    (s.site ι).OK s.scope (f.carry .inr) := by
  refine ⟨(s.site_via ι).on, ?_⟩
  rw [Site.On.inc, (s.site_via ι).emb_on]
  intro b
  apply Disjoint.mono_left ((f b).span_lift_le _)
  have h := (QEmb.id (s.ax b ⊕ ι b)).disjoint_space
  simp only [QEmb.left, QEmb.right, QEmb.id_comp] at h
  exact h.symm

variable (Z : DCols κ ι) (x : Vtx ι)

/-- Append probe columns with face and width. -/
@[implicit_reducible] def apV : Vtx (DSum s.ax ι) :=
  vx (x.face.val.carry .inr) (s.B.append Z x.width)

/-- World appending probe columns. -/
@[implicit_reducible] def ap : World := ⟨s.site ι, s.apV Z x⟩

theorem ap_valid : (s.ap Z x).Valid s.scope := s.site_ok _

theorem face_apV :
    (s.apV Z x).face = ⟨x.face.val.carry .inr, trivial⟩ := rfl

theorem width_apV :
    (s.apV Z x).width = s.B.append Z x.width := rfl

end OAI.NumberTheory.BSD.C05.Plot.Lot
