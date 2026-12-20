module

public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C14.Box.Stretch
public import OAI.NumberTheory.BSD.Central.Point.Tensor
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual Function
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD

theorem BoxStretch.continuous {L M : Type*} [RankLat L] [RankLat M]
    {c : ℝ} {f : L → M} (h : BoxStretch c f) :
    Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c) ?_).continuous
  intro x y
  rw [dist_eq_d1, h.d1_eq, ← dist_eq_d1]
  exact mul_le_mul_of_nonneg_right (le_max_left c 0) dist_nonneg

namespace AC.Point

variable {A : AC} [A.Tensor]
variable (P : A.Point) (B C : A.Bundle)

/-! ## Dual specialization -/

section

@[simp] theorem dspec_bot : P.dspec B ⊥ = ⊥ :=
  congrArg toDual (P.spec_top B)

@[simp] theorem dspec_top : P.dspec B ⊤ = ⊤ :=
  congrArg toDual (P.spec_bot B)

@[gcongr] theorem dspec_mono : Monotone (P.dspec B) :=
  (P.spec_mono B).dual

variable (X Y : B.DCut)

theorem gap_dspec_le :
    gap (P.dspec B X) (P.dspec B Y) ≤ gap X Y := by
  rw [DCut.gap_def, DCut.gap_def X]
  exact P.gap_spec_le B (ofDual Y) (ofDual X)

theorem lipschitz_dspec : LipschitzWith 1 (P.dspec B) := P.lipschitz_spec B

theorem continuous_dspec : Continuous (P.dspec B) := (P.lipschitz_dspec B).continuous

/-- Two cuts specialize together, in dual orientation. -/
def DRigid : Prop := P.Rigid B (ofDual X) (ofDual Y)

theorem drigid_iff_inf :
    P.DRigid B X Y ↔ P.dspec B (X ⊓ Y) = P.dspec B X ⊓ P.dspec B Y :=
  eq_comm

theorem drigid_iff_sup :
    P.DRigid B X Y ↔ P.dspec B (X ⊔ Y) = P.dspec B X ⊔ P.dspec B Y :=
  (P.rigid_iff_inf B (ofDual X) (ofDual Y)).trans eq_comm

theorem drigid_iff_gap :
    P.DRigid B X Y ↔ gap (P.dspec B X) (P.dspec B Y) = gap X Y := by
  rw [DCut.gap_def, DCut.gap_def X, ofDual_dspec, ofDual_dspec, ← P.rigid_iff_gap]
  exact ⟨Rigid.symm, Rigid.symm⟩

variable {P B X Y}

theorem DRigid.inf (h : P.DRigid B X Y) :
    P.dspec B (X ⊓ Y) = P.dspec B X ⊓ P.dspec B Y :=
  (P.drigid_iff_inf ..).mp h

theorem DRigid.sup (h : P.DRigid B X Y) :
    P.dspec B (X ⊔ Y) = P.dspec B X ⊔ P.dspec B Y :=
  (P.drigid_iff_sup ..).mp h

theorem DRigid.symm (h : P.DRigid B X Y) : P.DRigid B Y X :=
  Rigid.symm h

theorem Inherits.drigid {Q : A.Point} (h : Q.Inherits P) (hr : P.DRigid B X Y) :
    Q.DRigid B X Y :=
  h B (ofDual X) (ofDual Y) hr

end

section

variable {B C} (f : B ⟶ᵦ C)

theorem dmap_dspec_le (Y : C.DCut) :
    (P.map f).dmap (P.dspec C Y) ≤ P.dspec B (f.fiber.dmap Y) :=
  P.drespect f le_rfl

theorem dspec_dcomap_le (X : B.DCut) :
    P.dspec C (f.fiber.dcomap X) ≤ (P.map f).dcomap (P.dspec B X) :=
  P.map_spec_le f (ofDual X)

theorem dspec_dker_le : P.dspec C f.fiber.dker ≤ (P.map f).dker :=
  P.range_le_spec f

theorem drange_le_dspec : (P.map f).drange ≤ P.dspec B f.fiber.drange :=
  P.spec_ker_le f

variable {f}

theorem dmap_dspec_epi (hf : Surjective (P.map f)) (Y : C.DCut) :
    (P.map f).dmap (P.dspec C Y) = P.dspec B (f.fiber.dmap Y) :=
  congrArg toDual (P.comap_spec_of_surjective hf (ofDual Y))

theorem dcomap_dspec_monic (hf : Injective (P.map f)) (X : B.DCut) :
    (P.map f).dcomap (P.dspec B X) = P.dspec C (f.fiber.dcomap X) :=
  congrArg toDual (P.map_spec_of_injective hf (ofDual X))

theorem dmap_dspec_iso (e : B ≅ᵦ C) (Y : C.DCut) :
    (P.map e.hom).dmap (P.dspec C Y) = P.dspec B (e.hom.fiber.dmap Y) :=
  P.dmap_dspec_epi (f := e.hom) (P.mapIso e).surjective _

theorem dcomap_dspec_iso (e : B ≅ᵦ C) (X : B.DCut) :
    (P.map e.hom).dcomap (P.dspec B X) = P.dspec C (e.hom.fiber.dcomap X) :=
  P.dcomap_dspec_monic (f := e.hom) (P.mapIso e).injective _

end

/-! ## Lattice and length rules -/

@[gcongr] theorem dbox_mono {U U' : (P.obj B).DCut} {V V' : (P.obj C).DCut}
    (hu : U ≤ U') (hv : V ≤ V') :
    P.dbox B C U V ≤ P.dbox B C U' V' :=
  (P.tensIso B C).hom.dmap_mono (DCut.tens_mono hu hv)

section

variable (U U' : (P.obj B).DCut) (V V' : (P.obj C).DCut)

@[simp] theorem dbox_bot_left : P.dbox B C ⊥ V = ⊥ := by simp [dbox]

@[simp] theorem dbox_bot_right : P.dbox B C U ⊥ = ⊥ := by simp [dbox]

@[simp] theorem dbox_top : P.dbox B C ⊤ ⊤ = ⊤ := by
  rw [dbox, DCut.top_tens_top]
  exact map_top (P.tensIso B C).dmapIso

theorem dbox_inf :
    P.dbox B C (U ⊓ U') (V ⊓ V') =
      P.dbox B C U V ⊓ P.dbox B C U' V' := by
  rw [dbox, DCut.inf_tens_inf]
  exact map_inf (P.tensIso B C).dmapIso _ _

theorem dbox_inf_left :
    P.dbox B C (U ⊓ U') V = P.dbox B C U V ⊓ P.dbox B C U' V := by
  rw [← dbox_inf, inf_idem]

theorem dbox_inf_right :
    P.dbox B C U (V ⊓ V') = P.dbox B C U V ⊓ P.dbox B C U V' := by
  rw [← dbox_inf, inf_idem]

theorem dbox_eq_inf :
    P.dbox B C U V = P.dbox B C U ⊤ ⊓ P.dbox B C ⊤ V := by
  rw [← dbox_inf, inf_top_eq, top_inf_eq]

theorem len_dbox_dspec_left (X : B.DCut) (V : (P.obj C).DCut) :
    len (P.dbox B C (P.dspec B X) V) = len X * len V := by
  rw [dbox, Iso.len_dmap, DCut.len_tens_eq_vol, ofDual_dspec, P.vol_quot_tens,
    Cut.vol_quot, Cut.vol_quot, len_spec, vol_obj, DCut.len_def X, DCut.len_def V]
  rfl

theorem len_dbox_dspec_right (Y : C.DCut) :
    len (P.dbox B C U (P.dspec C Y)) = len U * len Y := by
  rw [dbox, Iso.len_dmap, DCut.len_tens_eq_vol, (braid _ _).vol_eq, ofDual_dspec,
    P.vol_quot_tens, Cut.vol_quot, Cut.vol_quot, len_spec, vol_obj,
    DCut.len_def Y, DCut.len_def U, mul_comm]
  rfl

theorem len_dbox_top_left :
    len (P.dbox B C ⊤ V) = B.rank * len V := by
  rw [← P.dspec_top, len_dbox_dspec_left, DCut.len_top]; rfl

theorem len_dbox_top_right :
    len (P.dbox B C U ⊤) = len U * C.rank := by
  rw [← P.dspec_top, len_dbox_dspec_right, DCut.len_top]; rfl

end

theorem stretch_dbox_dspec_left (X : B.DCut) :
    BoxStretch (len X) (P.dbox B C (P.dspec B X)) :=
  BoxStretch.of_inf_len (P.dbox_inf_right B C _) (P.len_dbox_dspec_left B C X)

theorem stretch_dbox_dspec_right (Y : C.DCut) :
    BoxStretch (len Y) (fun U => P.dbox B C U (P.dspec C Y)) :=
  BoxStretch.of_inf_len (fun _ _ => P.dbox_inf_left ..)
    (fun _ => by rw [len_dbox_dspec_right, mul_comm])

theorem stretch_dbox_top_left :
    BoxStretch B.rank (P.dbox B C ⊤) := by
  have h := P.stretch_dbox_dspec_left B C ⊤
  rw [DCut.len_top, P.dspec_top] at h
  exact h

theorem stretch_dbox_top_right :
    BoxStretch C.rank (fun U => P.dbox B C U ⊤) := by
  have h := P.stretch_dbox_dspec_right B C ⊤
  rw [DCut.len_top, P.dspec_top] at h
  exact h

/-- Cylinder coming from the left factor. -/
def dleft : BoundedLatticeHom (P.obj B).DCut (P.obj (B ⊗ᵦ C)).DCut where
  toFun U := P.dbox B C U ⊤
  map_inf' := (P.stretch_dbox_top_right B C).inf
  map_sup' := (P.stretch_dbox_top_right B C).sup
  map_top' := P.dbox_top ..
  map_bot' := P.dbox_bot_left ..

/-- Cylinder coming from the right factor. -/
def dright : BoundedLatticeHom (P.obj C).DCut (P.obj (B ⊗ᵦ C)).DCut where
  toFun := P.dbox B C ⊤
  map_inf' := (P.stretch_dbox_top_left B C).inf
  map_sup' := (P.stretch_dbox_top_left B C).sup
  map_top' := P.dbox_top ..
  map_bot' := P.dbox_bot_right ..

section

variable (U : (P.obj B).DCut) (V : (P.obj C).DCut)

theorem dleft_apply : P.dleft B C U = P.dbox B C U ⊤ := rfl

theorem dright_apply : P.dright B C V = P.dbox B C ⊤ V := rfl

@[simp] theorem len_dleft : len (P.dleft B C U) = len U * C.rank :=
  P.len_dbox_top_right ..

@[simp] theorem len_dright : len (P.dright B C V) = B.rank * len V :=
  P.len_dbox_top_left ..

@[simp] theorem ofDual_dleft : ofDual (P.dleft B C U) = P.cyl B C (ofDual U) := by
  simp [dleft_apply, dbox, cyl, tensRight_cut]

@[simp] theorem ofDual_dright : ofDual (P.dright B C V) = P.cyl' B C (ofDual V) := by
  simp [dright_apply, dbox, cyl', tensLeft_cut]

theorem stretch_dleft : BoxStretch C.rank (P.dleft B C) :=
  P.stretch_dbox_top_right ..

theorem stretch_dright : BoxStretch B.rank (P.dright B C) :=
  P.stretch_dbox_top_left ..

theorem continuous_dbox : Continuous (Function.uncurry (P.dbox B C)) := by
  have e : Function.uncurry (P.dbox B C) =
      fun uv => P.dleft B C uv.1 ⊓ P.dright B C uv.2 :=
    funext (fun _ => P.dbox_eq_inf ..)
  rw [e]
  exact ((P.stretch_dleft B C).continuous.comp continuous_fst).inf
    ((P.stretch_dright B C).continuous.comp continuous_snd)

end

/-! ## Sums along a rigid pair, with arbitrary spectator -/

section

private theorem sup_of_inf_len {L M : Type*} [ValLat L] [ValLat M] [HeckeWeil.AR.Strict M]
    {f : L → M} (hf : Monotone f) {c : ℝ} (hl : ∀ x, len (f x) = c * len x)
    {x y : L} (hi : f (x ⊓ y) = f x ⊓ f y) :
    f (x ⊔ y) = f x ⊔ f y := by
  symm
  refine eq_of_len_eq (sup_le (hf le_sup_left) (hf le_sup_right)) ?_
  have h := len_val (f x) (f y)
  rw [← hi, hl, hl, hl, ← mul_add, ← len_val, mul_add] at h
  rw [hl]
  exact add_left_cancel h

variable {P B C}

theorem DRigid.dbox_sup_left {X X' : B.DCut} (h : P.DRigid B X X') (V : (P.obj C).DCut) :
    P.dbox B C (P.dspec B (X ⊔ X')) V =
      P.dbox B C (P.dspec B X) V ⊔ P.dbox B C (P.dspec B X') V :=
  sup_of_inf_len (f := fun X => P.dbox B C (P.dspec B X) V) (c := len V)
    (fun _ _ e => P.dbox_mono B C (P.dspec_mono B e) le_rfl)
    (fun _ => by rw [len_dbox_dspec_left, mul_comm])
    (by rw [h.inf, dbox_inf_left])

theorem DRigid.dbox_sup_right {Y Y' : C.DCut} (h : P.DRigid C Y Y') (U : (P.obj B).DCut) :
    P.dbox B C U (P.dspec C (Y ⊔ Y')) =
      P.dbox B C U (P.dspec C Y) ⊔ P.dbox B C U (P.dspec C Y') :=
  sup_of_inf_len (f := fun Y => P.dbox B C U (P.dspec C Y)) (c := len U)
    (fun _ _ e => P.dbox_mono B C le_rfl (P.dspec_mono C e))
    (P.len_dbox_dspec_right B C U)
    (by rw [h.inf, dbox_inf_right])

end

/-! ## Naturality for tensor arrows -/

variable {B C} {B' C' : A.Bundle}
variable (f : P.obj B ⟶ₒ P.obj B') (g : P.obj C ⟶ₒ P.obj C')

section

variable (U : (P.obj B').DCut) (V : (P.obj C').DCut)

theorem dmap_tensHom_dbox_le :
    (P.tensHom f g).dmap (P.dbox B' C' U V) ≤
      P.dbox B C (f.dmap U) (g.dmap V) := by
  rw [dbox, ← Hom.comp_dmap, tensIso_tensHom, Hom.comp_dmap]
  exact Hom.dmap_mono _ (Hom.dmap_tens_le ..)

variable {f g}

theorem dmap_tensHom_dbox_epi (hf : Surjective f) (hg : Surjective g)
    (U : (P.obj B').DCut) (V : (P.obj C').DCut) :
    (P.tensHom f g).dmap (P.dbox B' C' U V) =
      P.dbox B C (f.dmap U) (g.dmap V) := by
  rw [dbox, dbox, ← Hom.comp_dmap, tensIso_tensHom, Hom.comp_dmap,
    Hom.dmap_tens_epi hf hg]

end

theorem dbox_le_dcomap_tensHom (U : (P.obj B).DCut) (V : (P.obj C).DCut) :
    P.dbox B' C' (f.dcomap U) (g.dcomap V) ≤ (P.tensHom f g).dcomap (P.dbox B C U V) := by
  rw [← Hom.dmap_le_iff_le_dcomap]
  exact (P.dmap_tensHom_dbox_le ..).trans
    (P.dbox_mono B C (f.dgc.l_u_le U) (g.dgc.l_u_le V))

private theorem dcomap_eq_iff (U : (P.obj B).DCut) (V : (P.obj C).DCut)
    (U' : (P.obj B').DCut) (V' : (P.obj C').DCut) :
    (P.tensHom f g).dcomap (P.dbox B C U V) = P.dbox B' C' U' V' ↔
      (f ⊗ₕ g).dcomap (U ⊗ᵈ V) = U' ⊗ᵈ V' := by
  have hi : Injective (P.tensIso B' C').hom.dcomap := (P.tensIso B' C').dmapIso.symm.injective
  rw [← hi.eq_iff, dcomap_dbox, ← Hom.comp_dcomap, tensIso_tensHom,
    Hom.comp_dcomap, dcomap_dbox]

theorem dcomap_tensHom_id_dbox_top (C : A.Bundle) (U : (P.obj B).DCut) :
    (P.tensHom f (P.obj C).id).dcomap (P.dbox B C U ⊤) = P.dbox B' C (f.dcomap U) ⊤ :=
  (P.dcomap_eq_iff ..).mpr (f.dcomap_tens_id_tens_top ..)

theorem dcomap_id_tensHom_dbox_top (B : A.Bundle) (V : (P.obj C).DCut) :
    (P.tensHom (P.obj B).id g).dcomap (P.dbox B C ⊤ V) = P.dbox B C' ⊤ (g.dcomap V) :=
  (P.dcomap_eq_iff ..).mpr (g.dcomap_id_tens_top_tens ..)

theorem dker_tensHom_id (C : A.Bundle) :
    (P.tensHom f (P.obj C).id).dker = P.dbox B' C f.dker ⊤ := by
  simpa using P.dcomap_tensHom_id_dbox_top f C ⊥

theorem dker_id_tensHom (B : A.Bundle) :
    (P.tensHom (P.obj B).id g).dker = P.dbox B C' ⊤ g.dker := by
  simpa using P.dcomap_id_tensHom_dbox_top g B ⊥

variable {f g}

theorem dcomap_tensHom_dbox_epi (hf : Surjective f) (hg : Surjective g)
    (U : (P.obj B).DCut) (V : (P.obj C).DCut) :
    (P.tensHom f g).dcomap (P.dbox B C U V) = P.dbox B' C' (f.dcomap U) (g.dcomap V) :=
  (P.dcomap_eq_iff ..).mpr (Hom.dcomap_tens_epi hf hg ..)

variable (f g)

theorem dmap_tensHom_id_dbox_dspec (C : A.Bundle) (U : (P.obj B').DCut) (Y : C.DCut) :
    (P.tensHom f (P.obj C).id).dmap (P.dbox B' C U (P.dspec C Y)) =
      P.dbox B C (f.dmap U) (P.dspec C Y) := by
  refine (P.stretch_dbox_dspec_right B C Y).dmap_eq
    (P.stretch_dbox_dspec_right B' C Y) _ _ (P.dbox_bot_left ..) ?_ _
    (P.dmap_tensHom_dbox_le ..)
  rw [dker_tensHom_id, ← dbox_inf, top_inf_eq, inf_top_eq]

theorem dmap_id_tensHom_dbox_dspec (B : A.Bundle) (X : B.DCut) (V : (P.obj C').DCut) :
    (P.tensHom (P.obj B).id g).dmap (P.dbox B C' (P.dspec B X) V) =
      P.dbox B C (P.dspec B X) (g.dmap V) := by
  refine (P.stretch_dbox_dspec_left B C X).dmap_eq
    (P.stretch_dbox_dspec_left B C' X) _ _ (P.dbox_bot_right ..) ?_ _
    (P.dmap_tensHom_dbox_le ..)
  rw [dker_id_tensHom, ← dbox_inf, top_inf_eq, inf_top_eq]

theorem dmap_tensHom_id_dbox_top (C : A.Bundle) (U : (P.obj B').DCut) :
    (P.tensHom f (P.obj C).id).dmap (P.dbox B' C U ⊤) = P.dbox B C (f.dmap U) ⊤ := by
  simpa using P.dmap_tensHom_id_dbox_dspec f C U ⊤

theorem dmap_id_tensHom_dbox_top (B : A.Bundle) (V : (P.obj C').DCut) :
    (P.tensHom (P.obj B).id g).dmap (P.dbox B C' ⊤ V) = P.dbox B C ⊤ (g.dmap V) := by
  simpa using P.dmap_id_tensHom_dbox_dspec g B ⊤ V

end AC.Point
end OAI.NumberTheory.BSD
