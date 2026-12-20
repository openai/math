module

public import OAI.NumberTheory.BSD.C14.Box.PlaceDefs
public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C03.Place.Tensor
import OAI.NumberTheory.BSD.C14.Dual.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Local dual boxes

For monoidal bare places. Here we give formal properties, in particular
prefix compatibility. Lengths and specialization require more work and
are deferred.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OrderDual Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC} [A.Tensor] (v : A.BarePlace) [v.IsMonoidal]
variable (t : ℝ) (B D : A.Bundle)

/-! ## Extension of boxes -/

private theorem drange_iso_comp {C : Stage} {X Y Z : C.Obj}
    (f : X ⟶ₒ Y) (e : Y ≅ₒ Z) :
    (e.hom ∘ₒ f).drange = f.drange := by
  rw [← Hom.dmap_top, Hom.comp_dmap, Hom.dmap_top,
    Hom.drange_eq_top.mpr e.surjective_dapply, Hom.dmap_top]

theorem dextend_top_tensor :
    v.dextend t (B ⊗ᵦ D) ⊤ = v.dextend t B ⊤ ⊗ᵈ v.dextend t D ⊤ := by
  rw [dextend_top, dextend_top, dextend_top]
  have h := congrArg Hom.drange (v.redTens_comp_proj t B.obj D.obj)
  rw [drange_iso_comp, Hom.drange_tens_epi (v.proj_surjective t _) (v.proj_surjective t _)] at h
  exact h

theorem dextend_top_tensor_left :
    v.dextend t (B ⊗ᵦ D) ⊤ = v.dextend t B ⊤ ⊗ᵈ ⊤ := by
  rw [dextend_top, dextend_top]
  have h := congrArg Hom.drange (v.redLeft_comp_proj t B.obj D.obj)
  rw [drange_iso_comp, Hom.drange_tens_epi (v.proj_surjective t _)
    (show Surjective D.obj.id from fun x => ⟨x, rfl⟩)] at h
  exact h

theorem dextend_top_tensor_right :
    v.dextend t (B ⊗ᵦ D) ⊤ = ⊤ ⊗ᵈ v.dextend t D ⊤ := by
  rw [dextend_top, dextend_top]
  have h := congrArg Hom.drange (v.redRight_comp_proj t B.obj D.obj)
  rw [drange_iso_comp, Hom.drange_tens_epi
    (show Surjective B.obj.id from fun x => ⟨x, rfl⟩) (v.proj_surjective t _)] at h
  exact h

section

variable (U U' : (v.RL t B).DCut) (V V' : (v.RL t D).DCut)

theorem dextend_dbox :
    v.dextend t (B ⊗ᵦ D) (v.dbox t B D U V) =
      v.dextend t B U ⊗ᵈ v.dextend t D V := by
  rw [dbox, dextend_dcontract, dextend_top_tensor]
  exact inf_eq_right.mpr (DCut.tens_mono (v.dextend_mono t B le_top) (v.dextend_mono t D le_top))

theorem dextend_dbox_contract_right (Y : D.obj.DCut) :
    v.dextend t (B ⊗ᵦ D) (v.dbox t B D U (v.dcontract t D Y)) =
      v.dextend t B U ⊗ᵈ Y := by
  have h : v.dextend t B U ⊗ᵈ Y ≤ v.dextend t (B ⊗ᵦ D) ⊤ := by
    rw [dextend_top_tensor_left]
    exact DCut.tens_mono (v.dextend_mono t B le_top) le_top
  rw [dextend_top_tensor_right] at h
  rw [dextend_dbox, dextend_dcontract]
  simpa only [← DCut.inf_tens_inf, top_inf_eq] using inf_eq_right.mpr h

theorem dextend_dbox_contract_left (X : B.obj.DCut) :
    v.dextend t (B ⊗ᵦ D) (v.dbox t B D (v.dcontract t B X) V) =
      X ⊗ᵈ v.dextend t D V := by
  have h : X ⊗ᵈ v.dextend t D V ≤ v.dextend t (B ⊗ᵦ D) ⊤ := by
    rw [dextend_top_tensor_right]
    exact DCut.tens_mono le_top (v.dextend_mono t D le_top)
  rw [dextend_top_tensor_left] at h
  rw [dextend_dbox, dextend_dcontract]
  simpa only [← DCut.inf_tens_inf, top_inf_eq] using inf_eq_right.mpr h

theorem dextend_dbox_top_left :
    v.dextend t (B ⊗ᵦ D) (v.dbox t B D ⊤ V) = ⊤ ⊗ᵈ v.dextend t D V := by
  rw [← dextend_dbox_contract_left, dcontract_top]

theorem dextend_dbox_top_right :
    v.dextend t (B ⊗ᵦ D) (v.dbox t B D U ⊤) = v.dextend t B U ⊗ᵈ ⊤ := by
  rw [← dextend_dbox_contract_right, dcontract_top]

theorem dcontract_tens (X : B.obj.DCut) (Y : D.obj.DCut) :
    v.dcontract t (B ⊗ᵦ D) (X ⊗ᵈ Y) =
      v.dbox t B D (v.dcontract t B X) (v.dcontract t D Y) := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dbox, dextend_dcontract, dextend_dcontract, dextend_dcontract,
    DCut.inf_tens_inf, dextend_top_tensor]

/-! ## Lattice -/

@[simp] theorem dbox_bot_left : v.dbox t B D ⊥ V = ⊥ := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  simp [dextend_dbox]

@[simp] theorem dbox_bot_right : v.dbox t B D U ⊥ = ⊥ := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  simp [dextend_dbox]

@[simp] theorem dbox_top : v.dbox t B D ⊤ ⊤ = ⊤ := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dbox, dextend_top_tensor]

theorem dbox_inf :
    v.dbox t B D (U ⊓ U') (V ⊓ V') =
      v.dbox t B D U V ⊓ v.dbox t B D U' V' := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  simp only [dextend_inf, dextend_dbox, DCut.inf_tens_inf]

theorem dbox_inf_left :
    v.dbox t B D (U ⊓ U') V = v.dbox t B D U V ⊓ v.dbox t B D U' V := by
  rw [← dbox_inf, inf_idem]

theorem dbox_inf_right :
    v.dbox t B D U (V ⊓ V') = v.dbox t B D U V ⊓ v.dbox t B D U V' := by
  rw [← dbox_inf, inf_idem]

theorem dbox_eq_inf :
    v.dbox t B D U V = v.dbox t B D U ⊤ ⊓ v.dbox t B D ⊤ V := by
  rw [← dbox_inf, inf_top_eq, top_inf_eq]

variable {U U' V V'}

@[gcongr] theorem dbox_mono (hu : U ≤ U') (hv : V ≤ V') :
    v.dbox t B D U V ≤ v.dbox t B D U' V' := by
  rw [← inf_eq_left, ← dbox_inf, inf_eq_left.mpr hu, inf_eq_left.mpr hv]

end

/-! ## Changing duration -/

section

variable {s t : ℝ} (h : s ≤ t) (B D : A.Bundle)

theorem dmap_shorter_dbox (U : (v.RL s B).DCut) (V : (v.RL s D).DCut) :
    (v.shorterL h (B ⊗ᵦ D).obj).dmap (v.dbox s B D U V) =
      v.dbox t B D ((v.shorterL h B.obj).dmap U) ((v.shorterL h D.obj).dmap V) := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dmap_shorter, dextend_dbox, dextend_dbox,
    dextend_dmap_shorter, dextend_dmap_shorter]

omit [A.Tensor] [v.IsMonoidal] in
theorem dcomap_shorter_dcontract (X : B.obj.DCut) :
    (v.shorterL h B.obj).dcomap (v.dcontract t B X) = v.dcontract s B X := by
  refine eq_of_forall_le_iff (fun U => ?_)
  rw [← Hom.dmap_le_iff_le_dcomap, ← v.dextend_gc, ← v.dextend_gc, dextend_dmap_shorter]

omit [A.Tensor] [v.IsMonoidal] in
theorem dcontract_dextend_shorter (U : (v.RL t B).DCut) :
    v.dcontract s B (v.dextend t B U) = (v.shorterL h B.obj).dcomap U := by
  rw [← dcomap_shorter_dcontract v h, dcontract_dextend]

theorem dcomap_shorter_dbox (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) :
    (v.shorterL h (B ⊗ᵦ D).obj).dcomap (v.dbox t B D U V) =
      v.dbox s B D ((v.shorterL h B.obj).dcomap U) ((v.shorterL h D.obj).dcomap V) := by
  simp only [← dcontract_dextend_shorter v h, dextend_dbox, dcontract_tens]

/-- Prefix rule: with one prefix side, the box can be computed entirely
at the shorter duration. -/
theorem dbox_dmap_shorter_left (U : (v.RL s B).DCut) (V : (v.RL t D).DCut) :
    v.dbox t B D ((v.shorterL h B.obj).dmap U) V =
      (v.shorterL h (B ⊗ᵦ D).obj).dmap
        (v.dbox s B D U ((v.shorterL h D.obj).dcomap V)) := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dbox, dextend_dmap_shorter, dextend_dmap_shorter,
    ← dcontract_dextend_shorter v h, dextend_dbox_contract_right]

theorem dbox_dmap_shorter_right (U : (v.RL t B).DCut) (V : (v.RL s D).DCut) :
    v.dbox t B D U ((v.shorterL h D.obj).dmap V) =
      (v.shorterL h (B ⊗ᵦ D).obj).dmap
        (v.dbox s B D ((v.shorterL h B.obj).dcomap U) V) := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dbox, dextend_dmap_shorter, dextend_dmap_shorter,
    ← dcontract_dextend_shorter v h, dextend_dbox_contract_left]

end

/-! ## Unwrapped form and cylinders -/

theorem dbox_wrap (U : (v.R t B).DCut) (V : (v.R t D).DCut) :
    v.dbox t B D (v.dwrapR t B U) (v.dwrapR t D V) =
      v.dwrapR t (B ⊗ᵦ D) ((v.redTens t B.obj D.obj).hom.dmap (U ⊗ᵈ V)) := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [dextend_dbox]
  have he (B : A.Bundle) (U : (v.R t B).DCut) :
      v.dextend t B (v.dwrapR t B U) = (v.proj t B.obj).dmap U := rfl
  rw [he, he, he]
  rw [← Hom.comp_dmap, ← Hom.dmap_tens_epi (v.proj_surjective t _) (v.proj_surjective t _),
    ← redTens_comp_proj]
  rfl

theorem dbox_top_right_wrap (U : (v.R t B).DCut) :
    v.dbox t B D (v.dwrapR t B U) ⊤ =
      v.dwrapR t (B ⊗ᵦ D) (toDual (v.cyl t B D (ofDual U))) := by
  rw [← v.dcontract_dextend t B (v.dwrapR t B U), ← v.dcontract_top t D,
    ← dcontract_tens, cyl]
  rw [tensRight_cut]
  rw [← DCut.cross_bot]
  rfl

theorem dbox_top_left_wrap (V : (v.R t D).DCut) :
    v.dbox t B D ⊤ (v.dwrapR t D V) =
      v.dwrapR t (B ⊗ᵦ D) (toDual (v.cyl' t B D (ofDual V))) := by
  rw [← v.dcontract_dextend t D (v.dwrapR t D V), ← v.dcontract_top t B,
    ← dcontract_tens, cyl']
  rw [tensLeft_cut]
  rw [← DCut.bot_cross]
  rfl

/-! ## Naturality for reduction of tensor arrows -/

section

variable (B' D' : A.Bundle) (f : B.obj ⟶ₒ B'.obj) (g : D.obj ⟶ₒ D'.obj)

theorem dmap_red_tens_dbox_le (U : (v.RL t B').DCut) (V : (v.RL t D').DCut) :
    ((v.redL t).map (f ⊗ₕ g)).dmap (v.dbox t B' D' U V) ≤
      v.dbox t B D (((v.redL t).map f).dmap U) (((v.redL t).map g).dmap V) := by
  apply (v.dextend_le_dextend t (B ⊗ᵦ D)).mp
  rw [v.dextend_dmap t (B ⊗ᵦ D) (B' ⊗ᵦ D'), dextend_dbox, dextend_dbox,
    v.dextend_dmap t B B', v.dextend_dmap t D D']
  exact Hom.dmap_tens_le ..

theorem dbox_le_dcomap_red_tens (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) :
    v.dbox t B' D' (((v.redL t).map f).dcomap U) (((v.redL t).map g).dcomap V) ≤
      ((v.redL t).map (f ⊗ₕ g)).dcomap (v.dbox t B D U V) := by
  rw [← Hom.dmap_le_iff_le_dcomap]
  exact (v.dmap_red_tens_dbox_le t B D B' D' f g ..).trans
    (v.dbox_mono t B D (Hom.dgc _ |>.l_u_le U) (Hom.dgc _ |>.l_u_le V))

theorem dcomap_red_tens_id_dbox_top (U : (v.RL t B).DCut) :
    ((v.redL t).map (f ⊗ₕ D.obj.id)).dcomap (v.dbox t B D U ⊤) =
      v.dbox t B' D (((v.redL t).map f).dcomap U) ⊤ := by
  rw [← v.dcontract_dextend t B U, ← v.dcontract_top t D,
    ← v.dcontract_dcomap t B B', ← dcontract_tens, ← dcontract_tens,
    ← v.dcontract_dcomap t (B ⊗ᵦ D) (B' ⊗ᵦ D), Hom.dcomap_tens_id_tens_top]

theorem dcomap_red_id_tens_dbox_top (V : (v.RL t D).DCut) :
    ((v.redL t).map (B.obj.id ⊗ₕ g)).dcomap (v.dbox t B D ⊤ V) =
      v.dbox t B D' ⊤ (((v.redL t).map g).dcomap V) := by
  rw [← v.dcontract_dextend t D V, ← v.dcontract_top t B,
    ← v.dcontract_dcomap t D D', ← dcontract_tens, ← dcontract_tens,
    ← v.dcontract_dcomap t (B ⊗ᵦ D) (B ⊗ᵦ D'), Hom.dcomap_id_tens_top_tens]

theorem dker_red_tens_id :
    ((v.redL t).map (f ⊗ₕ D.obj.id)).dker =
      v.dbox t B' D ((v.redL t).map f).dker ⊤ := by
  simpa using v.dcomap_red_tens_id_dbox_top t B D B' f ⊥

theorem dker_red_id_tens :
    ((v.redL t).map (B.obj.id ⊗ₕ g)).dker =
      v.dbox t B D' ⊤ ((v.redL t).map g).dker := by
  simpa using v.dcomap_red_id_tens_dbox_top t B D D' g ⊥

end

/-! ## Coherence -/

variable (E : A.Bundle)
variable (U : (v.RL t B).DCut) (V : (v.RL t D).DCut) (W : (v.RL t E).DCut)

theorem dbox_braid :
    ((v.redL t).map (B.obj.braid D.obj).hom).dmap (v.dbox t D B V U) =
      v.dbox t B D U V := by
  apply v.dextend_injective t (B ⊗ᵦ D)
  rw [v.dextend_dmap t (B ⊗ᵦ D) (D ⊗ᵦ B), dextend_dbox, dextend_dbox]
  exact dmap_braid_tens ..

theorem dbox_assoc :
    ((v.redL t).map (B.obj.assoc D.obj E.obj).hom).dmap
        (v.dbox t B (D ⊗ᵦ E) U (v.dbox t D E V W)) =
      v.dbox t (B ⊗ᵦ D) E (v.dbox t B D U V) W := by
  apply v.dextend_injective t ((B ⊗ᵦ D) ⊗ᵦ E)
  rw [v.dextend_dmap t ((B ⊗ᵦ D) ⊗ᵦ E) (B ⊗ᵦ D ⊗ᵦ E)]
  simp only [dextend_dbox]
  exact dmap_assoc_tens ..

theorem dbox_unitLeft :
    ((v.redL t).map B.obj.unitLeft.hom).dmap U = v.dbox t A.unit B ⊤ U := by
  apply v.dextend_injective t (A.unit ⊗ᵦ B)
  rw [v.dextend_dmap t (A.unit ⊗ᵦ B) B, dextend_dbox_top_left]
  exact dmap_unitLeft_tens ..

theorem dbox_unitRight :
    ((v.redL t).map B.obj.unitRight.hom).dmap U = v.dbox t B A.unit U ⊤ := by
  apply v.dextend_injective t (B ⊗ᵦ A.unit)
  rw [v.dextend_dmap t (B ⊗ᵦ A.unit) B, dextend_dbox_top_right]
  exact dmap_unitRight_tens ..

end OAI.NumberTheory.BSD.AC.BarePlace
