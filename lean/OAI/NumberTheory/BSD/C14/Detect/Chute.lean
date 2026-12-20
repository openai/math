module

public import OAI.NumberTheory.BSD.C14.Detect.Packer
public import OAI.NumberTheory.BSD.C14.Detect.Transit
public import OAI.NumberTheory.BSD.C15.Correction.Correction
import OAI.NumberTheory.BSD.C14.Detect.LiftOff
import OAI.NumberTheory.BSD.C14.Dual.Cylinder
import OAI.NumberTheory.BSD.C14.Tape.DMap

/-!
# Transfer via an extra coordinate

Start with the speed conclusion of the peel lemma, for the cut
supported on tor packets over sectors. Tensor with an extra unary
factor, and pack into one packet along the shear row (`ξ`):
repeated triangle was budgeted for this. Then the speed persists to
the desired unary factor by going through a joint epimorphism from
the target shape (zero-auxiliary correction) and then changing
coordinates, splitting and cancelling.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect.Flight
open ShaFiniteness Stage Obj HeckeWeil.AR Mixed Horiz FMat
open scoped HeckeWeil.AR.DualLen

variable {ι : Type} [Fintype ι] (f : Flight ι)
  {X : Case} {S : ArithSys} {F : Mixed.Bank X S}

private lemma bit (i : ι) : WallRow f.Z.z .E (f.p i).z.row :=
  .axis' (by
    rw [Z, f.Z_eq, Shape.sum_z]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp⟩)
    (f.pv i).color_z

private lemma torus : WallRow f.Y.z .E f.tor := by
  rw [tor, ← natCast_zsmul]
  exact (WallRow.axis' (by simp [Y]) f.yv.color_z).zsmul (by exact_mod_cast f.s.M_pos.ne')

private lemma last : WallRow f.extra.z .E f.z.z.row :=
  .axis' (by simp [extra]) f.zv.color_z

private lemma combined (I : Finset ι) : WallRow f.src.z .E (f.coord I) :=
  ⟨f.coord_int I, (f.coord_good I).2, f.coord_ne I⟩

private lemma rotates :
    (f.rest + f.out).Rotates f.target (shearW (f.rest + f.out).z f.z.z f.shift) :=
  .shear f.join_out.valid (f.product_same.trans f.target_same.symm)
    (by rw [f.product_same.1]; exact f.z_mem)
    (by rw [f.zv.color_z]; exact f.offset_int _)
    (by rw [f.product_same.1]; exact (f.offset_good _).2.trans f.rest_sub)
    f.shift_zero f.shear_width

private lemma target_good : f.target.Good :=
  f.rotates.good (f.join_out.good f.rest_good f.out_good)

private lemma subZ : f.Z.z ⊆ (f.Z + f.Y).z := Finset.subset_union_left

private lemma subY : f.Y.z ⊆ (f.Z + f.Y).z := Finset.subset_union_right

private lemma sub : (f.Z + f.Y).z ⊆ f.src.z := Finset.subset_union_left

private lemma subExtra : f.extra.z ⊆ f.src.z := Finset.subset_union_right

variable (p : Port F)
include p

private lemma pack (x : ι → Dyad) {U : (F.obj f.src).DCut}
    (parts : ∀ i, U ≤ F.J f.src (f.p i).z.row (x i) f.chip)
    (tor : U ≤ F.J f.src f.tor (f.site x ∅) f.s.r)
    (z : U ≤ F.J f.src f.z.z.row 0 f.s.h) :
    U ≤ F.J f.src f.ξ 0 f.d := by
  classical
  have loop (I : Finset ι) :
      U ≤ F.J f.src (f.coord I) (f.site x I) (f.depth I) := by
    induction I using Finset.induction with
    | empty =>
        exact (le_inf tor z).trans
          (p.triangle f.src_good.toValid 1 1 (f.torus.mono (f.subY.trans f.sub))
            (f.last.mono f.subExtra) (f.combined ∅)
            (by rw [f.coord_empty, one_smul, one_smul])
            (by rw [smul_zero, add_zero, one_smul])
            f.s.r_pos f.s.h_pos f.depth_empty.ge (f.paid_tor.pair f.paid_z f.r_le f.h_le))
    | insert i I hi ih =>
        exact (le_inf ih (parts i)).trans
          (p.triangle f.src_good.toValid 1 (f.coeff i) (f.combined I)
            ((f.bit i).mono (f.subZ.trans f.sub)) (f.combined _)
            (by rw [f.coord_insert hi, one_smul]) (by rw [f.site_insert x hi, one_smul])
            (f.depth_pos I) f.chip_pos (f.depth_insert hi).ge
            ((f.paid_coord I).pair (f.paid_bit i) (f.depth_le I) (f.chip_le i)))
  rw [← f.site_all x]
  exact (loop Finset.univ).trans (F.J_mono (by exact_mod_cast f.depth_le _))

private lemma pack_sector (x : ι → Dyad)
    {b : (F.obj f.Z).DCut} {k : (F.obj f.Y).DCut}
    (parts : ∀ i, b ≤ F.J f.Z (f.p i).z.row (x i) f.chip)
    (tor : k ≤ F.J f.Y f.tor (-(f.s.M • ∑ i, f.e i • x i)) f.s.r) :
    (F.split (f.Z + f.Y) f.extra f.src).fiber.dmap
        ((F.split f.Z f.Y _).fiber.dmap (b ⊗ᵈ k) ⊗ᵈ F.J f.extra f.z.z.row 0 f.s.h)
      ≤ F.J f.src f.ξ 0 f.d := by
  apply f.pack p x
  · intro i
    rw [p.left f.join_src ((f.bit i).mono f.subZ), p.left f.join_ZY (f.bit i)]
    exact Hom.dmap_mono _ (DCut.tens_mono
      (Hom.dmap_mono _ (DCut.tens_mono (parts i) le_top)) le_top)
  · rw [p.left f.join_src (f.torus.mono f.subY), p.right f.join_ZY f.torus, f.site_empty]
    exact Hom.dmap_mono _ (DCut.tens_mono
      (Hom.dmap_mono _ (DCut.tens_mono le_top tor)) le_top)
  · rw [p.right f.join_src f.last]
    exact Hom.dmap_mono _ (DCut.tens_mono le_top le_rfl)

variable {v : S.A.Place} {T r s : ℝ}

section
variable [SplitAPI] [Correction] [TorsAPI] [RotateAPI]

/-- From source speed with all-packet target, descend to output speed. -/
private lemma descend (label : f.SameLabel X) (hv : v.n = 1) (neutral : (F.obj f.rest).Neutral)
    (h : Fast v T r (F.obj f.src) (F.J f.src f.ξ 0 f.d)) :
    Fast v T r (F.obj f.out) (F.J f.out f.z.z.row 0 f.d) := by
  have m : Fast v T r (F.obj f.target) (F.J f.target f.ξ 0 f.d) := by
    obtain ⟨_,_,g,epi,pres⟩ := F.exists_correction f.target_good f.src_good.toValid
      f.target_same f.residual_good (mul_nonneg (by decide) f.w_pos.le)
      (f.correction_zero label) f.target_le
    exact h.joint hv g epi (fun i => (pres i).dmap_J (f.combined _))
  have w : WallRow f.out.z .E f.z.z.row := f.last
  have back : Fast v T r (F.obj (f.rest + f.out))
      (F.J (f.rest + f.out) f.z.z.row 0 f.d) := by
    apply m.iso hv (F.rotateIso f.rotates)
    have e := p.rotate f.rotates (w.mono Finset.subset_union_right) 0 f.d
    rw [f.shear_z (f.product_same.1.symm ▸ f.z_mem)] at e
    exact e.le
  apply Fast.cancel _ hv neutral
  apply back.iso hv (F.splitIso f.join_out).symm
  rw [p.right f.join_out w, ← F.splitIso_fiber_hom f.join_out, AC.Bundle.Iso.symm_fiber,
    ← Iso.dcomap_eq, Iso.dcomap_dmap]

variable [AC.BarePlace.EvalGap]

/-- Transfer the speed conclusion of the peeling. `k` are tor packets or
subcuts thereof; sectors indexed by `κ`. Only additional speed cost
is the extra-coordinate origin packet fee rate. -/
public theorem transfer
    (label : f.SameLabel X) (hv : v.n = 1) (neutral : (F.obj f.rest).Neutral)
    {κ : Type} {b : κ → (F.obj f.Z).DCut} {k : κ → (F.obj f.Y).DCut}
    (x : κ → ι → Dyad)
    (parts : ∀ j i, b j ≤ F.J f.Z (f.p i).z.row (x j i) f.chip)
    (tor : ∀ j, k j ≤ F.J f.Y f.tor (-(f.s.M • ∑ i, f.e i • x j i)) f.s.r)
    (small :
      let e := F.J f.extra f.z.z.row 0 f.s.h
      (F.obj f.extra).DGood e ∧ (F.obj f.extra).fee e ≤ s * len e ∧ 0 < len e)
    (h : Fast v T r (F.obj f.Z ⊗ᵦ F.obj f.Y) (bind b k)) :
    Fast v T (r+s) (F.obj f.out) (F.J f.out f.z.z.row 0 f.d) := by
  apply f.descend p label hv neutral
  have h1 := h.iso hv (F.splitIso f.join_ZY) le_rfl
  have h2 := h1.tens small.1 small.2.1 small.2.2
  apply h2.iso hv (F.splitIso f.join_src)
  rw [bind, Hom.dmap_iSup, DCut.iSup_tens, Hom.dmap_iSup]
  exact iSup_le fun j => f.pack_sector p (x j) (parts j) (tor j)

end

end OAI.NumberTheory.BSD.C14.Detect.Flight
