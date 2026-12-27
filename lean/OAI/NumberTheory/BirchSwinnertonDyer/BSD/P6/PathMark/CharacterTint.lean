module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Threads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Paint.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Affine

/-!
Character on vertical homology for connected base.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark

open BSD.Plate Dia Character

variable {S T : QP ℚ} {r s : ℕ} {d e : ℤ}

open Paint
variable {C C' : Type 1} [Category.{0} C] [Category.{0} C']

namespace VRep

@[instance_reducible]
def unzip (F : VRep (still C S)) : C ⥤ VB S where
  obj i := F.obj i
  map f := F.arrow f
  map_id i := F.map_id i _
  map_comp f g := F.map_comp f g (𝟙 _) _ _ rfl rfl

variable {F H : VRep (still C S)}

def unzipIso (e : F.unzip ≅ H.unzip) : F ≅ H :=
  ofArrows _ _ (fun i => Iso.app e i) (fun f => e.hom.naturality f)

variable (F H)

theorem unzip_prod :
    (F.prod H).unzip = (F.unzip.prod' H.unzip) ⋙ VB.prodF S := rfl

theorem unzip_tensor :
    (F.tensor H).unzip = (F.unzip.prod' H.unzip) ⋙ VB.tensorF S := rfl

theorem unzip_pull (u : T ⟶ S) :
    (F.pull ((Functor.const C).map u)).unzip = F.unzip ⋙ VB.pulling u :=
  Functor.hext (fun _ => rfl)
    (fun _ _ f => heq_of_eq (F.map_pull f u (𝟙 _) (𝟙 _) rfl).symm)

end VRep

variable [ConnectedSpace S.space.scheme.left] [ConnectedSpace T.space.scheme.left]

theorem VB.Rank.same_tint {A : VB S} (h : A.Rank r) (k : A.Rank s) : r = s := by
  let : GoodBase ℚ := .of_field (algebraMap ℚ ℂ)
  obtain ⟨x,_⟩ := Common.Sch.All.surjective_support (Classical.ofNonempty : S.space.scheme.left)
  exact (h x).symm.trans (k x)

theorem VRep.Rank.dress_unzip {F H : VRep (still C S)} (g : F.Rank r) (h : H.Rank s)
    (e : F.unzip ≅ H.unzip) (p : C) (x : V C d) :
    g.dress x = h.dress x := by
  obtain rfl := VB.Rank.same_tint (S := S) ((g p).iso (e.app p)) (h p)
  exact g.dress_iso h (unzipIso e) x


namespace Character

attribute [local instance_reducible] dine

omit [ConnectedSpace S.space.scheme.left] in
@[instance_reducible]
def banquet (A : VB S) : VRep (still (Table A) S) :=
  VRep.system (dine A) (fun _ => inferInstance)

noncomputable def size (A : VB S) := A.exists_rank.choose

theorem banquet_rank (A : VB S) : (banquet A).Rank (size A) :=
  fun _ => A.exists_rank.choose_spec

theorem tinted (S : QP ℚ) [ConnectedSpace S.space.scheme.left] (d : ℤ) :
    ∃ f : V (VB S) d →ₗ[ℚ] M (of S) M.point,
      ∀ A x, f (run (dine A) x) = (banquet_rank A).dress x := by
  apply table_glue
  intro A B e x
  rw [← (banquet_rank B).dress_pre]
  exact VRep.Rank.dress_unzip _ _ (dine_conjIso e).symm .seat x

/-- Character on vertical homology, connected base. -/
def tint : V (VB S) d →ₗ[ℚ] M (of S) M.point :=
  (tinted S d).choose

theorem tint_dine (A : VB S) (x : V (Table A) d) :
    tint (run (dine A) x) = (banquet_rank A).dress x :=
  (tinted S d).choose_spec A x

theorem tint_deg (x : V (VB S) d) : (tint x).KDeg d := by
  induction x using table_ind with
  | seat => rw [tint_dine]; exact VRep.Rank.dress_deg ..
  | zero => rw [map_zero]; exact .zero
  | add _ _ h k => rw [map_add]; exact h.add k

theorem tint_unzip {F : VRep (still C S)} (g : F.Rank r) (x : V C d) :
    tint (run F.unzip x) = g.dress x := by
  induction x using table_ind with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | seat A x =>
    obtain ⟨L,h⟩ := dine_lift (X := F.unzip.obj A) (dine A ⋙ F.unzip) (fun _ => rfl)
    rw [run_run,← h,← run_run,tint_dine,← g.dress_pre,
      ← (banquet_rank _).dress_pre]
    exact VRep.Rank.dress_unzip _ _ (eqToIso h) .seat x

theorem tint_pull (u : T ⟶ S) (x : V (VB S) d) :
    tint (run (VB.pulling u) x) = M.of u ≫ᵐ tint x := by
  induction x using table_ind with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | seat A x =>
    rw [run_run,tint_dine,← (banquet_rank A).dress_pull,
      ← tint_unzip,VRep.unzip_pull]; rfl

theorem tint_tensor (x : V (VB S) d) (y : V (VB S) e) :
    tint (run (VB.tensorF S) (outer x y)) = (tint x).cup (tint y) := by
  induction x using table_ind with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | seat A x =>
    induction y using table_ind with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | seat B y =>
      rw [outer_run,run_run,tint_dine,tint_dine,
        ← (banquet_rank A).dress_tensor (banquet_rank B),← tint_unzip,
        VRep.unzip_tensor]
      rfl

theorem tint_prod (x : V (VB S × VB S) d) :
    tint (run (VB.prodF S) x) =
      tint (run (CategoryTheory.Prod.fst _ _) x) +
      tint (run (CategoryTheory.Prod.snd _ _) x) := by
  induction x using table_ind with
  | zero => simp
  | add _ _ h k => simpa only [map_add,h,k] using add_add_add_comm _ _ _ _
  | seat A x =>
    let F := VRep.system (dine A ⋙ CategoryTheory.Prod.fst _ _) (fun _ => inferInstance)
    let H := VRep.system (dine A ⋙ CategoryTheory.Prod.snd _ _) (fun _ => inferInstance)
    have g : F.Rank (size A.1) := fun _ => A.1.exists_rank.choose_spec
    have h : H.Rank (size A.2) := fun _ => A.2.exists_rank.choose_spec
    rw [run_run,run_run,run_run]
    change _ = tint (run F.unzip _) + tint (run H.unzip _)
    rw [tint_unzip g,tint_unzip h,← g.dress_prod h,← tint_unzip,VRep.unzip_prod]
    rfl

theorem tint_nil :
    tint (spot (VB.nil S)) = 0 := by
  have r := VB.isZero_iff.mp (VB.isZero_nil S)
  let i := (VB.isZero_iff.mpr (r.prod r)).iso (VB.isZero_nil S)
  have h := tint_prod (spot (VB.nil S, VB.nil S))
  rw [run_spot,run_spot,run_spot] at h
  change tint (spot ((VB.nil S).prod (VB.nil S))) =
      tint (spot (VB.nil S)) + tint (spot (VB.nil S)) at h
  rw [spot_iso i] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem tint_one :
    tint (spot (VB.one S)) = M.top S := by
  have h := tint_unzip (VRep.one_rank (still (VB S) S)) (spot (VB.one S))
  rw [run_spot,VRep.Rank.dress_spot,Split.chi_unit,M.one_comp] at h
  exact h

open Joist in
section
variable {A : VB S} (e : A ≅ A)

abbrev fiddle : (Table.seat (X:=A)) ≅ .seat := asIso (show Table.seat ⟶ .seat from e)

@[instance_reducible]
def twirl : VRep (still spring.Obj S) :=
  (banquet A).pre (ride (fiddle e))

omit [ConnectedSpace S.space.scheme.left] in
theorem twirl_rank (g : A.Rank r) : (twirl e).Rank r := fun _ => g

theorem tint_spin (g : A.Rank r) :
    tint (spin e) = (twirl_rank e g).stitch swing spring.coda := by
  have rA : (banquet A).Rank r := fun _ => g
  have h := tint_unzip rA (spin (fiddle e))
  rw [VRep.Rank.dress_spin,run_spin,
    show (banquet A).unzip.mapIso (fiddle e) = e from CategoryTheory.Iso.ext rfl] at h
  exact h
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
