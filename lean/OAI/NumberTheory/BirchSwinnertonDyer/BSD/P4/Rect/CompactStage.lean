module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tableau
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.WideProbe

/-!
# Compact stage readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits SharedCat P3.Stars

universe v

open scoped QuickProLimit
open Truss Category

namespace Valid

attribute [local instance_reducible] IP.const PIP.const

variable {p : Cfg} [fl : Flooring p] {C : Type*} [Category.{v} C] [Abelian C]
    {X : Raw p C} (x : Valid X) {i : Finset ℝ}


variable (d : Tableau p i)

/-- The finite (bounded band) part. -/
abbrev Early := PIP.const.obj (X.sight.cell d.D) ⊞ x.wStep d.u d.mid

/-- Compact observation stage: plate, step band, finite-support tail. -/
abbrev Pc := x.Early d ⊞ x.wE d.s d.y

/-- Stage reading. -/
def pc : x.R.obj i ⟶ x.Pc d :=
  biprod.lift
    (biprod.lift
      (x.RA.app i ≫ x.cell d.D d.above d.here.ge)
      (x.wProbe d.u d.face_u.ge d.x d.mx ≫ x.wES d.u (I:=d.mid) le_rfl))
    (x.wProbe d.s d.face.ge d.y d.ty)

@[reassoc]
lemma KR_pc :
    x.KR.app i ≫ x.pc d = project x.K d.s d.face.ge ≫ x.wKE d.s d.y ≫ biprod.inr := by
  unfold pc
  refine biprod.hom_ext _ _ (biprod.hom_ext _ _ ?_ ?_) ?_
  all_goals simp only [assoc, biprod.lift_fst,
    biprod.lift_snd, biprod.inr_fst_assoc, biprod.inr_snd, comp_id, zero_comp, comp_zero]
  · rw [x.KR_RA_assoc,zero_comp]
  · rw [x.KR_wProbe_assoc,x.wKE_S,comp_zero]
  · exact x.KR_wProbe ..


/-- Low band. -/
abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Tableau.low (d : Tableau p i) : Slab :=
  ⟨(d.D.slab d.s.root).lo, d.x⟩

lemma low_map_exists :
    ∃ f, x.wSee d.s d.face.ge d.low ≫ f = x.pl d.D d.here.ge :=
  x.drape_factors d.s d.D d.dr (d.face.trans d.here.symm) d.low
    ⟨le_rfl,d.hi.le⟩ d.lo d.face.symm

def lowMap : x.wStep d.s d.low ⟶ PIP.const.obj (X.sight.cell d.D) :=
  (x.low_map_exists d).choose

lemma wSee_lowMap :
    x.wSee d.s d.face.ge d.low ≫ x.lowMap d = x.pl d.D d.here.ge :=
  (x.low_map_exists d).choose_spec

/-- Stage reading of the g-value at the whole star. -/
def gpc : x.wG d.s ⟶ x.Pc d :=
  biprod.lift
    (biprod.lift
      (x.wGS d.s d.low ≫ x.lowMap d)
      (x.wGtrim d.us ≫ x.wGS d.u d.mid))
    (x.wGE d.s d.y)

@[reassoc]
lemma gpc_snd : x.gpc d ≫ biprod.snd = x.wGE d.s d.y := biprod.lift_snd ..

@[reassoc]
lemma GR_pc :
    x.GR.app i ≫ x.pc d = x.wGG d.s d.face.ge ≫ x.gpc d := by
  unfold pc gpc
  refine biprod.hom_ext _ _ (biprod.hom_ext _ _ ?_ ?_) ?_
  all_goals simp only [assoc, biprod.lift_fst, biprod.lift_snd]
  · rw [x.GR_cell,← assoc]
    exact (x.wSee_lowMap d).symm
  · rw [x.GR_wProbe_assoc,x.wGE_S,x.wGG_trim_assoc]
  · exact x.GR_wProbe ..

private lemma triangular {A B L M : C} (a : A ⟶ B) (f : B ⟶ L) (g : B ⟶ M)
    (z : a ≫ g = 0) (r : Epi g) (l : Epi (a ≫ f)) : Epi (biprod.lift f g) := by
  constructor
  intro Z u v h
  rw [biprod.lift_eq] at h
  simp only [Preadditive.add_comp, assoc] at h
  have k := congrArg (a ≫ ·) h
  rw [Preadditive.comp_add,Preadditive.comp_add,reassoc_of% z,reassoc_of% z,
    zero_comp,zero_comp,add_zero,add_zero,← assoc,← assoc a, cancel_epi] at k
  rw [k,add_right_inj,cancel_epi] at h
  exact biprod.hom_ext' _ _ k h

lemma lowMap_epi : Epi (x.lowMap d) := by
  have aux (B : Plate) (e : B.face = i) : Epi (x.pl B e.ge) := by
    subst i
    exact x.plate_epi B
  have := aux _ d.here
  exact epi_of_epi_fac (x.wSee_lowMap d)

private lemma times_lift {A B L M : C} (a : A ⟶ B) (f : B ⟶ L) (g : B ⟶ M) :
    a ≫ biprod.lift f g = biprod.lift (a ≫ f) (a ≫ g) := by
  ext <;> simp

lemma gpc_epi : Epi (x.gpc d) := by
  refine triangular (x.wCG d.s d.y) _ _ (x.wGE_ses d.s d.y).zero (x.wGE_ses d.s d.y).epi ?_
  rw [times_lift]
  refine triangular (x.wRaise d.s d.xy) _ _ ?_ ?_ ?_
  · rw [wRaise_G_assoc,wCG_trim_assoc,x.wCG_S _ (I:=d.mid) le_rfl,comp_zero]
  · rw [x.wCG_trim_assoc]
    have := x.wCtrim_epi d.us d.y
    have := (x.wGS_ses d.u d.mid d.xy).epi
    exact epi_comp ..
  · rw [wRaise_G_assoc, ← assoc]
    have := (x.wGS_ses d.s d.low d.lo).epi
    have := x.lowMap_epi d
    exact epi_comp ..

lemma pc_epi : Epi (x.pc d) := by
  have : Epi (x.wGG d.s d.face.ge) :=
    project_epi x.G (x.g_tests.regular.post Pro.const) d.s d.face.symm
  have := x.gpc_epi d
  exact epi_of_epi_fac (x.GR_pc d)

lemma ess_biprod {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A B : D} (a : F.essImage A) (b : F.essImage B) :
    F.essImage (A ⊞ B) := by
  obtain ⟨s,⟨e⟩⟩ := a
  obtain ⟨t,⟨k⟩⟩ := b
  have := preservesBinaryBiproducts_of_preservesBinaryProducts F
  exact ⟨s ⊞ t,⟨(F.mapBiprod s t).trans (biprod.mapIso e k)⟩⟩

lemma Early_const : PIP.const.essImage (x.Early d) :=
  ess_biprod _ (Functor.obj_mem_essImage ..) (x.wStep_const ..)

lemma Pc_ip : Pro.const.essImage (x.Pc d) :=
  ess_biprod _ (by obtain ⟨s,h⟩ := x.Early_const d; exact ⟨IP.const.obj s,h⟩)
    (x.wE_ip ..)

end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
