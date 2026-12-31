module

public import OAI.NumberTheory.Langlands.AF.LocalExact.LocalExactFG
public import OAI.NumberTheory.Langlands.LGap
public import OAI.NumberTheory.Langlands.LocalExactBL
public import OAI.NumberTheory.Langlands.BLForm
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Length preserving local passage on forms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AF.LocalExact

open CategoryTheory.Langlands
open scoped Ac
open LForm

universe u

variable [GenericSeed.{u}]
variable {C D : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [Abel D] [TauDepth D] [Measured D] [LengthComplete D]
variable {F : AF C D} (h : F.LocalExact) (k : F.Scales 1)
variable {A B : FB C}

variable {P Q : FG C} {L : LForm P} {M : LForm Q}

theorem map_sq {u : Mor A B} {f : Mor P Q} {a : Mor (gen C A) P} {b : Mor (gen C B) Q}
    (r : (gen C).map u ≫ₐ b = a ≫ₐ f) :
    (gen D).map (h.fb.map u) ≫ₐ (h.fg k).map b =
      (h.fg k).map a ≫ₐ (h.fg k).map f := by
  simpa only [map_seq,fg_gen] using congrArg (h.fg k).map r

theorem integral_ofIso (a : L.Chart A) (b : M.Chart B) {f : Mor P Q}
    (i : L.Integral M f) :
    (ofIso (h.fb A) ((h.fg k).iso a.iso)).Integral (ofIso (h.fb B) ((h.fg k).iso b.iso))
      ((h.fg k).map f) := by
  apply ((ofIsoChart ..).integral_iff (ofIsoChart ..) _).mpr
  exact ⟨_, h.map_sq k (i.gen_lift a b)⟩

def form (L : LForm P) : LForm (h.fg k P) :=
  ofIso (h.fb L.model) ((h.fg k).iso L.chart.iso)

def chart (a : L.Chart A) : (h.form k L).Chart (h.fb A) where
  iso := (h.fg k).iso a.iso
  ok := by
    apply le_antisymm <;> rw [LForm.le_iff, ← (h.fg k).map_aid]
    · exact h.integral_ofIso k a L.chart L.integral_aid
    · exact h.integral_ofIso k L.chart a L.integral_aid

theorem form_ofIso (a : IsoA (gen C A) P) :
    h.form k (ofIso A a) = ofIso (h.fb A) ((h.fg k).iso a) :=
  (h.chart k (ofIsoChart A a)).ok.symm

theorem form_base (A : FB C) : h.form k (base A) = base (h.fb A) := by
  rw [base,form_ofIso, base]
  exact congrArg (ofIso _) (IsoA.ext ((h.fg k).map_aid _))

theorem form_integral {f : Mor P Q} (i : L.Integral M f) :
    (h.form k L).Integral (h.form k M) ((h.fg k).map f) :=
  h.integral_ofIso k L.chart M.chart i

theorem form_mono : Monotone (h.form k (P := P)) := by
  intro L M i
  rw [LForm.le_iff] at i ⊢
  simpa using h.form_integral k i

theorem form_reframe (L : LForm P) (a : IsoA P Q) :
    h.form k (L.reframe a) = (h.form k L).reframe ((h.fg k).iso a) := by
  symm
  exact (reframe_eq_iff ..).mpr
    ⟨h.form_integral k (L.integral_reframe a), h.form_integral k (L.integral_reframe_inv a)⟩

theorem form_restrict (M : LForm Q) {i : Mor P Q} (hi : i.Monic) :
    h.form k (M.restrict hi) = (h.form k M).restrict ((h.fg_exact k).map_monic hi) := by
  symm
  rw [restrict_eq_iff]
  have s := M.restrict_res hi
  exact res_of_strictMono (h.chart k (M.restrict hi).chart) (h.chart k M.chart) _
    (h.strictMono (s.strictMono hi _ _)) (h.map_sq k (s.integral.gen_lift _ _))

theorem form_project (L : LForm P) {p : Mor P Q} (hp : p.Epic) :
    h.form k (L.project hp) = (h.form k L).project ((h.fg_exact k).map_epic hp) := by
  symm
  rw [project_eq_iff]
  have s := L.project_proj hp
  exact proj_of_strictEpi (h.chart k L.chart) (h.chart k (L.project hp).chart) _
    (h.strictEpi (s.strictEpi hp _ _)) (h.map_sq k (s.integral.gen_lift _ _))

theorem form_sum (L : LForm P) (M : LForm Q) :
    (h.form k (L.sum M)).reframe ((h.fg k).bipIso P Q) =
      (h.form k L).sum (h.form k M) := by
  symm
  rw [sum_eq_iff]
  constructor
  · rw [integral_to_reframe_iff,bipIso_inl_inv]
    exact h.form_integral k (L.integral_inl M)
  · rw [integral_to_reframe_iff,bipIso_inr_inv]
    exact h.form_integral k (L.integral_inr M)
  · rw [integral_from_reframe_iff,bipIso_hom_fst]
    exact h.form_integral k (L.integral_fst M)
  · rw [integral_from_reframe_iff,bipIso_hom_snd]
    exact h.form_integral k (L.integral_snd M)

theorem form_pull (f : Mor P Q) (L : LForm P) (M : LForm Q) :
    h.form k (pull f L M) = pull ((h.fg k).map f) (h.form k L) (h.form k M) := by
  unfold pull
  rw [form_restrict,restrict_eq_iff, ← form_sum]
  intro _ _ _
  rw [integral_restrict_iff,integral_to_reframe_iff]
  have a := (h.fg k).bipIso_lift f (aid P)
  rw [map_aid] at a
  rw [← a]
  simp

theorem form_push (f : Mor P Q) (L : LForm P) (M : LForm Q) :
    h.form k (push f L M) = push ((h.fg k).map f) (h.form k L) (h.form k M) := by
  unfold push
  rw [form_project,project_eq_iff, ← form_sum]
  intro _ _ _
  rw [integral_project_iff,integral_from_reframe_iff]
  have a := (h.fg k).bipIso_desc (aid Q) (-f)
  rw [map_aid,map_neg] at a
  rw [← a]
  simp

theorem form_inf (L M : LForm P) :
    h.form k (L ⊓ M) = h.form k L ⊓ h.form k M := by
  have e := h.form_pull k (aid P) M L
  rw [map_aid] at e
  exact e

theorem form_sup (L M : LForm P) :
    h.form k (L ⊔ M) = h.form k L ⊔ h.form k M := by
  have e := h.form_push k (aid P) M L
  rw [map_aid] at e
  exact e

theorem form_loss {f : Mor P Q} (i : L.Integral M f) (d : ℝ) :
    (h.form_integral k i).loss d = i.loss d := by
  let a := L.chart
  let b := M.chart
  have l := ((h.form_integral k i).lift_eq (h.chart k a) (h.chart k b) _).mpr
    (h.map_sq k (i.gen_lift a b))
  rw [i.loss_eq a b,(h.form_integral k i).loss_eq (h.chart k a) (h.chart k b),l]
  exact (congrArg (len D).sb (h.exact.sub_ker _).symm).trans (k.sb_eq _)

theorem form_defect {M : LForm P} (e : L ≤ M) (d : ℝ) :
    defect (h.form_mono k e) d = defect e d := by
  have r := h.form_loss k ((LForm.le_iff _ _).mp e) d
  simpa [defect] using r

theorem form_wgap (d : ℝ) (L M : LForm P) :
    wgap d (h.form k L) (h.form k M) = wgap d L M := by
  simpa only [wgap,form_inf] using h.form_defect k (inf_le_right (a := M) (b := L)) d

theorem form_egap (L M : LForm P) :
    egap (h.form k L) (h.form k M) = egap L M := by simp [egap,form_wgap]

theorem form_isometry : Isometry (h.form k (P := P)) :=
  fun _ _ ↦ congrArg₂ (· + ·) (h.form_egap k _ _) (h.form_egap k _ _)

theorem form_le (L M : LForm P) : h.form k L ≤ h.form k M ↔ L ≤ M := by
  rw [← inf_eq_left, ← form_inf,(h.form_isometry k).injective.eq_iff,inf_eq_left]


open BF

theorem fg_bmapGen (f : Mor (bd C A) (bd C B)) :
    (h.fg k).map (bmapGen f) = bmapGen (h.bmap f) := by
  let G := (bgen C).seq (h.fg k)
  let H := h.bf.seq (bgen D)
  have n {X Y : FB C} (g : Mor X Y) :
      G.map ((bd C).map g) ≫ₐ aid _ = aid _ ≫ₐ H.map ((bd C).map g) := by
    rw [Mor.seq_aid, Mor.aid_seq]
    change (h.fg k).map (bmapGen _) = bmapGen (h.bmap ((bd C).map g))
    rw [bmap_bd,bmapGen_bd,bmapGen_bd,fg_gen]
  have m := (BF.loc C).natural G H (fun _ ↦ aid _) n f
  rw [Mor.seq_aid] at m
  exact m.trans (Mor.aid_seq _)

theorem form_bl (T : BL A) : h.form k T.toForm = (h.bl T).toForm := by
  obtain ⟨_,e,rfl⟩ := T.exists_chart
  rw [BL.toForm_act,BL.toForm_base,form_reframe,form_base,
    bl_act,bl_base,BL.toForm_act,BL.toForm_base]
  exact congrArg _ (IsoA.ext (h.fg_bmapGen k e.hom))

theorem form_put (a : L.Chart A) (T : BL A) :
    h.form k (a.put T) = (h.chart k a).put (h.bl T) := by
  rw [LForm.Chart.put,form_reframe,form_bl]
  rfl

theorem form_shift (L : LForm P) (t : ℝ) :
    h.form k (L.shift t) = (h.form k L).shift t := by
  have r := h.form_put k L.chart ((BL.base L.model).move t)
  rwa [LForm.Chart.put_move,LForm.Chart.put_base,bl_move,bl_base,
    LForm.Chart.put_move,LForm.Chart.put_base] at r

end OAI.NumberTheory.Langlands.AF.LocalExact
