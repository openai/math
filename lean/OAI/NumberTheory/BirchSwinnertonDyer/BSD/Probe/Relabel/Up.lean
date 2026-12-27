module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Relabel.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.Part.StarPart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian

/-!
# Lifting relabelings to an ultrapower
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped NNReal ENNReal

namespace BSD.Probe.Relabel
universe u v

open Filter Up
variable {P : Probe.{u}} (σ τ : P.Relabel) (F : Ultrafilter ℕ) (w : ℕ → ℝ≥0)

@[instance_reducible] def upObj : Equiv.Perm (P.upScale F w).C where
  toFun U := mkObj (fun n => σ.obj (U n))
  invFun U := mkObj (fun n => σ.obj.symm (U n))
  left_inv _ := obj_ext (fun _ => σ.obj.symm_apply_apply _)
  right_inv _ := obj_ext (fun _ => σ.obj.apply_symm_apply _)

section
variable {F w} {U V : (P.upScale F w).C}

def upMap : (U ⟶ V) ≃ (σ.upObj F w U ⟶ σ.upObj F w V) where
  toFun f := arrow fun n => σ.map (run f n)
  invFun g := arrow fun n => σ.map.symm (run g n)
  left_inv f := by
    refine Eq.trans (b := arrow (run f)) (arrow_eq.mpr ?_) (arrow_run _)
    exact (run_arrow _).mono fun n hn => by rw [hn, Equiv.symm_apply_apply]
  right_inv g := by
    refine Eq.trans (b := arrow (run g)) (arrow_eq.mpr ?_) (arrow_run _)
    exact (run_arrow _).mono fun n hn => by rw [hn, Equiv.apply_symm_apply]

theorem upMap_arrow (f : ∀ n, U n ⟶ V n) :
    σ.upMap (arrow f) = arrow (fun n => σ.map (f n)) :=
  arrow_eq.mpr ((run_arrow f).mono fun _ hn => congrArg σ.map hn)
end

@[instance_reducible] def upScale : (P.upScale F w).Relabel where
  obj := upObj σ F w
  map := σ.upMap
  scale := σ.scale
  map_id U := by rw [← arrow_id, upMap_arrow]; simp; rfl
  map_comp f g := by
    rw [← arrow_run f, ← arrow_run g, ← arrow_comp]
    rw [upMap_arrow, upMap_arrow, upMap_arrow, ← arrow_comp]; simp
  scale_pos := σ.scale_pos
  silent f := by
    rw [← arrow_run f, upMap_arrow, silent_arrow, silent_arrow]; simp
  loss f := by
    rw [← arrow_run f, upMap_arrow, loss_arrow, loss_arrow]
    apply Tendsto.limUnder_eq
    simp_rw [σ.loss, mul_left_comm (b := (σ.scale : ℝ≥0∞))]
    exact ENNReal.Tendsto.const_mul (tendsto_scale F w _) (Or.inr ENNReal.coe_ne_top)

abbrev up : P.up.Relabel := σ.upScale _ _

@[simp] theorem upScale_scale : (σ.upScale F w).scale = σ.scale := rfl

section
variable {F w} {U V : (P.upScale F w).C}

theorem upScale_obj (U : (P.upScale F w).C) (n : ℕ) :
    (σ.upScale F w).obj U n = σ.obj (U n) := rfl

theorem upScale_arrow (f : ∀ n, U n ⟶ V n) :
    (σ.upScale F w).map (arrow f) = arrow (fun n => σ.map (f n)) :=
  upMap_arrow σ f

theorem run_upScale (f : U ⟶ V) :
    ∀ᶠ n in F, run ((σ.upScale F w).map f) n = σ.map (run f n) :=
  run_arrow _

end

@[simp] theorem upScale_one : (1 : P.Relabel).upScale F w = 1 := by
  refine ext (fun _ => rfl) ?_ rfl
  intros U V f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← arrow_run f, upScale_arrow]
  rfl

theorem upScale_mul : (σ * τ).upScale F w = σ.upScale F w * τ.upScale F w := by
  refine ext (fun _ => rfl) ?_ rfl
  intros U V f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [mul_map, ← arrow_run f, upScale_arrow, upScale_arrow, upScale_arrow]
  rfl

@[instance_reducible] def upScaleHom :
    P.Relabel →* (P.upScale F w).Relabel where
  toFun σ := upScale σ F w
  map_one' := upScale_one ..
  map_mul' _ _ := upScale_mul ..

namespace Iso
open RAb
variable {σ} {X Y : ℕ → P.RAb} (e : ∀ n, σ.Iso (X n) (Y n))

def starHom : RAb.star F w X ⟶ (σ.upScale F w).pull.obj (RAb.star F w Y) :=
  packLift (fun U x => pack Y _ (fun n => (e n).app (x n)))
    (fun _ _ _ h => pack_congr (h.mono fun n hn => congrArg _ hn)) (by
      intros; rw [pull_res, upScale_arrow, res_pack_arrow]; simp) (by intros; simp)


theorem starHom_pack (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    (starHom F w e) (pack X U x) =
      pack Y ((σ.upScale F w).obj U) (fun n => (e n).app (x n)) :=
  packLift_pack ..

instance : IsIso (starHom F w e) := by
  rw [isIso_iff_mono_and_epi, mono_iff, epi_iff]
  constructor
  · intro U x y h
    dsimp only at h
    apply (RAb.star F w X).sheaf.sep
    apply ((loc_pack x).and (loc_pack y)).mono
    rintro V f ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [←ha, ←hb, pack_eq]
    have h' : (starHom F w e) (pack X V a) = (starHom F w e) (pack X V b) := by
      rw [ha, hb, ← PreAb.Hom.natural, ← PreAb.Hom.natural, h]
    rw [starHom_pack, starHom_pack, pack_eq, (σ.upScale F w).loc_iff] at h'
    apply h'.mono
    intro W g hg
    filter_upwards [hg, σ.run_upScale g] with n hn eqn
    rw [eqn, natural, natural] at hn
    exact (e n).app.injective hn
  · intro U y
    have h := loc_pack (show RAb.star F w Y ((σ.upScale F w).obj U) from y)
    rw [(σ.upScale F w).loc_iff] at h
    apply h.mono
    rintro V f ⟨a,ha⟩
    refine ⟨pack X V (fun n => (e n).app.symm (a n)), ?_⟩
    rw [starHom_pack, pull_res, ← ha]
    simp

def star : (σ.upScale F w).Iso (RAb.star F w X) (RAb.star F w Y) :=
  ⟨asIso (starHom F w e)⟩

@[simp] theorem star_pack (U : (P.upScale F w).C) (x : ∀ n, X n (U n)) :
    (star F w e).app (pack X U x) =
      pack Y ((σ.upScale F w).obj U) (fun n => (e n).app (x n)) :=
  starHom_pack ..

theorem star_ext {F : Ultrafilter ℕ} {w : ℕ → ℝ≥0}
    {T : (P.upScale F w).RAb} {ρ : (P.upScale F w).Relabel}
    {d d' : ρ.Iso (RAb.star F w X) T}
    (h : ∀ U x, d.app (pack X U x) = d'.app (pack X U x)) : d = d' := by
  apply congrArg Iso.mk
  apply CategoryTheory.Iso.ext
  exact RAb.star_ext h

theorem star_refl (X : ℕ → P.RAb) :
    star F w (fun n => refl (X n)) = (refl _).cast (upScale_one F w).symm := by
  apply star_ext
  intro U x
  rw [star_pack, cast_app, refl_app]
  change pack X U x = (RAb.star F w X).res (𝟙 U) (pack X U x)
  simp


theorem star_cast {τ} (h : σ = τ) :
    star F w (fun n => (e n).cast h) =
      (star F w e).cast (congrArg (fun s => upScale s F w) h) := by subst h; rfl

theorem star_trans {τ} {Z : ℕ → P.RAb} (d : ∀ n, Iso τ (Y n) (Z n)) :
    star F w (fun n => (e n).trans (d n)) =
      ((star F w e).trans (star F w d)).cast (upScale_mul ..).symm := by
  apply star_ext
  intro U x
  rw [star_pack, cast_app, trans_app, star_pack, star_pack]
  exact ((RAb.star F w Z).res_id _).symm

theorem conj_starMap {X' Y' : ℕ → P.RAb} (d : ∀ n, σ.Iso (X' n) (Y' n))
    (f : ∀ n, X n ⟶ X' n) :
    (star F w e).conj (star F w d) (starMap F w f) =
      starMap F w (fun n => (e n).conj (d n) (f n)) := by
  rw [conj_eq_iff]
  apply RAb.star_ext
  intro U x
  rw [comp_apply, comp_apply, pull_map_apply, hom_apply, hom_apply]
  simp

theorem part_star (A : ∀ n, (X n).Part) :
    (star F w e).part (Part.star F w A) =
      Part.star F w (fun n => (e n).part (A n)) := by
  apply le_antisymm
  · rw [← (star F w e).part.symm.le_iff_le, OrderIso.symm_apply_apply]
    apply Part.star_le
    intro U x hx
    rw [part_symm_apply, star_pack]
    exact Part.mem_star (hx.mono fun _ hn => (part_app ..).mpr hn)
  · apply Part.star_le
    intro V y hy
    obtain ⟨U,rfl⟩ := (σ.upScale F w).obj.surjective V
    choose x hx using fun n => (e n).app.surjective (y n)
    obtain rfl : (fun n => (e n).app (x n)) = y := funext hx
    rw [← star_pack, part_app]
    exact Part.mem_star (hy.mono fun _ hn => (part_app ..).mp hn)

end Iso

namespace Action

variable {G : Type v} [Monoid G] {ρ : G →* P.Relabel}
  {X : ℕ → P.RAb} (a : ∀ n, Action ρ (X n))

def star : Action ((upScaleHom F w).comp ρ) (RAb.star F w X) where
  act g := Iso.star F w (fun n => (a n).act g)
  act_one := by
    simp_rw [act_one]
    rw [Iso.star_cast, Iso.star_refl, Iso.cast_cast]
  act_mul g h := by
    simp_rw [act_mul]
    rw [Iso.star_cast, Iso.star_trans, Iso.cast_cast]

theorem star_act (g : G) : (star F w a).act g = Iso.star F w (fun n => (a n).act g) :=
  rfl

end Action
end BSD.Probe.Relabel

end OAI.NumberTheory.BirchSwinnertonDyer
