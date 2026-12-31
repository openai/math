module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.ThroughQLinear
public import OAI.NumberTheory.Langlands.Aperture
import OAI.NumberTheory.Langlands.Wires.Free
import OAI.NumberTheory.Langlands.Wires.WindowPeriod
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Armor of a cloud

A centered bench: same wires as the cloud but use the largest possible passive
category, with arrows the through arrows of empty support. Thus spread is automatic.

Observations: every positive width; each in the heart specific to that width and
length normalized. `widen` compares to the same width in the mixed-width category.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud

open CategoryTheory.Langlands
open LatticeModifications Depths
open scoped Ac

variable (A : Cloud) [QLinear A.C]

@[instance_reducible]
def bench : Bench where
  N := A.R.stored.center
  J := A.W.int
  qLinearN := A.qLinear_center
  qLinearJ := A.W.qLinear_int
  F := A.R.stored.out
  A := A.R.stored.outer
  S := A.S
  s := A.R.stored.outerD
  rank X := A.W.rank (A.R.stored.orig X)
  rank_nonneg _ := A.W.rank_nonneg _
  rank_bip X Y := A.W.rank_bip (A.R.stored.orig X) (A.R.stored.orig Y)
  rank_unit := A.R.rank_unit
  rank_tensor X Y := A.R.rank_tensor (A.R.stored.orig X) (A.R.stored.orig Y)
  iso_iff _ _ := by
    refine ⟨fun ⟨e⟩ => ?_, A.W.iso_of_rank_eq⟩
    rw [← A.W.len_eval_one, ← A.W.len_eval_one]
    exact (len _).iso ((A.W.win 1).iso e)
  has_rank := A.W.has_rank
  handles := A.handles.center

theorem bench_maximal : A.bench.Maximal :=
  fun _ _ _ => (A.R.center_passive _).mpr

variable [Wires.ExtensionKit.{0,0}] (d : {x : ℝ // 0 < x})

@[instance_reducible]
def wideSocket : Socket A.bench where
  H := { C := A.C }
  eye := {
    view := A.W.win d
    active := A.R.centerAt d
    store := A.R.centerStored d
    scale := d
    scale_pos := d.property
    view_wr f Z := A.R.center.coeff_wr f Z d
    view_move m {_ _} f := A.R.center.coeff_move m f d
    len_view X :=
      (A.W.len_eval d (A.R.stored.orig X)).trans
        (congrArg (· * _) (max_eq_left d.property.le))
    rk_wr := A.R.center.rk_wr
  }
  fit := {
    port := A.R.center.port d.property
    ctrl := A.R.center.controller d
    wr := A.R.center.tpp_wr
    move m {_ _} f := A.R.center.controller_move m f
  }

@[instance_reducible]
def armorSocket : Socket A.bench where
  H := { C := Aperture A.C d }
  eye := {
    view := A.W.iris d
    active := { (A.R.centerAt d) with }
    store := { (A.R.centerStored d) with
      inner' := by
        intro r ht m hm
        obtain ⟨u,h,h'⟩ := (A.R.centerStored d).inner' ht hm
        exact ⟨{ hom := u.hom, inv := u.inv, hom_inv := u.hom_inv, inv_hom := u.inv_hom }, h, h'⟩
    }
    scale := 1
    scale_pos := zero_lt_one
    view_wr f Z := A.R.center.coeff_wr f Z d
    view_move m {_ _} f := A.R.center.coeff_move m f d
    len_view X := (A.W.aperture_len d (A.R.stored.orig X)).trans (one_mul _).symm
    rk_wr {X Y} f Z := by
      let o := A.R.center.ocular d
      have he := o.narrow.rk_wr (X := X) (Y := Y) f Z
      rw [o.rank] at he
      exact (congrArg (len (Aperture A.C d)).rk (o.wr f Z).symm).trans he
  }
  fit := {
    port := (A.R.center.ocular d).narrow
    ctrl := (A.R.center.ocular d).ctrl
    wr := (A.R.center.ocular d).wr
    move m {_ _} f := (A.R.center.ocular d).move f m
  }

section
omit [Wires.ExtensionKit]

variable {N C : Ac} [Abel C] [Depths C] [Measured C] (W : Wires N C)
  [W.Rich] {t : ℝ} {Z : Win C t} {Y : N}

private theorem columns (f : Mor Z (W.panel t Y)) :
    ∃ g : Mor (W.panel t Y) Z, (g ≫ₐ f).range = f.range := by
  obtain ⟨p,hp⟩ := W.panel_sub_cover f.range.incl_monic
  obtain ⟨g,hg⟩ := W.panel_projective t p f.factor_epic
  refine ⟨g, ?_⟩
  conv => lhs; rw [← f.factor_incl]
  rw [← Mor.seq_assoc, hg, hp.range_seq, Sb.range_incl]

private theorem rows (f : Mor (W.panel t Y) Z) :
    ∃ g : Mor Z (W.panel t Y), (f ≫ₐ g).ker = f.ker := by
  obtain ⟨i,hi⟩ := W.panel_quot_cocover f.factor_epic
  obtain ⟨g,hg⟩ := W.panel_injective _ f.range.incl_monic i
  refine ⟨g, ?_⟩
  conv => lhs; rw [← f.factor_incl]
  rw [Mor.seq_assoc, hg, hi.ker_seq, Mor.ker_factor]

end

theorem armorBacklit : (A.armorSocket d).Backlit where
  rich := {
    onto {X Y} f := A.R.centerW.paneCoeff_surjective (le_refl d.1) (X := X) (Y := Y) f
    columns {_ Y} _ f := columns (t := d) (Y := Y) A.R.centerW f
    rows {_ Y} _ f := rows (t := d) (Y := Y) A.R.centerW f
  }
  spans Y := by
    obtain ⟨X,f,hf⟩ := A.R.centerW.panel_covers d Y
    exact ⟨X, ⟨.epi f hf⟩⟩

/-- Observation environment at every positive width. -/
@[instance_reducible]
def armor : Armor where
  B := A.bench
  View := {x : ℝ // 0 < x}
  socket := A.armorSocket
  nonempty := ⟨⟨1,zero_lt_one⟩⟩
  scale _ := rfl
  backlit := A.armorBacklit
  spread := A.bench_maximal.hasSpread
  joint {X Y f g} h := by
    apply A.R.stored.center_ext
    apply A.W.coeff_ext
    intro t
    apply (A.W.down_epic (le_max_left t 1) _).cancel.mp
    rw [← A.W.coeff_down, ← A.W.coeff_down]
    exact congrArg (· ≫ₐ _) (h ⟨max t 1, zero_lt_one.trans_le (le_max_right _ _)⟩)

theorem armor_projective : GeneratorMap.ProjectiveFamily (A.armor.eye d).eval.obj :=
  A.R.centerW.panel_projective d

theorem armor_maximal : A.armor.B.Maximal := A.bench_maximal

@[instance_reducible]
def armorInner : A.armor.Inner A.N where
  incl := A.R.stored.into
  bij := ⟨fun _ _ h => h, fun X => ⟨A.R.stored.orig X,rfl⟩⟩

/-- Compare with observations in the mixed-width category. -/
def widen : (A.armor.port d).Emb (A.wideSocket d).port :=
  (A.R.center.ocular d).widen

theorem widen_surjective : (A.widen d).Surjective := (A.R.center.ocular d).surj

variable {X Y : A.armor.B.N}

theorem widen_sb (a : Sb ((A.armor.eye d).eval X)) :
    (A.widen d).sb a = Aperture.incl.sub a :=
  (A.R.center.ocular d).image a

theorem widen_map (f : Mor ((A.armor.eye d).eval X) ((A.armor.eye d).eval Y)) :
    (A.widen d).map f = Aperture.incl.map f :=
  (A.R.center.ocular d).map f

theorem widen_run (m) (a : Sb ((A.armor.eye d).eval X)) :
    (A.widen d).sb (((A.armor.ctrl d).run m).wireSb a) =
      ((A.wideSocket d).ctrl.run m).wireSb ((A.widen d).sb a) :=
  (A.R.center.ocular d).run m a

theorem widen_supports (r) (a : Sb ((A.armor.eye d).eval X)) :
    (A.wideSocket d).ctrl.Supports r ((A.widen d).sb a) ↔
      (A.armor.ctrl d).Supports r a :=
  (A.widen d).supports_sb_iff (fun m => A.widen_run d m) _ _

end OAI.NumberTheory.Langlands.Cloud
