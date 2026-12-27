module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Level
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.WaterProof.Evaluates
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Dock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Invariant
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Jumps

/-!
# Growth levels and disk realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open _root_.CategoryTheory CategoryTheory Limits Filter BSDSpec Laurent Topology
open scoped ENNReal
open Ports


namespace WaterProof

open Ports.Disk Probe P3 P3.Vol Depth Relative SharedCat

variable (C : Context)

local notation "q" => C.R.q.up

lemma levels {X Y : (dock C).Obj} {f : X ⟶ Y} {s t g} (h : Acts f s t g) :
    Levels (canvas q) (dock C) f s t g := by
  intro n
  change (dock C).Emits f s t n (𝟙 _ ≫ g.series n ≫ 𝟙 _)
  rw [Category.id_comp, Category.comp_id]
  exact (emits_iff C f s t n (g.series n)).mpr (h.emits.coeff n)

abbrev fluid (i : Disk.Index) (d) :=
  Germ.O (S := C.R.P.up) (prec i) (disc d)

abbrev storm : Storm (dock C) where
  toSpray := spray q
  lift X _ _ h := Depth.raise X h
  scales X _ _ h := levels C (acts_raise X h)
  grow i d := diskRealization (prec i) (disc d)
  enter i d X s := growthι (fluid C i d) X s
  enter_lift i d X _ _ h := growthι_raise (fluid C i d) X h
  colimit i d X Z a ha := by
    have h := growthι_desc (fluid C i d) X a (fun e => ha _ _ e)
    exact ⟨_, h, fun b hb => growth_ext _ fun s => (hb s).trans (h s).symm⟩
  promotes f s := by
    refine (MatSystem.Hom.eventually_acts f s).mono ?_
    rintro t ⟨g,hg⟩
    exact ⟨g, levels C hg, fun i d => hg.naturality (fluid C i d)⟩

lemma records : Records (storm C) := by
  refine ⟨evaluates q, fun Q hQ => ?_⟩
  have hp (i : Precision.Index) : Plots i (𝟙 (recover Q)) Q.potential :=
    plots_id C Q i (jumps_strict C Q hQ)
  obtain ⟨μ,hμ,_⟩ := (hp default).mass
  refine ⟨_, curvature hμ, fun i d => reads q Q.toBPair
    (diskRealization (prec i) (disc d)) ?_⟩
  have h := (hp (prec i)).tracks hμ (disc d)
  have h' : Alternates (size Q.toBPair (diskRealization (prec i) (disc d))) _ :=
    h.congr fun j => by
      beta_reduce
      erw [(diskH (prec i) (disc d) j).map_id (recover Q), Len.rk_id]
      rfl
  exact ⟨h'.finite, h'.tsum.symm⟩

end WaterProof

theorem diskResult (C : Context) : DiskResult (dock C) :=
  ⟨_, WaterProof.records C⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
