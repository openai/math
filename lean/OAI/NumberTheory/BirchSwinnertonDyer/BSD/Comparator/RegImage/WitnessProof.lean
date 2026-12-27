module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.HasWitness
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GlobPer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LogTracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Reedy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Inside
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.LogF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerIntegration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.InkForm.Rise
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage.InkForm.Descend

/-!
# Diagram Hodge classes and their witnesses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open BSD.Common BSD.Plate BSDSpec.RegImage.Space
open CategoryTheory Sing
open scoped BSD.Common.Analytic

/-- Degree-wise representative on global forms, then integrate it
viewwise. -/
private theorem viaIntegral (D : Dia (QP ℂ)) (d p : ℤ) (x : (D.pt (.id ℂ)).B ℂ)
    (a : (diaStage D (.id ℂ)).eval Glob) (h : DG.Cycle _ a) (g : DG.Deg _ d a)
    (per : (diaStage D (.id ℂ)).globPer (DG.cl _ a h) = x)
    (vtx : ∀ i, VertexF (D.X i) (.id ℂ) p
      (integrateRaw _ ((diaStage D (.id ℂ)).get Glob a i))) :
    HasWitness D (.id ℂ) p d x := by
  let E := diaStage D (.id ℂ)
  let f := SmRawTh.integrate.eval E
  refine ⟨f a,f.cycle h,f.deg₀ g, ?_, ?_⟩
  · subst x
    exact (congrArg _ (SmRawTh.integrate.ev_cl E a h).symm).trans (E.restrict_globPer_raw _).symm
  · intro i
    dsimp only [f]
    rw [SmRawTh.integrate.get_eval₀]
    exact vtx i


private theorem vertex_log (K : SNC ℂ) (p : ℤ) {a}
    (h : a ∈ K.directF (.id ℂ) p) :
    VertexF K.U (.id ℂ) p (integrateRaw _ a) :=
  fun _ v hv => InkForm.witness h.2 h.1 v hv

private theorem compact (C : Dia (SNC ℂ)) (d p : ℤ)
    (x : (C.inside.pt (.id ℂ)).B ℂ) (g : DG.Deg _ d x)
    (hx : x ∈ C.compactMH.F p) :
    HasWitness C.inside (.id ℂ) p d x := by
  obtain ⟨a,h,ha,ga,e⟩ := (C.logF_tracks p).lift_deg hx g
  refine viaIntegral C.inside d p x a h ga e (fun i => ?_)
  exact vertex_log (C.X i) p ((SNC.LogF (.id ℂ) p).get_mem ha i)

private theorem complex_root (D : Dia (QP ℂ)) (d p : ℤ)
    (x : (D.pt (.id ℂ)).B ℂ) (g : DG.Deg _ d x)
    (hx : x ∈ (D.MH (.id ℂ)).F p) :
    HasWitness D (.id ℂ) p d x := by
  induction D using Dia.inside_induction with
  | _ C =>
    rw [Dia.MH_inside₀] at hx
    exact compact C d p x g hx

theorem lift_witness {R : Type} [CommRing R] (D : Dia (QP R)) (r : R →+* ℂ)
    (p d : ℤ) (x : (D.pt r).B ℂ) (g : DG.Deg _ d x) (h : x ∈ (D.MH r).F p) :
    HasWitness D r p d x :=
  hasWitness_of_bc D r p d x (complex_root (D.bc r) d p x g (by rw [Dia.MH_bc]; exact h))


/-! ## Converse

First glue on complexes, using that integration is injective at chain
level (even for germ cochains).
-/

private theorem assemble (E : Dia StageCat)
    (z : E.eval (SmRawTh ℂ)) (c : DG.Cycle _ z) {x}
    (e : (SS.quotient ℂ).ev E (DG.cl _ z c) = (SS.restrict ℂ).ev E x)
    (q : ∀ i, Glob.obj (E.X i) → Prop)
    (l : ∀ i, ∃ a, q i a ∧
      SS.integrate.app _ a = (SS.quotient ℂ).app _ (E.get (SmRawTh ℂ) z i)) :
    ∃ (a : E.eval Glob) (c : DG.Cycle _ a), (∀ i, q i (E.get Glob a i)) ∧
      E.globPer (DG.cl _ a c) = x := by
  choose a v f using l
  have map : SS.integrate.eval E (E.pack Glob a) = (SS.quotient ℂ).eval E z := by
    refine Dia.eval_ext fun i => ?_
    rw [SS.integrate.get_eval₀,(SS.quotient ℂ).get_eval₀,Dia.get_pack]
    exact f i
  have d : DG.Cycle _ (E.pack Glob a) := by
    apply (SS.integrate.eval E).cycle_of
    · exact SS.integrate.eval_injective E (fun _ => integrate_injective _)
    rw [map]
    exact DG.Hom.cycle _ c
  refine ⟨_,d,by simpa only [Dia.get_pack],?_⟩
  apply (SS.restrict_ev_bijective E ℂ).1
  rw [E.restrict_globPer, ← e,Theory.Hom.ev_cl,Theory.Hom.ev_cl]
  exact DG.cl_congr map

open InkForm Filter

local notation "ι" => RingHom.id ℂ
private abbrev shell (D : Dia (QP ℂ)) := diaStage D ι

/-- Reedy-compactify the diagram to record the cochains at vertices.
The known tracking theorem handles the compactified case. -/
private theorem on_complex (D : Dia (QP ℂ)) (p : ℤ)
    (x : (D.pt ι).B ℂ)
    (z : (shell D).eval (SmRawTh ℂ)) (c : DG.Cycle _ z)
    (e : (SS.quotient ℂ).ev (shell D) (DG.cl _ z c) = (SS.restrict ℂ).ev (shell D) x)
    (w : ∀ i, ∀ᶠ K : (D.X i).Wrap in atTop,
      Recorded K.snc p ((shell D).get (SmRawTh ℂ) z i)) :
    x ∈ (D.MH ι).F p := by
  obtain ⟨C,u,f⟩ := D.reedy_vertices _ w
  subst D
  obtain ⟨a,d,q,h⟩ := assemble _ z c e (fun i b => b ∈ (C.X i).directF ι p) f
  subst x
  rw [Dia.MH_inside₀]
  exact (C.logF_tracks p).cl_mem (Theory.Sub.mem_eval.mpr q) d

theorem descend_witness {R : Type} [CommRing R] (D : Dia (QP R)) (r : R →+* ℂ)
    (p d : ℤ) (x : (D.pt r).B ℂ) (h : HasWitness D r p d x) :
    x ∈ (D.MH r).F p := by
  obtain ⟨z,c,g,e,w⟩ := h
  rw [show D.MH r = _ from (D.MH_bc r ι).symm]
  exact on_complex (D.bc r) p x z c e fun i =>
    recorded_of_vertex (D.X i) r _ (((diaStage D r).eval_deg_iff _).mp g i) (w i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
