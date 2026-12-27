module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks.Arith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.PoleDefs

/-!
# Rational actions on blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks

open _root_.CategoryTheory CategoryTheory MonoidalCategory P2 P2.H SharedCat
open scoped RHom
open _root_.OAI.NumberTheory.BirchSwinnertonDyer

attribute [-simp] End.one_def End.mul_def

variable {ι : Type*} [Fintype ι] {A : Arith} {X Y Z M N : A.C}
variable (b : Blocks ι (End M))

def rat : Blocks ι (RHom M M) := b.map (RHom.mapEnd M)

lemma rat_p (i) : b.rat.p i = RHom.map (b.p i).coeHom := rfl

lemma rat_sel (s) : b.rat.sel s = RHom.map (b.sel s).coeHom := b.map_sel ..

lemma gen_rat_p (i) : (b.rat.p i).gen = (b.gen.p i).coeHom := rfl

lemma gen_rat_sel (s) : (b.rat.sel s).gen = (b.gen.sel s).coeHom := by
  rw [rat_sel, gen_sel]
  rfl

lemma whisker_rat_p (X) (i) : (b.whisker X).rat.p i = (b.rat.p i).left X :=
  RHom.map_whiskerLeft ..

lemma whisker_rat_sel (X) (s) : (b.whisker X).rat.sel s = (b.rat.sel s).left X := by
  rw [rat_sel, whisker_sel, rat_sel]
  exact RHom.map_whiskerLeft ..

lemma map_console (g : ι → (X ≅ Y)) :
    (RIso.map (b.console g)).hom = ∑ i, (RHom.map (g i).hom).tensor (b.rat.p i) := by
  change RHom.map (b.panel _) = _
  simp only [panel, RHom.map_sum, RHom.map_tensorHom, rat_p]

lemma map_console_control (g : ι → (X ≅ X)) :
    (RIso.map (b.console g)).hom =
      (b.whisker X).rat.control (fun i ↦ (RHom.map (g i).hom).right M) := by
  rw [map_console, control_def]
  simp only [whisker_rat_p, RHom.mul_def, RHom.left_comp_right]

lemma commute_map_console {g : ι → (X ≅ X)} {f : RHom (X⊗M) (X⊗M)}
    (h : ∀ i, Commute f ((b.rat.p i).left X))
    (h' : ∀ i, Commute f ((RHom.map (g i).hom).right M)) :
    Commute f (RIso.map (b.console g)).hom := by
  rw [map_console_control]
  apply commute_control _ _ h'
  simpa only [whisker_rat_p] using h

lemma commute_left_map_console (g : ι → (X ≅ X)) {r : RHom M M}
    (h : ∀ i, Commute r (b.rat.p i)) :
    Commute (r.left X) (RIso.map (b.console g)).hom :=
  b.commute_map_console (fun i ↦ (h i).map (RHom.leftEnd X M))
    (fun _ ↦ (RHom.commute_right_left ..).symm)

lemma commute_right_map_console {g : ι → (X ≅ X)} {r : RHom X X}
    (h : ∀ i, Commute r (RHom.map (g i).hom)) :
    Commute (r.right M) (RIso.map (b.console g)).hom :=
  b.commute_map_console (fun _ ↦ RHom.commute_right_left ..)
    (fun i ↦ (h i).map (RHom.rightEnd X M))

lemma commute_console_console {ι' : Type*} [Fintype ι'] {c : Blocks ι' (End M)}
    {g : ι → (X ≅ X)} {g' : ι' → (X ≅ X)}
    (h : ∀ i j, Commute (b.rat.p i) (c.rat.p j))
    (h' : ∀ i j, Commute (RHom.map (g i).hom) (RHom.map (g' j).hom)) :
    Commute (RIso.map (b.console g)).hom (RIso.map (c.console g')).hom :=
  (b.commute_map_console
    (fun i ↦ (c.commute_left_map_console g' (h i)).symm)
    (fun i ↦ (c.commute_right_map_console (h' i)).symm)).symm

lemma conj_map_console {c : Blocks ι (End N)}
    {e : RIso X Y} {e' : RIso M N}
    {g : ι → (X ≅ X)} {g' : ι → (Y ≅ Y)}
    (h : ∀ i, e'.conj (b.rat.p i) = c.rat.p i)
    (h' : ∀ i, e.conj (RHom.map (g i).hom) = RHom.map (g' i).hom) :
    (e.tensor e').conj (RIso.map (b.console g)).hom = (RIso.map (c.console g')).hom := by
  rw [map_console, map_console, map_sum]
  simp only [RIso.tensor_conj, h, h']

lemma commute_rat_map_iff [Bundle M] (f : End M) (i) :
    Commute (RHom.map f.coeHom) (b.rat.p i) ↔ Commute f (b.p i) := by
  change Commute (RHom.mapEnd M f) (RHom.mapEnd M (b.p i)) ↔ _
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, RHom.mapEnd_apply, RHom.mapEnd_apply, RHom.map_injective.eq_iff]
  rfl

variable {b}

lemma Split.lattice_conj_p {P : Subobject M} (h : b.Split P) (hp : H.liftCut P = ⊤) (i) :
    (RIso.lattice P hp).symm.conj (b.rat.p i) = h.cut.rat.p i := by
  rw [← RIso.conj_symm, RingEquiv.symm_apply_eq]
  symm
  rw [RIso.conj_eq_iff, RIso.lattice_hom, rat_p, rat_p, ← RHom.map_comp, ← RHom.map_comp, h.cut_p_arrow]

lemma Split.lattice_conj_sel {P : Subobject M} (h : b.Split P) (hp : H.liftCut P = ⊤) (s) :
    (RIso.lattice P hp).symm.conj (b.rat.sel s) = h.cut.rat.sel s := by
  classical
  rw [sel_def, sel_def, map_sum]
  simp only [h.lattice_conj_p hp]

lemma Split.push_rat {r : RHom M M} {U : Cut M} (h : b.gen.Split U)
    (hr : ∀ i, Commute r (b.rat.p i)) :
    b.gen.Split (r.push U) := by
  intro i
  have k := congrArg RHom.gen (hr i).eq
  rw [RHom.gen_mul, RHom.gen_mul, gen_rat_p] at k
  rw [Subobject.MapsTo, RHom.push, ← Subobject.push_comp, ← k, Subobject.push_comp]
  exact Subobject.push_mono _ (h i)

lemma push_gen_sub (b : Blocks ι (End M)) (e : RIso M M)
    (h : ∀ i, Commute e.hom (b.rat.p i)) (s) :
    e.push (b.gen.sub s) = b.gen.sub s := by
  have k := congrArg RHom.gen (b.rat.commute_sel h s).eq
  rw [RHom.gen_mul, RHom.gen_mul, gen_rat_sel] at k
  change Subobject.push e.hom.gen _ = _
  rw [sub_eq_push, ← Subobject.push_comp, k, Subobject.push_comp]
  have he : Subobject.push e.hom.gen ⊤ = ⊤ := by
    rw [Subobject.push_top, Subobject.image_eq_top_iff]
    infer_instance
  rw [he]

variable (b)

lemma rank_rat_sel (s) : (b.rat.sel s).rank = size (b.gen.sub s) := by
  rw [RHom.rank, gen_rat_sel, sub_eq_push, Subobject.push_top]
  rfl

lemma sum_rank_rat_p : ∑ i, (b.rat.p i).rank = mass M := by
  rw [mass, ← size_top, b.gen.split_top.size]
  simp only [RHom.rank, gen_rat_p, Subobject.push_top]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blocks
