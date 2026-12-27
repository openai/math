module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Rep.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relabel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Base unit

The presentation of the base differs from the unit matrix only by
relabeling. Columns and rows are the raw coordinate maps relative
to this identification.
-/

namespace BSD.P2.Box.Rep

open Log

variable {I : Type} {P : Type*} [AddCommGroup P] [Lattice P] [Mass P ℝ] {r : P}
variable [IsOrderedAddMonoid P] [Fresh P] [Positive r]
variable {C : Type*} [Category C] [Preadditive C] {V : Box I r ⥤ C} [Binary V]
variable {A : Type*} [Ring A] {D E F : Box I r} {u : Route I P}


variable (ρ : Rep V A)

/-- Relabeling from the unit. -/
def unitLabel : Proj.Relabel (Raw.unit A) (ρ.rect.obj base) where
  e _ := (Equiv.equivPUnit (Index (base : Box I r))).symm
  natural _ _ _ := (ρ.entry_base _ _).trans (Matrix.one_apply_eq (α := A) ()).symm

def unit : Raw.unit A ≅ ρ.rect.obj base := ρ.unitLabel.iso

lemma unit_hom_entry (j i) : ρ.unit.hom.matrix j i = 1 := ρ.entry_base _ _

lemma unit_inv_entry (j i) : ρ.unit.inv.matrix j i = 1 :=
  Matrix.one_apply_eq (α := A) ()

lemma unit_hom_over (T : Subring A) : ρ.unit.hom.over T :=
  fun _ _ => ρ.unit_hom_entry _ _ ▸ T.one_mem

lemma unit_inv_over (T : Subring A) : ρ.unit.inv.over T :=
  fun _ _ => ρ.unit_inv_entry _ _ ▸ T.one_mem

@[reassoc]
lemma unit_loop (h : IsLoop r u) :
    Raw.scalar A (ρ.loop h) ≫ ρ.unit.hom = ρ.unit.hom ≫ h.eval ρ.rect :=
  ρ.unitLabel.square ρ.unitLabel (Proj.Hom.rep (Raw.scalar A (ρ.loop h)))
    (Proj.Hom.rep (h.eval ρ.rect)) (fun _ _ _ => ρ.entry_loop h _ _)

lemma entry_c (k : D.Index) (j i) :
    (c ρ.rect D k).matrix j i = (ρ.rect.obj D).proj k i := by
  rw [c, ρ.entry_eval, ρ.entry_obj]
  exact ρ.loop_congr _ _ (by simp)

lemma entry_d (k : D.Index) (j i) :
    (d ρ.rect D k).matrix j i = (ρ.rect.obj D).proj j k := by
  rw [d, ρ.entry_eval, ρ.entry_obj]
  exact ρ.loop_congr _ _ (by simp)

lemma unit_d (k : D.Index) :
    ρ.unit.hom ≫ d ρ.rect D k = Raw.coordIncl (ρ.rect.obj D) k := by
  have hh := ρ.unitLabel.square (.refl _) (Raw.coordIncl (ρ.rect.obj D) k).rep
    (d ρ.rect D k).rep (fun _ _ _ => ρ.entry_d k _ _)
  exact hh.symm.trans (Category.comp_id _)

lemma c_unit (k : D.Index) :
    c ρ.rect D k ≫ ρ.unit.inv = Raw.coordProj (ρ.rect.obj D) k := by
  have hh := (Proj.Relabel.refl _).square ρ.unitLabel.symm (c ρ.rect D k).rep
    (Raw.coordProj (ρ.rect.obj D) k).rep (fun _ _ _ => (ρ.entry_c k _ _).symm)
  exact hh.trans (Category.id_comp _)

namespace Action

variable {C' : Type*} [Category C'] [Preadditive C']
variable {ρ} {W : Box I r ⥤ C'} [Binary W] (σ : ρ.Action W)

lemma compare_unit (G : ∀ X, Raw.Frame σ.act X) :
    (Raw.Frame.functor G).map ρ.unit.hom ≫ (σ.compare G base).hom =
      (G _).unitIso.hom := by
  rw [σ.compare_base G default]
  apply (G _).incl_ext
  intro i
  change (G (Raw.unit A)).incl () ≫ (G _).map (G _) ρ.unit.hom ≫ _ =
    (G (Raw.unit A)).incl () ≫ (G (Raw.unit A)).proj ()
  rw [Raw.Frame.incl_map_proj,Raw.Frame.incl_proj,ρ.unit_hom_entry]
  exact congrArg σ.act (Matrix.one_apply_eq ()).symm

end Action
end BSD.P2.Box.Rep

end OAI.NumberTheory.BirchSwinnertonDyer
