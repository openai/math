module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Frame

/-!
Filtered splittings on pool constants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open _root_.CategoryTheory CategoryTheory Log

variable {C : Context} (P : Pool C) {U V W : Primary}

def Filtered (f : P.D U ⟶ P.D V) : Prop :=
  P.incF U ≫ f ≫ P.projJ V = 0

def onF (f : P.D U ⟶ P.D V) : P.F U ⟶ P.F V :=
  P.incF U ≫ f ≫ P.projF V

def onJ (f : P.D U ⟶ P.D V) : P.J U ⟶ P.J V :=
  P.incJ U ≫ f ≫ P.projJ V

lemma filtered_dmap (U V) (f) : P.Filtered (P.dmap U V f) :=
  P.dmap_filtered ..

lemma filtered_mapD (f : U ⟶ V) : P.Filtered (P.mapD f) :=
  P.dmap_filtered ..

@[simp] lemma onF_mapD (f : U ⟶ V) : P.onF (P.mapD f) = P.mapF f := rfl
@[simp] lemma onJ_mapD (f : U ⟶ V) : P.onJ (P.mapD f) = P.mapJ f := rfl

@[simp] lemma onF_id : P.onF (𝟙 (P.D U)) = 𝟙 _ := by simp [onF]
@[simp] lemma onJ_id : P.onJ (𝟙 (P.D U)) = 𝟙 _ := by simp [onJ]
@[simp] lemma onF_zero : P.onF (0 : P.D U ⟶ P.D V) = 0 := by simp [onF]
@[simp] lemma onJ_zero : P.onJ (0 : P.D U ⟶ P.D V) = 0 := by simp [onJ]

@[simp] lemma onF_add (f g : P.D U ⟶ P.D V) :
    P.onF (f + g) = P.onF f + P.onF g := by rw [onF,Preadditive.add_comp,Preadditive.comp_add]; rfl

@[simp] lemma onJ_add (f g : P.D U ⟶ P.D V) :
    P.onJ (f + g) = P.onJ f + P.onJ g := by rw [onJ,Preadditive.add_comp,Preadditive.comp_add]; rfl

namespace Filtered

variable {P} {f : P.D U ⟶ P.D V} {g : P.D V ⟶ P.D W}

@[reassoc] lemma inc (hf : P.Filtered f) :
    P.onF f ≫ P.incF V = P.incF U ≫ f := by
  simpa [onF] using (P.split V).factor_i (P.incF U ≫ f)
    (by rw [Category.assoc]; exact hf)

@[reassoc] lemma proj (hf : P.Filtered f) :
    P.projJ U ≫ P.onJ f = f ≫ P.projJ V :=
  (P.split U).factor_p _ hf

lemma comp (hf : P.Filtered f) (hg : P.Filtered g) : P.Filtered (f ≫ g) := by
  rw [Filtered, Category.assoc, ← hf.inc_assoc,hg, Limits.comp_zero]

lemma compF (hf : P.Filtered f) :
    P.onF (f ≫ g) = P.onF f ≫ P.onF g := by
  rw [onF,Category.assoc, ← hf.inc_assoc]
  rfl

lemma compJ (hg : P.Filtered g) :
    P.onJ (f ≫ g) = P.onJ f ≫ P.onJ g := by
  rw [onJ, Category.assoc, ← hg.proj]
  simp only [onJ,Category.assoc]

end Filtered

/-- Filtered splitting on D for a primary sequence. -/
structure FilteredSplit (i : U ⟶ V) (p : V ⟶ W)
    extends Wide.Splitting (P.mapD i) (P.mapD p) where
  filtered_r : P.Filtered r
  filtered_s : P.Filtered s

namespace FilteredSplit
variable {P} {i : U ⟶ V} {p : V ⟶ W} (t : P.FilteredSplit i p)

def splF : Wide.Splitting (P.mapF i) (P.mapF p) where
  r := P.onF t.r
  s := P.onF t.s
  zero := by
    simpa [(P.filtered_mapD i).compF] using congrArg P.onF t.zero
  i_r := by
    simpa [(P.filtered_mapD i).compF] using congrArg P.onF t.i_r
  s_p := by simpa [t.filtered_s.compF] using congrArg P.onF t.s_p
  total := by
    simpa [t.filtered_r.compF,(P.filtered_mapD p).compF] using congrArg P.onF t.total

def splJ : Wide.Splitting (P.mapJ i) (P.mapJ p) where
  r := P.onJ t.r
  s := P.onJ t.s
  zero := by
    simpa [(P.filtered_mapD p).compJ] using congrArg P.onJ t.zero
  i_r := by simpa [t.filtered_r.compJ] using congrArg P.onJ t.i_r
  s_p := by simpa [(P.filtered_mapD p).compJ] using congrArg P.onJ t.s_p
  total := by
    simpa [(P.filtered_mapD i).compJ,t.filtered_s.compJ] using congrArg P.onJ t.total

end FilteredSplit

variable (C)

/-- A family of filtered splittings over the pools with uniform control. -/
structure SplitFamily (i : U ⟶ V) (p : V ⟶ W) where
  split (P : Pool C) : P.FilteredSplit i p
  shows_r : Shows C (fun P => (split P).r)
  shows_s : Shows C (fun P => (split P).s)

variable {C} {i : U ⟶ V} {p : V ⟶ W}

lemma shows_onF {f : (P : Pool C) → P.D U ⟶ P.D V} (hf : Shows C f) :
    Shows C (fun P => P.onF (f P)) :=
  (shows_incF C U).comp (hf.comp (shows_projF C V))

lemma shows_onJ {f : (P : Pool C) → P.D U ⟶ P.D V} (hf : Shows C f) :
    Shows C (fun P => P.onJ (f P)) :=
  (shows_incJ C U).comp (hf.comp (shows_projJ C V))

namespace SplitFamily
variable (t : SplitFamily C i p)

lemma shows_rF : Shows C (fun P => (t.split P).splF.r) :=
  shows_onF t.shows_r
lemma shows_sF : Shows C (fun P => (t.split P).splF.s) :=
  shows_onF t.shows_s
lemma shows_rJ : Shows C (fun P => (t.split P).splJ.r) :=
  shows_onJ t.shows_r
lemma shows_sJ : Shows C (fun P => (t.split P).splJ.s) :=
  shows_onJ t.shows_s
end SplitFamily

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
