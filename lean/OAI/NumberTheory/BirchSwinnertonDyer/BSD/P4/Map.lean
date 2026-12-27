module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.OddArch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.WindBreeze
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.Op
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sem
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Len

/-!
# Reading archimedean slots

For unary words, a sensor, and an archimedean pane, we read sections
as a vector of arch coordinates (Betti convention). These maps take
values directly in the ambient category. Here we only define them;
see further `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Reader` for verification and use.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open _root_.CategoryTheory CategoryTheory P2 P3 Log SharedCat

variable {R : Realization} [R.World] {p : Nat.Primes} (S : Sense R p Unit)

/-! ## Evaluation conventions -/

/-- Realized unary object. -/
abbrev watch (A : RawOver (R.palette {S.dir})) :=
  (R.eye p S.n).obj A.raw

/-- Inclusion into sensors has expected effect in the ambient category. -/
abbrev watchIso (A : RawOver (R.palette {S.dir})) :
    S.watch A ≅ S.apply.obj ((Obj.toReps S.breezeOver).obj A) :=
  (S.applyReps.app (S.breezeOver.obj A)).symm

@[reassoc] lemma watch_map {A B} (f : A ⟶ B) :
    (S.watchIso A).hom ≫ S.apply.map ((Obj.toReps S.breezeOver).map f)
    = (R.eye p S.n).map f.raw ≫ (S.watchIso B).hom :=
  (S.applyReps.inv.naturality (S.breezeOver.map f)).symm

abbrev screen (X : Sh Unit (STw p Unit) (Obj S.P)) (D : Pole) :=
  S.apply.obj ((Γ X).obj (STw.path p D))

attribute [local instance_reducible] TMap.ofHom

def screenIso (D : Pole) :
    S.watch ((R.sWire S.dir).obj D) ≅ S.screen (S.X 1) D :=
  S.watchIso _ ≪≫ S.apply.mapIso (S.breeze.app D)

/-- Projection to slot. -/
abbrev screenπ (w : Wrd Unit) (D : Pole) (z : Cut (STw p Unit)) :
    S.screen (S.X w) D ⟶ S.screen (S.slot w [z]) D :=
  S.apply.map ((Γmap (QSlot.π (S.X w) [z])).app (STw.path p D))

section
variable {v : Place ℚ}

def lit (a : Pane v) (D : Pole) (z : Cut (STw p Unit)) :
    S.watch (a.obj (R.sWire S.dir)) ⟶ S.screen (S.slot 1 [z]) D :=
  (S.watchIso _).hom ≫ S.apply.map (S.breeze.flash a D z)

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.STw.Files (p : Nat.Primes)
    (a : Pane v) (D : Pole) (z : Cut (STw p Unit)) :=
  a.Filed (TMap.ofHom (STw.path p)) D z

variable {a : Pane v} {D : Pole} {z : Cut (STw p Unit)}
lemma isIso_lit (h : STw.Files p a D z) : IsIso (S.lit a D z) := by
  have := S.breeze.isIso_flash h
  unfold lit
  infer_instance

@[reassoc]
lemma read_lit (h : STw.Files p a D z) :
    (R.eye p S.n).map (a.read (R.sWire S.dir) D).raw ≫ S.lit a D z
    = (S.screenIso D).hom ≫ S.screenπ 1 D z := by
  rw [lit, ← watch_map_assoc, ← Functor.map_comp, S.breeze.read_flash h]
  simp [screenIso, screenπ]

end

/-! ## Reader -/

variable (w : Wrd Unit)
variable (s t : ℝ) (D : Pole) (z : Cut (STw p Unit))

abbrev _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AP (s t : ℝ) := Pane.band (.infinite ()) s t

abbrev bandL (m : BSD.Shape) (s t : ℝ) : Raw R.A :=
  (Raw.copies m).obj ((AP s t).obj (R.sWire S.dir)).raw

abbrev eyeL (m : BSD.Shape) (s t : ℝ) :=
  (R.eye p S.n).obj (S.bandL m s t)

abbrev eyeProj (m : BSD.Shape) (s t : ℝ) (i : m) :
    S.eyeL m s t ⟶ S.watch ((AP s t).obj (R.sWire S.dir)) :=
  (R.eye p S.n).map (Raw.sumProj _ i)

abbrev eyeIncl (m : BSD.Shape) (s t : ℝ) (i : m) :
    S.watch ((AP s t).obj (R.sWire S.dir)) ⟶ S.eyeL m s t :=
  (R.eye p S.n).map (Raw.sumIncl (fun _ => ((AP s t).obj (R.sWire S.dir)).raw) i)

abbrev rowView (i : w.ι) (c : Cut ℝ) :
    S.screen (S.slot w [z]) D ⟶ S.screen (S.slot 1 [z]) D :=
  S.apply.map (((WOp.readRow w i c).eval S [z]).Γ.app
    (STw.path p D) (STw.path p D) (by simp))

/-- Betti reading isomorphism of the slot at matched endpoint. -/
def reader :
    S.screen (S.slot w [z]) D ⟶ S.eyeL w.ι s t := by
  classical
  refine if h : STw.Files p (AP s t) D z then ?_ else 0
  have := S.isIso_lit h
  exact ∑ i, S.rowView w D z i 0 ≫ inv (S.lit ..) ≫ S.eyeIncl _ s t i

lemma eye_total (m : BSD.Shape) :
    ∑ i, S.eyeProj m s t i ≫ S.eyeIncl m s t i = 𝟙 _ := by
  simp_rw [eyeProj,eyeIncl, ← Functor.map_comp]
  rw [← Functor.map_sum, Raw.sum_total, (R.eye p S.n).map_id]

variable {m : BSD.Shape}

@[reassoc]
lemma eye_dot (i j : m) :
    S.eyeIncl m s t i ≫ S.eyeProj m s t j = if i = j then 𝟙 _ else 0 := by
  rw [eyeProj,eyeIncl,← Functor.map_comp]
  split_ifs with h
  · subst j; simp
  · rw [Raw.sumIncl_proj_ne h, Functor.map_zero]

variable {s t D z}

@[reassoc] lemma reader_row_zero (h : STw.Files p (AP s t) D z) (i : w.ι) :
    S.reader w s t D z ≫ S.eyeProj _ s t i ≫ S.lit _ D z =
    S.rowView w D z i 0 := by
  have := S.isIso_lit h
  rw [reader,dite_eq_left h, Preadditive.sum_comp]
  simp only [Category.assoc, eye_dot_assoc]
  rw [Finset.sum_eq_single i]
  · simp
  · intros; simp_all
  · simp

lemma eyeProj_ext {X} {f g : X ⟶ S.eyeL m s t}
    (h : ∀ i, f ≫ S.eyeProj m s t i = g ≫ S.eyeProj m s t i) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← S.eye_total]
  simp_rw [Preadditive.comp_sum, ← Category.assoc,h]

lemma eyeIncl_ext {X} {f g : S.eyeL m s t ⟶ X}
    (h : ∀ i, S.eyeIncl m s t i ≫ f = S.eyeIncl m s t i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← S.eye_total]
  simp_rw [Preadditive.sum_comp, Category.assoc,h]

variable (s t D z)

/-- Betti display of sections on an arch band. -/
def slide : S.screen (S.X w) D ⟶ S.eyeL w.ι s t :=
  S.screenπ w D z ≫ S.reader w s t D z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
