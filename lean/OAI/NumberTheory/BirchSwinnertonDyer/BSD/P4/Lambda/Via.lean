module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.EvalFull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lambda.Path

/-!
# Running raw morphisms

Interpret raw finite-local matrices (bounded denominators) on the adic
realizations. At infinity, use the Banach interpretation as usual. For
rational raw matrices, both commute with rational evaluation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Graph Log P3.Vol

variable {R : P2.Realization} {X Y Z : Raw R.A}

abbrev model (X : Raw R.A) := R.W.evalA.obj X

def qFrame (X : Raw R.A) : Raw.Frame R.W.actAQ X.rational where
  obj := model X
  incl := Lat.evalIncl R.W.actA X
  proj := Lat.evalProj R.W.actA X
  incl_proj := Lat.evalIncl_proj R.W.actA X
  total := Lat.eval_total R.W.actA X

def rFrame (X : Raw R.A) :
    Raw.Frame (RingHom.id (End R.W.arch)) X.real where
  obj := (model X).arch
  incl i := (Lat.evalIncl R.W.actA X i).arch
  proj i := (Lat.evalProj R.W.actA X i).arch
  incl_proj := ((qFrame X).push (Lat.archFunctor _)).incl_proj
  total := ((qFrame X).push (Lat.archFunctor _)).total

def fFrame (p : Nat.Primes) (X : Raw R.A) : Raw.Frame (R.fc p) (X.finite p) where
  obj := (model X).adic p
  incl i := (Lat.evalIncl R.W.actA X i).adic p
  proj i := (Lat.evalProj R.W.actA X i).adic p
  incl_proj i j := (((qFrame X).push (Lat.adicFunctor _ p)).incl_proj i j).trans
    (R.fc_af p _).symm
  total := ((qFrame X).push (Lat.adicFunctor _ p)).total

def runQ (f : X.rational ⟶ Y.rational) : model X ⟶ model Y :=
  (qFrame X).map (qFrame Y) f

def runR (f : X.real ⟶ Y.real) : (model X).arch.obj ⟶ (model Y).arch.obj :=
  ((rFrame X).map (rFrame Y) f).hom

def runF (p : Nat.Primes) (f : X.finite p ⟶ Y.finite p) :
    (model X).adic p ⟶ (model Y).adic p :=
  (fFrame p X).map (fFrame p Y) f

lemma runQ_rational (f : X ⟶ Y) : runQ f.rational = R.W.evalA.map f :=
  Lat.rawFrame_map R.W.actA f

lemma runR_eval (f : X.real ⟶ Y.real) :
    runR f = ((Ban.evalRaw (RingHom.id _)).map f).hom := rfl

lemma runR_toReal (f : X.rational ⟶ Y.rational) : runR f.toReal = (runQ f).arch.hom :=
  congrArg Ban.Hom.hom (Raw.Frame.push_map (Lat.archFunctor _) (qFrame X) (qFrame Y) f)

lemma runQ_id : runQ (𝟙 (X.rational)) = 𝟙 (model X) :=
  (qFrame X).map_id

lemma runQ_comp (f : X.rational ⟶ Y.rational) (g : Y.rational ⟶ Z.rational) :
    runQ (f ≫ g) = runQ f ≫ runQ g :=
  (qFrame X).map_comp (qFrame Y) (qFrame Z) f g

lemma runQ_add (f g : X.rational ⟶ Y.rational) :
    runQ (f + g) = runQ f + runQ g :=
  (qFrame X).map_add (qFrame Y) f g

lemma runQ_zero : runQ (0 : X.rational ⟶ Y.rational) = 0 := by
  simpa using (runQ_add (0 : X.rational ⟶ Y.rational) 0)

lemma runR_id : runR (𝟙 (X.real)) = 𝟙 ((model X).arch.obj) :=
  congrArg Ban.Hom.hom ((rFrame X).map_id)

lemma runR_comp (f : X.real ⟶ Y.real) (g : Y.real ⟶ Z.real) :
    runR (f ≫ g) = runR f ≫ runR g :=
  congrArg Ban.Hom.hom ((rFrame X).map_comp (rFrame Y) (rFrame Z) f g)

lemma runR_add (f g : X.real ⟶ Y.real) :
    runR (f + g) = runR f + runR g :=
  congrArg Ban.Hom.hom ((rFrame X).map_add (rFrame Y) f g)

lemma runR_zero : runR (0 : X.real ⟶ Y.real) = 0 := by
  simpa using (runR_add (0 : X.real ⟶ Y.real) 0)

variable (p : Nat.Primes)

lemma runF_id : runF p (𝟙 (X.finite p)) = 𝟙 ((model X).adic p) :=
  (fFrame p X).map_id

lemma runF_comp (f : X.finite p ⟶ Y.finite p) (g : Y.finite p ⟶ Z.finite p) :
    runF p (f ≫ g) = runF p f ≫ runF p g :=
  (fFrame p X).map_comp (fFrame p Y) (fFrame p Z) f g

lemma runF_add (f g : X.finite p ⟶ Y.finite p) :
    runF p (f + g) = runF p f + runF p g :=
  (fFrame p X).map_add (fFrame p Y) f g

lemma runF_zero : runF p (0 : X.finite p ⟶ Y.finite p) = 0 := by
  simpa using (runF_add p (0 : X.finite p ⟶ Y.finite p) 0)

lemma runQ_sum {α : Type*} (s : Finset α) (f : α → (X.rational ⟶ Y.rational)) :
    runQ (∑ a ∈ s, f a) = ∑ a ∈ s, runQ (f a) := by
  classical
  induction s using Finset.induction_on <;> simp [*, runQ_zero, runQ_add]

lemma runQ_entry (f : X.rational ⟶ Y.rational) (i j) :
    (Lat.evalIncl R.W.actA X i) ≫ runQ f ≫ (Lat.evalProj R.W.actA Y j) =
      (R.W.actAQ (f.matrix j i)).coeHom :=
  (qFrame X).incl_map_proj (qFrame Y) f i j

lemma runR_sum {α : Type*} (s : Finset α) (f : α → (X.real ⟶ Y.real)) :
    runR (∑ a ∈ s, f a) = ∑ a ∈ s, runR (f a) := by
  classical
  induction s using Finset.induction_on <;> simp [*, runR_zero, runR_add]

lemma runR_entry (f : X.real ⟶ Y.real) (i j) :
    (Lat.evalIncl R.W.actA X i).arch.hom ≫ runR f ≫ (Lat.evalProj R.W.actA Y j).arch.hom =
      (f.matrix j i).coeHom.hom :=
  congrArg Ban.Hom.hom ((rFrame X).incl_map_proj (rFrame Y) f i j)

lemma runF_sum {α : Type*} (s : Finset α) (f : α → (X.finite p ⟶ Y.finite p)) :
    runF p (∑ a ∈ s, f a) = ∑ a ∈ s, runF p (f a) := by
  classical
  induction s using Finset.induction_on <;> simp [*, runF_zero, runF_add]

lemma runF_entry (f : X.finite p ⟶ Y.finite p) (i j) :
    (Lat.evalIncl R.W.actA X i).adic p ≫ runF p f ≫ (Lat.evalProj R.W.actA Y j).adic p =
      (R.fc p (f.matrix j i)).coeHom :=
  (fFrame p X).incl_map_proj (fFrame p Y) f i j

lemma runF_ext {f g : (model X).adic p ⟶ (model Y).adic p}
    (h : ∀ i j,
      (Lat.evalIncl R.W.actA X i).adic p ≫ f ≫ (Lat.evalProj R.W.actA Y j).adic p =
      (Lat.evalIncl R.W.actA X i).adic p ≫ g ≫ (Lat.evalProj R.W.actA Y j).adic p) :
    f = g :=
  (fFrame p X).entry_ext (fFrame p Y) h

lemma runF_toFinite (f : X.rational ⟶ Y.rational) :
    runF p (f.toFinite p) = (runQ f).adic p := by
  apply runF_ext
  intro i j
  rw [runF_entry, ← Lat.comp_adic, ← Lat.comp_adic, runQ_entry]
  exact R.fc_af p _

lemma runR_real (f : X ⟶ Y) :
    runR f.real = (R.W.evalA.map f).arch.hom := by
  rw [← runQ_rational]
  exact runR_toReal _

lemma runF_finite (f : X ⟶ Y) :
    runF p (f.finite p) = (R.W.evalA.map f).adic p := by
  rw [← runQ_rational]
  exact runF_toFinite _ _

def run (v : Place ℚ) (a : X.real ⟶ Y.real) (b : ∀ p, X.finite p ⟶ Y.finite p) :
    (model X).toQ.realize v ⟶ (model Y).toQ.realize v :=
  match v with
  | .infinite _ => runR a
  | .finite p => runF p (b p)

variable (v : Place ℚ)

lemma run_id : run v (𝟙 X.real) (fun _ => 𝟙 _) = 𝟙 _ := by
  cases v with
  | infinite => exact runR_id
  | finite p => exact runF_id p

lemma run_zero : run v (0 : X.real ⟶ Y.real) (fun _ => 0) = 0 := by
  cases v with
  | infinite => exact runR_zero
  | finite p => exact runF_zero p

lemma run_comp (a : X.real ⟶ Y.real) (b : ∀ p, X.finite p ⟶ Y.finite p)
    (c : Y.real ⟶ Z.real) (d : ∀ p, Y.finite p ⟶ Z.finite p) :
    run v (a ≫ c) (fun p => b p ≫ d p) = run v a b ≫ run v c d := by
  cases v with
  | infinite => exact runR_comp a c
  | finite p => exact runF_comp p _ _

lemma run_sum {α : Type*} (s : Finset α)
    (a : α → (X.real ⟶ Y.real)) (b : α → ∀ p, X.finite p ⟶ Y.finite p) :
    run v (∑ i ∈ s, a i) (fun p => ∑ i ∈ s, b i p) = ∑ i ∈ s, run v (a i) (b i) := by
  cases v with
  | infinite => exact runR_sum s a
  | finite p => exact runF_sum p s (fun i => b i p)

lemma run_congr {a a' : X.real ⟶ Y.real} {b b' : ∀ p, X.finite p ⟶ Y.finite p}
    (ha : a = a') (hb : ∀ p, b p = b' p) :
    run v a b = run v a' b' := by rw [ha, funext hb]

lemma run_realize (f : X.rational ⟶ Y.rational) :
    run v f.toReal f.toFinite = QForm.realizeMap v (runQ f).toQ := by
  rw [Lat.realizeMap_toQ]
  cases v with
  | infinite => exact runR_toReal f
  | finite p => exact runF_toFinite p f

lemma run_integral (f : X ⟶ Y) :
    run v f.real f.finite = QForm.realizeMap v (R.W.evalA.map f).toQ := by
  rw [← runQ_rational]
  exact run_realize _ _

end BSD.P4.Lambda

/-!
## Paths and keys of frames

Evaluate a raw frame as a path from the power of the model unit.
Extract its key. Any other choice of coordinates at source (in rational
forms) gives the same key. In particular we can take powers of W itself
and obtain the local path with entries given directly by those of the raw
frame.
-/

namespace BSD.P4.Lambda

open _root_.CategoryTheory CategoryTheory Graph Log P3.Vol

/-- Concrete powers: preferred integral models, convenient also for origins. -/
def powerFixture {P : Probe} [P.Saturated] (ι : Type) [Fintype ι] (W : Lat P) :
    Fixture ι W (W.power ι) where
  col := Lat.ι _
  row := Lat.π _
  col_row_self := Lat.ι_π_self _
  col_row_ne := Lat.ι_π_ne _
  total := Lat.pi_total _

def powerFixtureQ {P : Probe} [P.Saturated] (ι : Type) [Fintype ι] (W : Lat P) :
    Fixture ι W.toQ (W.power ι).toQ :=
  (powerFixture ι W).image (Lat.toQFunctor P)

abbrev tile (R : P2.Realization) := model (Raw.unit R.A)

def tileIso (R : P2.Realization) : tile R ≅ R.W :=
  (Lat.rawFrame R.W.actA _).unitIso

variable {ι : Type} [Fintype ι]

/-- Evaluated columns jointly detect arrows. -/
lemma realize_col_ext {P : Probe} [P.Saturated] {W U : QForm P} (b : Fixture ι W U)
    (v : Place ℚ) {V} {f g : U.realize v ⟶ V}
    (h : ∀ i, QForm.realizeMap v (b.col i) ≫ f = QForm.realizeMap v (b.col i) ≫ g) :
    f = g :=
  (b.image (QForm.realizeFunctor P v)).col_ext h

namespace Frame

variable {R : P2.Realization} {X : Raw R.A} (f : Frame X ι)
  {U : QForm R.sat}

def see (v : Place ℚ) :
    Fixture ι ((tile R).toQ.realize v) ((model X).toQ.realize v) where
  col i := run v (f.arch.col i) (fun p => (f.fin p).col i)
  row i := run v (f.arch.row i) (fun p => (f.fin p).row i)
  col_row_self i := by
    rw [← run_comp, Fixture.col_row_self]
    simp only [Fixture.col_row_self, run_id]
  col_row_ne h := by
    rw [← run_comp]
    simp only [Fixture.col_row_ne _ h, run_zero]
  total := by
    simp only [← run_comp, ← run_sum, Fixture.total, run_id]

def via (b : Fixture ι (tile R).toQ U) :
    Path U (model X).toQ :=
  fun v => (b.image (QForm.realizeFunctor _ v)).mapIso (f.see v) (Iso.refl _)

@[reassoc] lemma via_col (b : Fixture ι (tile R).toQ U) (v) (i) :
    QForm.realizeMap v (b.col i) ≫ (f.via b v).hom = (f.see v).col i :=
  ((b.image (QForm.realizeFunctor _ v)).col_map (f.see v) (𝟙 _) i).trans
    (Category.id_comp _)

@[reassoc] lemma via_row (b : Fixture ι (tile R).toQ U) (v) (i) :
    (f.via b v).hom ≫ (f.see v).row i = QForm.realizeMap v (b.row i) :=
  ((b.image (QForm.realizeFunctor _ v)).map_row (f.see v) (𝟙 _) i).trans
    (Category.comp_id _)

lemma via_eq (b : Fixture ι (tile R).toQ U) (p : Path U (model X).toQ)
    (h : ∀ v i, QForm.realizeMap v (b.col i) ≫ (p v).hom = (f.see v).col i) :
    f.via b = p := by
  funext v
  apply Iso.ext
  apply realize_col_ext b
  intro i
  rw [via_col, h]

variable (ι R) in
abbrev base : Fixture ι (tile R).toQ ((tile R).power ι).toQ :=
  powerFixtureQ _ _

def key : Key R.sat :=
  (f.via (base ι R)).key

theorem via_key (b : Fixture ι (tile R).toQ U) :
    (f.via b).key = f.key := by
  refine Path.key_eq_source _ _ (b.mapIso (base ι R) (Iso.refl _)) ?_
  intro v
  apply realize_col_ext b
  intro i
  rw [← Category.assoc, ← QForm.realizeMap_comp,
    Fixture.mapIso_hom, b.col_map, Iso.refl_hom, Category.id_comp, via_col, via_col]

/-- Use W rather than the evaluated raw unit. -/
def path (b : Fixture ι R.W.toQ U) : Path U (model X).toQ :=
  f.via (b.pre ((Lat.toQFunctor _).mapIso (tileIso R)))

theorem path_key (b : Fixture ι R.W.toQ U) :
    (f.path b).key = f.key :=
  f.via_key _

@[reassoc] lemma path_col (b : Fixture ι R.W.toQ U) (v) (i) :
    QForm.realizeMap v (b.col i) ≫ (f.path b v).hom =
      (tileIso R).inv.realize v ≫ (f.see v).col i := by
  rw [path]
  let e := (Lat.toQFunctor _).mapIso (tileIso R)
  have h : b.col i = e.inv ≫ (b.pre e).col i := (Iso.inv_hom_id_assoc _ _).symm
  rw [h, QForm.realizeMap_comp, Category.assoc, via_col]
  rw [← Lat.realizeMap_toQ]
  rfl

lemma path_entry_arch (b : Fixture ι R.W.toQ U) (i j) :
    QForm.realizeMap (.infinite default) (b.col i) ≫
      (f.path b (.infinite default)).hom ≫ (Lat.evalProj R.W.actA X j).arch.hom =
      ((f.arch.col i).matrix j ()).coeHom.hom := by
  rw [path_col_assoc]
  exact runR_entry _ _ _

lemma path_entry_finite (b : Fixture ι R.W.toQ U) (p : Nat.Primes) (i j) :
    QForm.realizeMap (.finite p) (b.col i) ≫
      (f.path b (.finite p)).hom ≫ (Lat.evalProj R.W.actA X j).adic p =
      (R.fc p (((f.fin p).col i).matrix j ())).coeHom := by
  rw [path_col_assoc]
  exact runF_entry _ _ _ _

/-- Reading the frame path from column transport on free raw coordinates. -/
lemma key_read {L A : Raw R.A} (e : L ≅ Raw.unit R.A) (b : Fixture ι L A)
    (p : Path (model A).toQ (model X).toQ)
    (h : ∀ i, (R.W.evalA.map (b.col i)).arch.hom ≫ (p (.infinite default)).hom =
      runR (e.hom.real ≫ f.arch.col i))
    (h' : ∀ q i, (R.W.evalA.map (b.col i)).adic q ≫ (p (.finite q)).hom =
      runF q (e.hom.finite q ≫ (f.fin q).col i)) :
    p.key = f.key := by
  have hc (v : Place ℚ) (i : ι) :
      QForm.realizeMap v (R.W.evalA.map (b.col i)).toQ ≫ (p v).hom =
      QForm.realizeMap v (R.W.evalA.map e.hom).toQ ≫ (f.see v).col i := by
    rw [← run_integral _ e.hom, Lat.realizeMap_toQ]
    cases v with
    | infinite w =>
      obtain rfl : w = default := Subsingleton.elim ..
      exact (h i).trans (runR_comp ..)
    | finite q => exact (h' q i).trans (runF_comp ..)
  let F := R.W.evalA ⋙ Lat.toQFunctor _
  let b' : Fixture ι (tile R).toQ (model A).toQ :=
    (b.image F).pre (F.mapIso e).symm
  rw [← f.via_key b', f.via_eq b' p]
  intro v i
  change QForm.realizeMap v ((F.mapIso e).inv ≫ F.map (b.col i)) ≫ _ = _
  rw [QForm.realizeMap_comp, Category.assoc]
  have hc' : QForm.realizeMap v (F.map (b.col i)) ≫ (p v).hom =
      QForm.realizeMap v (F.mapIso e).hom ≫ (f.see v).col i := hc v i
  rw [hc', ← Category.assoc, ← QForm.realizeMap_comp, Iso.inv_hom_id,
    QForm.realizeMap_id, Category.id_comp]

end Frame
end BSD.P4.Lambda

end OAI.NumberTheory.BirchSwinnertonDyer
