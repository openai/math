module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ModelPlan.Accessor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

/-!
# Models: the sheaves and catalog comparisons
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 Log

variable {R : Realization} [R.World]

namespace Model

variable (M : Model R)
variable {α β I J K : Type}
variable [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K]

/-- The catalog of the given solution. -/
noncomputable def catalog : Catalog R M.toModelPlan ⊤ :=
  (cast (M.solution_eq R) M.modelSolution).catalog

lemma extra : M.catalog.Extra :=
  (cast (M.solution_eq R) M.modelSolution).extra

@[expose] section

/-- Solution from model data. -/
abbrev ofModelData {N : ModelPlan} (D : ModelData R N) : Model R :=
  ⟨N, cast (N.solution_eq R).symm D⟩

lemma catalog_ofModelData {N : ModelPlan} (D : ModelData R N) :
    (ofModelData D).catalog = D.catalog :=
  congrArg (ModelData.catalog (M := N))
    (cast_cast (N.solution_eq R).symm (N.solution_eq R) D)

variable (b : Budget α) (B : α → AxBlock ℝ I)

/-- The integral sheaf. -/
abbrev X (w : α → Wrd I) : Room R B (.ord b I) := M.catalog.X b B w

/-- Station facade for the integral models. -/
abbrev station : Station R B (.ord b I) := M.catalog.station b B

@[simp] lemma station_valid (w) : (M.station b B).Valid w ↔ M.Valid b B w := Iff.rfl

variable {b B} {c : Budget β} {w v : α → Wrd I}

abbrev scan (hw : M.Valid b B w) :
    Scan (.ord b I) (M.X b B w) (fun s => s.sense.X (w s.i)) :=
  M.catalog.scan hw

lemma isPMat (hw : M.Valid b B w) :
    IsPMat ((atlas (Ctrl b.u Pole)).rays I (Ctrl b.u Seam)) (M.X b B w) :=
  M.catalog.isPMat hw

lemma frame (hw : M.Valid b B w) :
    IsFrame hw.margin hw.margin FrameRule (RΓ (M.X b B w)) :=
  M.catalog.frame hw

lemma gate (hw : M.Valid b B w) {k : Gate b I} (hk : k.WF) :
    (M.station b B).Slot (k.cuts (.ord b I)) w :=
  M.catalog.gate hw hk

lemma uniform (hw : M.Valid b B w) (hv : M.Valid b B v)
    {f : ∀ i, Matrix (v i).ι (w i).ι ℤ}
    (hu : ∀ i, WW.Uniform (w i) (v i) (f i)) (hb : BoxMat f) :
    (M.station b B).Has [] 0 (fun i => (WAtom.coeff (w i) (v i) (f i)).op) :=
  M.catalog.uniform hw hv hu hb

lemma weave (hw : M.Valid b B w) (hv : M.Valid b B v)
    (e : ∀ i, WW.Weave (w i) (v i)) :
    (M.station b B).Has [] 0 (fun i => .weave (e i)) :=
  M.catalog.weave hw hv e

lemma red_test (hw : M.Valid b B w) (s : Sonde R b B) {m : ℕ} (hm : m ≤ s.n)
    (x : Pt (M.X b B w)) :
    ((M.scan hw).test (.mk s.i s.p m)).pt x =
      (s.sense.red hm (w s.i)).pt (((M.scan hw).test s).pt x) :=
  M.catalog.red_test hw s hm x

abbrev scalar (b : Budget α) (hB : ∀ i, M.Allows (B i)) :
    Plain R b B ≅ M.X b B (fun _ => 1) :=
  M.catalog.scalar b hB

lemma scalar_test (b : Budget α) (hB : ∀ i, M.Allows (B i)) (s : Sonde R b B)
    (x : Pt (Plain R b B)) :
    ((M.scan (.one b hB)).test s).pt (x.ap (M.scalar b hB).hom) = s.scalarTest.pt x :=
  M.catalog.scalar_test b hB s x

abbrev reindex (hw : M.Valid b B w)
    (r : β → α) (le : (b.comp r).LinLe c) :
    Txn (Obj.change (House.pull B r le.le)) (Twist.reindexMap r le.lin)
      (M.X b B w) (M.X c (fun i => B (r i)) (fun i => w (r i))) :=
  M.catalog.reindex hw r le

lemma reindex_test (hw : M.Valid b B w)
    (r : β → α) (le : (b.comp r).LinLe c)
    (s : Sonde R c (fun i => B (r i))) (x : Pt (M.X b B w)) :
    ((M.scan (hw.reindex r le)).test s).pt ((M.reindex hw r le).pt x) =
      ((M.scan hw).test (s.atIndex (r s.i))).pt x :=
  M.catalog.reindex_test hw r le s x

abbrev grow (hw : M.Valid b B w) (r : β → α) (le : (b.comp r).LinLe c) (e : I ↪ J)
    {D : β → AxBlock ℝ J} (h : ∀ i, (B (r i)).Sub e (D i)) (hD : ∀ i, M.Allows (D i)) :
    Txn (Obj.change (House.grow r le.le (fun i => (h i).subset)))
      ((Twist.reindexMap r le.lin).trans (Twist.inflateMap (Ctrl.const c.u R.ref) e))
      (M.X b B w) (M.X c D (fun i => (w (r i)).reaxis e)) :=
  M.catalog.grow hw r le e h hD

lemma grow_test (hw : M.Valid b B w) (r : β → α) (le : (b.comp r).LinLe c) (e : I ↪ J)
    {D : β → AxBlock ℝ J} (h : ∀ i, (B (r i)).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
    (s : Sonde R c D) (x : Pt (M.X b B w)) :
    ((M.scan ((hw.reindex r le).reaxis hD (fun _ => e))).test s).pt ((M.grow hw r le e h hD).pt x) =
      ((s.atIndex (r s.i) : Sonde R b B).sense.grow e ((h s.i).map phy) (w (r s.i))).pt
        (((M.scan hw).test (s.atIndex (r s.i))).pt x) :=
  M.catalog.grow_test hw r le e h hD s x

abbrev inflate (hw : M.Valid b B w) (e : I ↪ J)
    {D : α → AxBlock ℝ J} (h : ∀ i, (B i).Sub e (D i)) (hD : ∀ i, M.Allows (D i)) :
    Txn (Obj.change (House.grow id (.refl b) (fun i => (h i).subset)))
      (Twist.inflateMap (Ctrl.const b.u R.ref) e)
      (M.X b B w) (M.X b D (fun i => (w i).reaxis e)) :=
  M.grow hw id (.refl b) e h hD

lemma inflate_test (hw : M.Valid b B w) (e : I ↪ J)
    {D : α → AxBlock ℝ J} (h : ∀ i, (B i).Sub e (D i)) (hD : ∀ i, M.Allows (D i))
    (s : Sonde R b D) (x : Pt (M.X b B w)) :
    ((M.scan (hw.reaxis hD (fun _ => e))).test s).pt ((M.inflate hw e h hD).pt x) =
      ((s.atIndex s.i : Sonde R b B).sense.grow e ((h s.i).map phy) (w s.i)).pt
        (((M.scan hw).test (s.atIndex s.i)).pt x) :=
  M.grow_test hw id (.refl b) e h hD s x

variable {C : α → AxBlock ℝ J} {D : α → AxBlock ℝ K} {v : α → Wrd J}

omit [Finite I] [LinearOrder I] [Finite J] [LinearOrder J] [Finite K] [LinearOrder K] in
lemma stack_valid (hw : M.Valid b B w) (hv : M.Valid b C v)
    (e : I ↪ K) (f : J ↪ K) (hD : ∀ i, M.Allows (D i)) :
    M.Valid b D (fun i => (w i).reaxis e * (v i).reaxis f) :=
  (hw.reaxis hD _).mul (hv.reaxis hD _)

abbrev stack (hw : M.Valid b B w) (hv : M.Valid b C v)
    (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (hD : ∀ i, M.Allows (D i)) :
    Stack (House.tensor (fun i => ⟨(h i).subset, (k i).subset, hd i⟩)).day
      (Twist.joinMap (Ctrl.const b.u R.ref) e f)
      (M.X b B w) (M.X b C v) (M.X b D (fun i => (w i).reaxis e * (v i).reaxis f)) :=
  M.catalog.stack hw hv e f h k hd (M.stack_valid hw hv e f hD)

lemma stack_test (hw : M.Valid b B w) (hv : M.Valid b C v)
    (e : I ↪ K) (f : J ↪ K) (h : ∀ i, (B i).Sub e (D i)) (k : ∀ i, (C i).Sub f (D i))
    (hd : ∀ i, Disjoint (B i).s (C i).s)
    (hD : ∀ i, M.Allows (D i))
    (s : Sonde R b D) (x : Pt (M.X b B w)) (y : Pt (M.X b C v)) :
    ((M.scan (M.stack_valid hw hv e f hD)).test s).pt
      ((M.stack hw hv e f h k hd hD).pt x y) =
      ((s.atIndex s.i : Sonde R b B).sense.stack e f ((h s.i).map phy) ((k s.i).map phy)
        (AxBlock.disjoint_map phy (hd s.i)) (w s.i) (v s.i)).pt
          (((M.scan hw).test (s.atIndex s.i)).pt x)
          (((M.scan hv).test (s.atIndex s.i)).pt y) :=
  M.catalog.stack_test hw hv e f h k hd (M.stack_valid hw hv e f hD) s x y

end
end Model

instance Catalog.standard {M : ModelPlan} (C : Catalog R M ⊤)
    {α I : Type} [Finite I] [LinearOrder I] (b : Budget α) (B : α → AxBlock ℝ I) :
    (C.station b B).Standard where
  one hx := ModelPlan.Valid.one b (ModelPlan.Valid.allows hx)
  mul := ModelPlan.Valid.mul
  gate hk hx := C.gate hx hk
  weave hx hy := C.weave hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
