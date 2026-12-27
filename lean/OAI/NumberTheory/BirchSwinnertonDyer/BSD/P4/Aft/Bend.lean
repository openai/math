module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP.TensorCoherence

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft

open _root_.CategoryTheory CategoryTheory Log

section
variable {R : Type*} [Ring R] {X Y U B : Raw R}

lemma uncurl (u : U.shape) [Subsingleton U.shape]
    (f : Y ⟶ X) (g : B ⟶ U) (x y a) :
    (Knot.grid (𝟙 Y) g ≫ (Knot.waist Y U).hom ≫ f).matrix x (y,a) =
      f.matrix x y * g.matrix u a := by
  have e (k) : ((Knot.waist Y U).hom ≫ f).matrix x k = f.matrix x k.1 :=
    congrArg (· x k.1) f.right_matrix
  let : Unique U.shape := ⟨⟨u⟩, fun _ => Subsingleton.elim ..⟩
  change ∑ k : Y.shape × U.shape,
    ((Knot.waist Y U).hom ≫ f).matrix x k * (Y.proj k.1 y * g.matrix k.2 a) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, e, ← mul_assoc, ← Finset.sum_mul]
  exact congrArg (fun m => m x y * g.matrix u a) f.right_matrix

lemma wind (u : U.shape) [Subsingleton U.shape]
    (f : X ⟶ Y) (g : U ⟶ B)
    (h : ∀ a y z, Commute (Y.proj y z) (g.matrix a u)) (y a x) :
    (f ≫ (Knot.waist Y U).inv ≫ Knot.grid (𝟙 Y) g).matrix (y,a) x =
      g.matrix a u * f.matrix y x := by
  rw [← Category.assoc]
  have e k : (f ≫ (Knot.waist Y U).inv).matrix k x = f.matrix k.1 x :=
    congrArg (· k.1 x) f.left_matrix
  let : Unique U.shape := ⟨⟨u⟩, fun _ => Subsingleton.elim ..⟩
  change ∑ k : Y.shape × U.shape,
    (Y.proj y k.1 * g.matrix a k.2) * (f ≫ (Knot.waist Y U).inv).matrix k x = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, e]
  simp_rw [show (default : U.shape) = u from rfl]
  simp_rw [show ∀ z, Y.proj y z * _ = _ from fun z => (h a y z).eq, mul_assoc, ← Finset.mul_sum]
  exact congrArg (fun m => g.matrix a u * m y x) f.left_matrix

end

local instance {C : Context} {p : Nat.Primes} :
    Subsingleton ((Raw.unit C.R.A).finite p).shape := inferInstanceAs (Subsingleton Unit)

lemma coordDual {K U d : Type*} [Field K] [AddCommGroup U] [Module K U] [Fintype d] [DecidableEq d]
    (e : Module.Basis d K U) (k : d) :
    e.dualBasis.coord k = Module.Dual.eval K _ (e k) := by
  classical
  apply e.dualBasis.ext
  intro l
  rw [Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  simp [eq_comm, Finsupp.single_apply]

variable {C : Context} {V : Primary}
variable {d : Nat.Primes → Log.Shape} (e : Basis V d)

section
variable {P : Pool C} {s : Set ℝ} {Y Z : Raw C.R.W.AQ}
variable {j : Pool.Native C V Y Z} (h : P.HdrLaw j s) (p : Nat.Primes)

variable {X : Raw (C.R.F p)}
variable (a : Columns ℚ_[p] (Module.Dual ℚ_[p] (V.dR p)) X (Y.toFinite p))

include h

lemma down (f : Z.toFinite p ⟶ X)
    (g : ∀ v, (h.columns p).col v ≫ f = a.row (Module.Dual.eval ℚ_[p] _ v)) (x y r) :
    (((P.hdr j).push (C.R.af p)).hom ≫ f).matrix x (y,r) =
      ∑ k, (a.row ((twin e p).coord k)).matrix x y *
        ((P.jetD V p).row ((e p).coord k)).matrix () r := by
  rw [← Category.id_comp f, ← (h.columns p).total (e p)]

  rw [Preadditive.sum_comp, Preadditive.comp_sum, Pitch.mat_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Category.assoc _ _ f, g, h.columns_row,h.hom_row_assoc]
  rw [uncurl (), ← coordDual]

lemma up (f : X ⟶ Z.toFinite p)
    (g : ∀ l, f ≫ (h.columns p).row l = a.col l) (x y r) :
    (f ≫ ((P.hdr j).push (C.R.af p)).inv).matrix (y,r) x =
      ∑ k, ((P.jetD V p).col (e p k)).matrix r () *
        (a.col (twin e p k)).matrix y x := by
  rw [← Category.comp_id f, ← (h.columns p).total (e p)]
  rw [Preadditive.comp_sum, Preadditive.sum_comp, Pitch.mat_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have cy := h.src.toFinitePlus p
  have ov := P.jetD_over V p
  have ov' : (P.D V).rational.over (C.R.paletteAQ.live P.supp) :=
    fun i j => C.R.aAQ_mem_aqSupport.mpr (P.overD V i j)
  have cr := (Plus C p).crossUnion h.disjoint
  rw [← Category.assoc f,g,Category.assoc,h.columns_col,
    (h.tight.push _).map_inv _ cr (ov'.toFinitePlus p) cy.id]
  rw [wind (), twin, Module.Basis.coe_dualBasis]
  exact fun _ _ _ => (Plus C p).commute h.disjoint _ (cy ..) _ (ov.col _ _ _)

end

variable {I : Type} {b : Budget I}

lemma sight {s : I → Set ℝ} {X Y : VP C.R.W.plotAQ b (C.R.paletteAQ.live ∘ s)}
    (x : X.IsConcrete) (y : Y.IsConcrete) (f : X ⟶ Y) :
    Sight C b s f.raw :=
  ⟨f.over,(VP.good_iff_concrete x y _).mp f.good⟩

lemma bend (q : Pool.Layout C b) {X Y Z : q.Slot} (x : X.IsConcrete) (y : Y.IsConcrete)
    (a : Neg V q.spur X.raw Y.raw)
    {j : q.Cue V Y Z} (h : q.HdrPlot V Y Z j)
    (f : Z ⟶ X) (g : X ⟶ Z)
    (hf : ∀ i p v, ((h.law i).columns p).col v ≫ (f.raw i).toFinite p =
      (a.cols i p).row (Module.Dual.eval ℚ_[p] _ v))
    (hg : ∀ i p l, (g.raw i).toFinite p ≫ ((h.law i).columns p).row l =
      (a.cols i p).col l) :
    Laced b (a.low (twin e)) ((D V q.pool).low e) ∧
      Laced b (a.high (twin e)) ((D V q.pool).high e) := by
  let i : q.Slot ⥤ _ := VP.enlarge (fun i => (q.cross i).left)
  have xx : (q.wide X).IsConcrete := x.enlarge _
  have yy : (q.tens V Y).IsConcrete := y.tensor _ rfl
  constructor
  · intro J r z t
    refine (sight_drops ((sight yy xx (h.iso.hom ≫ i.map f)).reindex r)
      (fun k => (z k).1) (fun k => ((z k).2,(t k).2))).congr fun k p => ?_
    refine Eq.trans ?_ (down e _ p _ _ (hf (r k) p) ..)
    exact Matrix.ext_iff.mpr (Matrix.map_mul (f := C.R.af p)
      (L := (f.raw (r k)).matrix) (M := (h.iso.hom.raw (r k)).matrix)) _ _
  · refine Laced.symm ?_ (fun i => (q.disjoint i).symm)
    intro J r t z
    refine ((sight_drops ((sight xx yy (i.map g ≫ h.iso.inv)).reindex r)
      (fun k => ((z k).1,(t k).1)) (fun k => (z k).2)).mono (fun _ =>
        (Set.union_comm _ _).le)).congr fun k p => ?_
    refine Eq.trans ?_ (up e _ p _ _ (hg (r k) p) ..)
    exact Matrix.ext_iff.mpr (Matrix.map_mul (f := C.R.af p)
      (L := (h.iso.inv.raw (r k)).matrix) (M := (g.raw (r k)).matrix)) _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Aft
