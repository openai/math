module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent.Slice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gauge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns

/-!

# Slice matrices

An arrow between integral projectives on a slice has a matrix in endomorphisms
of the lattice on that slice. By completion and localization we get the matrix
`cast` over `Operators`. At frozen precision, we are back at arrows on
gauges, in particular we can promote Squares (`Traces`) to actual squares
over `Operators`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory Probe RAb P3.Vol P2 SharedCat Log Realization P3
open scoped ENNReal

attribute [-simp] End.one_def End.mul_def

variable {r : Realization} {U : r.sat.C}
variable {m : ℕ} {X Y Z : Raw r.A}

section
variable (r U m) (X : Raw r.A)

def incl (a : X.shape) : (r.Wmod m).over U ⟶ (r.gauge U m).obj X :=
  (r.sat.over U).map ((r.evalFrame (CoeffMod.cyc m) X).incl a)

def proj (a : X.shape) : (r.gauge U m).obj X ⟶ (r.Wmod m).over U :=
  (r.sat.over U).map ((r.evalFrame (CoeffMod.cyc m) X).proj a)

lemma total : ∑ a, proj r U m X a ≫ incl r U m X a = 𝟙 _ := by
  have h := congrArg (r.sat.over U).map (r.evalFrame (CoeffMod.cyc m) X).total
  simp only [Functor.map_sum,Functor.map_comp] at h
  exact h

end

def sliceMatrix (f : (r.gauge U m).obj X ⟶ (r.gauge U m).obj Y) :
    Matrix Y.shape X.shape (ModOp r U m) :=
  Matrix.of fun a b => End.coeEnd (incl r U m X b ≫ f ≫ proj r U m Y a)

lemma sliceMatrix_comp (f : (r.gauge U m).obj X ⟶ (r.gauge U m).obj Y)
    (g : (r.gauge U m).obj Y ⟶ (r.gauge U m).obj Z) :
    sliceMatrix (f ≫ g) = sliceMatrix g * sliceMatrix f := by
  ext a b
  rw [Matrix.mul_apply]
  conv_lhs => rw [← Category.id_comp g, ← total]
  apply End.coeHom_injective
  simp [sliceMatrix,Preadditive.sum_comp,Preadditive.comp_sum]

lemma sliceMatrix_unit (x : BaseOp r U) :
    sliceMatrix ((r.gaugeUnit U 0).hom ≫ x.coeHom ≫ (r.gaugeUnit U 0).inv) () () = x := by
  apply End.coeHom_injective
  change (r.gaugeUnit U 0).inv ≫ _ ≫ (r.gaugeUnit U 0).hom = _
  simp

variable (p : Nat.Primes) (n : ℕ)

lemma sliceMatrix_fgauge (f : X.fint p ⟶ Y.fint p) (a b) :
    sliceMatrix (r.fgauge U p n f) a b = atLevel r U p n (herei r U p (f.matrix a b)) := by
  rw [atLevel_herei]
  have h := congrArg (r.sat.over U).map ((r.fintFrame p n X).incl_map_proj
    (r.fintFrame p n Y) f b a)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact End.coeHom_injective h

section
variable (r U m)

@[reassoc] lemma incl_trans (X : Raw r.A) (a : X.shape) :
    (r.sat.over U).map (r.trans (dvd_zero m)) ≫ incl r U m X a =
      incl r U 0 X a ≫ (r.gaugeTrans U (dvd_zero m)).app X := by
  have h := congrArg (r.sat.over U).map (r.eval_incl_map (CoeffMod.cast (dvd_zero m)) a)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h.symm

@[reassoc] lemma trans_proj (X : Raw r.A) (a : X.shape) :
    (r.gaugeTrans U (dvd_zero m)).app X ≫ proj r U m X a =
      proj r U 0 X a ≫ (r.sat.over U).map (r.trans (dvd_zero m)) := by
  have h := congrArg (r.sat.over U).map (r.eval_map_proj (CoeffMod.cast (dvd_zero m)) a)
  rw [Functor.map_comp,Functor.map_comp] at h
  exact h

end

lemma sliceMatrix_down (f : r.Cast U X Y) (a b) :
    sliceMatrix (Cast.down p n f) a b = atLevel r U p n (thicken r U p (sliceMatrix f a b)) := by
  apply End.coeHom_injective
  rw [← cancel_epi ((r.sat.over U).map (r.trans (dvd_zero (p.val ^ n)))),atLevel_thicken]
  simp only [sliceMatrix,Matrix.of_apply,End.coeHom_coeEnd,Cast.down]
  rw [incl_trans_assoc,gaugeTrans_gaugeDown_assoc,trans_proj]; simp

/-- An adic matrix with frozen readings. -/
def Reads (f : ∀ k : ℕ, (r.gauge U (p.val^k)).obj X ⟶ (r.gauge U (p.val^k)).obj Y)
    (A : Matrix Y.shape X.shape (Operators r U p)) : Prop :=
  ∃ B, Matrix.map B (invert r U p) = A ∧
    ∀ k, Matrix.map B (atLevel r U p k) = sliceMatrix (f k)

section
variable {p} {f : ∀ k : ℕ, (r.gauge U (p.val^k)).obj X ⟶ (r.gauge U (p.val^k)).obj Y}
  {g : ∀ k : ℕ, (r.gauge U (p.val^k)).obj Y ⟶ (r.gauge U (p.val^k)).obj Z}
  {A B : Matrix Y.shape X.shape (Operators r U p)}
  {C : Matrix Z.shape Y.shape (Operators r U p)}

lemma Reads.unique (a : Reads p f A) (b : Reads p f B) : A = B := by
  obtain ⟨A,rfl,h⟩ := a
  obtain ⟨B,rfl,h'⟩ := b
  have : A = B := Matrix.ext fun i j => atLevel_ext r U p
    (fun k => congrArg (· i j) ((h k).trans (h' k).symm))
  rw [this]

lemma Reads.comp (a : Reads p f A) (b : Reads p g C) : Reads p (fun k => f k ≫ g k) (C*A) := by
  obtain ⟨A,rfl,h⟩ := a
  obtain ⟨C,rfl,h'⟩ := b
  exact ⟨C*A,Matrix.map_mul,fun k => by rw [Matrix.map_mul,h',h,sliceMatrix_comp]⟩

end

lemma reads_fgauge (U : r.sat.C) (f : X.fint p ⟶ Y.fint p) :
    Reads p (fun k => r.fgauge U p k f) (f.toF.matrix.map (here r U p)) :=
  ⟨f.matrix.map (herei r U p),Matrix.ext fun _ _ => invert_herei ..,
    fun _ => Matrix.ext fun _ _ => (sliceMatrix_fgauge ..).symm⟩

def castMatrix (f : r.Cast U X Y) :
    Matrix Y.shape X.shape (Operators r U p) :=
  (sliceMatrix f).map (enter r U p)

lemma reads_cast (f : r.Cast U X Y) :
    Reads p (fun k => Cast.down p k f) (castMatrix p f) :=
  ⟨(sliceMatrix f).map (thicken r U p), rfl,
    fun _ => Matrix.ext fun _ _ => (sliceMatrix_down ..).symm⟩

lemma castMatrix_comp (f : r.Cast U X Y) (g : r.Cast U Y Z) :
    castMatrix p (f ≫ g) = castMatrix p g * castMatrix p f := by
  refine (reads_cast ..).unique ?_
  simp only [Cast.down,gaugeDown_comp]
  exact (reads_cast p f).comp (reads_cast p g)

lemma castMatrix_map (U : r.sat.C) (f : X ⟶ Y) :
    castMatrix p ((r.gauge U 0).map f) = (f.finite p).matrix.map (here r U p) := by
  refine (reads_cast ..).unique ?_
  have h := reads_fgauge p U ((Raw.baseChange _).map f)
  simp only [fgauge_afi] at h
  simp only [Cast.down,gaugeDown_map]
  exact h

abbrev nearFunctor (r : Realization) (U : r.sat.C) (p : Nat.Primes) :=
  Raw.baseChange (here r U p)

instance : (nearFunctor r U p).Linear ℚ_[p] where
  map_smul := by
    intro X Y f a
    refine Proj.Hom.ext_matrix (Matrix.ext fun i j => ?_)
    change here r U p (a • _) = a • here r U p _
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl

lemma castMatrix_id (U : r.sat.C) :
    castMatrix p (𝟙 ((r.gauge U 0).obj X)) =
      ((nearFunctor r U p).obj (X.finite p)).proj := by
  rw [← (r.gauge U 0).map_id,castMatrix_map]
  rfl

def perform (f : r.Cast U X Y) :
    (nearFunctor r U p).obj (X.finite p) ⟶ (nearFunctor r U p).obj (Y.finite p) :=
  Raw.hom (castMatrix p f)
    (by rw [← castMatrix_id,← castMatrix_comp,Category.id_comp])
    (by rw [← castMatrix_id,← castMatrix_comp,Category.comp_id])

lemma perform_comp (f : r.Cast U X Y) (g : r.Cast U Y Z) :
    perform p (f ≫ g) = perform p f ≫ perform p g :=
  Proj.Hom.ext_matrix (castMatrix_comp ..)

lemma perform_map (U : r.sat.C) (f : X ⟶ Y) :
    perform p ((r.gauge U 0).map f) = (nearFunctor r U p).map (f.finite p) :=
  Proj.Hom.ext_matrix (castMatrix_map ..)

lemma perform_unit (x : BaseOp r U) :
    (perform p ((r.gaugeUnit U 0).hom ≫ x.coeHom ≫ (r.gaugeUnit U 0).inv)).matrix () () =
      enter r U p x :=
  congrArg (enter r U p) (sliceMatrix_unit x)

lemma raw_cancel {V W : Raw (Operators r U p)} {f g : V ⟶ W}
    (m : ℕ) (hm : 0 < m) (e : m • f = m • g) : f = g := by
  apply smul_right_injective _ (show (m:ℚ_[p]) ≠ 0 by exact_mod_cast hm.ne')
  simpa only [Nat.cast_smul_eq_nsmul] using e

theorem perform_square {T : Raw r.A} {f : r.Cast U X Y} {g : r.Cast U Z T}
    {a : X.finite p ⟶ Z.finite p} {b : Y.finite p ⟶ T.finite p}
    (h : Traces p f g a b) :
    perform p f ≫ (nearFunctor r U p).map b =
      (nearFunctor r U p).map a ≫ perform p g := by
  obtain ⟨m,hm,a',b',ha,hb,tr⟩ := h
  apply raw_cancel p m hm
  rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,
      ← Functor.map_nsmul,← Functor.map_nsmul,← ha,← hb]
  have l := (reads_cast p f).comp (reads_fgauge p U b')
  simp only [tr] at l
  exact Proj.Hom.ext_matrix (l.unique ((reads_fgauge p U a').comp (reads_cast p g)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Descent
