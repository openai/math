module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Score


@[expose] public section
noncomputable section

/-! ## Algebraic coordinates on the abelian weight -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

open Module AV

variable {K L : Type} [Field K] [Field L] {G H : GS K}
    (A : AbQuot G) (B : AbQuot H)

namespace AbQuot

/-- The other graded space: dual Lie of the dual AV. -/
abbrev Crest := Dual K A.A.dual.toGS.Lie

def crestMap (f : G ⟶ H) : A.Crest →ₗ[K] B.Crest :=
  (dualHom (A.avMap B f)).lie.dualMap

def crestBC (σ : K →+* L) (v : A.Crest) : (A.bc σ).Crest :=
  (A.A.dual.toGS.lieDualBC σ v).comp (A.A.dualBC σ).inv.lie

end AbQuot

namespace Ambient

/-- Dual Lie space for the dual AV (ambient AVs). -/
abbrev Edge (K : Type) [Field K] [Algebra ℚ K] (U : AV ℚ) :=
  Dual K (U.dual.toGS.LieOver K)

def edgeMap [Algebra ℚ K] {U V : AV ℚ} (f : U.toGS.HomOver V.toGS K) :
    Edge K U →ₗ[K] Edge K V :=
  (dualOver f).lie.dualMap

variable [NumberField K] (a : Ambient ℚ G) (b : Ambient ℚ H)

/-- Dual of `toA`. -/
def lipMap : a.A.dual.toGS.bc (algebraMap ℚ K) ⟶ A.A.dual.toGS :=
  (a.A.dualBC (algebraMap ℚ K)).hom ≫ dualHom (B := a.A.bc _) (a.toA A)

/-- Identify `Crest` as a factor in `Edge` for the ambient quotient. -/
def crest : A.Crest →ₗ[K] Edge K a.A :=
  (lipMap A a).lie.dualMap

abbrev liftLip : A.A.dual.toGS ⟶ a.A.dual.toGS.bc (algebraMap ℚ K) :=
  dualHom (A := a.A.bc _) (a.fromA A) ≫ (a.A.dualBC (algebraMap ℚ K)).inv

lemma lift_lip :
    a.liftLip A ≫ a.lipMap A = 𝟙 _ := by
  rw [lipMap, liftLip, Category.assoc, Iso.inv_hom_id_assoc,
    ← dualHom_comp, to_fromA, dualHom_id]

private lemma lip_lift :
    a.lipMap A ≫ a.liftLip A = 𝟙 _ - dualOver a.e := by
  rw [lipMap, liftLip, Category.assoc, ← Category.assoc (dualHom _),
    ← dualHom_comp, from_toA]
  erw [dualHom_sub, dualHom_id, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Iso.hom_inv_id]
  rfl

lemma lip_surj : Function.Surjective (a.lipMap A).lie :=
  fun x => ⟨(a.liftLip A).lie x,
    DFunLike.congr_fun (show _ = _ from
      (comp_lie _ _).symm.trans
        ((congrArg NatHom.lie (a.lift_lip A)).trans (id_lie _))) x⟩

lemma crest_inj : Function.Injective (a.crest A) := by
  intro f g h
  ext x
  obtain ⟨y, rfl⟩ := lip_surj A a x
  exact DFunLike.congr_fun h y

lemma crest_exact : Function.Exact (a.crest A) (edgeMap a.e) := by
  let back := (a.liftLip A).lie.dualMap
  have b (v) : back (a.crest A v) = v := by
    ext x
    change v ((a.lipMap A).lie.comp (a.liftLip A).lie x) = v x
    rw [← comp_lie, lift_lip, id_lie]; rfl
  have p (x) : a.crest A (back x) = x - edgeMap a.e x := by
    ext v
    change x ((a.liftLip A).lie.comp (a.lipMap A).lie v) =
      x v - x ((dualOver a.e).lie v)
    have j : (𝟙 _ - dualOver a.e).lie = _ := (lieAddHom _ _).map_sub ..
    rw [← comp_lie, lip_lift, j]
    change x (v - _) = _; rw [map_sub]; rfl
  intro x
  constructor
  · intro h; exact ⟨_, (p x).trans (by rw [h, sub_zero])⟩
  · rintro ⟨y, rfl⟩; exact sub_eq_self.mp ((p _).symm.trans (by rw [b]))

lemma crest_compare (f : G ⟶ H) (x) :
    edgeMap (a.compareA b A B f) (a.crest A x) =
      b.crest B (A.crestMap B f x) := by
  have h : dualOver (a.compareA b A B f) ≫ a.lipMap A =
      b.lipMap B ≫ dualHom (A.avMap B f) := by
    rw [dualOver, lipMap, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    erw [← dualHom_comp, to_compareA, dualHom_comp]
    rw [lipMap, Category.assoc]
  ext v
  change x ((dualOver (a.compareA ..) ≫ a.lipMap A).lie v) = _
  rw [h]; rfl

private lemma crestEnlargeAux (σ : K →+* L) {τ : ℚ →+* L}
    (e : σ.comp (algebraMap ℚ K) = τ) (f : (A.A.bc σ).Hom (a.A.bc τ))
    (h : (A.bc σ).π ≫ f = a.uConj σ e ≫ a.π.bc τ)
    (x : A.Crest) (v) :
    A.crestBC σ x (((a.A.dualBC τ).hom ≫ dualHom f).lie (a.A.dual.toGS.lieMap σ e v))
      = σ (a.crest A x v) := by
  subst τ
  have j : f = (a.toA A).bc σ := by
    erw [← cancel_epi (A.bc σ).π, h]
    exact congrArg (fun g => g.bc σ) (a.π_toA A).symm
  have s : (a.A.dualBC _).hom ≫ dualHom f ≫ (A.A.dualBC σ).inv = (a.lipMap A).bc σ := by
    rw [j, ← dualBC_comp, Category.assoc]
    erw [dualBC_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  change A.A.dual.toGS.lieDualBC σ x (((a.A.dualBC _).hom ≫ dualHom f
    ≫ (A.A.dualBC σ).inv).lie ((a.A.dual.toGS.bc _).lieBaseChange σ v)) = _
  rw [s]
  erw [NatHom.lie_baseChange, lieDualBC_baseChange]
  rfl

lemma crest_enlarge [NumberField L] (σ : K →ₐ[ℚ] L) (x) (v) :
    (a.enlarge σ).crest (A.bc _) (A.crestBC _ x) (a.A.dual.toGS.lieMapOver σ v)
      = σ (a.crest A x v) :=
  crestEnlargeAux A a _ σ.comp_algebraMap _ ((a.enlarge σ).π_toA _) x v

end Ambient
end BSD.Common.GS

/-! ## The second coordinates, ambient -/

namespace BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Module

variable {C : Context} (P : Pool C)

variable {K : Type} [Field K] [NumberField K] (j : K →ₐ[ℚ] AlgebraicClosure ℚ)
    (A : AV ℚ)

abbrev page := finBasis ℚ A.dual.toGS.Lie

abbrev pageK := A.dual.toGS.lieBasisOver K (page A)

def echo : Inlet (color P j) (Edge K A) (P.F A.toGS.primary).rational :=
  Inlet.basis (pageK A).dualBasis _ (fun i => (P.treble A).col ((page A).dualBasis i))

lemma echo_full : (echo P j A).Full := by
  let b := (page A).dualBasis
  have l := Inlet.basis_basis (pageK A).dualBasis (color P j) (fun i => (P.treble A).col (b i))
  constructor
  · refine Inlet.free_frame _ _ _ (fun n => (P.treble A).row (b.coord n)) (fun _ => l) ?_ ?_
    · intro m n; rw [Columns.col_row]; by_cases m=n <;> simp [*]
    · intro _ _ ne; exact (ne rfl).elim
  · exact Inlet.spans_frame _ _ _ _ (fun _ => l) ((P.treble A).total b)
      (by rw [Fintype.sum_unique, color_one])

lemma echo_col (x) :
    (echo P j A).col x = ∑ i, (color P j).scalar (x (A.dual.toGS.lieExtend K (page A i))) ≫
      (P.treble A).col ((page A).dualBasis i) := by
  rw [echo, Inlet.basis_col]
  simp only [Basis.dualBasis_repr, pageK, lieBasisOver_apply]

lemma echo_extend (x) :
    (echo P j A).col (A.dual.toGS.lieDualOver K x) = (P.treble A).col x := by
  rw [echo_col]
  simp only [lieDualOver_lieExtend, color_rat, Linear.smul_comp, Category.id_comp,
    ← Basis.dualBasis_repr]
  exact Columns.sum_col ..

/-- Rows for `echo` (postcompose with scalar actions to scale). -/
def peal (v : A.dual.toGS.LieOver K) :=
  (echo_full P j A).row (Dual.eval K _ v)

lemma echo_peal (x v) :
    (echo P j A).col x ≫ peal P j A v = (color P j).scalar (x v) :=
  (echo_full P j A).col_row ..

lemma peal_extend (v) :
    peal P j A (A.dual.toGS.lieExtend K v) = (P.treble A).row (Dual.eval ℚ _ v) := by
  apply (P.treble A).col_ext
  intro x
  rw [Columns.col_row, ← echo_extend P j, echo_peal, lieDualOver_lieExtend, color_rat]
  rfl

lemma peal_add (v w) : peal P j A (v+w) = peal P j A v + peal P j A w := by
  refine (echo_full P j A).ext fun x => ?_
  rw [Preadditive.comp_add, echo_peal, echo_peal, echo_peal, map_add, map_add]

lemma peal_smul (t : K) (v) :
    peal P j A (t • v) = peal P j A v ≫ (color P j).scalar t := by
  refine (echo_full P j A).ext fun x => ?_
  rw [echo_peal, ← Category.assoc, echo_peal, map_smul, smul_eq_mul, Timbre.mul, mul_comm]

lemma peal_ext {T} {f g : T ⟶ (P.F A.toGS.primary).rational}
    (h : ∀ v, f ≫ peal P j A v = g ≫ peal P j A v) : f = g := by
  apply (P.treble A).row_ext
  intro u
  obtain ⟨v, rfl⟩ := (evalEquiv ℚ A.dual.toGS.Lie).surjective u
  rw [show evalEquiv ℚ _ v = Dual.eval ℚ _ v from rfl, ← peal_extend P j]
  exact h _

variable (C)

lemma shows_echo (x) : refines C (fun P => (echo P j A).col x) := by
  have r := ((shows_treble C A).col 0).good
  simp only [echo_col]
  exact Plot.Shows.sum _ r.col r.row
    (fun _ _ => (shows_alphaHom C _).comp ((shows_treble C A).col _))

lemma shows_peal (v) : refines C (fun P => peal P j A v) := by
  induction v using lie_induction with
  | extend v =>
    simp only [peal_extend]
    exact (shows_treble C A).row _
  | add x y hx hy =>
    simp only [peal_add]
    exact hx.add hy
  | smul t x hx =>
    simp only [peal_smul]
    exact hx.comp (shows_alphaHom C _)

end Ambient
end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
