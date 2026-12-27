module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Knot.KnotWaist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Ready

/-!
# Slicing the horizontal move

We only need the knot carrying the pool coefficient into a bead,
with literal reading identities on both finite jet rows and
archimedean period rows. We slice its inverse leg against
fresh-supported scalar rows.

Given this link, finite denominator bound near zero for the jet action
and the division formula bound, the two-place trials follow.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path
open Log _root_.CategoryTheory CategoryTheory Common P5.Lie

section
variable {A : Type*} [Ring A] {x y : Log.Shape}

private def flap (y : Log.Shape) (H : Matrix Unit x A) :
    Matrix y (x*y : Log.Shape) A :=
  Matrix.of (fun i j => if i = j.2 then H () j.1 else 0)

variable {X Y Z : Raw A}

private def fling (K : Knot X Y Z) (h : Matrix Unit X.shape A) :=
  flap Y.shape (h * X.proj) * K.inv.matrix

private theorem fling_row (K : Knot X Y Z) (h : Matrix Unit X.shape A)
    {U : Raw A} (w : Y ⟶ U) (u : U.shape) [Subsingleton U.shape]
    (hc : ∀ i j, Commute (w.matrix u j) ((h * X.proj) () i)) :
    w.matrix.submatrix (fun _ => u) id * fling K h =
      h * (K.map (Knot.waist X U) (𝟙 X) w).matrix := by
  rw [Knot.map_matrix, Proj.Hom.matrix_id,fling,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc h, ← Matrix.mul_assoc h]
  congr 1
  let : Unique U.shape := ⟨⟨u⟩, fun _ => Subsingleton.elim ..⟩
  ext ⟨⟩ ⟨i,j⟩
  have hw k l : (h * (Knot.waist X U).hom.matrix) () (k,l) =
      (h * X.proj) () k := rfl
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs =>
    rw [Matrix.mul_apply]
    change ∑ j : X.shape × U.shape, _
    rw [Fintype.sum_prod_type]
  simp only [flap,Matrix.of_apply,Matrix.submatrix_apply,id_eq,mul_ite,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ,↓reduceIte,Fintype.sum_unique,hw,
    mkron_apply, ←mul_assoc, ←Finset.sum_mul]
  rw [hc]
  congr 1
  change _ = (h * X.proj * X.proj) () i
  rw [Matrix.mul_assoc,X.proj_idem]


private theorem fling_map {D : Type*} [Ring D] (φ : A →+* D)
    (K : Knot X Y Z) (h : Matrix Unit X.shape A) :
    (fling K h).map φ = fling (K.push φ) (h.map φ) := by
  rw [fling,fling,Matrix.map_mul,Knot.inv_push]
  congr 1
  ext i j
  rw [flap,flap,Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
  split
  · exact congrArg (fun M => M () j.1) (Matrix.map_mul (f:=φ) (L:=h) (M:=X.proj))
  · exact map_zero φ

end


section
variable {A D : Type*} [Ring A] [Ring D] {X Y Z J L : Raw A}

private def stride (K : Knot X Y Z) (h : Matrix Unit X.shape A)
    (proj : Y ⟶ J) (asc : L ⟶ Z) :=
  proj.matrix * fling K h * asc.matrix

private theorem stride_proj (K : Knot X Y Z) (h : Matrix Unit X.shape A)
    (proj : Y ⟶ J) (asc : L ⟶ Z) :
    J.proj * stride K h proj asc = stride K h proj asc := by
  rw [stride,← Matrix.mul_assoc,← Matrix.mul_assoc,proj.left_matrix]

private theorem stride_loc (K : Knot X Y Z) (h : Matrix Unit X.shape A)
    (proj : Y ⟶ J) (asc : L ⟶ Z) (φ : A →+* D) {U : Raw D}
    (w : (Raw.baseChange φ).obj Y ⟶ U)
    (native : (Raw.baseChange φ).obj Z ⟶ (Raw.baseChange φ).obj X)
    (u : U.shape) [Subsingleton U.shape]
    {ι : Type} (m : Matrix ι J.shape D) (i : ι)
    (hw : (m.submatrix (fun _ : Unit => i) id) * (proj.matrix.map φ) =
       w.matrix.submatrix (fun _ => u) id)
    (hread : (K.push φ).map (Knot.waist _ U) (𝟙 _) w = native)
    (hc : ∀ k j, Commute (w.matrix u j) (φ ((h * X.proj) () k))) :
    (m * (stride K h proj asc).map φ).submatrix (fun _ : Unit => i) id =
      h.map φ * ((Raw.baseChange φ).map asc ≫ native).matrix := by
  have hc' : ∀ k j, Commute (w.matrix u j)
      ((h.map φ * ((Raw.baseChange φ).obj X).proj) () k) := by
    intro k j
    change Commute _ ((h.map φ * X.proj.map φ) () k)
    rw [←Matrix.map_mul]; exact hc k j
  change m.submatrix (fun _ : Unit => i) id * (stride K h proj asc).map φ = _
  rw [stride, Matrix.map_mul,Matrix.map_mul,fling_map,←Matrix.mul_assoc,
    ←Matrix.mul_assoc,hw,fling_row _ _ _ _ hc',hread,Matrix.mul_assoc]
  rfl

end

variable {C : Context} (P R : Pool C) (Y : GS ℚ) [Y.IsSplitSemiAV] (p : Nat.Primes)
    {ι : Type} (b : Module.Basis ι ℚ Y.Lie)

abbrev LinkKnot :=
  Knot ((bead R).S 2).rational (P.D Y.primary).rational ((bead R).D Y.primary 2).rational

structure Link where
  k : LinkKnot P R Y
  finite l :
    (k.push (C.R.af p)).map (Knot.waist _ _) (𝟙 _) ((P.jetD Y.primary p).row l) =
      ((bead R).jetD Y.primary p 2).row l
  real l :
    (k.push C.R.W.archAQ).map (Knot.waist _ _) (𝟙 _) (P.period Y.emptyMotive l) =
      (bead R).period Y.emptyMotive l 2

private theorem cp_projJ (i) :
    ((P.cp Y p b).submatrix (fun _ : Unit => i) id) *
      ((P.projJ Y.primary).finite p).matrix =
    ((P.jetD Y.primary p).row (dual Y p b i)).matrix := by
  change ((P.projJ Y.primary).finite p ≫ (P.jetJ Y.primary p).row
    ((Y.emptyMotive.tangentBasis p b).coord i)).matrix = _
  congr 1
  refine (P.jetD Y.primary p).col_ext fun v => ?_
  rw [P.jetD_projJ_assoc,Columns.col_row,Columns.col_row]
  rfl

private theorem cr_projJ (i) :
    ((P.cr Y b).submatrix (fun _ : Unit => i) id) *
      (P.projJ Y.primary).real.matrix =
    (P.period Y.emptyMotive (b.coord i)).matrix :=
  congrArg Proj.Hom.matrix (P.projJ_archLie_row ..)


/-! ## Landing in H: on finite coordinates -/

section
variable (B : Bead C)

private def reading (i) :=
  (B.asc Y.primary 2).finite p ≫ (B.jetD Y.primary p 2).row (dual Y p b i)

private lemma reading_short (i) :
    reading Y p b B i ≫ B.shortS.finite p = 0 := by
  have through :
      (B.projJ Y.primary).finite p ≫
        (B.jetJ Y.primary p).row ((Y.emptyMotive.tangentBasis p b).coord i) =
      (B.jetD Y.primary p).row (dual Y p b i) := by
    refine (B.jetD Y.primary p).col_ext fun v => ?_
    rw [B.jetD_projJ_assoc, Columns.col_row, Columns.col_row]
    rfl
  have shorter :
      (B.jetD Y.primary p 2).row (dual Y p b i) ≫ B.shortS.finite p =
      (B.shortD Y.primary).finite p ≫ (B.jetD Y.primary p).row (dual Y p b i) := by
    refine (B.jetD Y.primary p 2).col_ext fun v => ?_
    rw [B.jetD_shortD_assoc, ← Category.assoc, Columns.col_row, Columns.col_row]
    simp
  rw [reading,Category.assoc,shorter, ← through]
  let F := Bead.rho C p
  have : F.Additive := inferInstanceAs (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).Additive
  change F.map _ ≫ F.map _ ≫ F.map _ ≫ _ = 0
  rw [← F.map_comp_assoc, ← F.map_comp_assoc,B.asc_short,Category.assoc,
    B.asc_projJ,Limits.comp_zero,F.map_zero,Limits.zero_comp]

private lemma reading_ret (i) :
    reading Y p b B i ≫ (ret B).finite p = reading Y p b B i := by
  let F := Bead.rho C p
  have : F.Additive := inferInstanceAs (Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)).Additive
  change reading Y p b B i ≫ F.map (B.projH ≫ B.incH) = _
  have h : reading Y p b B i ≫ F.map B.shortS = 0 := reading_short ..
  conv_rhs =>
    rw [← Category.comp_id (reading Y p b B i)]
    change reading Y p b B i ≫ 𝟙 (F.obj _)
    rw [← F.map_id, ← B.layers.sum, F.map_add, Preadditive.comp_add,
      F.map_comp B.shortS, ← Category.assoc _ (F.map B.shortS), h,
      Limits.zero_comp, add_zero]

private lemma beta_reading (l i) :
    B.beta Y.primary p l 2 ≫ reading Y p b B i = qf B Y p b i l :=
  B.beta_jet ..

private lemma qf_ret (l i) :
    qf B Y p b i l ≫ (ret B).finite p = qf B Y p b i l := by
  rw [← beta_reading,Category.assoc,reading_ret]

end

/-! ## Slicing the knot -/

variable {P R Y p}

private def carry (K : Link P R Y p) (h) :=
  stride K.k h (P.projJ Y.primary).rational ((bead R).asc Y.primary 2).rational

variable {h : Matrix Unit ((bead R).S 2).shape C.R.AQ}

private theorem xc (hs : Entries (paint C R.supp : Set _) h) :
    Entries (paint C R.supp : Set _) (h * ((bead R).S 2).rational.proj) :=
  hs.mul (fun i j => C.R.aAQ_mem_aqSupport.mpr
    (C.R.palette.live.mono R.head_subset ((bead R).S_over 2 i j)))

private theorem frow (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hs : Entries (paint C R.supp : Set _) h) (i) :
    (P.cp Y p b * (C.R.lie p).Fm (carry K h)).submatrix (fun _ : Unit => i) id =
      (C.R.lie p).Fm h * (reading Y p b (bead R) i).matrix := by
  let : Subsingleton (((Raw.unit C.R.A).finite p).shape) :=
    inferInstanceAs (Subsingleton Unit)
  exact stride_loc K.k h (P.projJ Y.primary).rational
    ((bead R).asc Y.primary 2).rational (C.R.af p)
    ((P.jetD Y.primary p).row (dual Y p b i)) _ () (P.cp Y p b) i
    (cp_projJ ..) (K.finite _) (fun k j =>
      (C.R.paletteFPlus p).live.commute hd _ ((P.jetD_over _ _).row _ _ _) _
        (af_dye p R.supp (xc hs () k)))

private theorem fleg (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hs : Entries (paint C R.supp : Set _) h) (l i) :
    (P.cp Y p b * (C.R.lie p).Fm (carry K h) * ((bead R).path Y.primary p 2).beta l
      ).submatrix (fun _ : Unit => i) id =
      (C.R.lie p).Fm h * (qf (bead R) Y p b i l).matrix := by
  have hc := frow b K hd hs i
  apply (congrArg (· * ((bead R).path Y.primary p 2).beta l) hc).trans
  rw [Matrix.mul_assoc]
  exact congrArg ((C.R.lie p).Fm h * ·)
    (congrArg Proj.Hom.matrix ((bead R).beta_jet _ p l 2 _))


private theorem rleg (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hs : Entries (paint C R.supp : Set _) h) (i) :
    (P.cr Y b * (C.R.lie p).Rm (carry K h)).submatrix (fun _ : Unit => i) id =
      (C.R.lie p).Rm h * (qr (bead R) Y b i).matrix := by
  let : Subsingleton (((Raw.unit C.R.A).real).shape) :=
    inferInstanceAs (Subsingleton Unit)
  exact stride_loc K.k h (P.projJ Y.primary).rational
    ((bead R).asc Y.primary 2).rational C.R.W.archAQ
    (P.period Y.emptyMotive (b.coord i)) _ () (P.cr Y b) i
    (cr_projJ ..) (K.real _) (fun k j =>
      C.R.paletteReal.live.commute hd _ ((Pool.shows_period C _ _).over P _ _) _
        (C.R.mem_aqSupport.mp (xc hs () k)))


/-! ## Landing in H: on the arithmetic transport -/

private abbrev fence (R : Pool C) := (ret (bead R)).rational.matrix

private theorem fence_over (R : Pool C) :
    Entries (paint C R.supp : Set _) (fence R) :=
  fun i j => C.R.aAQ_mem_aqSupport.mpr
    (C.R.palette.live.mono R.head_subset
      (((bead R).projH_over.comp (bead R).incH_over) i j))

variable [Fintype ι]

include b in
/-- Testing after retraction doesn't change the transport. -/
private theorem carry_ret (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hs : Entries (paint C R.supp : Set _) h) :
    carry K (h * fence R) = carry K h := by
  let O := C.R.lie p
  have e : P.cp Y p b * O.Fm (carry K (h * fence R)) = P.cp Y p b * O.Fm (carry K h) := by
    ext i j
    suffices ∀ i, (P.cp Y p b * O.Fm (carry K (h * fence R))).submatrix (fun _ : Unit => i) id =
        (P.cp Y p b * O.Fm (carry K h)).submatrix (fun _ => i) id from
      congrArg (fun M => M () j) (this i)
    intro i
    rw [frow b K hd hs, frow b K hd (hs.mul (fence_over R)), Ops.Fm_mul, Matrix.mul_assoc]
    exact congrArg (O.Fm h * ·) (congrArg Proj.Hom.matrix (reading_ret ..))
  have m t : P.cpInv Y p b * (P.cp Y p b * O.Fm (carry K t)) = O.Fm (carry K t) := by
    rw [← Matrix.mul_assoc,P.cpInv_cp]
    exact (O.Fm_mul (P.J Y.primary).rational.proj _).symm.trans
      (congrArg O.Fm (stride_proj ..))

  apply Matrix.map_injective (C.R.af_injective p)
  change O.Fm _ = O.Fm _
  rw [← m,e,m]


/-! ## Support (read at the real place) -/

include b in
private theorem carry_over (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hs : Entries (paint C R.supp : Set _) h)
    {s : Set ℝ} (hp : P.supp ⊆ s) (hr : R.supp ⊆ s) :
    Entries (paint C s : Set _) (carry K h) := by
  let B := bead R
  let O := C.R.lie p
  let u := C.R.paletteReal.live s

  -- After coordinates, all supported even on R alone.
  have asc : (B.asc Y.primary 2).real.over (C.R.paletteReal.live B.support) :=
    fun i j => C.R.mem_aqSupport.mp (C.R.aAQ_mem_aqSupport.mpr (B.asc_over _ _ i j))
  have ov : Entries (u : Set _) (P.cr Y b * O.Rm (carry K h)) := by
    intro i j
    have qr' : (qr B Y b i).over (C.R.paletteReal.live B.support) :=
      asc.comp (B.period_over _ _ (.inr rfl))
    have s1 : Entries (u : Set _) (O.Rm h) :=
      fun i j => C.R.paletteReal.live.mono hr (C.R.mem_aqSupport.mp (hs i j))
    have s2 : Entries (u : Set _) (qr B Y b i).matrix :=
      fun i' j => C.R.paletteReal.live.mono (R.head_subset.trans hr) (qr' i' j)
    change ((P.cr Y b * O.Rm (carry K h)).submatrix (fun _ => i) id) () j ∈ u
    rw [rleg b K hd hs]
    exact s1.mul s2 () j

  -- Coordinates invert; recover arithmetic support.
  have inv : Entries (u : Set _) (P.crInv Y b) := by
    intro i j
    rw [crInv_apply]
    exact C.R.paletteReal.live.mono hp (P.archLie_col_over _ _ _ _)
  have m : P.crInv Y b * (P.cr Y b * O.Rm (carry K h)) = O.Rm (carry K h) := by
    rw [← Matrix.mul_assoc,P.crInv_cr]
    exact (O.Rm_mul (P.J Y.primary).rational.proj _).symm.trans
      (congrArg O.Rm (stride_proj ..))
  have a := inv.mul ov
  rw [m] at a
  exact fun i j => C.R.mem_aqSupport.mpr (a i j)

/-! ## Conclusion -/

variable [Y.Separated]

private theorem runs (K : Link P R Y p) (hd : Disjoint P.supp R.supp)
    (hj : (bead R).JetClear p)
    (hb : ∀ i, Disp.DivisionBound Y.emptyMotive (b.coord i) (col Y p b i))
    (s : Set ℝ) (hp : P.supp ⊆ s) (hr : R.supp ⊆ s) :
    Runs P R Y p b s where
  ready := (bead R).path_ready Y.emptyMotive p (.inr rfl)
  cut := (bead R).beta_mul_cut _ _ _
  raw i := PathBand.Correct.mono
    ((bead R).path_correct p _ _ hj rfl _ (hb i))
    (C.R.paletteAQ.live.mono R.head_subset)
  nesting := C.R.paletteAQ.live.mono hr
  trial := C.R.paletteAQ.live.mono (R.head_subset.trans hr)
  support := fence_over R
  fixes i l := congrArg Proj.Hom.matrix (qf_ret Y p b (bead R) l i)
  transports _ hs := ⟨carry K _, stride_proj .., carry_over b K hd hs hp hr, fleg b K hd hs,
    by rw [← carry_ret b K hd hs]; exact rleg b K hd (hs.mul (fence_over R))⟩

theorem choir_of_link [DecidableEq ι]
    (hl : ∀ R, Disjoint P.supp R.supp → Nonempty (Link P R Y p))
    (hj : ∀ B : Bead C, B.JetClear p)
    (hb : ∀ i, Disp.DivisionBound Y.emptyMotive (b.coord i) (col Y p b i)) :
    P.Choir p (P.J Y.primary).rational.proj (P.cp Y p b) (P.cr Y b) :=
  concert P Y p b (fun R hd => runs b ((hl R hd).some) hd (hj _) hb)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Path
