module

public import OAI.NumberTheory.Langlands.AG.Higher.Shapes
public import OAI.NumberTheory.Langlands.AG.ChowEuler
public import OAI.NumberTheory.Langlands.AG.QPFlat
import OAI.NumberTheory.Langlands.AG.AffSpace.AffineTotal
import OAI.NumberTheory.Langlands.AG.ImageCover
import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Smooth orientations on affine spaces and simplex boards -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y : Space k} {n m d : ℕ}

private lemma empty_open (f : simplex k 0 ⟶ pt k) : OpenImm f := by
  have : Mono f := by
    rw [Space.mono_iff_injective]
    intro A x y _
    exact simplex.ext (fun i => i.elim0)
  refine OpenImm.of_open f isOpen_empty ?_
  intro A x
  constructor
  · rintro ⟨y,-⟩ p
    have : Nontrivial A := p.nontrivial
    exact isEmptyElim y
  · intro h
    have : Subsingleton A := by
      by_contra hh
      have := not_subsingleton_iff_nontrivial.mp hh
      exact h (Classical.ofNonempty)
    exact ⟨⟨fun _ => 0, Subsingleton.elim _ _⟩,rfl⟩

instance (k : Type) [Field k] : IsEmpty (simplex k 0).Pt := by
  constructor
  intro x
  cases x with
  | point A x p =>
    have := p.nontrivial; exact isEmptyElim x

instance : IsEmpty (pad X 0).Pt := ⟨fun x => isEmptyElim (ptMap prod.snd x)⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]

/-- A parameter space with smooth orientation. -/
abbrev Board (X : Space k) (d : ℕ) := BSmooth (toPt X) d

lemma Board.prod (hx : Board X n) (hy : Board Y m) : Board (X ×ₛ Y) (n+m) :=
  (hx.base (Space.prod.isPullback _ _)).comp hy

lemma Board.iso (h : Board X d) (e : Y ≅ X) : Board Y d := by
  rw [← zero_add d]
  exact (BSmooth.iso e.hom).comp h

lemma Board.fst (hy : Board Y d) : BSmooth (prod.fst : X ×ₛ Y ⟶ X) d :=
  hy.base (prod.isPullback _ _).flip

lemma Board.snd (hx : Board X d) : BSmooth (prod.snd : X ×ₛ Y ⟶ Y) d :=
  hx.base (prod.isPullback _ _)

lemma pt_board (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [FlatBasic k] : Board (pt k) 0 :=
  BSmooth.iso (𝟙 _)

variable [TotalChowAPI k]

lemma aff_smooth (X : Space k) (ι : Type) [Finite ι] :
    BSmooth (AffSpace.π X ι) (Nat.card ι) :=
  AffSpace.bsmooth X ι

variable (k)

lemma plane_board (ι : Type) [Finite ι] : Board (plane k ι) (Nat.card ι) :=
  Board.iso (aff_smooth (pt k) ι) (plane.aff k ι)

lemma axis_board : Board (axis k) 1 := by
  simpa using Board.iso (plane_board k Unit) (plane.single k)

lemma simplex_board (n : ℕ) : Board (simplex k n) (n-1) := by
  cases n with
  | zero => exact (empty_open _).bsmooth
  | succ n => simpa using Board.iso (plane_board k (Fin n)) (simplex.chart k n)

variable {k}

/-- A surjective vertex function is a trivial affine projection. -/
lemma arrow_smooth {r : Fin m → Fin n} (h : Function.Surjective r) :
    BSmooth (simplex.arrow (k:=k) r) (m-n) := by
  obtain ⟨e,he⟩ := h.hasRightInverse
  have card := simplex.card_extra he.injective
  have := simplex.collapse_iso (k:=k) (e:=e) he
  rw [show m-n = 0 + Nat.card (simplex.Extra e) by omega]
  exact (BSmooth.iso (simplex.collapse r e)).comp (plane_board k _).fst

variable [QPFlatAPI k]

omit [FlatBasic k] [TotalChowAPI k] in
lemma Board.qp (h : Board X d) : QP X :=
  ((QPFlatAPI.smooth_pt _ _).mp h).1

omit [FlatBasic k] [TotalChowAPI k] in
lemma Board.good [ChowModelAPI k] (h : Board X d) : Good X :=
  have := h.qp
  inferInstance

private lemma closed {e : Fin n → Fin m} (h : Function.Injective e) :
    ClosedImm (simplex.arrow (k:=k) e) := by
  have := (simplex_board k n).qp
  have := (simplex_board k m).qp
  cases n with
  | zero => exact .of_empty (relZariski _) inferInstance
  | succ n =>
    obtain ⟨r,hr⟩ := h.hasLeftInverse
    apply ClosedImm.of_comp (g := simplex.arrow r)
    · rw [simplex.comp, hr.id, simplex.id_arrow]
      exact .of_isIso _
    · exact .of_comp (g := toPt _) QcSepScheme.separated

variable (k)

private lemma plane_geom (ι : Type) [Finite ι] :
    dim (plane k ι) = Nat.card ι ∧ IrreducibleSpace (plane k ι).Pt := by
  let e := ((ptHomeo (asIso (canvas k ι))).symm.trans (ptSpec _))
  have : IsDomain (paint k ι) := inferInstanceAs (IsDomain (MvPolynomial ι k))
  have hi := e.irreducibleSpace_iff.mpr inferInstance
  have := e.isOpenEmbedding.quasiSober
  have : QP (pt k) := (pt_board k).qp
  exact ⟨(plane_board k ι).flat.pureDim.dim_eq, hi⟩

theorem Shapes.proved : Shapes k where
  point := (pt_board k).qp
  plane_qp ι _ := (plane_board k ι).qp
  axis_qp := (axis_board k).qp
  affine_qp X _ ι _ := (aff_smooth X ι).qp
  simplex_qp n := (simplex_board k n).qp
  pad_qp X _ n := ((simplex_board k n).fst (X:=X)).qp
  plane_dim ι _ := (plane_geom k ι).1
  plane_irred ι _ := (plane_geom k ι).2
  arrow_closed h := closed h
  rush_closed X _ h := (closed h).base (prod.map_snd_pb X _)
