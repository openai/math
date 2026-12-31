module

public import OAI.NumberTheory.Langlands.ED.Physical.Day
public import OAI.NumberTheory.Langlands.ED.Physical.Lift
public import OAI.NumberTheory.Langlands.ED.Scalar.Scale

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type} [Fintype d] [Fintype e] [Fintype f]
variable [Division] {R : Arith} {s : Scalar R}
variable [Division.Laws] [PencilExtension.{0}]

variable [R.Coherent]

lemma Loaded.scale {X : Cargo R d} (x : Loaded s X) {A : Diagram e R.B}
    (h : s.Horizontal A) :
    let P := pair s X ⟨Set.univ,A⟩
    Constant tag P.rk ∧ Quadratic tag P.deg := by
  intro P
  let Y : Cargo R e := ⟨Set.univ,A⟩
  have y : Loaded s Y := h.family x.valid
  obtain ⟨V,w⟩ := x.upper.nonempty
  have u := x.ride V
  have o : (0 : Width d) ∈ (drift (blow V) X).D := by
    change 0 + V ∈ X.D
    rwa [zero_add]
  let Q := pair s (drift (blow V) X) Y
  have q := Scalar.Family.box_scales u o y (u.isBox y)
  let Z := (V.sum (0 : Width e)).mat
  have j : Q.rk = fun W => P.rk (W + Z) :=
    rk_drift (blow V) (calm e) x y u y
  have k : Q.deg = fun W => P.deg (W + Z) :=
    deg_drift (blow V) (calm e) x y u y
  have fix (z) : stretch tag z Z = Z := by
    rw [show Z = _ from mat_sum V (0 : Width e),tag,stretch_sum,stretch_false,
      Width.mat_zero,map_zero]
  constructor
  · intro W z
    have a : Q.rk (stretch tag z (W - Z)) = Q.rk (W - Z) := q.rank _ _
    simpa only [map_sub,fix,j,sub_add_cancel] using a
  · intro W
    have a : (fun z => P.deg (stretch tag z W)) = fun z => Q.deg (stretch tag z (W - Z)) := by
      funext z
      simp only [k,map_sub,fix,sub_add_cancel]
    rw [a]
    exact q.degree _

theorem IsPhysical.horizontalAt {t : Tests R} (p : IsPhysical s t)
    (hs : s.Valid) (q : Labels) {A : Diagram d R.B} (h : s.Horizontal A)
    (x y : d → ℂ) (W : Matrix d d ℂ) :
    let P := pair s (t q) ⟨Set.univ,A⟩
    shotAt x y P.rk W = 0 ∧ shotAt x y P.deg W / brank (A 0) =
      (q.val * horiz s A x y).halo := by
  intro P
  have a : Loaded s (t q) := ⟨hs,(p.test q).upper,(p.test q).pencil⟩
  have g : Loaded s P := a.both (h.family hs)
  obtain ⟨r,w⟩ := a.scale h
  exact ⟨shotAt_constant g.isRank.toRect r x y W, by
    rw [shotAt_quadratic (P := P.deg) g.isDegree.toRect w]
    exact p.horizontal q h x y⟩


end OAI.NumberTheory.Langlands.ED.Physical
