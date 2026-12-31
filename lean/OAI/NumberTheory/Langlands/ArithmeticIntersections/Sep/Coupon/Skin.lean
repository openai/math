module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.Free
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Etch
import OAI.NumberTheory.Langlands.RepeatCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Small

/-!
The row addresses for etching Tri on repeated Fabric bath.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri


open scoped Ac Classical

variable {F B D : Type} [Field F] {a : Assay F B} {N : Fabric a.C}
variable {p : B → ℕ+} {b : B}

/-- State and tape address. -/
structure Skin (N : Fabric a.C) (p : B → ℕ+) (b : B) (D : Type) where
  z : N.State (a.bath b)
  tape : D ≃ a.Tape p (a.bath b).grade

namespace Skin

variable (v : Skin N p b D)

abbrev core := N.pack v.z
abbrev line (R : Type) [Finite R] [Nonempty R] := N.drop (v.core.reps R)

theorem dim_line (R : Type) [Fintype R] [Nonempty R] :
    (v.line R).dim = Fintype.card R := by
  rw [line, N.dim_drop, Row.dim_reps, ← N.dim_drop v.core]
  change _ * (a.bath b).dim = _
  rw [a.dim_bath, mul_one]

section
variable (K : ℕ+)
private theorem address {R : Type}
    {p₀ : BiproData (fun _ : R ↦ v.core.obj)} (h : p₀.Repeat) :
    ∃ e : R ≃ a.I (N.forget p₀.obj) K, ∀ i x y,
      a.ev (N.forget.map (p₀.incl i)) K x y = if x = e i then 1 else 0 := by
  let : Unique (a.I (N.forget v.core.obj) K) := a.bathI b K
  induction h with
  | single R =>
      let : Unique R := { default := Classical.ofNonempty, uniq := fun _ ↦ Subsingleton.elim .. }
      let f := Equiv.ofUnique R (a.I (N.forget v.core.obj) K)
      refine ⟨f, ?_⟩
      change ∀ i x y, a.ev (aid (N.forget v.core.obj)) K x y = if x = f i then 1 else 0
      intro i x y
      rw [a.ev_aid, Matrix.one_apply, Subsingleton.elim y (f i)]
  | @option R _ _ P h ih =>
      obtain ⟨e,he⟩ := ih
      let s := a.bipI (N.forget v.core.obj) (N.forget P.obj) K
      let f := Equiv.ofUnique Unit (a.I (N.forget v.core.obj) K)
      refine ⟨(Equiv.optionEquivSumPUnit R).trans ((Equiv.sumComm ..).trans
        ((f.sumCongr e).trans s)), ?_⟩
      rintro (_|i)
      · change ∀ x y, a.ev bip.inl K x y = if x = s (.inl (f ())) then 1 else 0
        intro x y
        rw [a.ev_inl, Subsingleton.elim y (f ())]
      · change ∀ x y, a.ev (N.forget.map (P.incl i) ≫ₐ bip.inr) K x y =
          if x = s (.inr (e i)) then 1 else 0
        intro x y
        rw [a.ev_seq, Matrix.mul_apply]
        simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [a.ev_inr]
  | reindex h e ih => exact ⟨e.trans ih.choose, fun i ↦ ih.choose_spec (e i)⟩
end

@[no_expose] def idx (R : Type) [Finite R] [Nonempty R] (K : ℕ+) :
    R ≃ a.I (v.line R).obj K :=
  (v.address K (v.core.repData_repeat R)).choose

variable {R R' C C' : Type} [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R']

private theorem ev_inc (K : ℕ+) (i : R) (x y) :
    a.ev (N.forget.map (v.core.inc i)) K x y = if x = v.idx R K i then 1 else 0 :=
  (v.address K (v.core.repData_repeat R)).choose_spec i x y

abbrev gate [QLinear N.C] (g : MatIso R R') : (v.line R).Iso (v.line R') :=
  N.dropIso (v.core.gate g)

private theorem ev_gate [QLinear N.C] [CharZero F]
    (g : MatIso R R') (K : ℕ+) (i j) :
    a.ev (v.gate g).hom K (v.idx R' K i) (v.idx R K j) = g.mat i j := by
  let y : a.I (N.forget v.core.obj) K := (a.bathI b K).default
  let x := v.idx R' K i
  let f : Mor v.core.obj (v.core.reps R').obj →+ F :=
    { toFun := fun t ↦ a.ev (N.forget.map t) K x y
      map_zero' := by simp [a.ev_zero]
      map_add' := fun t u ↦ by simp [a.ev_add] }
  calc
    _ = f (v.core.inc j ≫ₐ (v.core.gate g).hom) := by
        simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AF.map_seq, a.ev_seq]
        rw [Matrix.mul_apply]
        simp only [v.ev_inc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rfl
    _ = _ := by
        have e (t : R') : f (v.core.inc t) = if i = t then 1 else 0 := by
          simpa [x,f] using v.ev_inc K t x y
        rw [Row.inc_gate, finsum_eq_sum_of_fintype, map_sum]
        simp [map_rat_smul, e, Rat.smul_def]

section

variable (R R')

theorem bath : (v.line R).Same (a.bath b) := N.grade_drop ..

theorem same : (v.line R).Same (v.line R') := (v.bath R).trans (v.bath R').symm

def reel : D ≃ a.Tape p (v.line R).grade :=
  v.tape.trans (Assay.tapeCast p (v.bath R).symm)

private theorem reel_eq :
    v.reel R' = (v.reel R).trans (Assay.tapeCast p (v.same R R')) := by
  rw [reel, reel, Equiv.trans_assoc, Assay.tapeCast_trans]

end

private def bothIdx (R R' : Type) [Fintype R] [Fintype R'] [Nonempty R] [Nonempty R']
    (K : ℕ+) :
    R ⊕ R' ≃ a.I (v.same R R').sum.obj K :=
  ((v.idx R K).sumCongr (v.idx R' K)).trans (a.bipI ..)

variable (R R') in
@[no_expose] def link : (v.same R R').sum.Iso (v.line (R ⊕ R')) :=
  a.perm ((v.same R R').left.trans (v.same ..)) (fun K ↦ (v.bothIdx R R' K).symm.trans (v.idx _ K))

/-- Etching at the prescribed addresses. -/
def Print (X : Tri F R D C) (x : a.Page p (v.line R)) : Prop :=
  Assay.Etch (A := v.line R) (v.idx R) (v.reel R) X x

variable {X : Tri F R D C} {Y : Tri F R' D C'} {x : a.Page p (v.line R)}
variable {y : a.Page p (v.line R')}

theorem print_exists [NumberField F] [Fintype D] [Fintype C] (h : X.Full) :
    ∃ x, v.Print X x :=
  Assay.exists_etch _ _ h

variable {v}

theorem Print.etch (h : v.Print X x) :
    Assay.Etch (A := v.line R) (v.idx R) (v.reel R) X x := h

theorem Print.gate [QLinear N.C] [CharZero F]
    (h : v.Print X x) (g : MatIso R R') :
    v.Print (X.gate g) ((a.charts p).act (v.gate g) x) := by
  rw [Print, v.reel_eq R R']
  exact h.etch.proj (v.gate g).proj (v.idx R') (g.mat.map (Rat.castHom F)) (v.ev_gate g)

set_option backward.isDefEq.respectTransparency.types false in
theorem Print.pair (h : v.Print X x) (k : v.Print Y y) :
    v.Print (X.pair Y)
      ((a.charts p).act (v.link R R') ((a.charts p).sum (v.same R R') x y)) := by
  have h' : Assay.Etch (A := (v.same R R').sum) (v.bothIdx R R') (v.reel R)
      (X.pair Y) ((a.charts p).sum (v.same R R') x y) := by
    rw [Print, v.reel_eq R R'] at k
    exact h.etch.pair _ k
  have eqn : (X.pair Y).row (1 : Matrix (R ⊕ R') (R ⊕ R') F) = X.pair Y :=
    Tri.ext (Matrix.ext fun i j ↦ by simp [row, Matrix.one_apply]) rfl
  rw [← eqn, Print, v.reel_eq R (R ⊕ R')]
  apply h'.proj (v.link R R').proj
  intro K i j
  change a.ev (v.link R R').hom K _ _ = _
  simp [link, a.ev_perm_hom, Matrix.one_apply]

end Skin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
