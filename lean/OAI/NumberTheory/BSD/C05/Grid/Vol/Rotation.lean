module

public import OAI.NumberTheory.BSD.C05.Mark.Basic
public import OAI.NumberTheory.BSD.C05.Mark.Rich
public import Mathlib.Data.Rat.Star
public import OAI.NumberTheory.BSD.C05.Grid.Diag.Shape
import OAI.NumberTheory.BSD.C05.Grid.Diag.Basic
import OAI.NumberTheory.BSD.C13.CashRat

/-!
# The rotation and two Koszul covers

We use a fixed rational rotation on two pairs. Take marker pencils along x,y
with grades δ and 40δ, then along rotated axes with grades 5δ and 100δ.
Two matrix inequalities for their lifted grades (on the two-pair plane)
let us obtain Koszul relations from `MarkAlg.Rich`. These lift to any larger
ambient, without needing Koszul cover at degenerate widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Vol

open Matrix
open scoped BSD.CashRat

/-- A marker pencil. -/
@[ext] structure Nib (M : MarkAlg) (I : Type) [Finite I] where
  lbl : Bool → M.Lbl I
  ok : (lbl false).Pencil (lbl true)

namespace Nib

variable {M : MarkAlg} {I J K : Type} [Finite I] [Finite J] [Finite K]

def wt (x : Nib M I) := (x.lbl false).wt

lemma wt_lbl (x : Nib M I) (b) : (x.lbl b).wt = x.wt := by
  cases b
  · rfl
  · exact x.ok.wt_eq.symm

lemma exists_single (h : M.Rich) {d : ℚ} (hd : 0 < d) :
    ∃ x : Nib M Unit, x.wt = d • 1 := by
  have hw : (d • (1 : Herm Unit ℚ)).RankOne :=
    ⟨d,1,hd,one_ne_zero, by ext ⟨⟩ ⟨⟩; simp⟩
  obtain ⟨a,b,hab,ha⟩ := h.pencil hw
  exact ⟨⟨Bool.rec (motive := fun _ => M.Lbl Unit) a b,hab⟩,ha⟩

def lift (x : Nib M I) (e : QEmb I J) : Nib M J where
  lbl b := (x.lbl b).lift e
  ok := x.ok.lift e

lemma lift_lift (x : Nib M I) (e : QEmb I J) (f : QEmb J K) :
    (x.lift e).lift f = x.lift (f.comp e) :=
  Nib.ext (funext fun b => (x.lbl b).lift_lift e f)

lemma wt_lift (x : Nib M I) (e : QEmb I J) :
    (x.lift e).wt = x.wt.lift e := rfl

def Covers (x y z : Nib M I) : Prop :=
  ∀ b c, ∃ r s : M.Lbl I,
    (x.lbl false * r).AddRel (x.lbl true * s) (z.lbl c * y.lbl b)

lemma Covers.lift {x y z : Nib M I} (h : x.Covers y z) (e : QEmb I J) :
    (x.lift e).Covers (y.lift e) (z.lift e) := by
  intro b c
  obtain ⟨r,s,hrs⟩ := h b c
  have h' := hrs.lift e
  rw [MarkAlg.Lbl.mul_lift, MarkAlg.Lbl.mul_lift, MarkAlg.Lbl.mul_lift] at h'
  exact ⟨_,_,h'⟩

lemma covers_of_pd {x y z : Nib M I} (h : M.Rich)
    (hw : (y.wt + z.wt - x.wt - x.wt).PD) : x.Covers y z :=
  fun _ _ => h.koszul x.ok _ (by
    simp only [MarkAlg.Lbl.wt_mul, wt_lbl]
    rw [add_comm]
    exact hw)

end Nib

abbrev Two := Unit ⊕ Unit

def spinMatrix : Matrix Two Two ℚ :=
  .of fun
    | .inl _, .inl _ => 4/5
    | .inl _, .inr _ => 3/5
    | .inr _, .inl _ => -3/5
    | .inr _, .inr _ => 4/5

lemma spinMatrix_orth : spinMatrixᵀ * spinMatrix = 1 := by
  ext (⟨⟨⟩⟩|⟨⟨⟩⟩) (⟨⟨⟩⟩|⟨⟨⟩⟩)
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, spinMatrix]; cash

def spin : QIso Two Two where
  mat := spinMatrix
  indep := QEmb.indep_of_left spinMatrix_orth
  card := ⟨.refl _⟩

lemma spin_mat : spin.mat = spinMatrix := rfl

lemma spin_dual : spin.dual = spin := by
  have h : spin.symm.mat = spinMatrixᵀ := by
    calc
      _ = spinMatrixᵀ * spin.mat * spin.symm.mat := by
        rw [spin_mat, spinMatrix_orth, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, QIso.mat_mul_symm, Matrix.mul_one]
  exact QIso.ext (by rw [QIso.mat_dual, h, transpose_transpose, spin_mat])

private lemma pos_comb {δ a b c : ℚ} (hd : 0 < δ)
    (ha : 0 < a) (hc : 0 < a*c-b^2)
    {x y : ℚ} (hv : x = 0 → y ≠ 0) :
    0 < δ * (a*x*x + 2*b*x*y + c*y*y) := by
  by_cases hy : y = 0
  · subst y; have : x ≠ 0 := fun hx => hv hx rfl
    cash
  apply mul_pos hd
  rw [← mul_pos_iff_of_pos_left ha]
  rw [show a * _ = (a*x+b*y)^2 + (a*c-b^2)*y^2 by cash only]
  cash only [hc,hy]

private lemma pd_turn {δ : ℚ} (hd : 0 < δ) :
    (((5*δ) • (1 : Herm Unit ℚ)).lift spin.right +
      ((40*δ) • (1 : Herm Unit ℚ)).lift (QIso.id Two).left -
      (δ • (1 : Herm Unit ℚ)).lift (QIso.id Two).right -
      (δ • (1 : Herm Unit ℚ)).lift (QIso.id Two).right).PD := by
  rw [Herm.pd_iff_quad]
  intro v hv
  have hv' : v (.inl ()) = 0 → v (.inr ()) ≠ 0 := by
    intro hl hr
    apply hv
    ext (⟨⟨⟩⟩|⟨⟨⟩⟩)
    · exact hl
    · exact hr
  have hh := pos_comb (a := 209/5) (b := 12/5) (c := 6/5) hd (by cash) (by cash) hv'
  simp [Herm.quad_eq, Herm.mat_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.mul_apply, QEmb.M_rat, QEmb.mat_left_apply, QEmb.mat_right_apply, spin_mat,
    spinMatrix, QIso.id_toQEmb, QEmb.mat_id]
  cash only [hh]

private lemma pd_return {δ : ℚ} (hd : 0 < δ) :
    (((40*δ) • (1 : Herm Unit ℚ)).lift (QIso.id Two).left +
      ((100*δ) • (1 : Herm Unit ℚ)).lift spin.left -
      ((5*δ) • (1 : Herm Unit ℚ)).lift spin.right -
      ((5*δ) • (1 : Herm Unit ℚ)).lift spin.right).PD := by
  rw [Herm.pd_iff_quad]
  intro v hv
  have hv' : v (.inl ()) = 0 → v (.inr ()) ≠ 0 := by
    intro hl hr
    apply hv
    ext (⟨⟨⟩⟩|⟨⟨⟩⟩)
    · exact hl
    · exact hr
  have hh := pos_comb (a := 502/5) (b := -264/5) (c := 148/5) hd (by cash) (by cash) hv'
  simp [Herm.quad_eq, Herm.mat_lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.mul_apply, QEmb.M_rat, QEmb.mat_left_apply, QEmb.mat_right_apply, spin_mat,
    spinMatrix, QIso.id_toQEmb, QEmb.mat_id]
  cash only [hh]

lemma rotation {M : MarkAlg} (h : M.Rich) {δ : ℚ} (hd : 0 < δ) {x y x' y' : Nib M Unit}
    (hx : x.wt = δ • 1) (hy : y.wt = (40*δ) • 1)
    (hx' : x'.wt = (5*δ) • 1) (hy' : y'.wt = (100*δ) • 1) :
    (x.lift (QIso.id Two).right).Covers (x'.lift spin.right) (y.lift (QIso.id Two).left) ∧
    (x'.lift spin.right).Covers (y.lift (QIso.id Two).left) (y'.lift spin.left) := by
  constructor
  · apply Nib.covers_of_pd h
    simp only [Nib.wt_lift, hx, hy, hx']
    exact pd_turn hd
  · apply Nib.covers_of_pd h
    simp only [Nib.wt_lift, hy, hx', hy']
    exact pd_return hd

end OAI.NumberTheory.BSD.C05.Vol

namespace OAI.NumberTheory.BSD.C05.Vol.Nib

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR

variable {M : MarkAlg} {ι : Bool → Type} [∀ b, Finite (ι b)]
variable {ok : DFace ι → Prop} {C : Stage}
variable (x : Nib M (ι true)) (d : Diagram M ι ok C)
variable (f : {f // ok f})

def label (b : Bool) : FLbl M ι := .ofMark (x.lbl b)

def op (b : Bool) : GOp (d.cell f) (d.cell f) := d.op f (x.label b)

def spread (U : DWidth ι) : (d.cell f U).Cut :=
  (x.op d f false).range U ⊔ (x.op d f true).range U

lemma range_le_spread (U : DWidth ι) (b) :
    (x.op d f b).range U ≤ x.spread d f U := by
  cases b
  · exact le_sup_left
  · exact le_sup_right

lemma spread_le {U : DWidth ι} {H : (d.cell f U).Cut}
    (h : ∀ b, (x.op d f b).range U ≤ H) : x.spread d f U ≤ H :=
  sup_le (h false) (h true)

/-- The two actions detect membership. -/
def Detects {U V : DWidth ι} (H : (d.cell f U).Cut) (K : (d.cell f V).Cut) : Prop :=
  ∀ a, (x.op d f false).run U V a ∈ K → (x.op d f true).run U V a ∈ K → a ∈ H

/-- Protection at one width. -/
structure Protector (x y : Nib M (ι true)) (d : Diagram M ι ok C)
    (f : {f // ok f}) {U : DWidth ι} (H : (d.cell f U).Cut) : Prop where
  le : x.spread d f U ≤ H
  test : ∃ (V : DWidth ι) (K : (d.cell f V).Cut), x.spread d f V ≤ K ∧ y.Detects d f H K

private lemma run_mem (b : Bool) (r : M.Lbl (ι true)) (S V : DWidth ι)
    (a : d.cell f S) :
    (d.op f (.ofMark (x.lbl b * r))).run S V a ∈ x.spread d f V := by
  rw [FLbl.ofMark_mul, d.op_mul]
  let g := x.op d f b
  let h := d.op f (.ofMark r)
  exact x.range_le_spread d f V b (g.range_comp_le h V
    ((g*h).run_range_le S V (((g*h).run S V).range_mem a)))

variable {x d f} {k : C.Scalars Kalg}

lemma Protector.contains {y z : Nib M (ι true)} {U : DWidth ι}
    {H : (d.cell f U).Cut} (hp : x.Protector z d f H)
    (hd : d.Rels k) (hc : x.Covers y z) :
    y.spread d f U ≤ H := by
  obtain ⟨V,K,hx,ht⟩ := hp.test
  apply spread_le
  intro b a ha
  let S := U - (y.op d f b).deg
  obtain ⟨a,rfl⟩ := Obj.Hom.mem_range.mp
    (show a ∈ ((y.op d f b).run S U).range from ha)
  suffices h : ∀ c, (z.op d f c).run U V ((y.op d f b).run S U a) ∈ K from
    ht _ (h false) (h true)
  intro c
  obtain ⟨r,s,hrs⟩ := hc b c
  have hw : S + (d.op f (.ofMark (y.lbl b))).deg = U := sub_add_cancel _ _
  have eq := DFunLike.congr_fun (hd.add f hrs S V) a
  rw [FLbl.ofMark_mul (z.lbl c), d.op_mul,
    GOp.run_mul_right _ _ hw, Obj.Hom.comp_apply] at eq
  unfold op label
  rw [← eq]
  exact hx ((x.spread d f V).add_mem
    (x.run_mem d f false r S V a) (x.run_mem d f true s S V a))

private lemma Detects.bound {U V : DWidth ι}
    {H : (d.cell f U).Cut} {K : (d.cell f V).Cut} (hd : x.Detects d f H K)
    {A B : (d.cell f V).Cut} (ha : A ≤ K) (hab : A ≤ B)
    (hb : x.spread d f V ≤ B) :
    (d.cell f U).vol - len H ≤ 2 * (len B - len A) := by
  let g b := (x.op d f b).run U V
  have h : (g false).comap K ⊓ (g true).comap K ≤ H :=
    fun a h => hd a h.1 h.2
  have he (b) : gap ⊤ ((g b).comap K) ≤ len B - len A := by
    rw [← (g b).gap_map, ← gap_of_ge hab, Obj.Hom.map_top]
    exact gap_mono (((x.op d f b).run_range_le U V).trans
      ((x.range_le_spread d f V b).trans hb)) ha
  rw [← Obj.len_top, ← gap_of_ge le_top]
  apply (gap_anti_right _ h).trans
  rw [two_mul]
  apply le_trans _ (add_le_add (he false) (he true))
  simpa using gap_inf_le (⊤ : (d.cell f U).Cut) ⊤ ((g false).comap K) ((g true).comap K)

/-- Two-pencil comparison. `H` is the cut at the lower width, `H₁`
and `H₂` are at the upper width (in two orientations). -/
theorem compare (hd : d.Rels k) {x y x' y' : Nib M (ι true)}
    (h : x.Covers x' y) (h' : x'.Covers y y')
    {U V V' : DWidth ι} (eq : V = V')
    {H : (d.cell f U).Cut} {H₁ : (d.cell f V).Cut} {H₂ : (d.cell f V').Cut}
    (ht : y.Detects d f H H₁)
    (h₁ : x.Protector y d f H₁) (h₂ : x'.Protector y' d f H₂) :
    (d.cell f U).vol - len H ≤ 2 * (len H₂ - len (x'.spread d f V')) := by
  subst V'
  exact ht.bound (h₁.contains hd h) h₂.le (h₂.contains hd h')

end OAI.NumberTheory.BSD.C05.Vol.Nib
