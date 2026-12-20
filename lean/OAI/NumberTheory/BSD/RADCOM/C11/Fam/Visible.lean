module
import OAI.NumberTheory.BSD.RADCOM.Cat.HomExtra
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.HullXY
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Additive
import OAI.NumberTheory.BSD.RADCOM.Cat.Linear.Basic

/-!
# Visible coordinates

Affine coordinates whose actors are integral in a given probe
give pure edges by the hull construction, when over a strong
actor ring. This uses inverse-closure of integral endomorphisms.
We give criteria on these coordinates for satisfying `Liftable`.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open AG CategoryTheory C11EC Sheet Energy

variable {C : Sheet} {W : C.Ob} {S : Shell C}

section
variable {c : Chart S ℝ} {F : S.F}

namespace Op

/-- Charts in which complex scalars on the family base are integral. -/
structure RegularBase [C.Linear ℂ] (W : C.Ob) (c : Chart S ℝ) (F : S.F) : Prop where
  law : c.Law
  scalar (z : ℂ) : c.Integral F F (W.sca z)

/-- Integral affine coordinate actors. -/
structure Visible [C.Linear KB] {X : Space KB}
    (P : Op W X) (c : Chart S ℝ) (F : S.F) (π : X ⟶ M) : Prop where
  fin : FiniteXY (P.y ≫ π)
  x : c.Integral F F (P.act (xcoord (P.y ≫ π))).arr
  y : c.Integral F F (P.act (ycoord (P.y ≫ π))).arr

theorem Visible.map [C.Linear KB] {V : C.Ob} {X Y : Space KB}
    {P : Op W X} {Q : Op V Y} {π : X ⟶ M} {ρ : Y ⟶ X}
    {S' : Shell C} {c' : Chart S' ℝ} {G}
    (h : P.Visible c F π) (m : P.Map Q.toSpot ρ)
    (int : ∀ a, c.Integral F F (P.act a).arr → c'.Integral G G (Q.act (m.φ a)).arr) :
    Q.Visible c' G (ρ ≫ π) := by
  have e : Q.y ≫ ρ ≫ π = Spec.map m.φ ≫ P.y ≫ π := by
    rw [← Category.assoc, ← m.compat, Category.assoc]
  constructor
  · rw [e]
    exact h.fin.map _
  · rw [e, h.fin.map_x]
    exact int _ h.x
  · rw [e, h.fin.map_y]
    exact int _ h.y

end Op

theorem arrowInverse (u : W.Endˣ) :
    (↑(u⁻¹) : W.End).arr = u.val.arr.inv := by
  suffices (↑(u⁻¹) : W.End) = u.val.inv by rw [this]; rfl
  apply u.isUnit.mul_right_cancel
  exact u.inv_mul.trans (Ob.Hom.inv_comp (Ob.Hom.iso_coe_unit u)).symm

variable [C.Linear ℂ]

theorem Op.RegularBase.sca {c : Chart S ℝ} (hc : RegularBase W c F) (z : ℂ) :
    c.Integral F F (algebraMap ℂ W.End z).arr :=
  hc.scalar z

theorem FromInv.integral {s : Set W.End} {x : W.End} (h : FromInv s x)
    (hc : Op.RegularBase W c F) (hs : ∀ x ∈ s, c.Integral F F x.arr) :
    c.Integral F F x.arr := by
  induction h with
  | of hx => exact hs _ hx
  | zero => simpa only [map_zero] using hc.sca 0
  | one => simpa only [map_one] using hc.sca 1
  | add _ _ ih ik => exact ih.add hc.law ik
  | neg _ ih => exact ih.neg hc.law
  | mul _ _ ih ik => exact ih.comp hc.law ik
  | inv u _ ih =>
    rw [arrowInverse]
    exact ((ih.isom hc.law (Ob.Hom.iso_coe_unit u) le_rfl).inv hc.law).toIntegral

variable [C.Linear KB] {X : Space KB} {P : Op W X} {I : Type}

namespace Op

theorem integral_of_hull {s} (h : P.actor.Hull s) (hc : RegularBase W c F)
    (hs : ∀ x ∈ s, c.Integral F F x.arr) : P.Integral c F := by
  intro a
  refine (h.fromInv a).integral hc ?_
  rintro x (hx | ⟨z,rfl⟩)
  · exact hs _ hx
  · exact hc.sca z

theorem Visible.pure {π : X ⟶ M} (v : P.Visible c F π)
    (hc : RegularBase W c F) {e : P.Edge π}
    (h : (P.edge e).actor.Hull {P.act (xcoord (P.y ≫ π)), P.act (ycoord (P.y ≫ π))}) :
    P.Pure c F e := by
  refine integral_of_hull h hc ?_
  rintro _ (rfl|rfl)
  · exact v.x
  · exact v.y

theorem pure_of_visible {π : X ⟶ mp I} {e : P.Edge π}
    (hc : RegularBase W c F) (h : (P.edge e).Minimal)
    (v : ∀ i, P.Visible c F (π ≫ axis i)) :
    P.Pure c F e := by
  refine integral_of_hull h.hull hc ?_
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · rw [(edge_act_xy h i).1, Category.assoc]
    exact (v i).x
  · rw [(edge_act_xy h i).2, Category.assoc]
    exact (v i).y

end Op
end

namespace Op

variable [C.Linear KB] [C.Linear ℂ]

section
variable {I : Type} [Fintype I]

/-- A family of charts indexed by real columns; fields independent
of which actor is applied. -/
structure LiftBase (W : C.Ob) (c : (I → ℝ) → Chart S ℝ)
    [C.Ab] (q : S.Shapes) (F : S.F) : Prop where
  law (z) : (c z).Law
  full (z) : (c z).Full q
  strict : q.Strict
  reg {z z' A U} : (c z).Reg A U → (c z').Reg A U
  quad {A} : S.Ok A → ∃ D : SymMat I, ∀ z, (c z).d A = D.ev z z
  scalar (z) {A} : S.Ok A → ∀ r : ℂ, (c z).Integral A A ((S.η A).sca r)
  ok : S.Ok F
  eta : S.η F = W

variable {c : (I → ℝ) → Chart S ℝ} {F : S.F} {P : Op W (mp I)}

omit [C.Linear KB] in
theorem LiftBase.regularBase [C.Ab] {q} (h : LiftBase W c q F) (z) :
    RegularBase W (c z) F := by
  refine ⟨h.law z,fun r => ?_⟩
  rw [← h.eta]
  exact h.scalar z h.ok r

@[expose] def Clear (P : Op W (mp I)) (c : (I → ℝ) → Chart S ℝ) (F : S.F)
    (d : I → ℤ) : Prop :=
  ∀ z : I → ℝ, (∑ i, (d i : ℝ) * z i) = 0 → P.Visible (c z) F (row 0 d)

omit [C.Linear ℂ] in
theorem Clear.zero {d} (h : P.Clear c F d) :
    P.Visible (c 0) F (row 0 d) :=
  h 0 (by simp)

variable [C.Tower KB ℂ] [C.Length] [C.Ranked]

theorem Clear.directed (hp : P.actor.Strong) (hc : ∀ z, RegularBase W (c z) F)
    {d} (h : P.Clear c F d) :
    P.Directed c F d := by
  obtain ⟨e,he⟩ := P.row_edge hp _ h.zero.fin
  refine ⟨e,?_,fun z hz => (h z hz).pure (hc z) he⟩
  have fin : FiniteXY e.spot.y := by
    have g := edge_finite he.toStrong (𝟙 _) (by simpa using h.zero.fin)
    simpa using g
  unfold Spot.LFrame
  rw [fin.comap_kum1, Line.pull_nsmul, fin.pull_theta, smul_zero]
  exact ⟨Line.one_mem, isUnit_one⟩

variable [DecidableEq I] [C.Ab]

theorem Minimal.liftable {q} (hp : P.Minimal) (hc : LiftBase W c q F)
    (axes : ∀ i : I, ∃ j, i ≠ j ∧
      ∀ n : ℤ, P.Clear c F (Pi.single i 1 + Pi.single j n)) :
    P.Liftable c q F := by
  have g i : P.Clear c F (Pi.single i 1) := by
    obtain ⟨j,-,h⟩ := axes i
    simpa using h 0
  have v i : P.Visible (c 0) F (axis i) := by
    simpa only [row_axis] using (g i).zero
  have int : P.Integral (c 0) F := integral_of_hull hp.hull (hc.regularBase _) (by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact (v i).x
    · exact (v i).y)
  refine {
    law := hc.law, full := hc.full, strict := hc.strict, reg := hc.reg, quad := hc.quad
    scalar := fun z A a k => ?_
    ok := hc.ok, eta := hc.eta
    rational := fun _ t => ⟨hc.ok, hc.ok, (int t).on, hc.reg (int t).reg⟩
    axes := fun i => (g i).directed hp.strong hc.regularBase
    shears := fun i => ?_ }
  · rw [← Tower.sca (L := ℂ)]
    exact hc.scalar z a _
  · obtain ⟨j,ij,h⟩ := axes i
    exact ⟨j,ij,(h 1).directed hp.strong hc.regularBase,(h 2).directed hp.strong hc.regularBase⟩

end

section Pairs
variable {J : Type} [Fintype J] [DecidableEq J]

private theorem row_dup (i j : J) (a b : ℤ) :
    row 0 (Pi.single i a + Pi.single j b) = a • axis i + b • axis j := by
  have h k (n : ℤ) : row 0 (Pi.single k n : J → ℤ) = n • axis k := by
    simp [row, Pi.single_apply, ite_smul]
  simpa only [add_zero,h] using row_add 0 (Pi.single i a) 0 (Pi.single j b)

private theorem row_dot (i j : J) (a b : ℤ) (z : J → ℝ) :
    (∑ k, (((Pi.single i a + Pi.single j b : J → ℤ) k : ℤ) : ℝ) * z k) =
      (a : ℝ) * z i + (b : ℝ) * z j := by
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

end Pairs

variable [C.Tower KB ℂ] [C.Length] [C.Ranked]

theorem Minimal.liftable_pair [C.Ab] {P : Op W (mp (Fin 2))}
    {c : (Fin 2 → ℝ) → Chart S ℝ} {q F} (hp : P.Minimal) (hc : LiftBase W c q F)
    (h : ∀ u : Fin 2 → ℤ, IsCoprime (u 0) (u 1) → P.Clear c F u) :
    P.Liftable c q F := by
  refine hp.liftable hc ?_
  rintro (i : Fin 2)
  obtain rfl|rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact ⟨1, by decide, fun n => h _ (by simp [isCoprime_one_left])⟩
  · exact ⟨0, by decide, fun n => h _ (by simp [isCoprime_one_right])⟩

variable {I : Type}

theorem rename_pair (i : I) (u : Fin 2 → ℤ) :
    rename (Prod.mk i) ≫ row 0 u = u 0 • axis (i,0) + u 1 • axis (i,1) := by
  simp [row, Fin.sum_univ_two, Space.Hom.comp_add, Space.Hom.comp_zsmul, rename_axis]

/-- Finiteness and integrality row-by-row at a probe. -/
@[expose] def ClearRows (P : Op W (mp (I × Fin 2))) (c : Chart S ℝ) (F : S.F)
    (z : I × Fin 2 → ℝ) : Prop :=
  ∀ (i : I) (u : Fin 2 → ℤ), IsCoprime (u 0) (u 1) →
    (∑ j, (u j : ℝ) * z (i,j)) = 0 → P.Visible c F (rename (Prod.mk i) ≫ row 0 u)

variable {P : Op W (mp (I × Fin 2))}

theorem Minimal.liftable_rows [C.Ab] [Fintype I] [DecidableEq I]
    {c : (I × Fin 2 → ℝ) → Chart S ℝ} {q F}
    (hp : P.Minimal) (hc : LiftBase W c q F)
    (h : ∀ z, P.ClearRows (c z) F z) :
    P.Liftable c q F := by
  refine hp.liftable hc ?_
  rintro ⟨i,j⟩
  have g (a b : ℤ) (hab : IsCoprime a b) :
      P.Clear c F (Pi.single (i,0) a + Pi.single (i,1) b) := by
    intro z hz
    rw [row_dot] at hz
    rw [row_dup]
    let u : Fin 2 → ℤ := ![a,b]
    have v := h z i u hab (by rw [Fin.sum_univ_two]; exact hz)
    rwa [rename_pair] at v
  obtain rfl|rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact ⟨(i,1), by simp, fun _ => g _ _ isCoprime_one_left⟩
  · exact ⟨(i,0), by simp, fun _ => by rw [add_comm]; exact g _ _ isCoprime_one_right⟩

theorem Minimal.splitter_rows {c : Chart S ℝ} {F} (hp : P.Minimal)
    (h : P.ClearRows c F 0) :
    ∃ s : P.Splitter, ∀ {S' : Shell C} {v : Chart S' ℝ} {G z},
      RegularBase W v G → P.ClearRows v G z →
      ∀ (u : I → Fin 2 → ℤ), (∀ i, IsCoprime (u i 0) (u i 1)) →
      (∀ i, ∑ j, (u i j : ℝ) * z (i,j) = 0) →
      P.Pure v G (s.edge u) := by
  have fin (u : I → Fin 2 → ℤ) (hu : ∀ i, IsCoprime (u i 0) (u i 1)) (i) :
      FiniteXY ((P.y ≫ pick u) ≫ axis i) := by
    rw [Category.assoc, pick_axis, ← rename_pair]
    exact (h i _ (hu i) (by simp)).fin
  obtain ⟨s,hs⟩ := hp.splitter fin
  refine ⟨s, fun hv v u hu hz => pure_of_visible hv (hs u hu) fun i => ?_⟩
  rw [pick_axis, ← rename_pair]
  exact v i _ (hu i) (hz i)

end Op
end OAI.NumberTheory.BSD.RADCOM.C11
