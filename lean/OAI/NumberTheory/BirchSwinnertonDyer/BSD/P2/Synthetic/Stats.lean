module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotStat.Agrees.Formulas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Nil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch

/-!
# Numerical formulas for synthetic divisor complexes

Convenient forms of synthetic Riemann–Roch in the original category's length.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Synthetic

open _root_.CategoryTheory CategoryTheory Limits SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C] [Abelian C] [Length C]
variable {I : Type*}

/-- Original-category length of cohomology (which will belong to
the essential image of C). -/
def hLength (R : ChDiagram (Divisor I) (Ind C)) (D : Divisor I) (k : ℤ) : ℝ :=
  (indLen C).len ((R.obj D).homology k)

/-- Concentration in one degree with specified length. -/
structure InDegree (R : ChDiagram (Divisor I) (Ind C)) (D : Divisor I)
    (k : ℤ) (l : ℝ) : Prop where
  len : hLength R D k = l
  vanish {i} (h : i ≠ k) : IsZero ((R.obj D).homology i)

/-- Euler length, summed over degrees 0 through the number of axes
(cohomology is zero outside this range). -/
def euler [Fintype I] (R : ChDiagram (Divisor I) (Ind C)) (D : Divisor I) : ℝ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) (Fintype.card I), (-1 : ℝ)^k * hLength R D k

/-! ## Pair geometry -/

section

lemma axes_ne (e : Bool ≃ I) : e false ≠ e true := e.injective.ne (by decide)

lemma axes (e : Bool ≃ I) (i : I) : i = e false ∨ i = e true := by
  obtain ⟨_ | _, rfl⟩ := e.surjective i <;> simp

lemma univ_axes (e : Bool ≃ I) : ({e false, e true} : Set I) = Set.univ :=
  Set.eq_univ_of_forall (axes e)

lemma univ_axes_finset [Fintype I] [DecidableEq I] (e : Bool ≃ I) :
    ({e false, e true} : Finset I) = Finset.univ := by
  ext i
  simpa using axes e i

-- As also in P3 Recovery's spine calculation.
lemma bigOn_pair {D : Divisor I} {i j : I} (ij : i ≠ j) {a b}
    (u : Allowance (D.seam i j) a b) (ha : a ≤ D.width i) (hb : b ≤ D.width j) :
    D.BigOn {i,j} 0 := by
  classical
  let c (k l : I) := if k = l then 0 else if k = i then a else b
  rw [Twist.bigOn_iff]
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · simp [c,ij,ij.symm,u]
    simpa using u.rev
  · exact fun _ _ => ((Set.finite_singleton _).insert _).inter_of_left _
  · rw [show ({i,j} : Set I) = (({i,j} : Finset I) : Set I) by simp]
    simp only [SeamTuple.due_finset]
    simp [c,ij,ij.symm,ha,hb]

lemma wide_pair (e : Bool ≃ I) {D : Divisor I} {a b}
    (u : Allowance (D.seam (e false) (e true)) a b)
    (ha : a ≤ D.width (e false)) (hb : b ≤ D.width (e true)) : D.Wide := by
  unfold Twist.Wide Twist.WideWith
  rw [← univ_axes e]; exact bigOn_pair (axes_ne e) u ha hb

lemma allowance_seam (s : Seam) : ∃ a b, Allowance s a b := by
  obtain ⟨t,ht⟩ := SeamSite.switch s; exact ⟨_,_,t,ht,rfl,rfl⟩

end

/-! ## Consequences of numerical agreement -/

lemma hLength_eq {R : ChDiagram (Divisor I) (Ind C)} {D : Divisor I} {k : ℤ}
    {X : C} (e : Ind.yoneda.obj X ≅ (R.obj D).homology k) :
    hLength R D k = len X :=
  LocalLen.essential_len_eq _ _ e

namespace Stat

variable [Fintype I] {R : ChDiagram (Divisor I) (Ind C)} {c : ℝ}
variable (s : Stat R c)
include s

lemma representable (D) (k) :
    ∃ X : C, Nonempty (Ind.yoneda.obj X ≅ (R.obj D).homology k) :=
  s.worksOn.nil D k

lemma isZero_of_hLength_eq_zero {D} {k} (h : hLength R D k = 0) :
    IsZero ((R.obj D).homology k) :=
  faithful_indLen (s.worksOn.nil D k) h

lemma degree_bounds (D) {k : ℤ} (hk : k < 0 ∨ (Fintype.card I : ℤ) < k) :
    IsZero ((R.obj D).homology k) := by
  apply s.isZero_of_hLength_eq_zero
  unfold hLength; rw [← LocalLen.betti_nil]
  rcases hk with hk | hk
  · exact s.agrees.neg_degree hk
  · exact s.agrees.high_degree (by simpa)

lemma inDegree_of_at {D k l} (h : ((indLen C).slotStat R).At [] D k l) :
    InDegree R D k l where
  len := by unfold hLength; rw [← LocalLen.betti_nil]; exact h.betti
  vanish hi := s.isZero_of_hLength_eq_zero (by
    unfold hLength; rw [← LocalLen.betti_nil]
    rw [h, _root_.ite_eq_right hi])

lemma euler_eq (D) : euler R D = ((indLen C).slotStat R).euler [] D := by
  rw [s.agrees.euler_eq_sum]
  simp [LocalLen.betti_nil, euler, hLength]

/-- Forest formula. -/
theorem forest [DecidableEq I] {D : Divisor I} (h : D.graph.IsAcyclic) :
    euler R D = c * D.rrMatrix.det := by
  rw [s.euler_eq]
  exact s.agrees.rr_univ h

/-- Star formula, summing once per potential edge incident to the center. -/
theorem star [DecidableEq I] {D : Divisor I} {i : I}
    (h : D.seam.StarOn Set.univ i) :
    euler R D = c * (∏ j, D.width j -
      ∑ j ∈ Finset.univ.erase i, (D.seam i j).energy *
        ∏ k ∈ (Finset.univ.erase i).erase j, D.width k) := by
  rw [s.euler_eq, s.agrees.rr_star (Finset.mem_univ i) (by simpa), Twist.rrStar_eq]
  rfl

/-- Degree-zero length for a null divisor. -/
lemma null_sections {D : Divisor I} (h : D.Null) :
    hLength R D 0 = c * ∏ i, (D.width i)⁺ := by
  unfold hLength; rw [← LocalLen.betti_nil]
  exact s.agrees.betti_zero_null (fun i _ j _ => h i j)

variable (e : Bool ≃ I)

lemma agrees_pair [DecidableEq I] :
    ((indLen C).slotStat R).Agrees {e false,e true} [] c := by
  rw [univ_axes_finset]; exact s.agrees

lemma pair_euler (D : Divisor I) :
    euler R D =
      c * (D.width (e false) * D.width (e true) - (D.seam (e false) (e true)).energy) := by
  classical
  rw [s.euler_eq]
  exact (s.agrees_pair e).rr_pair (axes_ne e) D

variable {D : Divisor I}

/-- Degree-one formula on two axes when adjusted widths
straddle zero (including either width zero). -/
theorem pair_mixed (h : D.width (e false) * D.width (e true) ≤ 0) :
    InDegree R D 1 (c * ((D.seam (e false) (e true)).energy -
      D.width (e false) * D.width (e true))) := by
  classical
  exact s.inDegree_of_at ((s.agrees_pair e).at_pair_mixed (axes_ne e) h)

lemma pair_wide (h : D.Wide) :
    InDegree R D 0 (c * (D.width (e false) * D.width (e true) -
      (D.seam (e false) (e true)).energy)) := by
  classical
  exact s.inDegree_of_at ((s.agrees_pair e).at_pair_big (axes_ne e) (h.bigOn _))

lemma pair_neg_wide (h : (-D).Wide) :
    InDegree R D 2 (c * (D.width (e false) * D.width (e true) -
      (D.seam (e false) (e true)).energy)) := by
  classical
  exact s.inDegree_of_at ((s.agrees_pair e).at_pair_small (axes_ne e) (h.bigOn _))

/-- Degree-zero formula on two axes when adjusted widths are sufficiently
positive (allowances always exist: `allowance_seam`). -/
theorem pair_large {a b} (h : Allowance (D.seam (e false) (e true)) a b)
    (ha : a ≤ D.width (e false)) (hb : b ≤ D.width (e true)) :
    InDegree R D 0 (c * (D.width (e false) * D.width (e true) -
      (D.seam (e false) (e true)).energy)) :=
  s.pair_wide e (wide_pair e h ha hb)

/-- Degree-two formula on two axes when adjusted widths are sufficiently
negative (allowances always exist: `allowance_seam`). -/
theorem pair_small {a b} (h : Allowance (D.seam (e false) (e true)) a b)
    (ha : D.width (e false) ≤ -a) (hb : D.width (e true) ≤ -b) :
    InDegree R D 2 (c * (D.width (e false) * D.width (e true) -
      (D.seam (e false) (e true)).energy)) :=
  s.pair_neg_wide e (wide_pair e h.neg
    (by simpa using neg_le_neg ha) (by simpa using neg_le_neg hb))

end Stat

/-! ## A twist of critical widths -/

/-- A divisor having prescribed seam and first width zero. -/
def critical (p : Seam) : Divisor Bool :=
  Twist.pair false true p + Twist.unary false ((-p.mu) • Pole.H)

@[simp] lemma critical_seam (p) : (critical p).seam false true = p := by
  simp [critical]

@[simp] lemma critical_width (p) : (critical p).width false = 0 := by
  simp [critical, Seam.mass_eq]

theorem Stat.critical_degree {R : ChDiagram (Divisor Bool) (Ind C)} {c}
    (s : Stat R c) (p : Seam) :
    InDegree R (critical p) 1 (c * p.energy) := by
  simpa using s.pair_mixed (.refl Bool) (D := critical p) (by simp)

namespace System

variable [MonoidalCategory C] [TensorExact C]
variable [Fintype I] {W : Wire C}

abbrev length {f} (S : System W f I) (D : Divisor I) (k : ℤ) : ℝ := hLength S.R D k

lemma stat_one (S : System W 1 I) : Stat S.R 1 := by
  simpa using S.stat

theorem length_critical (S : System W 1 Bool) (p : Seam) :
    S.length (critical p) 1 = p.energy :=
  (S.stat_one.critical_degree p).len.trans (one_mul _)

end System

/-! ## Finite diagrams -/

omit [Length C] in
/-- Finite models, functor form. -/
lemma FiniteModels.diagram
    {R : ChDiagram (Divisor I) (Ind C)} (h : FiniteModels R)
    {J : Type*} [Category* J] [Finite J] (D : J ⥤ Divisor I) :
    ∃ M : ChDiagram J C, (∀ j, CochainComplex.StrictlyBounded (M.obj j)) ∧
      DQRel (D ⋙ R) (M ⋙ Ind.yoneda.mapHomologicalComplex _) := by
  let s := (Set.finite_range D.obj).toFinset
  let F : J ⥤ ↥s := {
    obj j := ⟨D.obj j, (Set.Finite.mem_toFinset _).mpr ⟨j,rfl⟩⟩
    map f := homOfLE (leOfHom (D.map f)) }
  obtain ⟨M,b,hM⟩ := h s
  exact ⟨F ⋙ M, fun j => b _, hM.whisker F⟩

end Synthetic

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
