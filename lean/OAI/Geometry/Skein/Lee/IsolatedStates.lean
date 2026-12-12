import OAI.Geometry.Skein.Lee.TangleComposition

/-!
Isolated states of a composite correspond to compatible pairs of isolated states. Bounds on the size
of a support detect vanishing below the minimum degree.
-/

namespace OAI.Geometry.Skein.Lee

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching Contraction
namespace BasedTangle
open scoped Matrix Classical

variable {A B C D : Boundary} {X : TangleComplex A B} {Y : TangleComplex B C}

abbrev State (X : TangleComplex A B) := X.States

abbrev IsolatedState (X : TangleComplex A B) := {x : BasedTangle.State X // Isolated X.d x}

abbrev leftColors (x : BasedTangle.State X) := Boundary.sourceColors x.2

abbrev rightColors (x : BasedTangle.State X) := Boundary.targetColors x.2

abbrev firstState (x : BasedTangle.State (X◇Y)) := (Tangle.components (M := X) (N := Y) x).1

abbrev secondState (x : BasedTangle.State (X◇Y)) := (Tangle.components (M := X) (N := Y) x).2

def glueStates (x : BasedTangle.State X) (y : BasedTangle.State Y)
    (h : rightColors x = leftColors y) :
    BasedTangle.State (X◇Y) :=
  ⟨(x.1, y.1), Tangle.glueColorings x.2 y.2 h⟩

lemma middle_eq (x : BasedTangle.State (X◇Y)) :
    rightColors (firstState x) = leftColors (secondState x) := compatible _

lemma colors_comp (x : BasedTangle.State (X◇Y)) :
    leftColors x = leftColors (firstState x) ∧ rightColors x = rightColors (secondState x) :=
  colors_components _

@[simp] lemma first_glueStates (x : BasedTangle.State X) (y : BasedTangle.State Y)
    (h : rightColors x = leftColors y) :
    firstState (glueStates x y h) = x :=
  congrArg (fun t => @Sigma.mk _ (fun i => (X.gradedSum.resolution i).State) x.1 t)
     (congrArg Prod.fst (Tangle.components_glue x.2 y.2 h))

@[simp] lemma second_glueStates (x : BasedTangle.State X) (y : BasedTangle.State Y)
    (h : rightColors x = leftColors y) :
    secondState (glueStates x y h) = y :=
  congrArg (fun t => @Sigma.mk _ (fun i => (Y.gradedSum.resolution i).State) y.1 t)
     (congrArg Prod.snd (Tangle.components_glue x.2 y.2 h))

lemma state_ext {x y : BasedTangle.State (X◇Y)} (a : firstState x = firstState y)
    (b : secondState x = secondState y) :
    x = y :=
  TensorOperation.components_injective _ (Prod.ext a b)

lemma differential_support {a b : BasedTangle.State X} (n : X.d b a ≠ 0) :
   (b ≠ a ∧ ¬Isolated X.d a) ∧ ¬ Isolated X.d b ∧ leftColors a = leftColors b ∧ rightColors a =
     rightColors b := by
  have v := GradedSum.preserves X.d_filtered n
  have e := v.height
  exact ⟨⟨fun g => by rw[g] at e; omega, fun h => n (h.1 b)⟩, fun h => n (h.2 a), sameEnds_iff .. |>.mp v.ends⟩

lemma differential_ne_zero_iff (x y : BasedTangle.State (X◇Y)) :
  (X◇Y).d y x ≠ 0 ↔
  X.d (firstState y) (firstState x) ≠ 0 ∧ secondState y = secondState x ∨ Y.d (secondState y)
    (secondState x) ≠ 0 ∧ firstState y = firstState x := by
  change (tensorMap 0 X.d (1 : Y.Matrices Y) + tensorMap 1 (1 : X.Matrices X) Y.d) y x ≠ 0 ↔ _
  rw [Matrix.add_apply, tensorMap_at, tensorMap_at, Matrix.one_apply, Matrix.one_apply]
  change χ _*(X.d _ _ * (if secondState y = secondState x then 1 else 0))+χ _ *
    ((if firstState y = firstState x then 1 else 0)*Y.d _ _) ≠ 0 ↔ _

  by_cases a : firstState y = firstState x
  · have b : X.d (firstState x) (firstState x) = 0 :=
      by_contra fun h => (differential_support h).1.1 rfl
    simp [a, firstState, b]; intros; exact left_ne_zero_of_mul_eq_one (χ_flat _)
  · simp [a, firstState, secondState, and_comm]

private lemma isolated_comp (x : BasedTangle.State (X◇Y)) (a : Isolated X.d (firstState x))
    (b : Isolated Y.d (secondState x)) :
    Isolated (X◇Y).d x := by
  constructor
  · intro i; by_contra h
    rcases (differential_ne_zero_iff ..).1 h with h|h; exacts [h.1 (a.1 _),h.1 (b.1 _)]
  · intro i; by_contra h
    rcases (differential_ne_zero_iff ..).1 h with h|h; exacts [h.1 (a.2 _),h.1 (b.2 _)]

private abbrev Incident (g : Bool) (x y : BasedTangle.State X) :=
  if g then X.d y x ≠ 0 else X.d x y ≠ 0

private lemma lift_incidence_left (g : Bool) (x : BasedTangle.State (X◇Y)) (y : BasedTangle.State X)
    (h : Incident g (firstState x) y) :
    ∃ z, Incident g x z ∧ firstState z = y ∧ secondState z = secondState x := by
  have a : rightColors y=rightColors (firstState x) := by cases g; exacts [(differential_support h).2.2.2,(differential_support h).2.2.2.symm]
  let z := glueStates y (secondState x) (a.trans (middle_eq x))
  refine ⟨z, ?_, first_glueStates .., second_glueStates ..⟩
  cases g <;> simp [Incident, differential_ne_zero_iff, z] at * <;> tauto

private lemma lift_incidence_right (g : Bool) (x : BasedTangle.State (X◇Y))
    (y : BasedTangle.State Y) (h : Incident g (secondState x) y) :
    ∃ z, Incident g x z ∧ firstState z = firstState x ∧ secondState z = y := by
  have a : leftColors (secondState x)=leftColors y := by cases g; exacts [(differential_support h).2.2.1.symm,(differential_support h).2.2.1]
  let z := glueStates (firstState x) y ((middle_eq x).trans a)
  refine ⟨z, ?_, first_glueStates .., second_glueStates ..⟩
  cases g <;> simp [Incident, differential_ne_zero_iff, z] at * <;> tauto

lemma isolated_comp_iff {x : BasedTangle.State (X◇Y)} : Isolated (X◇Y).d x ↔
    Isolated X.d (firstState x) ∧ Isolated Y.d (secondState x) := by
  refine ⟨fun h => ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun i => ?_, fun i => ?_⟩⟩,
      fun h => isolated_comp x h.1 h.2⟩
  all_goals by_contra v
  · obtain ⟨z, w, _⟩ := lift_incidence_left true x i v; exact w (h.1 _)
  · obtain ⟨z, w, _⟩ := lift_incidence_left false x i v; exact w (h.2 _)
  · obtain ⟨z, w, _⟩ := lift_incidence_right true x i v; exact w (h.1 _)
  obtain ⟨z, w, _⟩ := lift_incidence_right false x i v; exact w (h.2 _)

private theorem incident_comp (b : Bool) (x y : BasedTangle.State (X◇Y)) (h : Incident b x y) :
    Incident b (firstState x) (firstState y) ∧ secondState x = secondState y ∨
    Incident b (secondState x) (secondState y) ∧ firstState x = firstState y := by
  cases b <;> simp [Incident, differential_ne_zero_iff] at * <;> simp [eq_comm] at * <;> assumption

private lemma not_isolated (b : Bool) {x y : BasedTangle.State X} (t : Incident b x y) :
    ¬ Isolated X.d x ∧ ¬Isolated X.d y := by
  cases b
  · exact ⟨(differential_support t).2.1, (differential_support t).1.2⟩
  · exact ⟨(differential_support t).1.2, (differential_support t).2.1⟩

private lemma exists_unique_match {l : BasedTangle.State X→Prop} (h : PerfectMatching X.d l)
    (b : Bool)
    (x) (a : l x ↔ b) (n:¬Isolated X.d x) :
    ∃! y, (l y ↔ ¬ b) ∧ Incident b x y := by
  cases b
  · simp at a; simpa [Incident] using h.incoming x a n
  simp at a; simpa [Incident] using h.outgoing x a n

theorem matched_comp (h : X.HasMatching) (g : Y.HasMatching) : (X◇Y).HasMatching := by
  obtain ⟨l, h⟩ := h; obtain ⟨r, g⟩ := g
  let L (x : BasedTangle.State (X◇Y)) :=
    if Isolated X.d (firstState x) then r (secondState x) else l (firstState x)
  suffices E : ∀ b x, (L x ↔ b = true) → ¬Isolated (X◇Y).d x →
                      ∃! y, (L y ↔ ¬ b = true) ∧ Incident b x y by
    exact ⟨L,
        fun x a
        t => by simpa [Incident] using E true x (by simp [a]) t, fun x a t => by simpa [Incident] using E false x (by simp [a]) t⟩
  intro b x c t
  have w : ¬(b = true ↔ ¬b = true) := iff_not_self
  by_cases q : Isolated X.d (firstState x)
  · obtain ⟨y, ⟨v, d⟩, f⟩ := exists_unique_match g b (secondState x) (by simpa [L, q] using c)
           (fun k => t (isolated_comp_iff.mpr ⟨q, k⟩))
    obtain ⟨z, k, zx, zy⟩ := lift_incidence_right b x y d
    refine ⟨z, ⟨?_, k⟩, fun a ⟨a1, a2⟩ => ?_⟩
    · simpa only [L, zx, ite_eq_left q, zy]
    rcases incident_comp b x a a2 with h|h
    · exact ((not_isolated b h.1).1 q).elim
    exact BasedTangle.state_ext (h.2.symm.trans zx.symm)
      ((f _ ⟨by simpa only [L, ←h.2, ite_eq_left q] using a1, h.1⟩).trans zy.symm)
  obtain ⟨y, ⟨v, d⟩, f⟩ := exists_unique_match h b (firstState x) (by simpa [L, q] using c) q
  obtain ⟨z, k, zx, zy⟩ := lift_incidence_left b x y d
  refine ⟨z, ⟨?_, k⟩, fun a ⟨a1, a2⟩ => ?_⟩
  · simpa only [L, zx, ite_eq_right (not_isolated b d).2]
  rcases incident_comp b x a a2 with h|h
  · exact BasedTangle.state_ext
      ((f _ ⟨by simpa only [L, ite_eq_right (not_isolated b h.1).2] using a1, h.1⟩).trans zx.symm)
        (h.2.symm.trans zy.symm)
  simp only [L, ←h.2, ite_eq_right q] at a1 c
  exact (w (c.symm.trans a1)).elim

end BasedTangle

end

end OAI.Geometry.Skein.Lee

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open Complexes Complexes.ChainComplex Tangle Tangle.Boundary Complexes.Matching Contraction
open scoped Matrix Classical

def basedNand (b x y : Bool) :=
  if x=b || y=b then !b else b

lemma flip_rel (b x y : Bool) : basedNand (!b) (!x) (!y) = !basedNand b x y := by
  cases x <;> cases y <;> cases b <;> rfl

structure BasedBoundary extends Boundary where
  base : toBoundary.Points → Bool

structure BasedComplex (I J : BasedBoundary) where
  complex : TangleComplex I.toBoundary J.toBoundary
  hasMatching : complex.HasMatching
  baseState : IsolatedState complex
  nand : IsolatedState complex→ IsolatedState complex→ IsolatedState complex
  left : leftColors baseState.val = I.base
  right : rightColors baseState.val = J.base
  nandL (x y : IsolatedState complex) : leftColors (nand x y).val = fun i => basedNand (I.base i) (leftColors x.val i) (leftColors y.val i)
  nandR (x y : IsolatedState complex) : rightColors (nand x y).val = fun i => basedNand (J.base i) (rightColors x.val i) (rightColors y.val i)

namespace BasedComplex
variable {A B C D : BasedBoundary} {M : BasedComplex A B} {N : BasedComplex B C}

abbrev IsolatedState (M : BasedComplex A B) := BasedTangle.IsolatedState M.complex

variable (M N)

abbrev leftColors (x : M.IsolatedState) := BasedTangle.leftColors x.val

abbrev rightColors (x : M.IsolatedState) := BasedTangle.rightColors x.val

abbrev ComposedState := BasedTangle.IsolatedState (M.complex◇N.complex)

abbrev fst (x : M.ComposedState N) : M.IsolatedState :=
  ⟨firstState x.val, (isolated_comp_iff.mp x.prop).1⟩

abbrev snd (x : M.ComposedState N) : N.IsolatedState :=
  ⟨secondState x.val, (isolated_comp_iff.mp x.prop).2⟩

theorem middle_colors_eq (x : M.ComposedState N) :
    M.rightColors (M.fst N x) = N.leftColors (M.snd N x) := middle_eq _

def glueState (x : M.IsolatedState) (y : N.IsolatedState) (h : M.rightColors x = N.leftColors y) :
    M.ComposedState N :=
  ⟨glueStates x.val y.val h, isolated_comp_iff.mpr (by rw [first_glueStates, second_glueStates]; exact ⟨x.prop, y.prop⟩)⟩

@[simp] lemma fst_glue (x : M.IsolatedState) (y : N.IsolatedState)
    (h : M.rightColors x = N.leftColors y) :
    M.fst N (M.glueState N x y h) = x :=
  Subtype.ext (first_glueStates ..)

@[simp] lemma snd_glue (x : M.IsolatedState) (y : N.IsolatedState)
    (h : M.rightColors x = N.leftColors y) :
    M.snd N (M.glueState N x y h) = y :=
  Subtype.ext (second_glueStates ..)

lemma composedState_ext {x y : M.ComposedState N} (ha : M.fst N x = M.fst N y)
    (hb : M.snd N x = M.snd N y) :
    x = y :=
  Subtype.ext (BasedTangle.state_ext (congrArg Subtype.val ha) (congrArg Subtype.val hb))

def nandComp (x y : M.ComposedState N) : M.ComposedState N :=
 M.glueState N (M.nand (M.fst N x) (M.fst N y)) (N.nand (M.snd N x) (M.snd N y)) (by
  unfold BasedComplex.leftColors BasedComplex.rightColors; rw [M.nandR, N.nandL]; dsimp; rw [middle_eq, middle_eq])

def comp : BasedComplex A C where
  complex := M.complex◇N.complex
  hasMatching := matched_comp M.hasMatching N.hasMatching
  baseState := M.glueState N M.baseState N.baseState (M.right.trans N.left.symm)
  left := (colors_comp _).1.trans ((congrArg (BasedComplex.leftColors M) (fst_glue ..)).trans M.left)
  right := (colors_comp _).2.trans ((congrArg (BasedComplex.rightColors N) (snd_glue ..)).trans N.right)
  nand := M.nandComp N
  nandL x y := by
    rw [(colors_comp _).1, (colors_comp x.val).1, (colors_comp y.val).1]
    exact (congrArg (BasedComplex.leftColors M) (fst_glue ..)).trans (M.nandL ..)
  nandR x y := by
    rw [(colors_comp _).2, (colors_comp x.val).2, (colors_comp y.val).2]
    exact (congrArg (BasedComplex.rightColors N) (snd_glue ..)).trans (N.nandR ..)

end BasedComplex

scoped infixr:65 " ⋆ " => BasedComplex.comp
namespace BasedComplex
variable {I J : BasedBoundary} {M X N : BasedComplex I J}

def Compatible (M X : BasedComplex I J) (x : M.IsolatedState) (y : X.IsolatedState) :=
  M.leftColors x = X.leftColors y ∧ M.rightColors x = X.rightColors y

lemma same_fill {x : M.IsolatedState} {y : X.IsolatedState} {q h : ℤ}
    {f : M.complex.Matrices X.complex}
    (u : f ∈ M.complex.Hom X.complex h q) (w : f y.val x.val ≠ 0) : M.Compatible X x y :=
  (sameEnds_iff ..).1 (hom_support u w).ends

/-- All compatible assignments along sides of a cell. -/
abbrev CompatiblePairs (M X : BasedComplex I J) :=
  {p : M.IsolatedState × X.IsolatedState // M.Compatible X p.1 p.2}

def basePair (M X : BasedComplex I J) : M.CompatiblePairs X :=
  ⟨(M.baseState, X.baseState), M.left.trans X.left.symm, M.right.trans X.right.symm⟩

def nandPair (M X : BasedComplex I J) (x y : M.CompatiblePairs X) : M.CompatiblePairs X :=
  ⟨(M.nand x.val.1 y.val.1, X.nand x.val.2 y.val.2), by
    unfold Compatible BasedComplex.leftColors BasedComplex.rightColors; dsimp
    rw [nandL, nandL, nandR, nandR]
    have a := x.prop;have b := y.prop;unfold Compatible BasedComplex.leftColors BasedComplex.rightColors at a b; rw [a.1, b.1, a.2, b.2];constructor <;>rfl⟩

lemma mul_isolated_entry {f : M.complex.Matrices X.complex} {g : X.complex.Matrices N.complex} {q r}
    (h : f ∈ M.complex.Hom X.complex 0 q) (i : g ∈ X.complex.Hom N.complex 0 r)
    (a : M.IsolatedState) (b : N.IsolatedState) :
    (g*f) b.val a.val = ∑ c : X.IsolatedState, g b.val c.val * f c.val a.val := by
  rw [compose_on_isolated X.hasMatching.complete (hom0_comm i) (hom0_comm h) b.prop a.prop]
  exact Finset.sum_subtype _ (fun x => by simp) (fun x => g b.val x * f x a.val)

end BasedComplex

end

end OAI.Geometry.Skein.Lee.BasedTangle

namespace OAI.Geometry.Skein.Lee.BasedTangle

noncomputable section

open scoped Matrix Classical
open Finset

variable {V : Type} [Fintype V]

def sign (i : V) (f : Amplitude (Colors V)) := fun x => Lee.sign (x i)*f x

theorem sign_filtered (i : V) {q} {f : Amplitude (Colors V)}
    (h : f ∈ filtration V q) : BasedTangle.sign i f ∈ filtration V (q+2) := by
  refine filtration_induct _ (P := fun z => BasedTangle.sign i z ∈ filtration V _) (by
    rw [show BasedTangle.sign i 0=0 by ext;simp [BasedTangle.sign]]; simp) (fun a l=>?_)
    (fun u v x y => ?_) (fun k u x => ?_) h
  · let b := Function.update a i (!(a i))
    have e : BasedTangle.sign i (monomial a) = monomial b := by
      ext x; unfold BasedTangle.sign monomial
      rw [←mul_prod_erase univ (fun j => factor (a j) (x j)) (mem_univ i),
        ←mul_prod_erase univ (fun j => factor (b j) (x j)) (mem_univ i), ←mul_assoc]
      congr 1
      · by_cases g : a i
        · simp only [b, Function.update_self, g, Bool.not_true, sign_mul_dot]
        change ¬a i = true at g; simp [b, g, div_eq_mul_inv]
      · exact prod_congr rfl fun j d=>by simp [b,Function.update_of_ne (mem_erase.mp d).1]
    rw [e]; apply monomial_mem_filtration
    unfold degree at *
    rw [← add_sum_erase _ _ (mem_univ i)] at l ⊢
    have t : ∑ j ∈ univ.erase i, dotDegree (b j) = ∑ j ∈ univ.erase i, dotDegree (a j) :=
      sum_congr rfl fun _ d=>by simp [b,Function.update_of_ne (mem_erase.mp d).1]
    rw [t]; have :dotDegree (b i) ≤ 1 := by cases b i <;>decide
    have :-1 ≤ dotDegree (a i) := by cases a i <;>decide
    omega
  · exact (show BasedTangle.sign i (u+v) = BasedTangle.sign i u+BasedTangle.sign i v by ext;simp [BasedTangle.sign, mul_add]) ▸
      (Submodule.add_mem _ x y)
  rw [show BasedTangle.sign i (k•u) = k • BasedTangle.sign i u by ext;simp [BasedTangle.sign];ring]
  exact Submodule.smul_mem _ _ x

lemma indicator_ne_zero_iff {i b : Bool} : 1 + Lee.sign i * Lee.sign b ≠ 0 ↔ i = b := by
 cases i <;> cases b <;> norm_num

abbrev supportFiltration (V : Type)[Fintype V] (k : ℕ) := filtration V ((Fintype.card V : ℤ)-2*k)

private def supportCard (f : Amplitude (Colors V)) : ℕ :=
 (univ.filter (fun x => f x ≠ 0)).card

theorem supportCard_lower_bound {k : ℕ} {f : Amplitude (Colors V)} (h : f ∈ supportFiltration V k)
    (n : f ≠ 0) :
    2^k ≤ supportCard f := by
 induction k generalizing f with
 | zero => obtain ⟨x,h⟩:=Function.ne_iff.mp n
           exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h⟩⟩
 | succ k ih =>
   have a := filtration_iff.mp h (fun _ => true) (by simp [degree, dotDegree])
   rw [coeff_apply] at a
   obtain ⟨x, b⟩ := Function.ne_iff.mp n; change f x ≠ 0 at b
   obtain ⟨y, d, e⟩ : ∃ y, y ≠ x ∧ f y ≠ 0 := by
     by_contra! e
     rw [sum_eq_single_of_mem x (mem_univ _) (fun j _ t => mul_eq_zero_of_right _ (e _ t))] at a
     simp [b] at a
   obtain ⟨i, c⟩ := Function.ne_iff.mp d
   have key (z : Colors V) (g : f z ≠ 0) :
       2^k ≤ (univ.filter (fun t => t i = z i ∧ f t ≠ 0)).card := by
     let w := f+Lee.sign (z i) • BasedTangle.sign i f
     have u (t) : w t ≠ 0 ↔ t i = z i ∧ f t ≠ 0 := by
        rw [show w t = (1+Lee.sign (t i)*Lee.sign (z i))*f t by simp [w, BasedTangle.sign];ring, mul_ne_zero_iff, indicator_ne_zero_iff]
     have j : (Fintype.card V : ℤ)-2*k.succ+2 = (Fintype.card V:ℤ)-2*k := by push_cast;ring
     have m := ih (f := w)
       (Submodule.add_mem _ ((filtration_mono V (by linarith : (Fintype.card V : ℤ)-2*k.succ ≤ (Fintype.card V : ℤ)-2*k)) h)
         (Submodule.smul_mem _ _ (j ▸ sign_filtered i h : BasedTangle.sign i f ∈ filtration V ((Fintype.card V : ℤ)-2*k)))) (fun h => (u z).mpr ⟨rfl, g⟩ (h ▸ rfl))
     rwa [←show univ.filter (fun t => w t ≠ 0) = _ from filter_congr (s := univ) (fun j _ => u j)]
   have q := Nat.add_le_add (key _ b) (key _ e)
   rw [←card_union_of_disjoint (by
     apply disjoint_filter.mpr
     intro a p s t; exact c (t.1.symm.trans s.1))] at q
   rw [pow_succ, mul_two]
   exact q.trans (card_le_card (union_subset
     (monotone_filter_right _ (fun _ _ a => a.2)) (monotone_filter_right _ (fun _ _ a => a.2))))

def pointwiseNand (a x y : Colors V) := fun i => basedNand (a i) (x i) (y i)

/-- Test linked coordinates on a minimal injection. -/
private lemma subsetColors {A : Colors V→Prop} (a : Colors V)
   (nand : ∀ x y, A x→A y→A (pointwiseNand a x y)) (α : A a) :
    ∃ s : Finset V, Fintype.card {x//A x} = 2^s.card ∧
    ∃ j : V→V, ∀ x, A x ↔ ∀ i ∈ sᶜ, (x i = a i ↔ x (j i) = a (j i)) := by

  let P (f : V→Bool) := A (fun i => if f i then !(a i) else a i)
  have u : P (fun _ => false) := α
  have v (f g) (h : P f) (i : P g) : P (fun i => !(f i && g i)) := by
     have b := nand _ _ h i
     unfold P
     convert b using 1
     funext i; exact (show ∀ a f g : Bool,
      (if !(f && g) then !a else a) =
      basedNand a (if f then !a else a) (if g then !a else a) by decide) _ _ _

  have ns {g} (h:P g) : P (fun i=> !g i) := by simpa using v _ _ h h
  have t : P (fun _ => true) := ns u

  have all {Z : Type} (s : Finset Z) (p : Z→V→Bool) (h : ∀ z, P (p z)) :
      P (fun i => decide (∀ z ∈ s, p z i)) := by
    classical
    induction s using Finset.induction with
    | empty => simpa
    | @insert z s _ ih =>
         convert ns (v _ _ (h z) ih) using 1; funext i;apply Bool.eq_iff_iff.mpr; simp
  let q (i : V) := (fun x : {g//P g} => x.val i)

  have one (i : V) : P (fun j => decide (q i = q j)) := by
    let m (x : {g//P g}) := if x.val i then x.val else fun j => !x.val j
    have e (x) : P (m x) := by dsimp [m]; split; exact x.prop; exact ns x.prop
    convert all Finset.univ m e using 1
    funext j; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_univ, true_implies]
    constructor
    · intro p x
      have z := congrFun p x; dsimp [q] at z
      cases k : x.val j <;> simp [m, z, k]
    intro p; funext x; have w := p x
    by_cases h : x.val i
    · simpa [q, m, h] using (Eq.symm w)
    have t : x.val j=false:=by simpa [m,h] using w
    simp [q, Bool.eq_false_iff.mpr h, t]

  have close (f : V→Bool) : P f ↔ ∀ i j, q i = q j → f i = f j := by
    refine ⟨fun p i j e => congrFun e ⟨f, p⟩, fun w => ?_⟩
    convert all {i | !(f i)} (fun i j=> !(decide (q i=q j)))
      (fun i => ns (one i)) using 1
    funext j; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_filter, mem_univ, true_and]
    constructor
    · intro d i t
      simp; intro g; rw [w _ _ g, d] at t; contradiction
    intro d
    by_contra t; specialize d j (by simpa using t); simp at d

  let Z := Set.range q
  let out : Z→ V := fun z => z.prop.choose
  let into (i : V) : Z := ⟨_, i, rfl⟩
  have r (z : Z) : into (out z) = z := Subtype.ext z.prop.choose_spec
  let s := univ.image out
  have e : ∀ z, out z ∈ s := fun z => mem_image_of_mem _ (mem_univ _)
  let j := out ∘ into
  let p (x : Colors V) (i) := Bool.xor (x i) (a i)
  have Pp (x) : P (p x) ↔ A x := by
    unfold P; apply iff_of_eq;congr 1; funext i; exact
      (show ∀ u v : Bool, (if Bool.xor u v then !v else v) = u by decide) _ _

  have rels (x : Colors V) (i k) :
    (x i = a i ↔ x k = a k) ↔ p x i = p x k :=
    (show ∀ a b c d : Bool, (a = b ↔ c = d) ↔ Bool.xor a b = Bool.xor c d by decide) _ _ _ _
  have r' (i : V) : q i = q (j i) := (congrArg Subtype.val (r (into i))).symm
  refine ⟨s, ?_, j, fun x => ?_⟩
  · let d : {x//A x} → Z →Bool := fun x k => p x.val (out k)
    have a1 : Function.Injective d := by
      intro x y e
      have f : p x.val = p y.val := funext fun i =>
        ((close _).mp ((Pp _).mpr x.prop) _ _ (r' _)).trans
        ((congrFun e (into i)).trans
           ((close _).mp ((Pp _).mpr y.prop) _ _ (r' _)).symm)
      exact Subtype.ext (funext fun i => (show ∀ a b c : Bool, Bool.xor a c = Bool.xor b c → a =
            b by decide) _ _ _ (congrFun f i))
    have a2 : Function.Surjective d := by
      intro y
      let x i := Bool.xor (a i) (y (into i))
      have h (i) : p x i = y (into i) := by
          exact (show ∀ a b : Bool, Bool.xor (Bool.xor a b) a = b by decide) _ _
      refine ⟨⟨x, (Pp x).mp ((close _).mpr ?_)⟩, funext fun i => (h _).trans (congrArg _ (r i))⟩
      intro i j e; rw [h, h, show into i = into j from Subtype.ext e]
    erw [Fintype.card_congr (Equiv.ofBijective d ⟨a1, a2⟩)]
    simp [s, card_image_of_injective _ (Function.LeftInverse.injective r)]
  rw [← Pp, close]; simp_rw [rels]; constructor
  · exact fun h i _ => h _ _ (r' i)
  intro h
  have t i : p x i = p x (j i) := by
    by_cases y : i ∈ sᶜ
    · exact h _ y
    obtain ⟨z, _, rfl⟩ := mem_image.mp (notMem_compl.mp y)
    simp [j, r]
  intro i k e
  exact (t i).trans ((congrArg (p x) (congrArg out (Subtype.ext e))).trans (t k).symm)

private lemma exists_constraint_amplitude (s : Finset V) (j : V→V) (a : Colors V) :
   ∃ f ∈ filtration V (-(Fintype.card V : ℤ)+2*s.card),
     ∀ x, f x ≠ 0 ↔ ∀ i ∈ s, (x i = a i ↔ x (j i) = a (j i)) := by
  induction s using Finset.induction with
  | empty =>
    have t : degree (fun _ : V=>false)= -(Fintype.card V:ℤ) := by simp [degree,dotDegree]
    exact ⟨monomial (fun _ => false), by simp; exact monomial_mem_filtration _ _ t.le, fun _ => by simp⟩
  | @insert i s h e =>
    obtain ⟨f, hf, H⟩ := e
    rw [card_insert_of_notMem h, Nat.cast_add, Nat.cast_one, mul_add, mul_one, ←add_assoc]
    refine ⟨Lee.sign (a i) • BasedTangle.sign i f + Lee.sign (a (j i)) • BasedTangle.sign (j i) f,
          Submodule.add_mem _ (Submodule.smul_mem _ _ (sign_filtered _ hf)) (Submodule.smul_mem _ _ (sign_filtered _ hf)), fun x => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, BasedTangle.sign, ←mul_assoc, ←add_mul,
        mul_ne_zero_iff, H, forall_mem_insert]
    exact and_congr ((show ∀ a b c d : Bool,
              Lee.sign a * Lee.sign b + Lee.sign c * Lee.sign d ≠ 0 ↔ (b = a ↔ d = c) by
              intro a b c d; cases a <;>cases b <;>cases c<;>cases d <;>norm_num) _ _ _ _) Iff.rfl

theorem exists_exact_support {A : Colors V→Prop} {k : ℕ} {a : Colors V}
   (nand : ∀ x y, A x→A y→A (pointwiseNand a x y)) (h : A a)
   (num : Fintype.card {x//A x} = 2^k) :
     ∃ f ∈ supportFiltration V k, ∀ x, f x ≠ 0 ↔ A x := by
  obtain ⟨s, e, j, r⟩ := subsetColors a nand h
  replace e : k = s.card := Nat.pow_right_injective (by decide : 1 < 2) (num.symm.trans e)
  obtain ⟨f, d, g⟩ := exists_constraint_amplitude sᶜ j a
  refine ⟨f, ?_, fun x => (g x).trans (r x).symm⟩
  rwa [card_compl, Nat.cast_sub s.card_le_univ, ←e,
    show -(Fintype.card V:ℤ)+2*((Fintype.card V:ℤ)-k)= ↑(Fintype.card V)-2*k by ring] at d

theorem eq_zero_of_small_support {A : Colors V→Prop} {k : ℕ} {a : Colors V} (h : A a)
    (num : Fintype.card {x//A x} = 2^k)
    {f} (p : f ∈ supportFiltration V k) (b : ∀ x, f x ≠ 0 → A x ∧ x ≠ a) : f = 0 := by
  by_contra n
  have t := supportCard_lower_bound p n
  have w : univ.filter (fun x => f x ≠ 0) ⊂ univ.filter A :=
    ⟨fun x m => mem_filter.mpr ⟨mem_univ _, (b x (mem_filter.mp m).2).1⟩,
       fun l => (b a (mem_filter.mp (l (mem_filter.mpr ⟨mem_univ _, h⟩))).2).2 rfl⟩
  have v := card_lt_card w
  erw [←Fintype.card_subtype A, num] at v
  exact t.not_gt v

end

end OAI.Geometry.Skein.Lee.BasedTangle
