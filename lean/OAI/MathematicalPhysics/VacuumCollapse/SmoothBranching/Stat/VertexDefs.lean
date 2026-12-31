module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierUltraDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow

/-!
# Vertex costs (V.D1, Rf)

A binary vertex is an operator on a **pair** of indices. We care not just
about the associated bilinear map. Controlling its norm on the Hilbert
tensor product is important, as is controlling the other orientations.
This is especially useful when composing Wick products.

* `fire`: the bilinear map. `joint`: going back. Use in finite boxes.
* `MaskPrice b p q r T A`: operator bounds (budget `b`) of size `A`, times
  the Bernstein factor of the cheaper of two like-oriented ports, for
  vertex `T` at frequencies `p, q, r`.
* `Peak` costs: relevant also for deterministic estimates; use finite
  Fourier support for L∞ tests here.
* Peak price does **not** include a Bernstein factor. This matters e.g.
  for products with a field controlled deterministically in L∞.
* `Fee`: both costs. We allow subpower budget for the peak price.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Ultra Micro

/-! ## Tensor operator representation -/

abbrev Vertex (X Y Z : Type) := Op (X × Y) Z

abbrev Port (I : Type) := Λ 3 × I

abbrev FVertex (I J K : Type) := Vertex (Port I) (Port J) (Port K)

section
variable {X Y Z : Type}

abbrev FireMap (X Y Z : Type) := Arr X →ₗ[ℂ] Arr Y →ₗ[ℂ] Arr Z

/-- The vertex as a curried bilinear operator. -/
def fire : Vertex X Y Z →ₗ[ℂ] FireMap X Y Z where
  toFun T := LinearMap.mk₂ ℂ (fun u v => T (fun w => u w.1 * v w.2))
    (fun _ _ _ => by rw [← map_add]; exact congrArg T (funext fun _ => add_mul ..))
    (fun _ _ _ => by rw [← map_smul]; exact congrArg T (funext fun _ => mul_assoc ..))
    (fun _ _ _ => by rw [← map_add]; exact congrArg T (funext fun _ => mul_add ..))
    (fun _ _ _ => by rw [← map_smul]; exact congrArg T (funext fun _ => mul_left_comm ..))
  map_add' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

theorem fire_def (T : Vertex X Y Z) (u : Arr X) (v : Arr Y) :
    fire T u v = T (fun w => u w.1 * v w.2) := rfl

attribute [irreducible] fire

theorem fire_unit (T : Vertex X Y Z) (x : X) (y : Y) :
    fire T (unit x) (unit y) = T (unit (x, y)) := by
  classical
  rw [fire_def]
  apply congrArg T
  funext ⟨x', y'⟩
  simp only [unit_apply, Prod.mk.injEq]
  split
  · simp [*]
  · simp [*]

/-- Recover joint coefficients from a curried operator. -/
def joint : FireMap X Y Z →ₗ[ℂ] Vertex X Y Z :=
  liftK ∘ₗ {
    toFun := fun f z w => f (unit w.1) (unit w.2) z
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem joint_def (f : FireMap X Y Z) :
    joint f = liftK (fun z w => f (unit w.1) (unit w.2) z) := rfl

attribute [irreducible] joint

theorem mat_joint (f : FireMap X Y Z) (z : Z) (w : X × Y) :
    mat (joint f) z w = f (unit w.1) (unit w.2) z := by
  rw [joint_def, mat_liftK]

theorem inSupp_by_lift {M : Y → X → ℂ} {s : Set X}
    (h : ∀ y, Supported s (M y)) :
    InSupp s (liftK M) := by
  refine .of_read fun u v e => funext fun y => ?_
  rw [liftK, liftWith_apply, liftWith_apply]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ s
  · rw [e hx]
  · rw [h y x hx, zero_mul, zero_mul]

theorem outSupp_by_lift {M : Y → X → ℂ} {t : Set Y}
    (h : ∀ y, y ∉ t → ∀ x, M y x = 0) :
    OutSupp t (liftK M) := by
  refine .of_write fun _ y hy => ?_
  rw [liftK, liftWith_apply]
  exact (congrArg _ (funext fun x => by rw [h y hy x, zero_mul]; rfl)).trans (map_zero hsum)

theorem joint_fire {T : Vertex X Y Z} (hT : Boxed T) :
    joint (fire T) = T := by
  obtain ⟨s, _, hs, -, hT⟩ := hT
  rw [joint_def]
  refine InSupp.ext (inSupp_by_lift ?_) hT.inp hs (fun z w _ => by rw [mat_liftK, fire_unit]; rfl)
  intro z w hw
  beta_reduce
  rw [fire_unit]
  exact hT.inp.mat_eq_zero z hw

theorem fire_joint_finSupp (f : FireMap X Y Z) {u : Arr X} {v : Arr Y}
    (hu : FinSupp u) (hv : FinSupp v) :
    fire (joint f) u v = f u v := by
  rw [← hu.sum_unit, ← hv.sum_unit]
  have e (x : X) (y : Y) : fire (joint f) (unit x) (unit y) = f (unit x) (unit y) := by
    rw [fire_unit]
    exact funext fun z => mat_joint f z (x, y)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, e]

variable {s : Set X} {t : Set Y} {f : FireMap X Y Z}

private theorem proj_unit_off {x : X} (hx : x ∉ s) : projOp s (unit x) = 0 := by
  rw [← map_zero (projOp s)]
  exact inSupp_projOp.read fun _ h => unit_of_ne (ne_of_mem_of_not_mem h hx)

theorem inSupp_joint (h : ∀ u v, f (projOp s u) (projOp t v) = f u v) :
    InSupp (s ×ˢ t) (joint f) := by
  rw [joint_def]
  refine inSupp_by_lift fun _ w hw => ?_
  rw [← h]
  by_cases h' : w.1 ∈ s
  · rw [proj_unit_off (show w.2 ∉ t from fun g => hw ⟨h', g⟩), map_zero]
    rfl
  · rw [proj_unit_off h', map_zero]
    rfl

theorem outSupp_joint {o : Set Z} (h : ∀ u v, Supported o (f u v)) :
    OutSupp o (joint f) := by
  rw [joint_def]
  exact outSupp_by_lift fun z hz _ => h _ _ z hz

theorem fire_proj {T : Vertex X Y Z} (h : InSupp (s ×ˢ t) T) (u : Arr X) (v : Arr Y) :
    fire T (projOp s u) (projOp t v) = fire T u v := by
  rw [fire_def, fire_def]
  exact h.read fun _ hw => congrArg₂ _ (projOp_mem u hw.1) (projOp_mem v hw.2)

theorem fire_joint (h : ∀ u v, f (projOp s u) (projOp t v) = f u v)
    (hs : s.Finite) (ht : t.Finite) :
    fire (joint f) = f := by
  refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
  rw [← fire_proj (inSupp_joint h), ← h]
  exact fire_joint_finSupp _ ((supported_projOp _ _).finSupp hs)
    ((supported_projOp _ _).finSupp ht)

theorem vertex_ext {T S : Vertex X Y Z} (hT : Boxed T) (hS : Boxed S)
    (he : ∀ u v, fire T u v = fire S u v) : T = S := by
  rw [← joint_fire hT, ← joint_fire hS]
  exact congrArg joint (LinearMap.ext fun u => LinearMap.ext (he u))

theorem vertex_box {T : Vertex X Y Z} (hT : Boxed T) :
    ∃ s t o, Set.Finite s ∧ Set.Finite t ∧ Set.Finite o ∧ Box (s ×ˢ t) o T := by
  obtain ⟨S, o, hS, ho, h⟩ := hT
  exact ⟨_, _, _, hS.image Prod.fst, hS.image Prod.snd, ho, h.mono
    (fun _ hw => ⟨⟨_, hw, rfl⟩, ⟨_, hw, rfl⟩⟩) (Set.Subset.refl _)⟩

/-! ### Turning -/

/-- Make the left input into the output. No conjugation. -/
def rotL : Vertex X Y Z →ₗ[ℂ] Vertex Y Z X :=
  liftK ∘ₗ {
    toFun := fun T x w => mat T w.2 (x, w.1)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem rotL_def (T : Vertex X Y Z) :
    rotL T = liftK (fun x w => mat T w.2 (x, w.1)) := rfl

attribute [irreducible] rotL

def rotR : Vertex X Y Z →ₗ[ℂ] Vertex Z X Y :=
  rotL ∘ₗ rotL

theorem rotL_rotL (T : Vertex X Y Z) :
    rotL (rotL T) = rotR T := rfl

attribute [irreducible] rotR

theorem mat_rotL (T : Vertex X Y Z) (x : X) (w : Y × Z) :
    mat (rotL T) x w = mat T w.2 (x, w.1) := by rw [rotL_def, mat_liftK]

theorem mat_rotR (T : Vertex X Y Z) (y : Y) (w : Z × X) :
    mat (rotR T) y w = mat T w.1 (w.2, y) := by rw [← rotL_rotL, mat_rotL, mat_rotL]

variable {T : Vertex X Y Z} {o : Set Z}

theorem box_rotL (hT : Box (s ×ˢ t) o T) :
    Box (t ×ˢ o) s (rotL T) := by
  rw [rotL_def]
  refine ⟨inSupp_by_lift ?_, outSupp_by_lift ?_⟩
  · intro _ w hw
    by_cases hw' : w.2 ∈ o
    · exact hT.inp.mat_eq_zero _ (fun g => hw ⟨g.2, hw'⟩)
    · exact hT.out.mat_eq_zero hw' _
  · exact fun _ hx _ => hT.inp.mat_eq_zero _ (fun g => hx g.1)

theorem box_rotR (hT : Box (s ×ˢ t) o T) :
    Box (o ×ˢ s) t (rotR T) := by rw [← rotL_rotL]; exact box_rotL (box_rotL hT)

theorem boxed_rotL (hT : Boxed T) : Boxed (rotL T) := by
  obtain ⟨_, _, _, hs, ht, ho, h⟩ := vertex_box hT
  exact (box_rotL h).boxed (ht.prod ho) hs

theorem boxed_rotR (hT : Boxed T) : Boxed (rotR T) := by
  rw [← rotL_rotL]
  exact boxed_rotL (boxed_rotL hT)

theorem rotL_rotR (hT : Boxed T) : rotL (rotR T) = T :=
  (boxed_rotL (boxed_rotR hT)).ext hT fun _ _ => by rw [mat_rotL, mat_rotR]

theorem rotR_rotL (hT : Boxed T) : rotR (rotL T) = T := by
  rw [← rotL_rotL, rotL_rotL T, rotL_rotR hT]

theorem rotR_rotR (hT : Boxed T) : rotR (rotR T) = rotL T := by
  rw [← rotL_rotL, rotL_rotR hT]

end

/-! ## Costs -/

/-- Bernstein factor in spatial dimension 3. -/
def bern (p : ℝ) := p ^ (1.5 : ℝ)

/-- Simultaneous operator prices for every proper orientation.
In applications `p q r` are positive, and frequencies of the three ports are
bounded by those scales, or localized near them. The definition doesn't
enforce these conditions; this makes the composition rules simpler. The
`boxed` property *is* required, for clean turning identities. -/
structure MaskPrice {X Y Z : Hy Type} (b : Budget) (p q r : Hy ℝ)
    (T : Family (Vertex X Y Z)) (A : Hy ℝ) : Prop where
  boxed : Ev (Boxed T)
  fwd : OBd b 1 1 T (A * bern (min p q))
  left : OBd b 1 1 (rotL T) (A * bern (min q r))
  right : OBd b 1 1 (rotR T) (A * bern (min r p))

variable {I J K : Type} {n : ℕ}

/-- Sup bound for a trigonometric polynomial. -/
structure Peak (b : Budget) (u : Hy (FSeq n I)) (A : Hy ℝ) : Prop where
  fin : Ev (FinSupp u)
  at_x (x : Hy (V n)) (i : Hy I) : ‖vsynth u x i‖ ≲[b] A

def PeakBd (b : Budget) (T : Hy (FOp n I J)) (C : Hy ℝ) : Prop :=
  ∀ ⦃u : Hy (FSeq n I)⦄ ⦃A : Hy ℝ⦄, Peak b u A → Peak b (T u) (C * A)

structure PeakPrice (b : Budget) (T : Hy (FVertex I J K)) (C : Hy ℝ) : Prop where
  left ⦃u : Hy (FSeq 3 I)⦄ ⦃v : Hy (FSeq 3 J)⦄ ⦃A B : Hy ℝ⦄ :
    Peak b u A → OBall b 1 v B → OBall b 1 (fire T u v) (C * A * B)
  right ⦃u : Hy (FSeq 3 I)⦄ ⦃v : Hy (FSeq 3 J)⦄ ⦃A B : Hy ℝ⦄ :
    OBall b 1 u A → Peak b v B → OBall b 1 (fire T u v) (C * A * B)

/-- Combined vertex cost. -/
structure Fee [Freq] (b : Budget) (p q r : Hy ℝ)
    (T : Hy (FVertex I J K)) (A : Hy ℝ) : Prop where
  mask : MaskPrice b p q r T A
  peak : PeakPrice subpow T A

/-! ## Basic closures -/

variable {b b' : Budget} {p q r A B C D : Hy ℝ}

namespace MaskPrice

variable {X Y Z : Hy Type} {T S : Family (Vertex X Y Z)}

theorem mono (h : MaskPrice b p q r T A) (hb : b ≤ b') :
    MaskPrice b' p q r T A :=
  ⟨h.boxed, h.fwd.mono hb, h.left.mono hb, h.right.mono hb⟩

theorem trans (h : MaskPrice b p q r T A) (ha : A ≲[b] B) :
    MaskPrice b p q r T B :=
  ⟨h.boxed, h.fwd.trans (ha.mul (.refl _)), h.left.trans (ha.mul (.refl _)),
   h.right.trans (ha.mul (.refl _))⟩

theorem congr (h : MaskPrice b p q r T A) (e : Ev (T = S)) :
    MaskPrice b p q r S A :=
  ⟨filter_all _i => ¡e ▸ ¡(h.boxed), h.fwd.congr e,
   h.left.congr (e.mono fun hi => congrArg rotL hi),
   h.right.congr (e.mono fun hi => congrArg rotR hi)⟩

theorem zero : MaskPrice (X := X) (Y := Y) (Z := Z) b p q r 0 A := by
  constructor
  · exact .of_forall boxed_zero
  · exact .zero
  · simp only [map_zero]; exact .zero
  · simp only [map_zero]; exact .zero

theorem add (h : MaskPrice b p q r T A) (g : MaskPrice b p q r S A) :
    MaskPrice b p q r (T + S) A := by
  constructor
  · exact filter_all _i => (¡(h.boxed)).add ¡(g.boxed)
  · exact h.fwd.add g.fwd
  · simp only [map_add]; exact h.left.add g.left
  · simp only [map_add]; exact h.right.add g.right

theorem smul (h : MaskPrice b p q r T A) {c : Hy ℂ} (hc : ‖c‖ ≲[b] C) :
    MaskPrice b p q r (c • T) (C * A) := by
  constructor
  · exact h.boxed.mono fun hi => hi.smul c
  · simpa only [mul_assoc] using h.fwd.smul hc
  · simpa only [map_smul, mul_assoc] using h.left.smul hc
  · simpa only [map_smul, mul_assoc] using h.right.smul hc

theorem rsmul (h : MaskPrice b p q r T A) {c : Hy ℝ} (hc : c ≲[b] C) :
    MaskPrice b p q r (c • T) (C * A) := by
  have hc' : ‖(c : ℂ)‖ ≲[b] C := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc.abs
  exact (h.smul hc').congr (.of_forall (IsScalarTower.algebraMap_smul ℂ c T))

theorem neg (h : MaskPrice b p q r T A) : MaskPrice b p q r (-T) A := by
  exact ((h.rsmul (.const (-1))).congr (.of_forall (neg_one_smul ℝ T))).trans
    (.of_ev_eq (.of_forall (one_mul _)))

theorem sub (h : MaskPrice b p q r T A) (g : MaskPrice b p q r S A) :
    MaskPrice b p q r (T - S) A := by simp only [sub_eq_add_neg]; exact h.add g.neg

theorem roll (h : MaskPrice b p q r T A) : MaskPrice b q r p (rotL T) A :=
  ⟨h.boxed.mono fun hi => boxed_rotL hi, h.left,
    h.right.congr (.of_forall (rotL_rotL _).symm),
    h.fwd.congr (h.boxed.mono fun hi => (rotR_rotL hi).symm)⟩

theorem roll' (h : MaskPrice b p q r T A) : MaskPrice b r p q (rotR T) A :=
  h.roll.roll.congr (.of_forall (rotL_rotL _))

end MaskPrice

namespace Peak

variable {u v : Hy (FSeq n I)}

theorem mono (h : Peak b u A) (hb : b ≤ b') : Peak b' u A :=
  ⟨h.fin, fun x i => (h.at_x x i).mono hb⟩

theorem trans (h : Peak b u A) (ha : A ≲[b] B) : Peak b u B :=
  ⟨h.fin, fun x i => (h.at_x x i).trans ha⟩

theorem congr (h : Peak b u A) (e : Ev (u = v)) : Peak b v A :=
  ⟨filter_all _i => ¡e ▸ ¡(h.fin),
   fun x i => (Budget.Bound.of_ev_eq (e.mono fun he => by rw [he])).trans (h.at_x x i)⟩

/-- Uniform bound; envelope need not be sharp. -/
theorem out (h : Peak b u A) :
    ∃ R : Hy ℝ, R ≲[b] A ∧ Ev (0 ≤ R) ∧ Ev (∀ x i, ‖vsynth u x i‖ ≤ R) := by
  obtain ⟨R, ha, hr, hw⟩ := Testable.uniform (ι := V n × I) (R := b.Bound)
    (fun w => ‖vsynth u w.1 w.2‖) (fun _ => A) (fun w => h.at_x w.1 w.2)
  exact ⟨R * |A|, ha.mul_left (.abs .rfl), hr.mono fun hi => mul_nonneg hi (abs_nonneg _),
    hw.mono fun hi x i => (le_abs_self _).trans (hi (x, i))⟩

theorem of_exact (hu : Ev (FinSupp u)) (he : Ev (∀ x i, ‖vsynth u x i‖ ≤ A)) :
    Peak b u A :=
  ⟨hu, fun x i => .of_le (.of_forall (norm_nonneg _)) (he.mono fun hi => hi x i)⟩

/-- Refit to another budget at an adjusted cost. -/
theorem shrink (h : Peak b u A) (b' : Budget) : ∃ R : Hy ℝ, R ≲[b] A ∧ Peak b' u R := by
  obtain ⟨R, ha, -, hw⟩ := h.out
  exact ⟨R, ha, .of_exact h.fin hw⟩

theorem zero : Peak (n := n) (I := I) b 0 A :=
  ⟨.of_forall .zero, fun _ _ => by simp only [map_zero, Pi.zero_apply, norm_zero]; exact .zero⟩

theorem add (hu : Peak b u A) (hv : Peak b v A) : Peak b (u + v) A := by
  refine ⟨filter_all _i => (¡(hu.fin)).add ¡(hv.fin), fun x i => ?_⟩
  simp only [map_add, Pi.add_apply]
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans
    ((hu.at_x x i).add (hv.at_x x i))

theorem neg (hu : Peak b u A) : Peak b (-u) A :=
  ⟨hu.fin.mono fun hi => hi.neg,
   fun x i => by simpa only [map_neg, Pi.neg_apply, norm_neg] using hu.at_x x i⟩

theorem sub (hu : Peak b u A) (hv : Peak b v A) : Peak b (u - v) A := by
  simp only [sub_eq_add_neg]; exact hu.add hv.neg

theorem smul (h : Peak b u A) {c : Hy ℂ} (hc : ‖c‖ ≲[b] C) : Peak b (c • u) (C * A) :=
  ⟨h.fin.mono fun hi => hi.smul c, fun x i => by
    simpa only [map_smul, Pi.smul_apply, norm_smul] using hc.mul (h.at_x x i)⟩

theorem rsmul (h : Peak b u A) {c : Hy ℝ} (hc : c ≲[b] C) : Peak b (c • u) (C * A) := by
  have hc' : ‖(c : ℂ)‖ ≲[b] C := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc.abs
  exact (h.smul hc').congr (.of_forall (IsScalarTower.algebraMap_smul ℂ c u))

end Peak

namespace PeakBd

variable {T S : Hy (FOp n I J)}

theorem mono (h : PeakBd b T C) (hb : b ≤ b') : PeakBd b' T C := by
  intro u A hu
  obtain ⟨_, ha, hr⟩ := hu.shrink b
  exact ((h hr).mono hb).trans (.mul .rfl ha)

theorem trans (h : PeakBd b T C) (ha : C ≲[b] D) : PeakBd b T D :=
  fun _ _ hu => (h hu).trans (ha.mul .rfl)

theorem congr (h : PeakBd b T C) (e : Ev (T = S)) : PeakBd b S C :=
  fun _ _ hu => (h hu).congr (e.mono fun he => by beta_reduce; rw [he])

theorem zero : PeakBd (n := n) (I := I) (J := J) b 0 C :=
  fun _ _ _ => Peak.zero

theorem add (h : PeakBd b T C) (g : PeakBd b S C) : PeakBd b (T + S) C :=
  fun _ _ hu => (h hu).add (g hu)

theorem neg (h : PeakBd b T C) : PeakBd b (-T) C :=
  fun _ _ hu => (h hu).neg

theorem sub (h : PeakBd b T C) (g : PeakBd b S C) : PeakBd b (T - S) C :=
  fun _ _ hu => (h hu).sub (g hu)

theorem smul (h : PeakBd b T C) {c : Hy ℂ} (hc : ‖c‖ ≲[b] D) : PeakBd b (c • T) (D * C) := by
  intro _ _ hu
  simp only [mul_assoc]
  exact (h hu).smul hc

theorem rsmul (h : PeakBd b T C) {c : Hy ℝ} (hc : c ≲[b] D) : PeakBd b (c • T) (D * C) := by
  intro _ _ hu
  simp only [mul_assoc]
  exact (h hu).rsmul hc

theorem id : PeakBd b (fun [UIdx] => (LinearMap.id : FOp n I I)) 1 := by
  intro _ _ hu
  simp only [one_mul]
  exact hu

theorem comp {R : Hy (FOp n J K)} (h : PeakBd b R D) (g : PeakBd b T C) :
    PeakBd b (R ∘ₗ T) (D * C) := by
  intro _ _ hu
  simp only [mul_assoc]
  exact h (g hu)

end PeakBd

namespace PeakPrice

variable {T S : Hy (FVertex I J K)}

private theorem shrink {X : Type} {v : Hy (Arr X)} (h : OBall b 1 v B) (b' : Budget) :
    ∃ R : Hy ℝ, R ≲[b] B ∧ OBall b' 1 v R :=
  let ⟨R, he, hr⟩ := h
  ⟨R, hr, .of_ball he⟩

theorem mono (h : PeakPrice b T C) (hb : b ≤ b') :
    PeakPrice b' T C := by
  constructor
  · intro u v A B hu hv
    obtain ⟨_, a, hu⟩ := hu.shrink b
    obtain ⟨_, d, hv⟩ := shrink hv b
    exact ((h.left hu hv).mono hb).trans (.mul (.mul .rfl a) d)
  · intro u v A B hu hv
    obtain ⟨_, a, hu⟩ := shrink hu b
    obtain ⟨_, d, hv⟩ := hv.shrink b
    exact ((h.right hu hv).mono hb).trans (.mul (.mul .rfl a) d)

theorem trans (h : PeakPrice b T C) (ha : C ≲[b] D) : PeakPrice b T D :=
  ⟨fun _ _ _ _ hu hv => (h.left hu hv).trans (.mul (.mul ha .rfl) .rfl),
   fun _ _ _ _ hu hv => (h.right hu hv).trans (.mul (.mul ha .rfl) .rfl)⟩

theorem congr (h : PeakPrice b T C) (e : Ev (T = S)) : PeakPrice b S C :=
  ⟨fun _ _ _ _ hu hv => (h.left hu hv).congr (e.mono fun he => by beta_reduce; rw [he]),
   fun _ _ _ _ hu hv => (h.right hu hv).congr (e.mono fun he => by beta_reduce; rw [he])⟩

theorem zero : PeakPrice (I := I) (J := J) (K := K) b 0 C := by
  constructor <;> intro _ _ _ _ _ _ <;> simp only [map_zero] <;> exact RBall.zero

theorem add (h : PeakPrice b T C) (g : PeakPrice b S C) : PeakPrice b (T + S) C := by
  constructor <;> intro _ _ _ _ hu hv <;> simp only [map_add]
  · exact (h.left hu hv).add (g.left hu hv)
  · exact (h.right hu hv).add (g.right hu hv)

theorem neg (h : PeakPrice b T C) : PeakPrice b (-T) C := by
  constructor <;> intro _ _ _ _ hu hv <;> simp only [map_neg]
  · exact (h.left hu hv).neg
  · exact (h.right hu hv).neg

theorem sub (h : PeakPrice b T C) (g : PeakPrice b S C) : PeakPrice b (T - S) C := by
  simp only [sub_eq_add_neg]; exact h.add g.neg

theorem smul (h : PeakPrice b T C) {c : Hy ℂ} (hc : ‖c‖ ≲[b] D) :
    PeakPrice b (c • T) (D * C) := by
  constructor <;> intro _ _ _ _ hu hv <;> simp only [map_smul]
  · simpa only [mul_assoc] using! (h.left hu hv).smul hc
  · simpa only [mul_assoc] using! (h.right hu hv).smul hc

theorem rsmul (h : PeakPrice b T C) {c : Hy ℝ} (hc : c ≲[b] D) :
    PeakPrice b (c • T) (D * C) := by
  have hc' : ‖(c : ℂ)‖ ≲[b] D := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hc.abs
  exact (h.smul hc').congr (.of_forall (IsScalarTower.algebraMap_smul ℂ c T))

end PeakPrice

namespace Fee
variable [Freq] {T S : Hy (FVertex I J K)}

theorem mono (h : Fee b p q r T C) (hb : b ≤ b') : Fee b' p q r T C :=
  ⟨h.mask.mono hb, h.peak⟩

theorem trans (h : Fee b p q r T C) (hb : b ≤ subpow) (ha : C ≲[b] D) :
    Fee b p q r T D :=
  ⟨h.mask.trans ha, h.peak.trans (ha.mono hb)⟩

theorem congr (h : Fee b p q r T C) (e : Ev (T = S)) : Fee b p q r S C :=
  ⟨h.mask.congr e, h.peak.congr e⟩

theorem zero : Fee (I := I) (J := J) (K := K) b p q r 0 C :=
  ⟨.zero, .zero⟩

theorem add (h : Fee b p q r T C) (g : Fee b p q r S C) : Fee b p q r (T + S) C :=
  ⟨h.mask.add g.mask, h.peak.add g.peak⟩

theorem neg (h : Fee b p q r T C) : Fee b p q r (-T) C :=
  ⟨h.mask.neg, h.peak.neg⟩

theorem sub (h : Fee b p q r T C) (g : Fee b p q r S C) : Fee b p q r (T - S) C :=
  ⟨h.mask.sub g.mask, h.peak.sub g.peak⟩

theorem smul (h : Fee b p q r T C) (hb : b ≤ subpow) {c : Hy ℂ} (hc : ‖c‖ ≲[b] D) :
    Fee b p q r (c • T) (D * C) :=
  ⟨h.mask.smul hc, h.peak.smul (hc.mono hb)⟩

theorem rsmul (h : Fee b p q r T C) (hb : b ≤ subpow) {c : Hy ℝ} (hc : c ≲[b] D) :
    Fee b p q r (c • T) (D * C) :=
  ⟨h.mask.rsmul hc, h.peak.rsmul (hc.mono hb)⟩

end Fee

section
variable {ι : Type*} {s : Finset ι}

/-- Standard finite sums. -/
private theorem by_sum {X : Hy Type} [∀ [UIdx], AddCommMonoid X]
    (P : Family X → Prop) (zero : P 0)
    (add : ∀ u v : Family X, P u → P v → P (u + v))
    {f : Family (ι → X)} (h : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add _ _ (h _ (Finset.mem_insert_self ..)) (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem MaskPrice.sum {X Y Z : Hy Type} {f : Family (ι → Vertex X Y Z)}
    (h : ∀ i ∈ s, MaskPrice b p q r (f i) C) :
    MaskPrice b p q r (∑ i ∈ s, f i) C :=
  by_sum (fun T => MaskPrice b p q r T C) .zero (fun _ _ => MaskPrice.add) h

theorem Peak.sum {f : Hy (ι → FSeq n I)} (h : ∀ i ∈ s, Peak b (f i) C) :
    Peak b (∑ i ∈ s, f i) C :=
  by_sum (fun u => Peak b u C) .zero (fun _ _ => Peak.add) h

theorem PeakBd.sum {f : Hy (ι → FOp n I J)} (h : ∀ i ∈ s, PeakBd b (f i) C) :
    PeakBd b (∑ i ∈ s, f i) C :=
  by_sum (fun T => PeakBd b T C) .zero (fun _ _ => PeakBd.add) h

theorem PeakPrice.sum {f : Hy (ι → FVertex I J K)}
    (h : ∀ i ∈ s, PeakPrice b (f i) C) :
    PeakPrice b (∑ i ∈ s, f i) C :=
  by_sum (fun T => PeakPrice b T C) .zero (fun _ _ => PeakPrice.add) h

theorem Fee.sum [Freq] {f : Hy (ι → FVertex I J K)} (h : ∀ i ∈ s, Fee b p q r (f i) C) :
    Fee b p q r (∑ i ∈ s, f i) C :=
  by_sum (fun T => Fee b p q r T C) .zero (fun _ _ => Fee.add) h

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
