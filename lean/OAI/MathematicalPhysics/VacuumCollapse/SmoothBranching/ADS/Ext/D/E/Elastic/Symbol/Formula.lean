module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Core
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial formulas for the plane symbol

Implements the rationality and gap propagation assertions used in F D5
at the plane-symbol level. The same denominators are useful for the higher
terms, which also use inverse virtual squares and tree factors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false

noncomputable section

open scoped Matrix
open MvPolynomial

public section

variable {L R S : Type}

/-! ## Plane vectors -/

section
variable [CommRing R]

theorem eta_mulVec (v : Fin 4 → R) :
    eta *ᵥ v = ![-v 3, v 1, v 2, -v 0] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eta]

theorem eta_sq : (eta : Matrix _ _ R) * eta = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, eta_mulVec, eta_mulVec, Matrix.one_mulVec]
  funext i
  fin_cases i <;> simp

theorem rosen_metric : SW.Rosen.metric (1 : Matrix _ _ R) = eta := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem eta_symm : (eta : Matrix _ _ R).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end

namespace Sample

section
variable [CommRing R] [Algebra ℚ R] (s : Sample L R)

theorem dvd_den [Fintype L] (I : Subset₂ L) :
    s.square I.1 ∣ s.den :=
  Finset.dvd_prod_of_mem (a := I) (s := Finset.univ) (fun j : Subset₂ L => s.square j.1) (Finset.mem_univ I)

theorem dvd_den_of [Fintype L] (I : Finset L) (h : 2 ≤ I.card)
    (h' : I.card + 2 ≤ Fintype.card L) :
    s.square I ∣ s.den :=
  s.dvd_den ⟨I, h, h'⟩

theorem omega (i : L) : SW.Rosen.omega 1 (s.velocity i) = s.cost i := by
  simp [SW.Rosen.omega, velocity, cost, dotProduct, Fin.sum_univ_two, sq]

theorem eta_p (i : L) : eta *ᵥ s.p i = s.k i := by
  rw [eta_mulVec]
  rfl

theorem mom (i : L) :
    SW.Rosen.mom 1 (s.velocity i) (s.w i) = s.w i • s.p i := by
  rw [SW.Rosen.mom, omega]
  rfl

end

section
variable [Field R] [CharZero R] (s : Sample L R)

theorem momenta (i : L) :
    Gen.momenta 1 s.velocity s.w i = s.w i • s.p i := s.mom i

theorem momenta_mom (I : Finset L) :
    Tree.mom (Gen.momenta 1 s.velocity s.w) I = s.moment I := by
  simp [moment, Tree.mom, momenta]

theorem momenta_sq (I : Finset L) :
    Tree.sq (SW.Rosen.metric 1)
      (Tree.mom (Gen.momenta 1 s.velocity s.w) I) = s.square I := by
  rw [momenta_mom, rosen_metric, Tree.sq, Tree.dot, Matrix.inv_eq_left_inv eta_sq]
  rfl

theorem momenta_ray (I : Finset L) :
    Tree.ray (Gen.momenta 1 s.velocity s.w) (SW.Rosen.gauge 1) I =
      (s.long I)⁻¹ • SW.Rosen.gauge 1 := by
  rw [Tree.ray, momenta_mom]
  simp [moment, long, dotProduct, SW.Rosen.gauge,
    SW.Rosen.vec, p, Fin.sum_univ_four]

end

end Sample

section Maps
variable [CommRing R] [CommRing S] {F : Type} [FunLike F R S] [RingHomClass F R S]

/-- Naturality of kinematics with respect to coefficient maps. -/
@[expose] def Maps (f : F) (s : Sample L R) (t : Sample L S) : Prop :=
  ∀ i, f (s i) = t i

theorem map_det {m : Type} [Fintype m] [DecidableEq m]
    (f : F) (A : Matrix m m R) (B : Matrix m m S)
    (h : ∀ i j, f (A i j) = B i j) :
    f A.det = B.det := by
  let g : R →+* S := f
  change g A.det = _
  have : g.mapMatrix A = B := Matrix.ext h
  rw [g.map_det, this]

theorem map_eta (f : F) (i j : Fin 4) : f (eta i j) = eta i j := by
  fin_cases i <;> fin_cases j <;> simp [eta]

theorem map_gauge (f : F) (i : Fin 4) :
    f (SW.Rosen.gauge 1 i) = SW.Rosen.gauge 1 i := by
  fin_cases i <;> simp [SW.Rosen.gauge, SW.Rosen.vec]

namespace Maps
open Sample
variable {s : Sample L R} {t : Sample L S} {f : F} (h : Maps f s t)
include h

section
omit [CommRing R] [CommRing S] [RingHomClass F R S]

theorem along {L' : Type} (e : L' → L) : Maps f (s.along e) (t.along e) :=
  fun _ => h _

theorem x (i : L) : f (s.x i) = t.x i := h _

theorem z (i : L) : f (s.z i) = t.z i := h _

theorem w (i : L) : f (s.w i) = t.w i := h _

end

theorem long (I : Finset L) :
    f (s.long I) = t.long I := by simp [Sample.long, h.w]

theorem velocity (i : L) (a : Fin 2) :
    f (s.velocity i a) = t.velocity i a := by
  fin_cases a <;> simp [Sample.velocity, h.x, h.z]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem cost (i : L) :
    f (s.cost i) = t.cost i := by simp [Sample.cost, EE.map_half, h.z, h.x]

theorem p (i : L) (a : Fin 4) :
    f (s.p i a) = t.p i a := by
  fin_cases a <;> simp [Sample.p, h.cost, h.z, h.x]

theorem k (i : L) (a : Fin 4) :
    f (s.k i a) = t.k i a := by
  fin_cases a <;> simp [Sample.k, h.cost, h.z, h.x]

theorem moment (I : Finset L) (a : Fin 4) :
    f (s.moment I a) = t.moment I a := by
  simp [Sample.moment, h.w, h.p]

theorem square (I : Finset L) :
    f (s.square I) = t.square I := by
  simp [Sample.square, dotProduct, Matrix.mulVec, map_eta, h.moment]

theorem four (j : Fin 4 ↪ L) : f (s.four j) = t.four j :=
  map_det _ _ _ fun _ _ => h.k _ _

theorem den [Fintype L] : f s.den = t.den := by simp [Sample.den, h.square]

theorem denOptic [DecidableEq L] (H : Finset L) : f (s.denOptic H) = t.denOptic H := by
  simp [Sample.denOptic, h.square, h.long]

end Maps
end Maps

theorem maps_indets [CommRing R] [Algebra ℝ R] (s : Sample L R) :
    Maps (aeval s) (indets L) s :=
  fun _ => aeval_X _ _

end

/-! ## Tree action and optical numerators

We take the universal relation for evaluating tree outputs in pairs of fields.
The relation holds at price n if the values in both fields are evaluations of
the same polynomial after multiplying by denominator to power 2n. Working
with pairs lets us extend a formula over the reals to every target field by
polynomial uniqueness.
-/

namespace Ink

variable {L R : Type} [Field R] [Algebra ℝ R]

def Writes (D : Poly L) (n : ℕ) (p : Poly L) (f : Sample L R → R) : Prop :=
  ∀ s, aeval s p = aeval s D ^ (n * 2) * f s

namespace Writes

variable {D : Poly L} {m n : ℕ}
  {p q : Poly L} {f g : Sample L R → R}

theorem mono (h : Writes D m p f) (hm : m ≤ n) :
    Writes D n (D ^ ((n-m)*2) * p) f := by
  intro s
  rw [map_mul, map_pow, h s, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hm]

theorem mul (h : Writes D m p f) (k : Writes D n q g) :
    Writes D (m+n) (p*q) (f*g) := by
  intro s
  rw [map_mul, h s, k s, add_mul, pow_add, mul_mul_mul_comm]
  rfl

theorem add (h : Writes D n p f) (k : Writes D n q g) :
    Writes D n (p+q) (f+g) := by
  intro s
  rw [map_add, h s, k s, ← mul_add]
  rfl

theorem neg (h : Writes D n p f) :
    Writes D n (-p) (-f) := by
  intro s
  rw [map_neg, h s, ← mul_neg]
  rfl

theorem basic (h : ∀ s, aeval s p = f s) : Writes D 0 p f := by
  intro s
  simp only [h, zero_mul, pow_zero, one_mul]

theorem inv (k : Poly L) (e : D = p * k)
    (h : ∀ s, f s = (aeval s p)⁻¹ * aeval s q) :
    Writes D 1 (D * k * q) f := by
  intro s
  rw [map_mul, map_mul, h, one_mul, pow_two, ← mul_assoc]
  by_cases h0 : aeval s p = 0
  · rw [e, map_mul, h0]; simp
  · congr 1
    rw [mul_assoc (aeval s D) (aeval s D), e, map_mul,
      mul_comm _ (aeval s p)⁻¹, ← mul_assoc (aeval s p)⁻¹, inv_mul_cancel₀ h0, one_mul]

end Writes

variable [CharZero R]

def rel (D : Poly L) : EE.Rel (Sample L ℝ → ℝ) (Sample L R → R) where
  r n f g := ∃ p, Writes D n p f ∧ Writes D n p g
  mono := fun ⟨_, h, h'⟩ hm => ⟨_, h.mono hm, h'.mono hm⟩
  add := fun ⟨_, h, h'⟩ ⟨_, k, k'⟩ => ⟨_, h.add k, h'.add k'⟩
  mul := fun ⟨_, h, h'⟩ ⟨_, k, k'⟩ => ⟨_, h.mul k, h'.mul k'⟩
  neg := fun ⟨_, h, h'⟩ => ⟨_, h.neg, h'.neg⟩
  zero := ⟨0, .basic fun _ => map_zero _, .basic fun _ => map_zero _⟩
  one := ⟨1, .basic fun _ => map_one _, .basic fun _ => map_one _⟩
  half := by
    refine ⟨EE.half, .basic ?_, .basic ?_⟩ <;>
      intro s <;> rw [EE.map_half] <;> rfl

variable {D : Poly L} {f : Sample L ℝ → ℝ} {g : Sample L R → R}

theorem rel_basic {n : ℕ} (p : Poly L)
    (h : ∀ s, aeval s p = f s) (h' : ∀ s, aeval s p = g s) :
    (rel D).r n f g :=
  (rel D).mono ⟨p, .basic h, .basic h'⟩ (Nat.zero_le n)

theorem rel_inv (p q : Poly L) (d : p ∣ D)
    (h : ∀ s, f s = (aeval s p)⁻¹ * aeval s q)
    (h' : ∀ s, g s = (aeval s p)⁻¹ * aeval s q) :
    (rel D).r 1 f g := by
  obtain ⟨k,e⟩ := d
  exact ⟨_, .inv k e h, .inv k e h'⟩

/-! ### Across hypotheses -/

open SW.Rosen

omit [CharZero R] in
theorem eval_co (s : Sample L R) (i : L) (m : Fin 2) (a : Fin 4) :
    aeval s (co 1 1 ((indets L).velocity i) m a) =
      co 1 1 (s.velocity i) m a := by
  fin_cases a <;>
    simp [co, vec, Matrix.one_apply, dotProduct, (maps_indets s).velocity]

omit [CharZero R] in
theorem eval_input (s : Sample L R) (w : Gen.Word L) (i : L) (a b : Fin 4) :
    aeval s (SW.pols (co 1 1 ((indets L).velocity i)) (w i) a b) =
      Gen.basis 1 1 s.velocity w i a b := by
  unfold Gen.basis Gen.pol SW.pols
  split <;> simp [EE.sym, Matrix.vecMulVec, eval_co]

theorem eval_momentum (s : Sample L R) (i : L) (a : Fin 4) :
    aeval s ((indets L).w i * (indets L).p i a) =
      Gen.momenta 1 s.velocity s.w i a := by
  rw [s.momenta, map_mul, (maps_indets s).w, (maps_indets s).p]
  rfl

omit [CharZero R] in
theorem eval_det (s : Sample L R) :
    aeval s (C (eta.det⁻¹ : ℝ)) = (metric 1).det⁻¹ := by
  rw [aeval_C, map_inv₀, rosen_metric,
    map_det (algebraMap ℝ R) _ _ (map_eta _)]

omit [CharZero R] in
theorem eval_unit (s : Sample L R) :
    aeval s (C (eta.det⁻¹ : ℝ) * eta.det) =
      (metric 1).det⁻¹ * (metric 1).det := by
  rw [map_mul, eval_det, map_det (aeval (R := ℝ) s) _ _ (map_eta _), rosen_metric]

def pm (s : Sample L R) := Gen.momenta 1 s.velocity s.w

def pol (w : Gen.Word L) (s : Sample L R) :=
  Gen.basis 1 1 s.velocity w

variable (D)

theorem across (H : Finset L) :
    Tree.Across (rel (R := R) D) H (fun _ => metric 1) (fun _ => metric 1) pm pm where
  metric a b := by
    simp only [rosen_metric]
    exact rel_basic (eta a b) (fun _ => map_eta _ a b) (fun _ => map_eta _ a b)
  di := rel_basic _ eval_det eval_det
  unit := rel_basic _ eval_unit eval_unit
  momenta i _ a := rel_basic _ (fun s => eval_momentum s i a) (fun s => eval_momentum s i a)

theorem inputs (H : Finset L) (w : Gen.Word L) :
    Tree.AcrossInputs (rel (R := R) D) H (pol w) (pol w) :=
  fun i _ a b => rel_basic _ (fun s => eval_input s w i a b) (fun s => eval_input s w i a b)

theorem hard (H : Finset L) (T : Set (Finset L))
    (h : ∀ I, I ⊆ H → I ∈ T → 2 ≤ I.card → (indets L).square I ∣ D) :
    Tree.AcrossHard (rel (R := R) D) H (fun _ => metric 1) (fun _ => metric 1) pm pm T := by
  intro I hi ht hn
  apply rel_inv _ 1 (h I hi ht hn) <;>
    intro s <;>
    rw [pm, s.momenta_sq, map_one, mul_one, (maps_indets s).square]

theorem rays (H : Finset L)
    (h : ∀ I, I ⊂ H → 2 ≤ I.card → (indets L).long I ∣ D) :
    Tree.AcrossGauge (rel (R := R) D) H
      (fun s => Tree.ray (pm s) (gauge 1)) (fun s => Tree.ray (pm s) (gauge 1))
      {I | I ⊂ H} := by
  intro I _ hi hn a
  apply rel_inv _ (gauge 1 a) (h I hi hn) <;>
    intro s <;>
    dsimp only [pm] <;>
    rw [s.momenta_ray, map_gauge, (maps_indets s).long] <;> rfl

/-! ### Numerators -/

theorem transfer {n : ℕ} {p : Poly L} (h : Writes D n p f)
    (hr : (rel D).r n f g) :
    Writes D n p g := by
  obtain ⟨q, h₁, h₂⟩ := hr
  have : p = q := MvPolynomial.funext (fun s => (h s).trans (h₁ s).symm)
  rwa [this]

variable [Tree.Theory] [Fintype L]

theorem rel_action (w : Gen.Word L) :
    (rel (R := R) (indets L).den).r (Tree.fee (Finset.univ (α := L)))
      (fun s => s.action w) (fun s => s.action w) := by
  unfold Sample.action Gen.row
  refine (across (R := R) (indets L).den Finset.univ).amp (inputs _ _ w) ?_
  apply hard
  intro I _ h hn
  exact Sample.dvd_den_of _ _ hn (by simpa using h.2)

variable [DecidableEq L]

theorem rel_optic (H : Finset L) (h : 2 ≤ H.card) (w : Gen.Word L) :
    (rel (R := R) ((indets L).denOptic H)).r (Tree.fee H)
      (fun s => s.optic H w) (fun s => s.optic H w) := by
  refine (across _ _).acrossOptic (inputs _ _ w) ?_ (u := fun _ => gauge 1)
    (u' := fun _ => gauge 1) ?_ ?_ h
  · apply hard
    intro I hi _ hn
    apply dvd_mul_of_dvd_left
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi, hn⟩)
  · intro a
    exact rel_basic _ (fun _ => map_gauge _ a) (fun _ => map_gauge _ a)
  · apply rays
    intro I hi hn
    apply dvd_mul_of_dvd_right
    exact Finset.dvd_prod_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hi.1, hn, ne_of_lt hi⟩)

end Ink

open Ink in
/-- Common real tree numerators, valid also at degenerate configurations. -/
public opaque makeQuill [Tree.Theory] : Quill := {
  num w := Exists.choose (rel_action (R := ℝ) w)
  optic H w :=
    if h : 2 ≤ H.card then Exists.choose (rel_optic (R := ℝ) H h w) else 0
  eval_num s w := by
    have e := transfer _ (Exists.choose_spec (rel_action (R := ℝ) w)).1 (rel_action w) s
    rw [(maps_indets s).den] at e
    exact e
  eval_optic s H w h := by
    rw [dite_eq_left h]
    have e := transfer _ (Exists.choose_spec (rel_optic (R := ℝ) H h w)).1 (rel_optic H h w) s
    rw [(maps_indets s).denOptic] at e
    exact e
}

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.makeQuill

/-! ## Homogeneities under weight rescaling -/

open Place

variable {L R : Type} {d : Dim} {k : Kind}

public section

theorem eta_metric [CommRing R] : EE.IsMetric (eta : Matrix _ _ R) := by
  refine ⟨eta_symm, isUnit_iff_exists_inv.mpr ⟨eta.det, ?_⟩⟩
  rw [← Matrix.det_mul, eta_sq, Matrix.det_one]

theorem pols_symm [CommRing R] (c : Fin 2 → Fin 4 → R) (a : Fin 2) :
    (SW.pols c a).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, SW.pols]
  split
  · simp [Matrix.vecMulVec, mul_comm]
  · simp [EE.sym, mul_comm, add_comm]

namespace Sample
variable [Field R] (s : Sample L R) (a : R)

theorem scale_x : (s.scale a).x = s.x := rfl
theorem scale_z : (s.scale a).z = s.z := rfl
theorem scale_w (i : L) : (s.scale a).w i = a * s.w i := rfl

theorem scale_long (I : Finset L) :
    (s.scale a).long I = a * s.long I :=
  (Finset.mul_sum _ _ _).symm

theorem scale_edge (t : Sample (d.Leg k) R) (e : d.Edge k) :
    (t.scale a).edge e = (t.edge e).scale a := rfl

variable [CharZero R]

theorem scale_p : (s.scale a).p = s.p := rfl
theorem scale_k : (s.scale a).k = s.k := rfl

theorem scale_moment (I : Finset L) :
    (s.scale a).moment I = a • s.moment I := by
  simp only [moment, scale_w, scale_p, mul_smul, Finset.smul_sum]

theorem scale_square (I : Finset L) :
    (s.scale a).square I = a ^ 2 * s.square I := by
  rw [square, scale_moment, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_smul, square, sq, smul_eq_mul]

theorem scale_den [Fintype L] :
    (s.scale a).den = (a ^ 2) ^ (Fintype.card (Subset₂ L)) * s.den := by
  simp [den, scale_square, Finset.prod_mul_distrib]

theorem scale_frame [Fintype L] (ha : a ≠ 0) (H : Finset L) :
    Tree.Frame 1 a 1 H (SW.Rosen.metric 1) (SW.Rosen.metric 1)
      (Gen.momenta 1 s.velocity s.w)
      (Gen.momenta 1 (s.scale a).velocity (s.scale a).w) where
  ne_factor := one_ne_zero
  ne_freq := ha
  det_ne := by simp
  metric := by rw [rosen_metric]; exact eta_metric
  pull := by simp
  covector i _ := by
    rw [momenta, momenta, Matrix.transpose_one, Matrix.one_mulVec,
      scale_w, scale_p, mul_smul]

theorem scale_action [Tree.Theory] [Fintype L] (ha : a ≠ 0) (w : Gen.Word L) :
    (s.scale a).action w = a ^ 2 * s.action w := by
  have h := s.scale_frame a ha Finset.univ
  rw [← div_one (a ^ 2)]
  refine (h.frameFacts (h := Gen.basis 1 1 s.velocity w)
    (h' := Gen.basis 1 1 (s.scale a).velocity w) (fun _ _ => pols_symm ..) ?_).amp
  intro i _
  rw [Matrix.transpose_one, one_mul, mul_one, one_smul]
  rfl

end Sample
end

public theorem map_flat_det {S F : Type} [DecidableEq L] [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F)
    {A : Gen.Word L → R} {B : Gen.Word L → S} {c : S}
    (h : ∀ w, f (A w) = c * B w) (i : L) :
    f (flat A i).det = c ^ 2 * (flat B i).det := by
  have e : f (flat A i).det = (c • flat B i).det :=
    map_det _ _ _ fun _ _ => h _
  rw [e, Matrix.det_smul, Fintype.card_fin]

public theorem Regular.den [Field R] [CharZero R] {s : Sample (d.Leg k) R}
    (h : Regular s) (e : d.Edge k) : (s.edge e).den ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun I _ => h (.square e I))

namespace Oil

/-! ## Combining denominators

The common denominator on regular samples is the product of all gap
tests multiplied by suitable powers of square factors on edges.
Each multiplied test is itself polynomial.
-/

def tariff [CommRing R] [Algebra ℚ R] (s : Sample (d.Leg k) R) :
    Gap d k → R
  | .plus e => (s.edge e).den ^ power d.Part
  | .flatten e _ => ((s.edge e).den ^ power d.Part) ^ 2
  | .long .. | .square .. | .sep .. | .four .. => 1

def test [Field R] [CharZero R] (s : Sample (d.Leg k) R) (g : Gap d k) : R :=
  tariff s g * gap s g

variable [Quill]

def num (e : d.Edge k) (w : Word d) : Poly (d.Leg k) :=
  rename (Prod.map (d.hit e) id) (Quill.num w)

def clear : Gap d k → Poly (d.Leg k)
  | .long e I => ((indets _).edge e).long I.1
  | .square e I => ((indets _).edge e).square I.1
  | .sep e i => ((indets _).edge e).x i.1.1 - ((indets _).edge e).x i.1.2
  | .four f j => ((indets _).fiber f).four j
  | .plus e => num e 0
  | .flatten e i => (flat (num e) i).det

section Evaluations

variable [Field R] [Algebra ℝ R] [CharZero R] (s : Sample (d.Leg k) R)

theorem eval_num (e : d.Edge k) (w : Word d) :
    aeval s (num e w) = (s.edge e).den ^ power d.Part * (s.edge e).action w := by
  rw [num, aeval_rename]
  exact Quill.eval_num _ _

omit [Quill] [CharZero R] in
theorem maps_edge (e : d.Edge k) :
    Maps (aeval s) ((indets _).edge e) (s.edge e) :=
  (maps_indets s).along _

omit [Quill] in
theorem eval_tariff (g : Gap d k) :
    aeval s (tariff (indets _) g) = tariff s g := by
  cases g <;> simp only [tariff, map_pow, map_one, (maps_edge s _).den]

theorem eval_clear (g : Gap d k) : aeval s (clear g) = test s g := by
  cases g with
  | plus e =>
    rw [clear, test, tariff, gap]
    exact eval_num s _ _
  | flatten e i =>
    rw [clear, test, tariff, gap]
    exact map_flat_det _ (eval_num s e) i
  | long e I =>
    rw [clear, test, tariff, gap, one_mul, (maps_edge s e).long]
  | square e I =>
    rw [clear, test, tariff, gap, one_mul, (maps_edge s e).square]
  | sep e i =>
    rw [clear, test, tariff, gap, one_mul, map_sub,
      (maps_edge s e).x, (maps_edge s e).x]
  | four f j =>
    rw [clear, test, tariff, gap, one_mul]
    have h : Maps (aeval s) ((indets _).fiber f) (s.fiber f) :=
      (maps_indets s).along _
    exact h.four j

end Evaluations

def inv (g : Gap d k) : MvPolynomial (Slot d k) ℝ :=
  rename some (tariff (indets _) g * ∏ u ∈ Finset.univ.erase g, clear u) * X none

def vat (d : Dim) (k : Kind) : Board d k where
  fuel := ∏ g, clear g
  action e w := (∏ I, inv (.square e I)) ^ power d.Part * rename some (num e w)
  inv := inv

section Works
variable [Field R] [Algebra ℝ R] [CharZero R] (s : Sample (d.Leg k) R)

theorem eval_fuel : aeval s (vat d k).fuel = ∏ g, test s g := by
  simp [vat, eval_clear]

theorem eval_fuel_ne_zero :
    aeval s (vat d k).fuel ≠ 0 ↔ Regular s := by
  rw [eval_fuel, Finset.prod_ne_zero_iff]
  constructor
  · exact fun h g => (mul_ne_zero_iff.mp (h g (Finset.mem_univ g))).2
  · intro h g _
    apply mul_ne_zero _ (h g)
    cases g <;> simp [tariff, h.den]

omit [CharZero R] in
theorem eval_some (p : Poly (d.Leg k)) :
    aeval ((vat d k).values s) (rename some p) = aeval s p :=
  aeval_rename _ _ _

theorem eval_inv (h : aeval s (vat d k).fuel ≠ 0) (g : Gap d k) :
    aeval ((vat d k).values s) (inv g) = (gap s g)⁻¹ := by
  rw [inv, map_mul, eval_some, map_mul, eval_tariff, map_prod, aeval_X]
  apply mul_left_cancel₀ ((eval_fuel_ne_zero s).mp h g)
  rw [mul_inv_cancel₀ ((eval_fuel_ne_zero s).mp h g), Board.values,
    ← mul_assoc, ← mul_assoc, mul_comm (gap s g), ← test]
  simp only [eval_clear]
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ _), ← eval_fuel, mul_inv_cancel₀ h]

theorem works (h : aeval s (vat d k).fuel ≠ 0) : (vat d k).Works s where
  regular := (eval_fuel_ne_zero s).mp h
  inv := eval_inv s h
  action e w := by
    show aeval _ ((∏ I, inv (.square e I)) ^ power d.Part * rename some (num e w)) = _
    rw [map_mul, eval_some, eval_num, map_pow, map_prod]
    simp only [eval_inv s h, gap, Finset.prod_inv_distrib]
    rw [← Sample.den, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ (((eval_fuel_ne_zero s).mp h).den e))]

end Works

/-! ### Product over fabrics -/

def splice (f : d.Fiber .loom) : Gap d .square → Gap d .loom
  | .long e i => .long (f,e) i
  | .square e i => .square (f,e) i
  | .plus e => .plus (f,e)
  | .flatten e i => .flatten (f,e) i
  | .sep e i => .sep (f,e) i
  | .four _ j => .four f j

def weave (d : Dim) : d.Fiber .loom × Gap d .square ≃ Gap d .loom where
  toFun x := splice x.1 x.2
  invFun
    | .long e i => (e.1, .long e.2 i)
    | .square e i => (e.1, .square e.2 i)
    | .plus e => (e.1, .plus e.2)
    | .flatten e i => (e.1, .flatten e.2 i)
    | .sep e i => (e.1, .sep e.2 i)
    | .four f j => (f, .four () j)
  left_inv := by rintro ⟨f,g⟩; cases g <;> rfl
  right_inv := by intro g; cases g <;> rfl

omit [Quill] in
theorem test_splice [Field R] [CharZero R] (s : Sample (d.Leg .loom) R)
    (f : d.Fiber .loom) (g : Gap d .square) :
    test s (splice f g) = test (s.fiber f) g := by
  cases g <;> rfl

theorem combine [Field R] [Algebra ℝ R] [CharZero R] (s : Sample (d.Leg .loom) R) :
    aeval s (vat d .loom).fuel =
      ∏ f : d.Fiber .loom, aeval (s.fiber f) (vat d .square).fuel := by
  rw [eval_fuel s, ← (weave d).prod_comp (test s), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [eval_fuel (k := .square) (s.fiber f)]
  exact Finset.prod_congr rfl fun g _ => test_splice s f g

/-! ### Scale -/

section
omit [Quill]
variable [Field R]

def Weight (a x y : R) : Prop :=
  ∃ n : ℕ, y = a^n * x

namespace Weight
variable {a x y : R}

theorem refl (a x : R) : Weight a x x :=
  ⟨0, by rw [pow_zero, one_mul]⟩

theorem mul (h : Weight a x y) {x' y'} (h' : Weight a x' y') :
    Weight a (x * x') (y * y') := by
  obtain ⟨p,rfl⟩ := h
  obtain ⟨q,rfl⟩ := h'
  exact ⟨p+q, by rw [pow_add, mul_mul_mul_comm]⟩

theorem pow (h : Weight a x y) (n : ℕ) : Weight a (x^n) (y^n) := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p*n, by rw [pow_mul, mul_pow]⟩

theorem prod [Fintype L] {f g : L → R} (h : ∀ i, Weight a (f i) (g i)) :
    Weight a (∏ i, f i) (∏ i, g i) := by
  choose n e using h
  refine ⟨∑ i, n i, ?_⟩
  simp only [e, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Weight

variable [CharZero R] [Tree.Theory] (s : Sample (d.Leg k) R) (a : R)

omit [Tree.Theory] in
theorem weight_tariff (g : Gap d k) : Weight a (tariff s g) (tariff (s.scale a) g) := by
  have H (e : d.Edge k) :
      Weight a (s.edge e).den ((s.scale a).edge e).den :=
    ⟨2 * Fintype.card (Subset₂ d.Part),
      by rw [pow_mul, Sample.scale_edge, Sample.scale_den]⟩
  cases g with
  | plus e => exact (H e).pow _
  | flatten e _ => exact ((H e).pow _).pow _
  | _ => exact .refl _ _

theorem weight_gap (ha : a ≠ 0) (g : Gap d k) :
    Weight a (gap s g) (gap (s.scale a) g) := by
  cases g with
  | long e I =>
    exact ⟨1, by rw [pow_one]; exact (s.edge e).scale_long a I.val⟩
  | square e I => exact ⟨2, (s.edge e).scale_square a I.val⟩
  | plus e => exact ⟨2, (s.edge e).scale_action a ha 0⟩
  | flatten e i =>
    refine ⟨2*2, ?_⟩
    rw [gap, gap, pow_mul, Sample.scale_edge]
    exact map_flat_det (RingHom.id R) ((s.edge e).scale_action a ha) i
  | _ => exact .refl _ _

end
end Oil

open Oil in
/-- Implementation of the regular denominators by a product of tests. -/
public opaque makeBoards [Quill] [Tree.Theory] : Boards := {
  board := vat
  works := works
  fires s := (eval_fuel_ne_zero s).mpr
  combine := combine
  scale s _ a ha := by
    rw [eval_fuel, eval_fuel]
    exact Weight.prod (fun g => (weight_tariff s a g).mul (weight_gap s a ha g))
}

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.makeBoards

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
