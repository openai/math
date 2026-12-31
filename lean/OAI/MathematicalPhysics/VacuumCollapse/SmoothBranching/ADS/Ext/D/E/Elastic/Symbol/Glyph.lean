module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol.Formula
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Grading and naturality of the plane symbol

For F D5, review of the equations at symbol level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol

set_option autoImplicit false

noncomputable section

open scoped Matrix
open Place MvPolynomial

variable {d : Dim} {k : Kind} {R S : Type}

@[expose] public section

/-! ## Readback defects

At an open leg, `step` is the change in base point read from a pair of participants,
to first order in the corresponding normal variable.
-/

namespace Staff

variable [CommRing R] (h : Staff d k R)
  (e : d.Edge k) (g : Duo d) (p : d.Part) (n : Fin 2)

def pulse (i : d.Part) (m : Fin 2) : R := if p = i ∧ n = m then 1 else 0

def step : Fin 3 → R :=
  let a := h.s.edge e
  back (a.x g.1.1) (a.z g.1.1) (h.sep e g)
    (pulse p n g.1.1) (pulse p n g.1.2)

/-- Readback error of leg `i` at a point where leg `p` is open. -/
def defect (i : d.Part) (m : Fin 2) :=
  pulse p n i m - intercept ((h.s.edge e).x i) ((h.s.edge e).z i) (h.step e g p n) m

variable (y : Letters → R)

theorem read_base (t) :
    h.read e g t y p none = if t.isSome then 0 else 1 := rfl

theorem read_free :
    h.read e g none y p (some n) = ∑ j, h.step e g p n j * y (some j) := rfl

theorem read_defect (i m) :
    h.read e g (some (i,m)) y p (some n) = h.defect e g p n i m := rfl

theorem defect_only (h₁ : p ≠ g.1.1) (h₂ : p ≠ g.1.2) (i m) :
    h.defect e g p n i m = if p = i ∧ n = m then 1 else 0 := by
  have : h.step e g p n = 0 := by
    funext j
    fin_cases j <;> simp [step, pulse, back, h₁, h₂]
  rw [defect, pulse, this]
  fin_cases m <;> simp [intercept]

end Staff

/-! ## Naturality -/

variable {F : Type} [FunLike F R S]

/-- Presentation of a staff under coefficient mapping. -/
structure Copies (f : F) (h : Staff d k R) (s : Staff d k S) : Prop where
  maps : Maps f h.s s.s
  action (e w) : f (h.action e w) = s.action e w
  sep (e g) : f (h.sep e g) = s.sep e g
  i : f h.I = s.I

theorem Staff.copies (h : Staff d k R) (f : F) :
    Copies f h (h.map f) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

open Staff

variable [CommRing R] [CommRing S] [RingHomClass F R S]
  {h : Staff d k R} {s : Staff d k S}

theorem map_pulse (f : F) (p : d.Part) (n : Fin 2) (i m) :
    f (pulse p n i m) = pulse p n i m := by
  simp [pulse, apply_ite f]

theorem map_pass (f : F) (stress u v i j) :
    f (pass stress u v i j) = pass stress u v i j := by
  cases stress <;> simp [pass, Matrix.single_apply, apply_ite f]

theorem map_unit [Algebra ℚ R] [Algebra ℚ S] (f : F) (u v i j) :
    f (unit u v i j) = unit u v i j := by
  simp [unit, Matrix.single_apply, EE.map_half, apply_ite f]

namespace Copies

variable {f : F} (c : Copies f h s)
include c

omit [CommRing R] [CommRing S] [RingHomClass F R S] in
theorem maps_edge (e : d.Edge k) :
    Maps f (h.s.edge e) (s.s.edge e) :=
  c.maps.along _

theorem step (e g p n j) :
    f (h.step e g p n j) = s.step e g p n j := by
  fin_cases j <;>
    simp [Staff.step, back, map_pulse, (c.maps_edge e).x, (c.maps_edge e).z, c.sep]

theorem defect (e g p n i m) :
    f (h.defect e g p n i m) = s.defect e g p n i m := by
  fin_cases m <;>
    simp [Staff.defect, intercept, map_pulse, c.step, (c.maps_edge e).x, (c.maps_edge e).z]

theorem flatten (e w p a b) :
    f (h.flatten e w p a b) = s.flatten e w p a b := by
  simp only [Staff.flatten, apply_ite f, c.action, map_zero]

variable {y : Letters → R} {z : Letters → S} (hy : ∀ i, f (y i) = z i)
include hy

theorem read (e g t p n) :
    f (h.read e g t y p n) = s.read e g t z p n := by
  cases n with
  | none => simp [read_base, apply_ite f]
  | some n =>
    rcases t with _|⟨i,m⟩
    · simp [read_free, c.step, hy]
    · rw [read_defect, c.defect, read_defect]

theorem covector (a) :
    f (h.covector y a) = s.covector z a := by
  cases a using Fin.cases <;> simp [Staff.covector, hy, c.i]

variable [Algebra ℚ R] [Algebra ℚ S]

theorem symbol (u v i j) :
    f (EE.symbol eta eta (h.covector y) (unit u v) i j) =
      EE.symbol eta eta (s.covector z) (unit u v) i j :=
  (EE.Rel.graph f).symbol (p := 0) (q := 0) (r := 0)
    (map_eta f) (map_eta f) (c.covector hy) (map_unit f u v) i j

theorem entry (stress r q) :
    f (h.entry stress y r q) = s.entry stress z r q := by
  cases r <;> cases q <;>
    simp [Staff.entry, apply_ite f, c.flatten, c.read hy, c.maps.w, c.maps.k,
      c.covector hy, c.i, c.symbol hy, map_pass, dotProduct, map_ofNat]

end Copies
end

@[expose] public section

/-! ## Coefficient and letter substitutions -/

variable [Boards]

theorem eval_matrix [CommRing R] [Algebra ℚ R] (f : PlaneRing d k →+* R)
    {h : Staff d k R} (c : Copies f (staff d k) h)
    (stress : Bool) (y : Letters → R) (i j) :
    eval₂Hom f y (matrix d k stress i j) = h.entry stress y i j := by
  have c' : Copies (eval₂Hom f y) ((staff d k).map C) h := {
    maps := fun _ => (eval₂Hom_C ..).trans (c.maps _)
    sep := fun _ _ => (eval₂Hom_C ..).trans (c.sep _ _)
    action := fun _ _ => (eval₂Hom_C ..).trans (c.action _ _)
    i := (eval₂Hom_C ..).trans c.i
  }
  have hy : ∀ j, eval₂Hom f y (X j) = y j := by simp
  exact c'.entry hy stress i j

section
variable [Field R] [CharZero R] [CommRing S] [Algebra ℂ S]
variable (s : Sample (d.Leg k) R) (f : R →+* S)

/-- Staff of evaluated symbols at the given sample, with coefficients
sent into the target ring. -/
def observe : Staff d k S where
  s := f ∘ s
  action e := f ∘ (s.edge e).action
  sep e g := f ((gap s (.sep e g))⁻¹)
  I := algebraMap ℂ S Complex.I

variable [Algebra ℝ R]

/-- Evaluation into the observed staff by mapping the sample values,
including the fuel variable. -/
theorem observe_copies (hs : aeval s (board d k).fuel ≠ 0)
    (hf : ∀ x, algebraMap ℂ S (algebraMap ℝ ℂ x) = f (algebraMap ℝ R x)) :
    Copies (aeval (f ∘ (board d k).values s)).toRingHom (staff d k) (observe s f) := by
  have e (p : MvPolynomial (Slot d k) ℝ) :
      aeval (f ∘ (board d k).values s) (map (algebraMap ℝ ℂ) p) =
        f (aeval ((board d k).values s) p) := by
    induction p using MvPolynomial.induction_on with
    | C => rw [map_C, aeval_C, aeval_C, hf]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [hp]
  have h := Boards.works s hs
  exact {
    maps := fun _ => aeval_X _ _
    action := fun v w => (e _).trans (congrArg f (h.action v w))
    sep := fun v g => (e _).trans (congrArg f (h.inv (.sep v g)))
    i := aeval_C _ _
  }

end

def witness (s : Sample (d.Leg k) ℝ) : Staff d k ℂ :=
  observe s (algebraMap ℝ ℂ)

theorem eval_ref (s : Sample (d.Leg k) ℝ) (hs : aeval s (board d k).fuel ≠ 0)
    (stress y i j) :
    eval₂Hom (subst s).toRingHom y (matrix d k stress i j) =
      (witness s).entry stress y i j :=
  eval_matrix _ (observe_copies s _ hs (fun _ => rfl)) stress y i j

end

/-! ## Grading

Read F relative to stress (`rowGrade - 2`).
The cushions and skew stress columns are order zero.
The axial variable is included with degree one.
-/

@[expose] public section

def rowGrade : Row d k → ℕ
  | .miss _ _ _ none => 3
  | .miss _ _ _ (some _) => 4
  | .stress _ _ => 2

def colGrade : Col d k → ℕ
  | .miss _ _ _ none => 2
  | .miss _ _ _ (some _) => 3
  | .joint _ _ _ none => 3
  | .joint _ _ _ (some _) => 4
  | .cushion _ => 3
  | .metric _ _ => 0
  | .pass _ _ => 2

end

namespace Grade

variable [CommRing R]

abbrev P (R : Type) [CommRing R] := MvPolynomial Letters R

abbrev V (n : ℕ) (v : Fin 4 → P R) :=
  ∀ i, (v i).IsHomogeneous n

abbrev M (n : ℕ) (A : Matrix (Fin 4) (Fin 4) (P R)) :=
  ∀ i j, (A i j).IsHomogeneous n

theorem const {x : R} {y : P R} (h : C x = y) : y.IsHomogeneous 0 :=
  h ▸ isHomogeneous_C Letters x

variable {m n : ℕ} {v w : Fin 4 → P R} {A B : Matrix (Fin 4) (Fin 4) (P R)}

theorem dot (hv : V m v) (hw : V n w) : (v ⬝ᵥ w).IsHomogeneous (m+n) :=
  .sum _ _ _ (fun i _ => (hv i).mul (hw i))

theorem matVec (ha : M m A) (hv : V n v) : V (m+n) (A *ᵥ v) :=
  fun i => dot (ha i) hv

theorem matMat (ha : M m A) (hb : M n B) : M (m+n) (A * B) :=
  fun i j => dot (ha i) (v := A i) (w := fun k => B k j) (fun k => hb k j)

variable [Algebra ℚ R]

theorem halfPair (ha : M 0 A) (hb : M n B) :
    (EE.half * EE.pair A B).IsHomogeneous n := by
  have h : (EE.pair A B).IsHomogeneous (0+n) :=
    .sum _ _ _ fun i _ => .sum _ _ _ fun j _ => (ha i j).mul (hb i j)
  simpa only [zero_add] using (const (EE.map_half C)).mul h

theorem symbol (ha : M 0 A) (hv : V 1 v) (hb : M 0 B) :
    M 2 (EE.symbol A A v B) := by
  have hg : V 1 (EE.gaugeSymbol A v B) :=
    fun i => (matVec hb (matVec ha hv) i).sub ((halfPair ha hb).mul (hv i))
  have hr : M 2 (EE.ricciSymbol A v B) := fun i j =>
    ((dot hv (matVec ha hv)).mul (hb i j)).sub
      (((hv i).mul (hg j)).add ((hg i).mul (hv j)))
  have hrev : M 2 (EE.rev A A (EE.ricciSymbol A v B)) :=
    fun i j => (hr i j).sub ((halfPair ha hr).mul (ha i j))
  exact matMat (matMat ha hrev) ha

variable {h : Staff d k R} {s : Staff d k (P R)}

theorem entry (c : Copies C h s)
    (stress : Bool) (r : Row d k) (q : Col d k)
    (p : P R) (hp : p.IsHomogeneous (colGrade q)) :
    (s.entry stress X r q * p).IsHomogeneous (rowGrade r) := by
  have hi := const c.i
  have hw i := const (c.maps.w i)
  have hk i : V 0 (s.s.k i) := fun _ => const (c.maps.k _ _)
  have hc : V 1 (s.covector X) := by
    intro a
    cases a using Fin.cases with
    | zero =>
      rw [Staff.covector, Fin.cons_zero]
      exact hi.mul (isHomogeneous_X _ _)
    | succ a =>
      rw [Staff.covector, Fin.cons_succ]
      exact isHomogeneous_X _ _
  have hzero n : (0 * p).IsHomogeneous n :=
    by rw [zero_mul]; exact isHomogeneous_zero ..
  cases r with
  | miss i a b m =>
    cases q with
    | miss =>
      rw [Staff.entry]; split
      next e =>
        rcases e with ⟨rfl,rfl,rfl,rfl⟩
        have h4 : (4 : P R).IsHomogeneous 0 := const (map_ofNat C 4)
        have h := ((((h4.mul hi).mul (hw i)).mul (dot hc (hk i))).mul hp)
        cases m <;> exact h
      · exact hzero _
    | joint e w g t =>
      rw [Staff.entry]; split
      · have hf := const (c.flatten e w (d.part i) a b)
        cases m with
        | none =>
          rcases t with _|⟨j,l⟩
          · rw [Staff.read_base, ite_eq_right (by simp), mul_one]
            exact hf.mul hp
          · rw [Staff.read_base, ite_eq_left (by rfl), mul_zero]
            exact hzero _
        | some n =>
          rcases t with _|⟨j,l⟩
          · have hr : (s.read e g none X (d.part i) (some n)).IsHomogeneous 1 := by
              rw [Staff.read_free]
              exact .sum _ _ _ fun u _ =>
                (const (c.step e g _ _ u)).mul (isHomogeneous_X _ _)
            exact (hf.mul hr).mul hp
          · rw [Staff.read_defect]
            exact (hf.mul (const (c.defect ..))).mul hp
      · exact hzero _
    | cushion =>
      rw [Staff.entry]; split
      next e =>
        rw [one_mul, e.2.2.2.2]
        exact hp
      · exact hzero _
    | metric | pass => exact hzero _
  | stress u v =>
    cases q with
    | miss i a b m =>
      rw [Staff.entry]; split
      next e =>
        rcases e with ⟨_,_,rfl⟩
        have h2 : (2 : P R).IsHomogeneous 0 := const (map_ofNat C 2)
        rw [sq]
        exact (((h2.neg.mul ((hw i).mul (hw i))).mul (hk i u)).mul (hk i v)).mul hp
      · exact hzero _
    | metric =>
      rw [Staff.entry]; split
      · exact (symbol (fun _ _ => const (map_eta ..)) hc
          (fun _ _ => const (map_unit ..)) u v).neg.mul hp
      · exact hzero _
    | pass =>
      rw [Staff.entry]
      exact (const (map_pass ..)).mul hp
    | joint | cushion => exact hzero _

end Grade

public theorem graded [Boards]
    (stress : Bool) (i : Row d k) (j : Col d k) (u : Letters) :
    (matrix d k stress i j * X u ^ colGrade j).IsHomogeneous (rowGrade i) :=
  Grade.entry ((staff d k).copies C) stress i j _ (isHomogeneous_X_pow u _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Symbol
