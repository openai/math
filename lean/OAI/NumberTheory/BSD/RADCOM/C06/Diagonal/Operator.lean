module
public import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Limit

/-!
# Operators on the frozen limit

Homogeneous operations, with admissible degree, form a monoid.
The wall families give commuting operators. Cheap walls become units,
so we extend them to negative thickness. Applying the program of
cheap directions gives `correct`: isomorphisms of correction degree
(right minus left), additive in the right-hand marker grade,
commuting with walls and more generally with anything that commutes
with walls.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Batch

open Sheet Sheet.Arr

variable {g : Chart} {p : Finset ℕ} {C : Sheet} [C.Length] {W : ℕ → WallRep C ℤ}
    [UPTheory] (B : Batch g p W) (U : Ultrafilter ℕ)

/-- Operator with admissible degree. Values off admissible inputs are
irrelevant; canonically set them to an identity arrow. -/
structure Op where
  degree : Widths
  ok : g.Good p degree
  run : Widths → (Limit U C).Arr
  on {X} : g.Good p X → run X :ₒ B.obj U X ⟶ B.obj U (X + degree)
  null {X} : ¬ g.Good p X → run X = (0 : (Limit U C).Ob).id

namespace Op
variable {B U} {X : Widths}

open scoped Classical in
def build (d : Widths) (ok : g.Good p d) (f : Widths → (Limit U C).Arr)
    (on : ∀ ⦃X⦄, g.Good p X → f X :ₒ B.obj U X ⟶ B.obj U (X + d)) :
    B.Op U where
  degree := d
  ok := ok
  run X := if g.Good p X then f X else (0 : (Limit U C).Ob).id
  on hx := by rw [ite_eq_left hx]; exact on hx
  null hx := ite_eq_right hx

theorem run_build {d ok f on} (hx : g.Good p X) :
    (build d ok f on : B.Op U).run X = f X := ite_eq_left hx

theorem ext {a b : B.Op U} (hd : a.degree = b.degree)
    (h : ∀ ⦃X⦄, g.Good p X → a.run X = b.run X) : a = b := by
  have : a.run = b.run := by
    funext X
    by_cases hx : g.Good p X
    · exact h hx
    · rw [a.null hx, b.null hx]
  cases a; cases b; cases hd; cases this; rfl

instance : One (B.Op U) :=
  ⟨build 0 .zero (fun X => (B.obj U X).id) (by intros; rw [add_zero]; wt)⟩

@[simp] theorem degree_one : (1 : B.Op U).degree = 0 := rfl

theorem run_one (hx : g.Good p X) : (1 : B.Op U).run X = (B.obj U X).id :=
  run_build hx

instance : Mul (B.Op U) where
  mul a b :=
    { degree := b.degree + a.degree
      ok := b.ok.add a.ok
      run := fun X => a.run (X + b.degree) ⊚ b.run X
      on := fun hx => by
        rw [← add_assoc]
        exact (a.on (hx.add b.ok)).comp (b.on hx)
      null := fun {X} hx => by
        have h : ¬ g.Good p (X + b.degree) := fun h =>
          hx (by simpa using h.add b.ok.neg)
        rw [a.null h, b.null hx]
        exact comp_id (by wt) }

theorem degree_mul (a b : B.Op U) : (a * b).degree = a.degree + b.degree := add_comm ..

theorem run_mul (a b : B.Op U) (X) :
    (a * b).run X = a.run (X + b.degree) ⊚ b.run X := rfl

instance : Monoid (B.Op U) where
  one_mul a := ext (add_zero _) fun _ hx => by
    rw [run_mul, run_one (hx.add a.ok), id_comp (a.on hx).tgt]
  mul_one a := ext (zero_add _) fun _ hx => by
    rw [run_mul, degree_one, add_zero, run_one hx, comp_id (a.on hx).src]
  mul_assoc a b c := ext (add_assoc c.degree b.degree a.degree).symm fun X _ => by
    simp only [run_mul]
    rw [degree_mul, add_comm b.degree c.degree, comp_assoc, add_assoc]

/-- Unit criterion in the direction used for inexpensive wall steps. -/
def toUnit (a : B.Op U) (h : ∀ ⦃X⦄, g.Good p X → (a.run X).Iso) : (B.Op U)ˣ := by
  let f (X) := (a.run (X + -a.degree)).inv
  let b : B.Op U := build _ a.ok.neg f (by
    intro X hx
    have t := a.on (hx.add a.ok.neg)
    rw [neg_add_cancel_right] at t
    unfold f; wt)
  have r {X} (hx : g.Good p X) : b.run X = (a.run (X + -a.degree)).inv :=
    run_build hx
  have d : b.degree = -a.degree := rfl
  refine ⟨a, b, ext (neg_add_cancel a.degree) (fun X hx => ?_),
    ext (add_neg_cancel a.degree) (fun X hx => ?_)⟩
  · have hv := hx.add a.ok.neg
    rw [run_mul, r hx, d, (h hv).comp_inv, (a.on hv).tgt, run_one hx]
    simp
  · rw [run_mul, r (hx.add a.ok)]
    simp only [add_neg_cancel_right, run_one hx, (h hx).inv_comp, (a.on hx).src]

theorem degree_inv (a : (B.Op U)ˣ) :
    (↑a⁻¹ : B.Op U).degree = -(a : B.Op U).degree :=
  eq_neg_of_add_eq_zero_left (by rw [← degree_mul, Units.inv_mul, degree_one])

theorem post_inv (a : (B.Op U)ˣ) (hx : g.Good p X) :
    (↑a⁻¹ : B.Op U).run (X + (a : B.Op U).degree) ⊚ (a : B.Op U).run X =
      (B.obj U X).id := by
  rw [← run_mul, Units.inv_mul, run_one hx]

theorem unit_run (a : (B.Op U)ˣ) (hx : g.Good p X) :
    ((a : B.Op U).run X).Iso := by
  have e := post_inv (a⁻¹) (hx.add (a : B.Op U).ok)
  rw [degree_inv, add_neg_cancel_right, inv_inv] at e
  have t := (a : B.Op U).on hx
  exact ⟨mono_of_left_inv (by rw [t.src]; exact post_inv a hx),
    epi_of_right_inv (by rw [t.tgt]; exact e)⟩

end Op

def stepWidth (v : ℕ → Wall ℤ) : Widths := fun i => (v i).wt

structure Admitted (g : Chart) (p : Finset ℕ) (v : ℕ → Wall ℤ) : Prop where
  step (i) : (g.dom p).Step (v i)
  good : g.Good p (stepWidth v)

variable {v w : ℕ → Wall ℤ} {X : Widths}

omit [UPTheory] in
theorem Admitted.mono {p'} (hv : Admitted g p v) (h : p ⊆ p') :
    Admitted g p' v :=
  ⟨fun i => (hv.step i).mono (Finset.union_subset_union_right h), hv.good.mono h⟩

def wall (hv : Admitted g p v) : B.Op U :=
  Op.build (stepWidth v) hv.good (fun X => UP.arr U fun i => (B.D i).d (v i) (X i))
    fun _ hx => UP.arr_on (.of_forall fun i => (B.frozen i).laws.on (hx.ok i) (hv.step i))

theorem degree_wall (hv : Admitted g p v) :
    (B.wall U hv).degree = stepWidth v := rfl

theorem run_wall (hv : Admitted g p v) (hx : g.Good p X) :
    (B.wall U hv).run X = UP.arr U (fun i => (B.D i).d (v i) (X i)) :=
  Op.run_build hx

variable [FreeUl U]

omit [UPTheory] in
theorem fits_wall (hv : Admitted g p v) (hx : g.Good p X) :
    UP.FitsArr U (fun i => (B.D i).d (v i) (X i)) :=
  .of_on (B.fits U hx) (B.fits U (hx.add hv.good)) (.of_forall fun i =>
    (B.frozen i).laws.on (hx.ok i) (hv.step i))

theorem commute_wall (hv : Admitted g p v) (hw : Admitted g p w) :
    Commute (B.wall U hv) (B.wall U hw) := by
  apply Op.ext
  · rw [Op.degree_mul, Op.degree_mul, add_comm]
  intro X hx
  have l := hx.add hw.good
  have r := hx.add hv.good
  rw [Op.run_mul, Op.run_mul, degree_wall, degree_wall,
    B.run_wall U hv l, B.run_wall U hw hx, B.run_wall U hw r, B.run_wall U hv hx,
    ← UP.arr_comp (B.fits_wall U hv l) (B.fits_wall U hw hx),
    ← UP.arr_comp (B.fits_wall U hw r) (B.fits_wall U hv hx)]
  exact UP.arr_congr (.of_forall fun i =>
    (B.frozen i).laws.comm (hx.ok i) (hw.step i) (hv.step i))

include B in
omit [UPTheory] in
theorem admitted_leg (a : Leg g) {t : ℚ} (ht : 0 ≤ t) :
    Admitted g p (a.wall t) :=
  ⟨a.step B.scope ht, a.good B.scope t⟩

section Correction
variable [C.Ranked] [WallRayTheory]

/-- Wall action along a cheap direction. It is a unit. -/
def positive (a : Leg g) (t : ℚ) (ht : 0 ≤ t) : (B.Op U)ˣ :=
  (B.wall U (B.admitted_leg a ht)).toUnit (by
    intro X hx
    have hv := B.admitted_leg a ht
    have mono : ((B.wall U hv).run X).Mono := by
      rw [B.run_wall U hv hx]
      exact UP.arr_mono (B.fits_wall U hv hx)
        (.of_forall fun i => B.mono a ht i (hx.ok i))
    apply mono.iso_of_le
    have on := (B.wall U hv).on hx
    obtain ⟨_,e⟩ := hx.converges
    have d := e.add (a.goes t)
    rw [add_zero] at d
    rw [on.src, on.tgt, degree_wall,
      B.rank_obj U (hx.add hv.good) d, B.rank_obj U hx e])

theorem val_positive (a : Leg g) (t : ℚ) (ht : 0 ≤ t) :
    ↑(B.positive U a t ht) = B.wall U (B.admitted_leg a ht) := rfl

theorem positive_sum (a : Leg g) {t u s : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (e : t + u = s) :
    B.positive U a t ht * B.positive U a u hu = B.positive U a s hs := by
  apply Units.ext
  simp only [Units.val_mul, val_positive]
  apply Op.ext
  · rw [Op.degree_mul]
    exact (map_add a.degree t u).symm.trans (congrArg a.degree e)
  intro X hx
  have tv := B.admitted_leg a ht
  have uv := B.admitted_leg a hu
  have l := hx.add uv.good
  rw [Op.run_mul, degree_wall, B.run_wall U tv l, B.run_wall U uv hx,
    B.run_wall U _ hx, ← UP.arr_comp (B.fits_wall U tv l) (B.fits_wall U uv hx)]
  refine UP.arr_congr (.of_forall fun i => ?_)
  rw [← e, add_comm t u, a.wall_add]
  exact ((B.frozen i).laws.add (hx.ok i) (uv.step i) (tv.step i) (a.same u t i)).symm

/-- Extend to negative thicknesses. -/
def signed (a : Leg g) (t : ℚ) : (B.Op U)ˣ :=
  B.positive U a t⁺ (posPart_nonneg _) * (B.positive U a t⁻ (negPart_nonneg _))⁻¹

theorem degree_signed (a : Leg g) (t) :
    (B.signed U a t : B.Op U).degree = a.degree t := by
  rw [signed, Units.val_mul, Op.degree_mul, Op.degree_inv]
  change a.degree t⁺ + - a.degree t⁻ = a.degree t
  rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]

theorem positive_commute (a : Leg g) {t u : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Commute (B.positive U a t ht) (B.positive U a u hu) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_positive, val_positive]
  exact (B.commute_wall U _ _).eq

theorem signed_eq (a : Leg g) {t u s : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : s = t - u) :
    B.signed U a s = B.positive U a t ht * (B.positive U a u hu)⁻¹ := by
  have hp := posPart_nonneg s
  have hn := negPart_nonneg s
  apply (mul_left_inj (B.positive U a u hu)).mp
  rw [signed, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    (B.positive_commute U a hn hu).inv_left.eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  have h : s⁺ + u = t + s⁻ := by linarith [posPart_sub_negPart s]
  rw [B.positive_sum U a hp hu (add_nonneg ht hn) h,
      B.positive_sum U a ht hn (add_nonneg ht hn) rfl]

theorem signed_add (a : Leg g) (t u : ℚ) :
    B.signed U a (t + u) = B.signed U a t * B.signed U a u := by
  have htp := posPart_nonneg t
  have hup := posPart_nonneg u
  have htn := negPart_nonneg t
  have hun := negPart_nonneg u
  rw [signed_eq B U a (add_nonneg htp hup) (add_nonneg hun htn)
      (by linarith [posPart_sub_negPart t, posPart_sub_negPart u] :
        t + u = t⁺ + u⁺ - (u⁻ + t⁻)),
    ← B.positive_sum U a htp hup _ rfl, ← B.positive_sum U a hun htn _ rfl,
    mul_inv_rev, signed, signed]
  exact (B.positive_commute U a hup htn).inv_right.mul_mul_mul_comm _ _

theorem signed_zero (a : Leg g) : B.signed U a 0 = 1 :=
  (B.signed_eq U a le_rfl le_rfl (sub_self (0 : ℚ)).symm).trans (mul_inv_cancel _)

/-- Commuting with wall moves. -/
def Central (o : B.Op U) : Prop :=
  ∀ ⦃v⦄ (hv : Admitted g p v), Commute o (B.wall U hv)

theorem commute_signed {o : B.Op U} (h : B.Central U o) (a : Leg g) (t) :
    Commute o (B.signed U a t : B.Op U) := by
  rw [signed, Units.val_mul]
  apply Commute.mul_right
  · rw [val_positive]
    exact h _
  · apply Commute.units_inv_right
    rw [val_positive]
    exact h _

/-- Apply a list of cheap corrections. -/
def evalList (l : List (Leg g)) (H : HMat ℕ) : (B.Op U)ˣ :=
  (l.map fun a => B.signed U a (a.fee H)).prod

@[simp] theorem eval_nil (H) : B.evalList U [] H = 1 := rfl

theorem eval_cons (a l H) :
    B.evalList U (a :: l) H = B.signed U a (a.fee H) * B.evalList U l H := by
  simp [evalList]

theorem degree_eval (l H) :
    (B.evalList U l H : B.Op U).degree = weight l H := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eval_cons, Units.val_mul, Op.degree_mul, degree_signed, ih, weight_cons]

theorem commute_eval {o : B.Op U} (h : B.Central U o) (l H) :
    Commute o (B.evalList U l H : B.Op U) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [eval_cons, Units.val_mul]
    exact (B.commute_signed U h a _).mul_right ih

theorem central_eval (l H) : B.Central U (B.evalList U l H) :=
  fun _ hv => (B.commute_eval U (fun _ => B.commute_wall U hv) _ _).symm

theorem eval_zero (l) : B.evalList U l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eval_cons, ih, mul_one, map_zero, signed_zero]

theorem eval_add (l H K) :
    B.evalList U l (H + K) = B.evalList U l H * B.evalList U l K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    apply Units.ext
    simp only [eval_cons, ih, map_add, signed_add, Units.val_mul]
    exact (B.commute_signed U (B.central_eval U l H) a _).symm.mul_mul_mul_comm _ _

/-- Correction operator. -/
def correct (H : HMat ℕ) : B.Op U := B.evalList U g.program H

theorem correct_degree {H} (h : (WallDom.rat g.r).Valid H) :
    (B.correct U H).degree = fixed H - fixed (H.pull g.P) :=
  (B.degree_eval U _ _).trans (g.program_weight h)

theorem correct_add (H K) :
    B.correct U (H + K) = B.correct U H * B.correct U K := by
  simp only [correct, eval_add, Units.val_mul]

theorem correct_zero : B.correct U 0 = 1 := by
  simp [correct, eval_zero]

theorem commute_correct {o : B.Op U} (h : B.Central U o) (H) :
    Commute o (B.correct U H) :=
  B.commute_eval U h _ _

theorem central_correct (H) : B.Central U (B.correct U H) :=
  B.central_eval U _ _

theorem correct_iso (H) (hx : g.Good p X) : ((B.correct U H).run X).Iso :=
  Op.unit_run (B.evalList U _ _) hx

end Correction
end OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Batch
