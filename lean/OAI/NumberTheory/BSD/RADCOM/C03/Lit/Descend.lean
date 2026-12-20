module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LocalOps
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Retract

/-! # Descent of local matrix solutions

Fix one finite place of F and an extension v of its absolute value.
`Press` acts on D-indexed matrices to retract them to F. Given any
finite set of constraints involving sums and multiplications with
matrices over F, one can choose such a press preserving all the Low(v)
bounds in sight.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Mold
open Filter Budget

variable {F : NF} {X Y Z T : Mold}

structure Press (F : NF) where
  r : ℕ → KB →ₗ[F] KB
  mem (D x) : r D x ∈ F
  one (D) : r D 1 = 1

namespace Press

variable (P : Press F)

lemma mul (D : ℕ) {x : KB} (hx : x ∈ F) (y : KB) : P.r D (x*y) = x * P.r D y :=
  (P.r D).map_smul (⟨x,hx⟩ : F) y

lemma mul' (D : ℕ) (x : KB) {y : KB} (hy : y ∈ F) : P.r D (x*y) = P.r D x * y := by
  rw [mul_comm, P.mul D hy, mul_comm]

lemma eq (D : ℕ) {x : KB} (hx : x ∈ F) : P.r D x = x := by
  simpa [P.one] using P.mul D hx 1

def run : X.Mat Y →+ X.Mat Y where
  toFun A D := (A D).map (P.r D)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma run_apply (A : X.Mat Y) (D i j) : P.run A D i j = P.r D (A D i j) := rfl

lemma based (A : X.Mat Y) : Based F (entries (P.run A)) :=
  based_nf.mpr (Eventually.of_forall fun D =>
    entries_subset.mpr fun _ _ => P.mem D _)

lemma fix {A : X.Mat Y} (ha : Based F (entries A)) : P.run A ≈ₘ A := by
  filter_upwards [ha.eventually_mem] with D h
  ext i j
  exact P.eq D (h (entry_mem A i j))

lemma left {A : X.Mat Y} (ha : Based F (entries A)) (B : Z.Mat X) :
    P.run (A ⊚ₘ B) ≈ₘ A ⊚ₘ P.run B := by
  filter_upwards [ha.eventually_mem] with D h
  ext i j
  simp only [run_apply, Mat.comp_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => P.mul D (h (entry_mem A i k)) _

lemma right (A : X.Mat Y) {B : Z.Mat X} (hb : Based F (entries B)) :
    P.run (A ⊚ₘ B) ≈ₘ P.run A ⊚ₘ B := by
  filter_upwards [hb.eventually_mem] with D h
  ext i j
  simp only [run_apply, Mat.comp_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => P.mul' D _ (h (entry_mem B k j))

variable {p : Nat.Primes} {v w : Abs (some p)}

def choose (F : NF) (v : Abs (some p)) (s : ℕ → Finset KB) : Press F where
  r D := (F.retract v (s D)).choose
  mem D := (F.retract v (s D)).choose_spec.1
  one D := (F.retract v (s D)).choose_spec.2.1

def system (F : NF) (v : Abs (some p)) : Filter (Press F) :=
  Filter.map (choose F v) atTop

instance : (system F v).NeBot := by
  classical
  unfold system
  infer_instance

lemma low {c : ℝ} {A : X.Mat Y} (h : Low v c (entries A)) :
    ∀ᶠ P in system F v, Low v c (entries (P.run A)) := by
  classical
  apply eventually_map.mpr
  filter_upwards [eventually_ge_atTop (fun D => (entries_finite A D).toFinset)] with s hs
  intro ε he
  filter_upwards [h ε he] with D hd
  rintro _ ⟨i,j,rfl⟩
  exact ((F.retract v (s D)).choose_spec.2.2 (A D i j)
    (hs D (((entries_finite A D).mem_toFinset).mpr (entry_mem A i j)))).trans (hd _ (entry_mem A i j))

/-- Projected descent, also sandwiching to respect projectors. -/
def down : X.Mat Y →+ X.Mat Y where
  toFun A := (P.run A).sandwich
  map_zero' := by simp [Mat.sandwich]
  map_add' := by simp [Mat.sandwich_add]

lemma good (A : X.Mat Y) (hx : X.Good F) (hy : Y.Good F) (e : X.grade = Y.grade) :
    (P.down A).Good F :=
  Mat.good_sandwich hx hy e (P.based A)

lemma down_fix {A : X.Mat Y} (ha : A.Good F) : P.down A ≈ₘ A :=
  (((P.fix ha.based).whiskerRight _).whiskerLeft _).trans ha.sandwich

lemma down_left {A : X.Mat Y} (ha : A.Good F) (B : Z.Mat X) :
    P.down (A ⊚ₘ B) ≈ₘ A ⊚ₘ P.down B := by
  change (P.run _).sandwich ≈ₘ A ⊚ₘ (P.run B).sandwich
  unfold Mat.sandwich
  apply (((P.left ha.based B).whiskerRight _).whiskerLeft _).trans
  rw [Mat.comp_assoc, ← Mat.comp_assoc Y.id, ← Mat.comp_assoc A]
  exact (ha.id_comp.trans ha.comp_id.symm).whiskerRight _

lemma down_right (A : X.Mat Y) {B : Z.Mat X} (hb : B.Good F) :
    P.down (A ⊚ₘ B) ≈ₘ P.down A ⊚ₘ B := by
  change (P.run _).sandwich ≈ₘ (P.run A).sandwich ⊚ₘ B
  unfold Mat.sandwich
  apply (((P.right A hb.based).whiskerRight _).whiskerLeft _).trans
  simp only [Mat.comp_assoc]
  exact ((hb.comp_id.trans hb.id_comp.symm).whiskerLeft _).whiskerLeft _

lemma down_local {c : ℝ} {A : X.Mat Y} (hx : X.Good F) (hy : Y.Good F)
    (e : X.grade = Y.grade) (h : Low v c (entries A)) :
    ∀ᶠ P in system F v, (P.down A).Local (v.restr F).zone c := by
  filter_upwards [low (F := F) h] with P hp
  refine ⟨(P.good A hx hy e).mono le_top, fun w hw => Mat.low_sandwich hx hy ?_⟩
  exact hp.same (P.based A) (AV.mem_zone.mp hw).symm

end Press
end OAI.NumberTheory.BSD.RADCOM.Mold
