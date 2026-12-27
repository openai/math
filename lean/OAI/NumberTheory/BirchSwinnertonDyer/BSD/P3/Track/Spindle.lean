module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Entrywise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Palette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BaseCore

/-!
# Coefficient ring for the refined scalar extension

The ring of coherent towers. We use a version where composition from
global to tower to level agrees definitionally with the level map;
useful for reading off the projective matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P3.Track

open P2 Refinement SharedCat Log

abbrev Wheel (R : Realization) (c : Nat.Primes) (n : ℕ) := End (R.Wmod (c.val ^ n))

variable (R : Realization) (c : Nat.Primes)

def spindle : Subring (∀ n, Wheel R c n) where
  carrier := {x | ∀ ⦃m n⦄ (h : m ≤ n), R.red (pow_dvd_pow _ h) (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  one_mem' _ _ _ := map_one _
  add_mem' hx hy _ _ h := (map_add ..).trans (congrArg₂ _ (hx h) (hy h))
  mul_mem' hx hy _ _ h := (map_mul ..).trans (congrArg₂ _ (hx h) (hy h))
  neg_mem' hx _ _ h := (map_neg ..).trans (congrArg _ (hx h))

abbrev Silk := ↥(spindle R c)

@[instance_reducible]
def bob (n : ℕ) : PlotHom (Plot.any (Silk R c)) (R.plotMod (c.val ^ n)) :=
  .toAny ((Pi.evalRingHom _ n).comp (spindle R c).subtype) _

@[instance_reducible]
def spin : PlotHom R.plot (Plot.any (Silk R c)) :=
  .toAny ((RingHom.pi (fun n => R.reduce (c.val ^ n))).codRestrict (spindle R c)
    fun x _ _ _ => R.red_reduce _ x) _

abbrev pick (n : ℕ) := Raw.baseChange (bob R c n).f

theorem bob_spin (n : ℕ) : (spin R c).trans (bob R c n) = R.reduceHom _ :=
  PlotHom.ext rfl

theorem same_bob {m n : ℕ} (h : m ≤ n) :
    (bob R c n).trans (R.redHom (pow_dvd_pow _ h)) = bob R c m :=
  PlotHom.ext (RingHom.ext fun x => x.property h)

theorem silk_ext {x y : Silk R c} (h : ∀ n, (bob R c n).f x = (bob R c n).f y) : x = y :=
  Subtype.ext (funext h)

variable {X Y : Raw (Silk R c)}

theorem pick_ext {f g : X ⟶ Y} (h : ∀ n, (pick R c n).map f = (pick R c n).map g) : f = g := by
  apply Proj.Hom.ext_matrix
  apply Matrix.ext
  exact fun i j => silk_ext R c fun n => congrArg (fun t => t.matrix i j) (h n)

theorem pick_sent (f : X ⟶ Y) {m n : ℕ} (h : m ≤ n) :
    Raw.Sent (R.red (pow_dvd_pow c.val h))
      ((pick R c n).map f) ((pick R c m).map f) := by
  refine ⟨rfl,rfl,heq_of_eq (Matrix.ext fun i j => ?_)⟩
  exact (f.matrix i j).property h

theorem pick_id_sent (X : Raw (Silk R c)) {m n : ℕ} (h : m ≤ n) :
    Raw.Sent (R.red (pow_dvd_pow c.val h))
      (𝟙 ((pick R c n).obj X)) (𝟙 ((pick R c m).obj X)) := by
  simpa using pick_sent R c (𝟙 X) h

theorem silk_matrix {i j : Shape} (A B : Matrix i j (Silk R c))
    (h : ∀ n, A.map (bob R c n).f = B.map (bob R c n).f) : A = B :=
  Matrix.ext fun i j => silk_ext R c fun n => Matrix.ext_iff.mpr (h n) i j

def lace (f : ∀ n, (pick R c n).obj X ⟶ (pick R c n).obj Y)
    (sent : ∀ ⦃m n⦄ (h : m ≤ n), Raw.Sent (R.red (pow_dvd_pow c.val h)) (f n) (f m)) :
    X ⟶ Y := by
  let A : Matrix Y.shape X.shape (Silk R c) := Matrix.of fun i j =>
    ⟨fun n => (f n).matrix i j, fun _ _ h => Matrix.ext_iff.mpr (sent h).matrix.eq i j⟩
  refine Raw.hom A (silk_matrix R c _ _ (fun n => ?_)) (silk_matrix R c _ _ (fun n => ?_))
  · rw [Matrix.map_mul]
    exact (f n).right_matrix
  · rw [Matrix.map_mul]
    exact (f n).left_matrix

@[simp]
theorem pick_lace (f : ∀ n, (pick R c n).obj X ⟶ (pick R c n).obj Y) (sent) (n) :
    (pick R c n).map (lace R c f sent) = f n :=
  Proj.Hom.ext_matrix rfl

theorem pick_iso (f : X ⟶ Y) (h : ∀ n, IsIso ((pick R c n).map f)) : IsIso f := by
  refine ⟨lace R c (fun n => inv ((pick R c n).map f))
    (fun _ _ h => Raw.Sent.inv_sent (pick_id_sent R c X h) (pick_id_sent R c Y h)
      (pick_sent R c f h)), ?_, ?_⟩ <;>
    apply pick_ext R c <;> simp

variable {R c}

def stacked {A : Type*} (P : ∀ n, Log.Support A (Wheel R c n)) :
    Log.Support A (Silk R c) where
  atSet s := ⨅ n, (P n s).comap (bob R c n).f
  mono _ _ h := iInf_mono fun n x hx => (P n).mono h (x := (bob R c n).f x) hx
  commute h x hx y hy := silk_ext R c fun n =>
    ((P n).commute h ((bob R c n).f x) (Subring.mem_iInf.mp hx n)
      ((bob R c n).f y) (Subring.mem_iInf.mp hy n)).eq

def rich (R : Realization) (c : Nat.Primes) : Log.Support ℝ (Silk R c) :=
  stacked (fun n => R.paletteMod (c.val ^ n))

theorem spin_support (R : Realization) (c : Nat.Primes) :
    (spin R c).Supported R.palette (rich R c) :=
  fun s _ h => Subring.mem_iInf.mpr fun n => R.reduceHom_supported (c.val ^ n) s _ h

variable [R.World] {p : Nat.Primes} {z : ℝ} (M : Refinement R z c p)

def richer : Log.Support (Axis z) (Silk R c) :=
  stacked M.palettePlus

theorem rich_gain (s) :
    rich R c (incl z '' s) ≤ richer M s :=
  iInf_mono fun n x hx => M.le_plus n s (x := (bob R c n).f x) hx

theorem rich_pay (n) :
    (bob R c n).Supported (richer M) (M.palettePlus n) :=
  fun _ _ h => Subring.mem_iInf.mp h n

theorem rich_over (s) (f : X ⟶ Y) (h : ∀ n, ((pick R c n).map f).over (M.palettePlus n s)) :
    f.over (richer M s) :=
  fun i j => Subring.mem_iInf.mpr fun n => h n i j

theorem rich_mem {s x} :
    x ∈ richer M s ↔ ∀ n, (bob R c n).f x ∈ M.palettePlus n s :=
  Subring.mem_iInf

end BSD.P3.Track

end OAI.NumberTheory.BirchSwinnertonDyer
