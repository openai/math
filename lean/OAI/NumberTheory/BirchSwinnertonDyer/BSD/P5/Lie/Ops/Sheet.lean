module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Brief
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Pitch


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter

variable {p : Nat.Primes} (O : Ops p)
variable {a b t : Type} [Fintype a] [Fintype b] [Fintype t]
variable (E : Matrix a a O.A) (cp : Matrix b a O.F) (cr : Matrix b a O.R)
  (sx sy : Set O.A)

/-- Sequence bounds and support (denominator, real growth). -/
structure Fair (s : Set O.A) (X : ℕ → Matrix a t O.A) : Prop where
  clear : O.AClear X
  cheap : O.Cheap id (fun n => O.Rm (X n))
  support (n) : Entries s (X n)

/-- Basic estimates other than the finite-place error. At a single coarse level; the sequences are indexed by n. -/
structure Game (X : ℕ → Matrix a t O.A) (Y : ℕ → Matrix b t O.A) : Prop where
  fairX : O.Fair sx X
  fairY : O.Fair sy Y
  proj (n) : E * X n = X n
  tiny : O.Tiny id (fun n => cr * O.Rm (X n) - O.Rm (Y n))

/-- First index k is coarse, second n is fine. As throughout, assertions
on clearings and the archimedean estimates are made after fixing k.
The pitch assertion quantifies across k. -/
structure Sheet (v : Matrix a t O.F)
    (X : ℕ → ℕ → Matrix a t O.A) (Y : ℕ → ℕ → Matrix b t O.A) : Prop where
  game (k) : O.Game E cr sx sy (X k) (Y k)
  brief (k) : O.Brief id (fun n => cp * O.Fm (X k n) - O.Fm (Y k n))
  pitch_Y : O.Pitch (fun k n => O.Fm (Y k n) - cp * v)

variable {O E cp cr sx sy}

namespace Fair

variable {X : ℕ → Matrix a t O.A}

theorem mono (h : O.Fair sx X) (le : sx ⊆ sy) : O.Fair sy X :=
  ⟨h.clear, h.cheap, fun n i j => le (h.support n i j)⟩

variable [O.Laws]

theorem cells :
    O.Fair sx X ↔ ∀ i j, O.Fair sx (fun n => cell (X n i j)) := by
  constructor
  · intro h i j
    exact ⟨Clear.cells.mp h.clear i j,Cheap.cells.mp h.cheap i j,fun n _ _ => h.support n i j⟩
  · intro h
    exact ⟨Clear.cells.mpr (fun i j => (h i j).clear),
      Cheap.cells.mpr (fun i j => (h i j).cheap), fun n i j => (h i j).support n () ()⟩

variable {s : Subalgebra ℚ O.A}

theorem zero : O.Fair s (fun _ => (0 : Matrix a t O.A)) := by
  refine ⟨Clear.zero, ?_, fun _ => .zero⟩
  simp only [map_zero]
  exact .zero

theorem neg (h : O.Fair s X) : O.Fair s (fun n => -X n) := by
  refine ⟨h.clear.neg, ?_, fun n => (h.support n).neg⟩
  simp only [map_neg]
  exact h.cheap.neg

theorem add (h : O.Fair s X) {Y : ℕ → Matrix a t O.A} (g : O.Fair s Y) :
    O.Fair s (fun n => X n + Y n) := by
  refine ⟨h.clear.add g.clear, ?_, fun n => (h.support n).add (g.support n)⟩
  simp only [map_add]
  exact h.cheap.add g.cheap

theorem mul (h : O.Fair s X) {Y : ℕ → Matrix t b O.A} (g : O.Fair s Y) :
    O.Fair s (fun n => X n * Y n) := by
  refine ⟨h.clear.mul g.clear, ?_, fun n => (h.support n).mul (g.support n)⟩
  simp only [Rm_mul]
  exact h.cheap.mul g.cheap

theorem nsmul (h : O.Fair s X) (d : ℕ) : O.Fair s (fun n => d • X n) := by
  refine ⟨h.clear.nsmul (fun _ => d), ?_, fun n => (h.support n).nsmul d⟩
  simp only [map_nsmul]
  exact h.cheap.nsmul d

end Fair

theorem Fair.const [O.Background] {T : Matrix a t O.A} (h : Entries sx T) :
    O.Fair sx (fun _ => T) :=
  ⟨AClear.const T, Cheap.arith _ T, fun _ => h⟩

variable {u : Type} [Fintype u]

namespace Game

variable {X : ℕ → Matrix a t O.A} {Y : ℕ → Matrix b t O.A}

theorem mono (h : O.Game E cr sx sy X Y) {sx' sy' : Set O.A}
    (i : sx ⊆ sx') (j : sy ⊆ sy') :
    O.Game E cr sx' sy' X Y :=
  ⟨h.fairX.mono i,h.fairY.mono j,h.proj,h.tiny⟩

theorem clearing (h : O.Game E cr sx sy X Y) :
    ∃ d : ℕ, 0 < d ∧ (∀ n, O.AI (d • X n)) ∧ (∀ n, O.AI (d • Y n)) := by
  obtain ⟨d,hd,hx⟩ := h.fairX.clear
  obtain ⟨e,he,hy⟩ := h.fairY.clear
  exact ⟨d*e,by positivity,fun n => (hx n).of_dvd (dvd_mul_right ..),
    fun n => (hy n).of_dvd (dvd_mul_left ..)⟩

variable [O.Laws]

theorem columns
    (h : ∀ j, O.Game E cr sx sy
      (fun n => (X n).submatrix id (fun _ : Unit => j))
      (fun n => (Y n).submatrix id (fun _ => j))) :
    O.Game E cr sx sy X Y := by
  refine ⟨Fair.cells.mpr (fun i j => Fair.cells.mp (h j).fairX i ()),
    Fair.cells.mpr (fun i j => Fair.cells.mp (h j).fairY i ()), fun n => ?_,
    Tiny.cells.mpr (fun i j => Tiny.cells.mp (h j).tiny i ())⟩
  ext i j
  exact congrArg (fun x : Matrix a Unit O.A => x i ()) ((h j).proj n)

theorem restrict (h : O.Game E cr sx sy X Y) (f : u → t) :
    O.Game E cr sx sy (fun n => (X n).submatrix id f) (fun n => (Y n).submatrix id f) :=
  ⟨Fair.cells.mpr (fun i j => Fair.cells.mp h.fairX i (f j)),
    Fair.cells.mpr (fun i j => Fair.cells.mp h.fairY i (f j)),
    fun n => congrArg (fun x => x.submatrix id f) (h.proj n),
    Tiny.cells.mpr (fun i j => Tiny.cells.mp h.tiny i (f j))⟩

variable {s w : Subalgebra ℚ O.A}

theorem zero : O.Game E cr s w (fun _ => (0 : Matrix a t O.A)) (fun _ => 0) := by
  refine ⟨.zero,.zero,fun _ => Matrix.mul_zero E, ?_⟩
  · simp only [map_zero,Matrix.mul_zero,sub_zero]
    exact .zero

theorem mul (h : O.Game E cr s w X Y) (le : w ≤ s)
    {F : ℕ → Matrix t u O.A} (hf : O.Fair w F) :
    O.Game E cr s w (fun n => X n * F n) (fun n => Y n * F n) := by
  refine ⟨h.fairX.mul (hf.mono le), h.fairY.mul hf, ?_, ?_⟩
  · intro n; rw [← Matrix.mul_assoc, h.proj]
  · simp only [Rm_mul, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    exact h.tiny.mul_cheap hf.cheap

theorem nsmul (h : O.Game E cr s w X Y) (d : ℕ) :
    O.Game E cr s w (fun n => d • X n) (fun n => d • Y n) := by
  refine ⟨h.fairX.nsmul d, h.fairY.nsmul d, ?_, ?_⟩
  · intro n; rw [Matrix.mul_smul,h.proj]
  · simp only [map_nsmul, Matrix.mul_smul, ← smul_sub]
    exact h.tiny.nsmul d

end Game

namespace Sheet

variable {X : ℕ → ℕ → Matrix a t O.A} {Y : ℕ → ℕ → Matrix b t O.A}
variable {v : Matrix a t O.F}

theorem columns [O.Laws]
    (h : ∀ j, O.Sheet E cp cr sx sy
      (v.submatrix id (fun _ : Unit => j))
      (fun k n => (X k n).submatrix id (fun _ => j))
      (fun k n => (Y k n).submatrix id (fun _ => j))) :
    O.Sheet E cp cr sx sy v X Y :=
  ⟨fun k => .columns (fun j => (h j).game k),
    fun k => Brief.cells.mpr (fun i j => Brief.cells.mp ((h j).brief k) i ()),
    Pitch.columns (fun j => (h j).pitch_Y)⟩

theorem restrict [O.Laws] (h : O.Sheet E cp cr sx sy v X Y) (f : u → t) :
    O.Sheet E cp cr sx sy (v.submatrix id f)
      (fun k n => (X k n).submatrix id f)
      (fun k n => (Y k n).submatrix id f) :=
  ⟨fun k => (h.game k).restrict f,
    fun k => Brief.cells.mpr (fun i j => Brief.cells.mp (h.brief k) i (f j)),
    h.pitch_Y.subcolumns f⟩

variable {s w : Subalgebra ℚ O.A}

theorem mul [O.Background] (h : O.Sheet E cp cr s w v X Y) (le : w ≤ s)
    {g : Matrix t u O.A} (hg : Entries w g) :
    O.Sheet E cp cr s w (v * O.Fm g)
      (fun k n => X k n * g) (fun k n => Y k n * g) := by
  refine ⟨fun k => (h.game k).mul le (.const hg), ?_, ?_⟩
  · intro k
    simp only [Fm_mul,← Matrix.mul_assoc,← Matrix.sub_mul]
    exact (h.brief k).mul (PClear.const _)
  · simp only [Fm_mul,← Matrix.mul_assoc,← Matrix.sub_mul]
    exact h.pitch_Y.right _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Sheet
