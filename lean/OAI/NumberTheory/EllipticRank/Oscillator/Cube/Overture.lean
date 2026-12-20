module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Score
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Register

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

abbrev Tune (E : EC.Env) := ℕˢ ⟶ᵢ SongChip E

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
variable {d n : ℕˢ}

/-- Play a final beat. -/
@[internal] def finale (s : Score E) (n d : ℕˢ) (t : Tune E) : Score E :=
  ★[l := opack (lo d)](fun i => if i = n then (fun j => t (l j)) else s i)

@[internal] def tagSheet (s : Score E) (n d : ℕˢ) (t : Tune E) : Sheet E :=
  sheet (finale s n d t) (n+1)

variable (h : Horn E V) [Oven V]

theorem run_finale (s : Score E) (b : n < breaths) (a : d ≤ full) (t : Tune E) :
    h.run (finale s n d t) (n+1) =
      update d (fun j => h.chip (t j)) (h.run s n) := by
  have e : h.run (finale s n d t) n = h.run s n := by
    apply h.run_congr _ _ b.le; intro i hi j _
    congr 1; standardize with hi; simp [hi.ne]
  rw [(h.runs _).2 n b,e]
  simp_rw [show ∀ j, finale s n d t n j = t (lo d j) by standardize; simp]
  exact bake_pad le_rfl a (f:=fun j => h.run s n + h.chip (t j)) (by legal)

theorem bake_stamp (s : Score E) (b : n < breaths) (a : d ≤ full) (t : Tune E)
    (f : ℕˢ → V.Pt) (lf : Legal f)
    (value : ∀ j < 2^d, h.chip (t j) = f j) :
    h.coat (tagSheet s n d t) = update d f (h.run s n) :=
  (run_finale h s b a t).trans (update_congr (by legal) lf value _)

/-- Clean sheet -/
@[internal] def wiped (E : EC.Env) : Sheet E :=
  ★[g := blank E](fun _ _ _ => g)

theorem coat_wiped : h.coat (wiped E) = 0 := by
  let s : Score E := ★[g := blank E](fun _ _ _ => g)
  rw [show wiped E = sheet s 0 by standardize; simp]
  exact (h.runs s).1

@[internal] def sign (x : Sheet E) (y : SongChip E) : OnEar E (Ink E) :=
  ★(fun i => (x i,y i))

omit [Oven V] in
theorem voice_sign (x y) : h.voice (sign x y) = h.coat x + h.chip y := by
  rw [Horn.voice]; congr 2 <;> standardize <;> rfl

@[internal] def muted (E : EC.Env) : SongChip E :=
  ★[g := blank E](fun _ => g)

omit [Oven V] in
theorem chip_muted : h.chip (muted E) = 0 := by
  rw [show muted E = opack (fun _ => blank E) by standardize; rfl,h.blank_chip]
