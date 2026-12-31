module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MUL.Kin.Tune
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cue

/-!
Trace and recurrence for tunes playing a Rotor's notes.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

namespace Kin

open Studio Pixel Scale Filter

abbrev Note (U : Type) := Option (Bool × U × U)

variable {I : ℕ → Type} {J U B : Type}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable {p : ℕ} [Fact p.Prime]

def notes (r : Rotor K p U) : Note U → TimeGroup K → ℝ
  | none => fun _ => 1
  | some (false,i,j) => fun z => r.X z i j
  | some (true,i,j) => fun z => r.X z⁻¹ i j

namespace Tune

def pulse (t : Tune I J (Note U) B) (j : J) : B := t.key j none
def play (t : Tune I J (Note U) B) (j : J) (a b : U) : B := t.key j (some (false,a,b))
def echo (t : Tune I J (Note U) B) (j : J) (a b : U) : B := t.key j (some (true,a,b))

variable {D M : Type} [Fintype D] [DecidableEq D] [Fintype M] [DecidableEq M]
  {r : Rotor K p (D × M)} {w : Wind M}
  {l : LieQuotient K} {q : RowSeq I Nat.Primes} {c : J → HT I}

section Trace

omit [DecidableEq D] [DecidableEq M]
def traceL (u v : J) (a b : M) : Form I J (Note (D × M)) :=
  fun _ _ t => ∑ d : D, ∑ k : D × M, t.echo u (d,a) k * t.play v k (d,b)

def traceR (u v : J) (s : Aqp I) : Form I J (Note U) :=
  fun _ _ t => t.pulse u * t.pulse v * t.cash s

lemma traceL_natural (u v : J) (a b : M) :
    Natural (traceL (I := I) (D := D) u v a b) := by
  intro _ _ _ _ g _ _ h
  exact g.sum _ fun _ => g.sum _ fun _ => g.mul (h.key ..) (h.key ..)

lemma traceR_natural (u v : J) (s : Aqp I) :
    Natural (traceR (U := U) u v s) := by
  intro _ _ _ _ g _ _ h
  exact g.mul (g.mul (h.key ..) (h.key ..)) (h.cash _)

end Trace

lemma RingsTrue.trace [Ring B]
    {t : Tune I J (Note (D × M)) B} (h : RingsTrue l q c (notes r) t)
    (sound : r.Sound)
    (xat : ∀ᶠ n in uf.f, ∀ i, w.XAt r (q n i) (Wind.Hit l (q n i)))
    {u v} {j} (gap : NotchGap (c v) (c u) q j) (a b : M)
    (s : Aqp I) (hs : ∀ n i, s.1 n i = (w.trace (q n i) (j n i) a b : ℝ)) :
    ∑ d : D, ∑ k : D × M, t.echo u (d,a) k * t.play v k (d,b) =
      t.pulse u * t.pulse v * t.cash s := by
  refine h (traceL u v a b) (traceR u v s)
    ⟨traceL_natural .., traceR_natural .., ?_⟩
  filter_upwards [gap, xat] with n g x
  intro i z hz
  let a' j := cuff ((z j).1.toAdd - reps (c j) n i)
  change ∑ d : D, ∑ k : D × M,
      a' u * r.X ((z u)⁻¹) (d,a) k * (a' v * r.X (z v) k (d,b)) =
    (a' u * 1) * (a' v * 1) * s.1 n i
  have rearr (x y : ℝ) : a' u * x * (a' v * y) = a' u * a' v * (x * y) := mul_mul_mul_comm ..
  simp_rw [rearr, ← Finset.mul_sum]
  rcases (show 0 ≤ a' u from cuff_nonneg _).eq_or_lt with e|e
  · simp [← e]
  rw [mul_one, mul_one, hs]
  apply congrArg (a' u * a' v * ·)
  have tr := (x i).trace (j n i) _ (hz.hit u v _ e (g i)).2
  rw [sound.X_mul] at tr
  exact congrArg (fun A : Matrix M M ℝ => A a b) tr

def recurL {n : ℕ} (s : Aqp I) (a b : U) : Form I (Fin (n+1)) (Note U) :=
  fun _ _ t => t.play 0 a b * t.cash s

def recurR {n : ℕ} (s : Fin n → Aqp I) (a b : U) : Form I (Fin (n+1)) (Note U) :=
  fun _ _ t => ∑ j : Fin n, t.play j.succ a b * t.cash (s j)

omit [DecidableEq D] [Fintype M] [DecidableEq M]
lemma RingsTrue.recurs [Ring B]
    {c : Fin (w.n+1) → HT I}
    {t : Tune I (Fin (w.n+1)) (Note (D × M)) B} (h : RingsTrue l q c (notes r) t)
    (xat : ∀ᶠ n in uf.f, ∀ i, w.XAt r (q n i) (Wind.Hit l (q n i)))
    {d} (gaps : ∀ j, NotchGap (c j) d q (fun _ _ => j.val))
    (a b : D × M) (s : Aqp I) (coef : Fin w.n → Aqp I)
    (hs : ∀ n i, s.1 n i = ((q n i).val : ℝ) ^ w.k)
    (hc : ∀ j n i, (coef j).1 n i = (w.coef (q n i) j : ℝ)) :
    t.play 0 a b * t.cash s =
      ∑ j : Fin w.n, t.play j.succ a b * t.cash (coef j) := by
  refine h (recurL s a b) (recurR coef a b) ⟨?_,?_,?_⟩
  · intro _ _ _ _ g _ _ e
    exact g.mul (e.key ..) (e.cash _)
  · intro _ _ _ _ g _ _ e
    exact g.sum _ fun _ => g.mul (e.key ..) (e.cash _)
  unfold NotchGap at gaps
  filter_upwards [eventually_all.mpr gaps, xat] with n g x
  intro i z hz
  let v j := cuff ((z j).1.toAdd - reps (c j) n i)
  have level (j) : v j = v 0 := hz.level _ _
  change v 0 * r.X (z 0) a b * s.1 n i =
    ∑ j : Fin w.n, v j.succ * r.X (z j.succ) a b * (coef j).1 n i
  have rearr (j) (y e : ℝ) : v j * y * e = v 0 * (e * y) := by rw [level j, mul_assoc, mul_comm y]
  simp_rw [rearr, hs, hc, ← Finset.mul_sum]
  rcases (show 0 ≤ v 0 from cuff_nonneg _).eq_or_lt with e|e
  · simp [← e]
  have recu := (x i).recurs z fun j k jk => (hz.hit j k _ (e.trans_eq (level j).symm) (by
    rw [g j i, g k i, Nat.cast_sub (Fin.le_def.mp jk.le)]
    unfold logPrime
    ring)).1
  apply congrArg (v 0 * ·)
  have := congrArg (fun (A : Matrix (D × M) (D × M) ℝ) => A a b) recu
  simpa [Matrix.sum_apply] using this

end Tune

end Kin
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
