module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Press
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.PathDefs

@[expose] public section
noncomputable section

/-!
# A single coordinate comparison

`Correct` will be proved using the displacement polynomial (bilateral
estimate, tangent correction, and local division formula). It expresses an
approximate pair for each path trial: an arithmetic matrix of controlled
size and denominators that simultaneously approximates the real-coordinate
reading on X and the finite-coordinate jet expression on the label sum.
No transport or Hodge comparison is needed to prove this for the direct
coordinate readings. Linearity will later allow projecting and transporting.

-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Lie

open Filter
open scoped ENNReal

namespace PathBand

variable {p : Nat.Primes} {O : Ops p} {V : Shape}

variable {B : PathBand O V} {b c : Type}

/-- Finite coordinate expression, changing the tensor target in the
formula for `Trial.atP`. -/
def atJet (q : V → Matrix b B.s O.F) (t : Trial B) : Matrix b B.s O.F :=
  ∑ σ, ∑ i, ∑ j, (∑ l, (t.pieces σ).lam i j l • q l) *
    O.Fm ((t.pieces σ).term i j)

def Partner [Finite b] (s : Set O.A)
    (q : V → Matrix b B.s O.F) (C : Matrix b B.x O.R)
    {I : Type} (n : I → ℕ) (t : I → Trial B) (Y : I → Matrix b B.s O.A) : Prop :=
  O.AClear Y ∧ O.Cheap n (fun i => O.Rm (Y i)) ∧
  (∀ i, Entries s (Y i)) ∧
  O.Cong n (fun i => atJet q (t i) - O.Fm (Y i)) ∧
  O.Tiny n (fun i => C * O.Rm (t i).X - O.Rm (Y i))

/-- A simultaneous approximate pair is available for these coordinate readings. -/
def Correct (B : PathBand O V) (r : LabelRules V) (s : Set O.A)
    [Finite b] (q : V → Matrix b B.s O.F) (C : Matrix b B.x O.R) : Prop :=
  ∀ {I : Type} {v d k} {n : I → ℕ} {t : I → Trial B},
    OnTrial r v d k n t →
    ∃ Y, Partner s q C n t Y

theorem mul_atJet [Fintype b] (f : Matrix c b O.F) (q : V → Matrix b B.s O.F) (t : Trial B) :
    f * atJet q t = atJet (fun l => f * q l) t := by
  unfold atJet
  simp only [Matrix.mul_sum, ← Matrix.mul_assoc, Matrix.mul_smul]

theorem atJet_apply (q : V → Matrix b B.s O.F) (t : Trial B) (i j) :
    atJet q t i j =
      atJet (fun l => (q l).submatrix (fun _ : Unit => i) id) t () j := by
  unfold atJet
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.submatrix_apply, id]


section
open Ops
variable [O.Background] {r : LabelRules V}
variable {q : V → Matrix b B.s O.F} {C : Matrix b B.x O.R}

omit [O.Background] in
theorem Correct.mono [Finite b] {s u : Set O.A}
    (h : B.Correct r s q C) (hsub : s ⊆ u) :
    B.Correct r u q C := by
  intro _ _ _ _ _ _ ht
  obtain ⟨Y,hy,hy',hs,hp,hr⟩ := h ht
  exact ⟨Y,hy,hy',fun i j k => hsub (hs i j k), hp,hr⟩

variable {I : Type} {n : I → ℕ} {t : I → Trial B} {Y : I → Matrix b B.s O.A}

theorem Partner.mul [Fintype b] [Finite c] {s : Subalgebra ℚ O.A} {f : Matrix c b O.A}
    (h : Partner s q C n t Y) (hf : Entries (s : Set O.A) f) :
    Partner s (fun l => O.Fm f * q l) (O.Rm f * C) n t (fun i => f * Y i) := by
  obtain ⟨hy,h'y,hs,hp,hr⟩ := h
  refine ⟨(AClear.const f).mul hy, ?_, fun i => hf.mul (hs i), ?_, ?_⟩
  · simp only [Rm_mul]
    exact (Cheap.arith n f).mul h'y
  · simp only [Fm_mul, ← mul_atJet, ← Matrix.mul_sub]
    exact (PClear.const (O.Fm f)).mul_cong hp
  · simp only [Rm_mul, Matrix.mul_assoc, ← Matrix.mul_sub]
    exact (Cheap.arith n f).mul_tiny hr


theorem Partner.rows [Finite b] {s : Set O.A}
    (h : ∀ i, Partner s (fun l => (q l).submatrix (fun _ : Unit => i) id)
      (C.submatrix (fun _ => i) id) n t (fun j => (Y j).submatrix (fun _ => i) id)) :
    Partner s q C n t Y := by
  unfold Partner at h
  refine ⟨Clear.cells.mpr (fun i m => Clear.cells.mp (h i).1 () m),
    Cheap.cells.mpr (fun i m => Cheap.cells.mp (h i).2.1 () m),
    fun j i m => (h i).2.2.1 j () m,
    Cong.cells.mpr (fun i m => ?_),
    Tiny.cells.mpr (fun i m => Tiny.cells.mp (h i).2.2.2.2 () m)⟩
  simp_rw [Matrix.sub_apply,atJet_apply q]
  exact Cong.cells.mp (h i).2.2.2.1 () m

end
end BSD.P5.Lie.PathBand

namespace BSD.P5.Lie

open Filter
open scoped ENNReal

namespace PathBand

variable {p : Nat.Primes} {O : Ops p} {V : Shape}

open Ops
variable {B : PathBand O V} {r : LabelRules V}
variable {a b : Type} [Fintype a] [Fintype b]
variable {d k : ℕ} {v : V → ℤ} {n : ℕ → ℕ}

private theorem term_integral {c : ℕ → Chunk B} (h : OnChunk r v d k n c)
    (i x y) : O.FI ((d ^ 3 : ℕ) • O.Fm ((c i).term x y)) := by
  rw [Chunk.term, Fm_mul, Fm_mul, show d ^ 3 = (d*d)*d by ring, mul_smul,
    ← Matrix.mul_smul, ← Matrix.smul_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact (((h.a.good i).mask x).tower.mul ((h.b.good i).mask y).tower).mul (h.c_good i).tower


/-!
## From path trials to sheets

Keep choices of path configurations uniform across slices.
-/

/-- Sequences at all coarse levels along one letter coordinate. -/
structure Docket (B : PathBand O V) (r : LabelRules V) (l : V) where
  d : ℕ
  pos : 0 < d
  first : ℕ
  N : ℕ → ℕ
  t : ℕ → ℕ → Trial B
  path (k : ℕ) : OnTrial r (Pi.single l 1) d (max first k) (max (N k)) (t k)

/-- From Ready. All sufficiently large k occur; for small k use a larger level. -/
def docket (ready : B.Ready r) (l : V) : Docket B r l := by
  refine Classical.choice ?_
  obtain ⟨d,hd,g⟩ := ready.2
  obtain ⟨m,hm⟩ := eventually_atTop.mp (g (Pi.single l 1))
  choose N hN using fun k => hm (max m k) (le_max_left ..)
  choose t ht using fun k => hN k ℕ (max (N k)) (le_max_left (N k))
  exact ⟨⟨d,hd,m,N,t,ht⟩⟩

variable [O.Background]
variable {E : Matrix a a O.A} {cp : Matrix b a O.F} {cr : Matrix b a O.R}

theorem Docket.sheet {T : Matrix a B.x O.A} {sx sy : Set O.A}
    {l : V} (D : Docket B r l) (cut : B.beta l * O.Fm B.cut = B.beta l)
    (pT : E * T = T) (supp : ∀ k n, Entries sx (T * (D.t k n).X))
    {Y : ℕ → ℕ → Matrix b B.s O.A}
    (h : ∀ k, Partner sy (fun i => cp * O.Fm T * B.beta i) (cr * O.Rm T)
      (max (D.N k)) (D.t k) (Y k)) :
    O.Sheet E cp cr sx sy (O.Fm T * B.beta l)
      (fun k n => T * (D.t k n).X) Y := by
  have e : (∑ j, ((Pi.single l 1 : V → ℤ) j) • B.beta j) * O.Fm B.cut = B.beta l := by
    simpa [Pi.single_apply,ite_smul] using cut
  rw [← e]
  refine Sheet.of_aligned (d := D.d ^ 3) pT (fun k => ?_)
  have ht := D.path k
  obtain ⟨ay,cy,s,hp,hr⟩ := h k
  simp_rw [← mul_atJet] at hp
  refine ⟨_,_,fun i => (D.t k i).atP, le_max_right D.first k,
    ht.clear,ht.cheap,supp k,ht.finite_error,ay,cy,s,hp,hr,fun i => ?_⟩
  rw [← ht.sum_term i]
  simp only [Trial.atP, map_sum]
  exact .sum fun σ => .sum fun x => .sum fun y =>
    .single (pow_pos D.pos _) (term_integral (ht.chunk σ) i x y) ((ht.chunk σ).coarse i x y)

/-! ## Thick band -/

/-- Raw coordinate estimates and sliced transport equations.
We allow inserting `ret` (an arithmetic retraction onto H in the application)
when comparing through the partners. The finite equations identify leading
terms with jets after transport; there `ret` acts as identity. -/
structure Slices (B : PathBand O V) (r : LabelRules V) (s w : Subalgebra ℚ O.A)
    (E : Matrix a a O.A) (cp : Matrix b a O.F) (cr : Matrix b a O.R)
    (q : b → V → Matrix B.s B.s O.F) (C : b → Matrix B.s B.x O.R)
    (ret : Matrix B.s B.s O.A) : Prop where
  ready : B.Ready r
  cut : ∀ l, B.beta l * O.Fm B.cut = B.beta l
  raw : ∀ i, B.Correct r w (q i) (C i)
  nesting : w ≤ s
  trial : B.support ≤ s
  support : Entries w ret
  fixes (i : b) (l : V) : O.Fm ret * q i l = q i l
  transports (h : Matrix Unit B.s O.A) (hs : Entries w h) :
    ∃ T : Matrix a B.x O.A,
      E * T = T ∧ Entries s T ∧
      (∀ l i, (cp * O.Fm T * B.beta l).submatrix (fun _ => i) id = O.Fm h * q i l) ∧
      (∀ i, (cr * O.Rm T).submatrix (fun _ => i) id = O.Rm (h * ret) * C i)


variable [DecidableEq b]
variable {s w : Subalgebra ℚ O.A} {u : Subalgebra ℚ O.F}
variable {q : b → V → Matrix B.s B.s O.F} {C : b → Matrix B.s B.x O.R}
variable {ret : Matrix B.s B.s O.A}

/-- Left generation, using one fixed input to the band.

For each coarse level and each l we use **one** path sequence
and **one** set of raw partner sequences for all the slices.
The final columns use `ret` on the partners, coordination by
the slicing identities, and the input `e`; we need no inference
of independence or compatibility between unrelated choices. -/
theorem Slices.leftAxis (H : Slices B r s w E cp cr q C ret)
    {e : Matrix B.s Unit O.A} (he : Entries w e)
    (gen : ∃ L : b → V → Matrix Unit B.s O.F,
      (∀ j l, Entries u (L j l)) ∧
      ∀ j i, ∑ l : V, L j l * (q i l * O.Fm e) = if j = i then 1 else 0) :
    O.LeftAxis E cp cr s w u := by
  -- Choose paths and partners.
  let D := docket H.ready
  choose Y partners using fun (l : V) k i => H.raw i ((D l).path k)
  -- Coordinate slices.
  let h (j : B.s) : Matrix Unit B.s O.A := Matrix.of fun _ i => if j = i then 1 else 0
  have hs j : Entries w (h j) := by
    intro _ i
    rw [show h j () i = if j = i then 1 else 0 from rfl]
    split
    · exact w.one_mem
    · exact w.zero_mem
  choose T pT t f g using fun j => H.transports (h j) (hs j)

  -- Sheets.
  let v l j := O.Fm (T j) * B.beta l * O.Fm e
  let X l j k n := T j * ((D l).t k n).X * e
  let Raw l j k n : Matrix b B.s O.A := Matrix.of fun i m => (h j * (ret * Y l k i n)) () m
  let Z l j k n := Raw l j k n * e
  have sheet l j : O.Sheet E cp cr s w (v l j) (X l j) (Z l j) := by
    refine Sheet.mul ((D l).sheet (Y := Raw l j) (H.cut l) (pT j) ?_ ?_) H.nesting he
    · exact fun k n => (t j).mul (fun i m => H.trial (((D l).path k).support n i m))
    · intro k
      refine Partner.rows (fun i => ?_)
      simp_rw [f,g]
      have a := (partners l k i).mul ((hs j).mul H.support)
      simp only [Fm_mul, Matrix.mul_assoc, H.fixes] at a
      exact a

  -- Leading coordinates.
  have lead l j i : (cp * v l j) i () = (q i l * O.Fm e) j () := by
    have single m : O.Fm (h j) () m = if j = m then 1 else 0 := by
      change O.af (if j = m then 1 else 0) = _
      split <;> simp
    have a := congrArg (fun F => (F * O.Fm e) () ()) (f j l i)
    unfold v
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    refine a.trans ?_
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp [single, ite_mul]

  -- Stack and generate.
  obtain ⟨L,over,mul⟩ := gen
  refine ⟨V × B.s, inferInstance, Matrix.of (fun i j => v j.1 j.2 i ()),
    Matrix.of (fun i j => L i j.1 () j.2),
    ⟨fun k n => Matrix.of (fun i j => X j.1 j.2 k n i ()),
     fun k n => Matrix.of (fun i j => Z j.1 j.2 k n i ()),
     .columns (fun j => sheet j.1 j.2)⟩,
    (fun i j => over i j.1 () j.2), ?_⟩
  ext j i
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change ∑ l : V, ∑ k : B.s, L j l () k * (cp * v l k) i () = _
  simp_rw [lead]
  change ∑ l : V, (L j l * (q i l * O.Fm e)) () () = _
  rw [← Matrix.sum_apply, mul]
  by_cases hji : j = i <;> simp [Matrix.one_apply,hji]

end PathBand
end BSD.P5.Lie

end OAI.NumberTheory.BirchSwinnertonDyer
