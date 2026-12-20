module

public import OAI.NumberTheory.BSD.C09.Center.API
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic

/-!
# Centering schemes

* Width, augmentation and envelope algebra.
* Operations on `N.Centering`: restrict vertices (`sub`); resolve
  order ties; add centerings; change diagonal; join systems; build or
  vary probe.
* `N.exists_centering D` in finite dimension;
  `N.canon_spec D ho` for a given injective order;
  `h.plusProbe x t` extends a centering sequence with canonical
  long waves on edges out of a new first vertex.
* `N.loss_tendsto` (assuming the `CenterLimit` law).
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C09.Numerics

open Filter Topology Function
open Sum
open scoped Quaternion Matrix Matrix.Norms.Frobenius

variable (N : Numerics)
variable {ι κ α β : Type}

section Aug
variable (D : QHerm ι) (x : QCol ι) (t : ℝ)

@[simp] theorem aug_m :
    (N.aug D x t).m = Matrix.fromBlocks D.m x xᴴ (QHerm.scalar (t / N.a)).m := rfl

theorem aug_add (D E : QHerm ι) (x y : QCol ι) (s t : ℝ) :
    N.aug (D + E) (x + y) (s + t) = N.aug D x s + N.aug E y t := by
  rw [aug, add_div, QHerm.aug_add]; rfl

theorem aug_sub (D E : QHerm ι) (x y : QCol ι) (s t : ℝ) :
    N.aug (D - E) (x - y) (s - t) = N.aug D x s - N.aug E y t := by
  rw [aug, sub_div, QHerm.aug_sub]; rfl

theorem aug_base :
    (N.aug D x t).submatrix inl = D := rfl

theorem aug_diagonal [DecidableEq ι] (d : ι → ℝ) (t : ℝ) :
    N.aug (.diagonal d) 0 t = .diagonal (Sum.elim d (fun _ => t / N.a)) := by
  ext (i|_) (j|_) : 2 <;> simp [Matrix.diagonal_apply]

theorem aug_zero : N.aug (0 : QHerm ι) 0 0 = 0 := by
  simpa using (N.aug_add (0 : QHerm ι) 0 0 0 0 0).symm

@[fun_prop] theorem continuous_aug [Fintype ι] :
    Continuous (fun p : QHerm ι × QCol ι × ℝ => N.aug p.1 p.2.1 p.2.2) := by
  unfold aug
  fun_prop

end Aug

section Width
variable (D E : QHerm ι) (x : QCol ι) (t : ℝ)

@[simp] theorem width_zero : N.width (0 : QHerm ι) = 0 := by
  ext; simp [width]

theorem width_add : N.width (D + E) = N.width D + N.width E := by
  ext; simp [width, QHerm.diag_add, mul_add]

theorem width_sub : N.width (D - E) = N.width D - N.width E := by
  ext; simp [width, QHerm.diag_sub, mul_sub]

theorem width_smul (r : ℝ) : N.width (r • D) = r • N.width D := by
  ext; simp [width, QHerm.diag_smul, mul_left_comm]

theorem width_diagonal [DecidableEq ι] (d : ι → ℝ) :
    N.width (.diagonal d) = fun i => N.a * d i := by ext; simp [width]

theorem width_diagonal_div [DecidableEq ι] (k : ι → ℝ) :
    N.width (.diagonal (fun i => k i / N.a)) = k := by
  ext; simp only [N.width_diagonal, mul_div_cancel₀ _ N.a_pos.ne']

theorem width_single [DecidableEq ι] (i : ι) (s : ℝ) :
    N.width (.diagonal (Pi.single i (s / N.a))) = Pi.single i s := by
  rw [width_diagonal]
  ext j
  rcases eq_or_ne j i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same, mul_div_cancel₀ _ N.a_pos.ne']
  · simp [h]

theorem width_submatrix (f : κ → ι) :
    N.width (D.submatrix f) = N.width D ∘ f := rfl

theorem width_block (x : Matrix ι κ ℍ) (F : QHerm κ) :
    N.width (D.block x F) = Sum.elim (N.width D) (N.width F) := by
  funext i
  cases i <;> rfl

@[simp] theorem width_aug :
    N.width (N.aug D x t) = Sum.elim (N.width D) fun _ => t := by
  funext i
  cases i
  · rfl
  · exact mul_div_cancel₀ t N.a_pos.ne'

theorem width_weight (w : ι → ℝ) :
    N.width (D.weight w) = fun i => w i ^ 2 * N.width D i := by
  ext; simp [width, QHerm.diag, sq, mul_left_comm]

variable [Fintype ι]

theorem sum_width :
    ∑ i, N.width D i = N.a * D.trace := by
  rw [QHerm.trace_eq_sum_diag, Finset.mul_sum]; rfl

@[fun_prop] theorem continuous_width : Continuous (N.width (ι := ι)) := by
  unfold width
  fun_prop

theorem width_mono : Monotone (N.width (ι := ι)) := fun _ _ h i =>
  mul_le_mul_of_nonneg_left (QHerm.diag_le h i) N.a_pos.le

end Width

section Envelope
variable [Fintype ι] [Fintype κ] (D E : QHerm ι)

theorem M_pos : 0 < N.M D := envelope_pos _

theorem M_mono : Monotone (N.M (ι := ι)) := envelope_mono.comp N.width_mono

@[fun_prop] theorem continuous_M : Continuous (N.M (ι := ι)) :=
  continuous_envelope.comp N.continuous_width

theorem M_add : N.M (D + E) = N.M D * Real.exp (N.a * E.trace) := by
  rw [M, M, width_add, envelope_add, sum_width]

theorem M_eq :
    N.M D = Real.exp (N.a * D.trace - Fintype.card ι) := by
  simp [M, envelope, Finset.sum_sub_distrib, sum_width]

theorem M_reindex (e : κ ≃ ι) :
    N.M (D.submatrix e) = N.M D := envelope_equiv e (N.width D)

theorem M_block (x : Matrix ι κ ℍ) (F : QHerm κ) :
    N.M (D.block x F) = N.M D * N.M F := by
  rw [M, width_block, envelope_elim]; rfl

theorem M_aug (x : QCol ι) (t : ℝ) :
    N.M (N.aug D x t) = N.M D * Real.exp (t - 1) := by
  rw [M, width_aug, envelope_elim]
  congr 1
  rw [envelope, Fintype.sum_unique]

end Envelope

namespace Centering

variable {N} {l : Filter α} {ord : ι → ℕ} {A B : α → WGraph ι}
variable {k r : α → ι → ℝ} {D E : QHerm ι}

theorem widths (h : N.Centering l ord A k D) :
    Tendsto k l (𝓝 (N.width D)) :=
  tendsto_pi_nhds.mpr h.width

theorem comp (h : N.Centering l ord A k D)
    {m : Filter β} {u : β → α} (hu : Tendsto u m l) :
    N.Centering m ord (fun n => A (u n)) (fun n => k (u n)) D :=
  ⟨fun _ => (h.width _).comp hu, fun hne => (h.q hne).comp hu,
    fun _ _ => (h.err _ _).comp hu, fun hij => (h.forward hij).comp hu⟩

theorem sub (h : N.Centering l ord A k D) (f : κ → ι) (hf : Injective f) :
    N.Centering l (ord ∘ f) (fun n => (A n).sub f) (fun n => k n ∘ f) (D.submatrix f) :=
  ⟨fun _ => h.width _, fun hne => h.q (hf.ne hne),
    fun _ _ => h.err _ _, fun hij => h.forward hij⟩

theorem monoOrder (h : N.Centering l ord A k D) {ord' : ι → ℕ}
    (hord : ∀ i j, ord' i ≤ ord' j → ord i ≤ ord j) :
    N.Centering l ord' A k D :=
  { h with forward := fun hij => h.forward (hord _ _ hij) }

theorem add (h : N.Centering l ord A k D) (g : N.Centering l ord B r E) :
    N.Centering l ord (fun n => A n + B n) (fun n => k n + r n) (D + E) where
  width i := by rw [N.width_add]; exact (h.width i).add (g.width i)
  q hij := by simpa using (h.q hij).add (g.q hij)
  err i j := by simpa using (h.err i j).add (g.err i j)
  forward hij := by simpa using (h.forward hij).add (g.forward hij)

theorem changeWidths (h : N.Centering l ord A k D)
    (hw : Tendsto r l (𝓝 (N.width E))) (he : ∀ i j, i ≠ j → E i j = D i j) :
    N.Centering l ord A r E :=
  { h with
    width := tendsto_pi_nhds.mp hw
    q := fun hij => by rw [he _ _ hij.symm]; exact h.q hij }

/-- Change the target on its diagonal and reset widths to corresponding constants. -/
theorem reset (h : N.Centering l ord A k D) (E : QHerm ι)
    (he : ∀ i j, i ≠ j → E i j = D i j) :
    N.Centering l ord A (fun _ => N.width E) E :=
  h.changeWidths tendsto_const_nhds he

theorem fixed (h : N.Centering l ord A k D) :
    N.Centering l ord A (fun _ => N.width D) D :=
  h.reset D (by simp)

theorem diagonal [DecidableEq ι] (d : ι → ℝ) (hw : Tendsto k l (𝓝 (fun i => N.a * d i))) :
    N.Centering l ord 0 k (.diagonal d) where
  width := by rw [N.width_diagonal]; exact tendsto_pi_nhds.mp hw
  q hij := by simp [hij.symm, tendsto_const_nhds]
  err i j := by simp [tendsto_const_nhds]
  forward hij := by simp [tendsto_const_nhds]

theorem zero : N.Centering l ord 0 0 0 := by
  classical
  rw [← QHerm.diagonal_zero]
  exact diagonal 0 (by simp; exact tendsto_const_nhds)

theorem add_diagonal [DecidableEq ι] (h : N.Centering l ord A k D) (d : ι → ℝ) :
    N.Centering l ord A (fun n => k n + fun i => N.a * d i) (D + .diagonal d) := by
  simpa only [Pi.zero_apply, add_zero] using h.add (diagonal d tendsto_const_nhds)

theorem block {ord' : κ → ℕ} {C : α → WGraph κ} {s : α → κ → ℝ} {F : QHerm κ}
    {p : α → ι → κ → WaveSum} {x : Matrix ι κ ℍ}
    (h : N.Centering l ord A k D) (g : N.Centering l ord' C s F)
    (hq : ∀ i j, Tendsto (fun n => (p n i j).q) l (𝓝 (star (x i j))))
    (he : ∀ i j, Tendsto (fun n => (p n i j).err) l (𝓝 0))
    (hc : ∀ i j, ord i ≤ ord' j → Tendsto (fun n => (p n i j).comass) l (𝓝 0))
    (hm : ∀ i j, ord' j ≤ ord i → Tendsto (fun n => (p n i j).mass) l (𝓝 0)) :
    N.Centering l (Sum.elim ord ord') (fun n => (A n).block (C n) (p n))
      (fun n => Sum.elim (k n) (s n)) (D.block x F) where
  width := by
    rintro (i|i)
    · exact h.width i
    · exact g.width i
  q := by
    rintro (i|i) (j|j) hij
    · exact h.q (ne_of_apply_ne _ hij)
    · exact hq i j
    · simpa using (hq j i).star
    · exact g.q (ne_of_apply_ne _ hij)
  err := by
    rintro (i|i) (j|j)
    · exact h.err i j
    · exact he i j
    · simpa using he j i
    · exact g.err i j
  forward := by
    rintro (i|i) (j|j) hij
    · exact h.forward (i := i) (j := j) hij
    · exact hc i j hij
    · simpa using hm j i hij
    · exact g.forward (i := i) (j := j) hij

theorem join {ord' : κ → ℕ} {C : α → WGraph κ} {s : α → κ → ℝ} {F : QHerm κ}
    (h : N.Centering l ord A k D) (g : N.Centering l ord' C s F) :
    N.Centering l (Sum.elim ord ord') (fun n => (A n).join (C n))
      (fun n => Sum.elim (k n) (s n)) (D.block 0 F) := by
  exact h.block (p := fun _ => 0) g (by simp [tendsto_const_nhds]) (by simp [tendsto_const_nhds])
    (by simp [tendsto_const_nhds]) (by simp [tendsto_const_nhds])

variable {p : α → ι → WaveSum} {x : QCol ι}

theorem withProbe (h : N.Centering l ord A k D) (t : ℝ) (o : ℕ)
    (hq : ∀ i, Tendsto (fun n => (p n i).q) l (𝓝 (star (x i ()))))
    (he : ∀ i, Tendsto (fun n => (p n i).err) l (𝓝 0))
    (hc : ∀ i, ord i ≤ o → Tendsto (fun n => (p n i).comass) l (𝓝 0))
    (hm : ∀ i, o ≤ ord i → Tendsto (fun n => (p n i).mass) l (𝓝 0)) :
    N.Centering l (Sum.elim ord (fun _ => o)) (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (fun _ => t)) (N.aug D x t) := by
  have g : N.Centering l (fun _ => o) 0 (fun _ _ => t) (.scalar (t / N.a)) := by
    rw [QHerm.scalar_eq_diagonal]
    exact diagonal _ (by simp only [mul_div_cancel₀ _ N.a_pos.ne']; exact tendsto_const_nhds)
  exact h.block (x := x) (p := fun n i _ => p n i) g (fun i _ => hq i)
    (fun i _ => he i) (fun i _ => hc i) (fun i _ => hm i)

variable {o : ι ⊕ Unit → ℕ} {r : α → Unit → ℝ} {s : ℝ}

theorem probeBase
    (h : N.Centering l o (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (r n)) (N.aug D x s)) :
    N.Centering l (o ∘ inl) A k D :=
  h.sub inl inl_injective

theorem changeProbeWidth
    (h : N.Centering l o (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (r n)) (N.aug D x s))
    (t : ℝ) :
    N.Centering l o (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (fun _ => t)) (N.aug D x t) := by
  apply h.changeWidths
  · rw [N.width_aug, tendsto_pi_nhds]
    rintro (i|_)
    · exact h.width (inl i)
    · exact tendsto_const_nhds
  · rintro (i|_) (j|_) hij <;> first | rfl | exact (hij rfl).elim

end Centering

section Canon

/-- Forward-edge wave at stage `n`: exact mixed degree, long negative window. -/
@[expose] def longWave (q : ℍ) (n : ℕ) : WaveSum :=
  .single q (-(n + 2)) 0

private theorem long (n : ℕ) : (1 : ℝ) < 0 - -(n + 2) := by
  linarith

@[simp] theorem longWave_zero (n : ℕ) : longWave 0 n = 0 :=
  WaveSum.single_zero ..

@[simp] theorem q_longWave (q : ℍ) (n : ℕ) : (longWave q n).q = q :=
  WaveSum.q_single _ (long _)

@[simp] theorem amp_longWave (q : ℍ) (n : ℕ) : (longWave q n).amp = 8 * ‖q‖ :=
  WaveSum.amp_single _ (long _)

theorem star_longWave (q : ℍ) (n : ℕ) :
    star (longWave q n) = WaveSum.single (star q) 0 (n + 2) := by
  simp [longWave]

private theorem tendsto_length : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop

theorem tendsto_err_longWave (q : ℍ) :
    Tendsto (fun n => (longWave q n).err) atTop (𝓝 0) := by
  simpa [Function.comp_def, ← star_longWave] using
    (WaveSum.tendsto_err_single (star q) 0).comp tendsto_length

theorem tendsto_comass_longWave (q : ℍ) :
    Tendsto (fun n => (longWave q n).comass) atTop (𝓝 0) := by
  simpa [Function.comp_def, ← star_longWave] using
    (WaveSum.tendsto_mass_single (star q) 0).comp tendsto_length

/-- Canonical centering addition, given a forward direction. -/
@[expose] def canon (ord : ι → ℕ) (D : QHerm ι) (n : ℕ) : WGraph ι where
  edge i j :=
    if ord i < ord j then longWave (D j i) n
    else if ord j < ord i then star (longWave (D i j) n)
    else 0
  diag i := by simp
  rev i j := by
    rcases lt_trichotomy (ord i) (ord j) with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]

variable {ord : ι → ℕ} (D : QHerm ι) (n : ℕ) {i j : ι}

theorem canon_lt (h : ord i < ord j) :
    canon ord D n i j = longWave (D j i) n := ite_eq_left h

theorem canon_gt (h : ord j < ord i) :
    canon ord D n i j = star (longWave (D i j) n) := by
  rw [← canon_lt D n h, Edges.rev]

theorem canon_tie (h : ord i = ord j) :
    canon ord D n i j = 0 := by simp [canon, h]

theorem canon_eq_zero (h : D j i = 0) :
    canon ord D n i j = 0 := by
  have h' : D i j = 0 := by rw [← D.star_apply, h, star_zero]
  simp [canon, h, h']

theorem q_canon_of_ne (h : ord i ≠ ord j) :
    (canon ord D n i j).q = D j i := by
  rcases h.lt_or_gt with h | h
  · rw [canon_lt D n h, q_longWave]
  · rw [canon_gt D n h, WaveSum.q_star, q_longWave, D.star_apply]

theorem q_canon (ho : Injective ord) (h : i ≠ j) :
    (canon ord D n i j).q = D j i :=
  q_canon_of_ne D n (ho.ne h)

theorem canon_spec_ties (h : ∀ i j, i ≠ j → ord i = ord j → D j i = 0) :
    N.Centering atTop ord (canon ord D) (fun _ => N.width D) D where
  width i := tendsto_const_nhds
  q := by
    intro i j hne
    by_cases hij : ord i = ord j
    · simp [canon_tie D _ hij, h i j hne hij]
    · simp [q_canon_of_ne D _ hij]
  err i j := by
    rcases lt_trichotomy (ord i) (ord j) with h | h | h
    · simpa [canon_lt D _ h] using tendsto_err_longWave (D j i)
    · simp [canon_tie D _ h]
    · simpa [canon_gt D _ h] using tendsto_err_longWave (D i j)
  forward := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · simpa [canon_lt D _ h] using tendsto_comass_longWave (D j i)
    · simp [canon_tie D _ h]

theorem canon_spec (ho : Injective ord) :
    N.Centering atTop ord (canon ord D) (fun _ => N.width D) D :=
  N.canon_spec_ties D (fun _ _ h he => (ho.ne h he).elim)

theorem exists_centering [Finite ι] :
    ∃ (o : ι → ℕ) (A : ℕ → WGraph ι),
      N.Centering atTop o A (fun _ => N.width D) D := by
  obtain ⟨o, ho⟩ := Countable.exists_injective_nat ι
  exact ⟨o, _, N.canon_spec D ho⟩

end Canon

/-- Resolve ties. -/
theorem refine_order [Finite ι] (ord : ι → ℕ) :
    ∃ o : ι → ℕ, Injective o ∧ ∀ i j, o i ≤ o j → ord i ≤ ord j := by
  cases nonempty_fintype ι
  let n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let o (i) := ord i * n + (e i).val
  have h (i j) : o i ≤ o j → ord i ≤ ord j := by
    contrapose!; intro hij
    calc o j < ord j * n + n := add_lt_add_right (e j).isLt _
         _ = (ord j + 1) * n := by ring
         _ ≤ ord i * n := Nat.mul_le_mul_right _ hij
         _ ≤ o i := Nat.le_add_right ..
  refine ⟨o, fun {i j} hij => ?_, h⟩
  have hij' := (h i j hij.le).antisymm (h j i hij.ge)
  dsimp [o] at hij
  rw [hij'] at hij
  exact e.injective (Fin.ext (Nat.add_left_cancel hij))

theorem Centering.resolve {N : Numerics} [Finite ι] {ord : ι → ℕ} {l : Filter α}
    {A : α → WGraph ι} {k : α → ι → ℝ} {D : QHerm ι} (h : N.Centering l ord A k D) :
    ∃ o : ι → ℕ, Injective o ∧ N.Centering l o A k D := by
  obtain ⟨o, ho, hord⟩ := refine_order ord
  exact ⟨o, ho, h.monoOrder hord⟩

/-- Probe-edge waves when the probe is the *first* vertex;
data stored on edges directed towards the probe. -/
@[expose] def longProbe (x : QCol ι) (n : ℕ) (i : ι) : WaveSum :=
  star (longWave (x i ()) n)

@[simp] theorem q_longProbe (x : QCol ι) (n : ℕ) (i : ι) :
    (longProbe x n i).q = star (x i ()) := by simp [longProbe]

theorem tendsto_mass_longProbe (x : QCol ι) (i : ι) :
    Tendsto (fun n => (longProbe x n i).mass) atTop (𝓝 0) := by
  simpa [longProbe] using tendsto_comass_longWave (x i ())

theorem tendsto_err_longProbe (x : QCol ι) (i : ι) :
    Tendsto (fun n => (longProbe x n i).err) atTop (𝓝 0) := by
  simpa [longProbe] using tendsto_err_longWave (x i ())

theorem longProbe_eq_zero {x : QCol ι} {i : ι} (hi : x i () = 0) (n : ℕ) :
    longProbe x n i = 0 := by simp [longProbe, hi]

@[simp] theorem longProbe_zero (n : ℕ) : longProbe (0 : QCol ι) n = 0 :=
  funext fun _ => longProbe_eq_zero rfl n

theorem Centering.plusProbe {N : Numerics} {ord : ι → ℕ} {D : QHerm ι}
    {A : ℕ → WGraph ι} {k : ℕ → ι → ℝ} (h : N.Centering atTop ord A k D)
    (x : QCol ι) (t : ℝ) :
    N.Centering atTop (Sum.elim (fun i => ord i + 1) (fun _ => 0))
      (fun n => (A n).aug (longProbe x n))
      (fun n => Sum.elim (k n) (fun _ => t)) (N.aug D x t) := by
  have g : N.Centering atTop (fun i => ord i + 1) A k D :=
    h.monoOrder (by simp)
  exact g.withProbe _ _ (by simp) (tendsto_err_longProbe x)
    (by simp) (fun i _ => tendsto_mass_longProbe x i)

section Loss

variable [Fintype ι]

section
variable [N.Basic] (B : WGraph ι) (k : ι → ℝ) (p : ι → WaveSum)

theorem loss_mono : Monotone (N.loss B k p) := by
  intro s t h
  unfold loss
  linarith only [N.vol_aug_secant_le B k p h]

theorem loss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ N.loss B k p t :=
  sub_nonneg.mpr (N.vol_aug_le B k p ht)

theorem loss_zero_probe {t : ℝ} (ht : 0 ≤ t) : N.loss B k 0 t = 0 := by
  rw [loss, N.vol_aug_zero, max_eq_right ht, sub_self]

end

variable [N.CenterLimit] {l : Filter α} {ord : ι ⊕ Unit → ℕ} {A : α → WGraph ι}
variable {p : α → ι → WaveSum} {k : α → ι → ℝ} {D : QHerm ι} {x : QCol ι}
variable {t : α → ℝ} {s : ℝ}

theorem V_tendsto_aug (B : WGraph ι)
    (h : N.Centering l ord (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (fun _ => t n)) (N.aug D x s)) :
    Tendsto (fun n => N.vol ((B + A n).aug (p n)) (Sum.elim (k n) (fun _ => t n)))
      l (𝓝 (N.V (B.aug 0) (N.aug D x s))) := by
  simpa only [← Edges.aug_add, zero_add] using N.V_tendsto (B.aug 0) h

theorem loss_tendsto (B : WGraph ι)
    (h : N.Centering l ord (fun n => (A n).aug (p n))
      (fun n => Sum.elim (k n) (fun _ => t n)) (N.aug D x s)) :
    Tendsto (fun n => N.loss (B + A n) (k n) (p n) (t n)) l (𝓝 (N.Rt B D x s)) := by
  have ht : Tendsto t l (𝓝 s) := by simpa using h.width (inr ())
  exact (ht.mul (N.V_tendsto B h.probeBase)).sub (N.V_tendsto_aug B h)

end Loss

end OAI.NumberTheory.BSD.C09.Numerics
