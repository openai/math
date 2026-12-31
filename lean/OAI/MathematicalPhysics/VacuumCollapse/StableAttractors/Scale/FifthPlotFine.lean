module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes

/-!
# Finer shifts

In the cap criterion (`Plot.Cap`) the key test shifts are finer than the claimed cap.
Here: API for this strict inequality of valuations; and notation `K.Sym`, `K.ASym`
for the special-symbol case of `Gauge.Sym` we often work with (all orders and
directions, sizes given by powers).

Sign crib: `K.Sym d b f x` says that at `x`, derivatives of order `n` have
valuation ≥ `-b - n*d` (and `f` has all fixed orders of regularity there).
`K.Fine d v` says that `v` has valuation > `d`, strictly more than paying
for one derivative in, say, a Taylor expansion of `f (x+v)`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

variable (K : Scale)

/-- Strictly finer than exponent `d` (valuation > `d`). See `fine_iff`. -/
def Fine {V : ℋ (Type*)} [∀ [Cur], Norm V] (d : ℝ) (v : ℋ V) : Prop :=
  ¬ K.Lo (-d) v

variable {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finer by coordinate. -/
def FineBox (c : ι → ℝ) (v : ℋ E) : Prop :=
  ∀ i : ι, K.Fine (c i) (Axes.coord i v)

/-- Symbol with anisotropic cap exponents `c` and size exponent `b`. -/
abbrev ASym (c : ι → ℝ) (b : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Sym ⊤ f x (fun i => K.val ^ (c i)) (K.val ^ b)

/-- Symbol with cap exponent `d` and size exponent `b`. -/
abbrev Sym (d b : ℝ) (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.g.Sym ⊤ f x (fun _ => K.val ^ d) (K.val ^ b)

variable {K} {a d : ℝ}

section

variable {U V : ℋ (Type*)}

section

variable [∀ [Cur], Norm U] {x x' : ℋ U}

theorem Fine.exists_bd (h : K.Fine d x) : ∃ e > d, K.Bd (-e) x := by
  obtain ⟨a, ha, hx⟩ := not_lo_iff.mp h
  exact ⟨-a, by simpa only [neg_neg] using neg_lt_neg ha, by rwa [neg_neg]⟩

theorem Bd.fine (h : K.Bd a x) (ha : a < -d) : K.Fine d x :=
  not_lo_iff.mpr ⟨_, ha, h⟩

theorem fine_iff : K.Fine d x ↔ ∃ e > d, K.Bd (-e) x :=
  ⟨Fine.exists_bd, fun ⟨_, he, h⟩ => h.fine (neg_lt_neg he)⟩

theorem Fine.bd (h : K.Fine d x) : K.Bd (-d) x :=
  (K.bd_or_lo (-d) x).resolve_right h

theorem Fine.mono (h : K.Fine d x) (ha : a ≤ d) : K.Fine a x :=
  fun hx => h (hx.mono (neg_le_neg ha))

theorem Negl.fine (h : K.Negl x) : K.Fine d x :=
  fun hx => hx.not_negl h

theorem Fine.mono_left [∀ [Cur], Norm V] {y : ℋ V} (h : K.Fine d x)
    (hle : Ev (‖y‖ ≤ ‖x‖)) : K.Fine d y :=
  fun hy => h (hy.mono_left hle)

theorem Fine.congr (h : K.Fine d x) (he : Ev (x = x')) : K.Fine d x' :=
  h.mono_left (by evt [he]; exact le_of_eq (congrArg _ he.symm))

end

variable [∀ [Cur], SeminormedAddCommGroup U] {x x' : ℋ U}

theorem Fine.zero : K.Fine d (0 : ℋ U) :=
  Negl.zero.fine

theorem Fine.norm (h : K.Fine d x) : K.Fine d ‖x‖ :=
  fun hx => h hx.of_norm

theorem Fine.of_norm (h : K.Fine d ‖x‖) : K.Fine d x :=
  fun hx => h hx.norm

theorem Fine.neg (h : K.Fine d x) : K.Fine d (-x) :=
  h.mono_left (by evt []; exact le_of_eq (norm_neg _))

theorem Fine.add (h : K.Fine d x) (h' : K.Fine d x') : K.Fine d (x + x') := by
  obtain ⟨_, ha, hx⟩ := not_lo_iff.mp h
  obtain ⟨_, ha', hx'⟩ := not_lo_iff.mp h'
  exact (hx.add_max hx').fine (max_lt ha ha')

theorem Fine.sub (h : K.Fine d x) (h' : K.Fine d x') : K.Fine d (x - x') :=
  (h.add h'.neg).congr (by evt []; exact (sub_eq_add_neg ..).symm)

theorem Fine.sum {J : Type*} (s : Finset J) {f : ℋ (J → U)}
    (h : ∀ j ∈ s, K.Fine d (f j)) : K.Fine d (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Fine.zero (K := K) (d := d) (U := U))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable [∀ [Cur], SeminormedAddCommGroup V] [∀ [Cur], SMulZeroClass U V]
  [∀ [Cur], IsBoundedSMul U V] {y : ℋ V}

theorem Bd.smul_fine (hx : K.Bd a x) (hy : K.Fine d y) :
    K.Fine (d - a) (x • y) := by
  obtain ⟨_, h, hy⟩ := not_lo_iff.mp hy
  exact (hx.smul hy).fine (by rw [neg_sub, sub_eq_add_neg]; exact add_lt_add_right h a)

theorem Fine.smul_bd (hx : K.Fine d x) (hy : K.Bd a y) :
    K.Fine (d - a) (x • y) := by
  obtain ⟨_, h, hx⟩ := not_lo_iff.mp hx
  exact (hx.smul hy).fine (by rw [add_comm, neg_sub, sub_eq_add_neg]; exact add_lt_add_right h a)

theorem Fine.smul (hy : K.Fine d y) (hx : K.Bd 0 x) : K.Fine d (x • y) := by
  simpa only [sub_zero] using hx.smul_fine hy

end

/-- A fixed continuous linear map preserves fineness. -/
theorem Fine.map {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {x : ℋ U} (hx : K.Fine d x) (L : U →L[ℝ] V) : K.Fine d (L x) :=
  (hx.norm.smul (K.const_bd ‖L‖)).mono_left (by
    evt []
    exact (L.le_opNorm _).trans (le_abs_self _))

variable {c c' : ι → ℝ} {x y : ℋ E}

theorem FineBox.congr (hx : K.FineBox c x) (he : Ev (x = y)) : K.FineBox c y :=
  fun i => (hx i).congr (by evt [he]; exact congrArg _ he)

theorem FineBox.mono (hx : K.FineBox c x) (hc : ∀ i, c' i ≤ c i) : K.FineBox c' x :=
  fun i => (hx i).mono (hc i)

theorem FineBox.zero : K.FineBox c (0 : ℋ E) :=
  fun i => Fine.zero.congr (by evt []; exact (map_zero _).symm)

theorem FineBox.neg (hx : K.FineBox c x) : K.FineBox c (-x) :=
  fun i => (hx i).neg.congr (by evt []; exact (map_neg ..).symm)

theorem FineBox.add (hx : K.FineBox c x) (hy : K.FineBox c y) : K.FineBox c (x + y) :=
  fun i => ((hx i).add (hy i)).congr (by evt []; exact (map_add ..).symm)

theorem FineBox.sub (hx : K.FineBox c x) (hy : K.FineBox c y) : K.FineBox c (x - y) :=
  fun i => ((hx i).sub (hy i)).congr (by evt []; exact (map_sub ..).symm)

theorem FineBox.smul (hx : K.FineBox c x) {t : ℋ ℝ} (ht : K.Bd 0 t) :
    K.FineBox c (t • x) :=
  fun i => ((hx i).smul ht).congr (by evt []; exact (map_smul ..).symm)

theorem FineBox.axis (i : ι) {t : ℋ ℝ} (ht : K.Fine (c i) t) :
    K.FineBox c (t • axis E i) := by
  classical
  intro j
  by_cases h : j = i
  · subst j
    exact ht.congr (by evt []; simp only [map_smul, Axes.coord_axis, ite_true, smul_eq_mul, mul_one])
  · exact Fine.zero.congr (by evt []; simp only [map_smul, Axes.coord_axis, ite_eq_right h, smul_zero])

theorem Fine.box (hx : K.Fine d x) : K.FineBox (fun _ => d) x :=
  fun i => hx.map (Axes.coord i)

theorem FineBox.fine [Finite ι] (hx : K.FineBox (fun _ => d) x) : K.Fine d x := by
  let := Fintype.ofFinite ι
  have hs : K.Fine d (∑ i : ι, Axes.coord i x • StableAttractors.axis E i) := by
    apply Fine.sum
    intro i _
    simpa only [sub_zero] using (hx i).smul_bd (K.const_bd (StableAttractors.axis E i))
  exact hs.congr (by evt []; exact Axes.expansion x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
