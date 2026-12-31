module

public import OAI.NumberTheory.Langlands.EN.EmitterCore
public import OAI.NumberTheory.Langlands.EN.Em.Pair
public import OAI.NumberTheory.Langlands.ALab.Flag.Difference
public import OAI.NumberTheory.Langlands.BTDefs

/-!
# The emitter lattice

Paper 7, wave-entropy, `Wflag:thm:EN2-lattice`. We implement the lattice
structure, rank and BT structure using the general grading principles
collected in `EmCore`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.Em

open ALab Lab

variable {K : LabelKit} {G : Geo K} [EmCore G] {A B : ALab K}

theorem emit_ker_diff {x y : Em G A} {J : Lab K} {f : Map J A.lab} {z : State G J} :
    Emit A f z ((x.pair y).ker (.diff A)).state ↔ Emit A f z x.state ∧ Emit A f z y.state := by
  rw [emit_ker_iff, emit_pair_iff]
  rfl

theorem sup_spec {x y z : Em G A} :
    (x.pair y).ker (.diff A) ≤ z ↔ x ≤ z ∧ y ≤ z :=
  emit_ker_diff

theorem inf_spec {x y z : Em G A} :
    z ≤ (x.pair y).quot (.diff A) ↔ z ≤ x ∧ z ≤ y := by
  have h₁ : (Flag.diff A).p.comp (.inl A A) = -Hom.id A :=
    Hom.ext fun _ => zero_sub _
  have h₂ : (Flag.diff A).p.comp (.inr A A) = Hom.id A :=
    Hom.ext fun _ => sub_zero _
  rw [le_quot, pair_emit_iff, h₁, h₂, emit_neg_id]
  rfl

instance : Lattice (Em G A) where
  sup x y := (x.pair y).ker (.diff A)
  inf x y := (x.pair y).quot (.diff A)
  le_sup_left _ _ := (sup_spec.mp le_rfl).1
  le_sup_right _ _ := (sup_spec.mp le_rfl).2
  sup_le _ _ _ h k := sup_spec.mpr ⟨h, k⟩
  inf_le_left _ _ := (inf_spec.mp le_rfl).1
  inf_le_right _ _ := (inf_spec.mp le_rfl).2
  le_inf _ _ _ h k := inf_spec.mpr ⟨h, k⟩

theorem ker_diff (x y : Em G A) : (x.pair y).ker (.diff A) = x ⊔ y := rfl
theorem quot_diff (x y : Em G A) : (x.pair y).quot (.diff A) = x ⊓ y := rfl

/-- Emitting an arbitrary value into a join. -/
theorem emit_sup {x y : Em G A} {J : Lab K} {f : Map J A.lab} {z : State G J} :
    Emit A f z (x ⊔ y).state ↔ Emit A f z x.state ∧ Emit A f z y.state :=
  emit_ker_diff

omit [EmCore G] in
theorem le_translate_of_bounds {x y : Em G A} {l u : ℝ}
    (hx : c G A l ≤ x) (hy : y ≤ c G A u) :
    y ≤ x.translate (u-l) :=
  hy.trans (calc
    c G A u = (c G A l).translate (u-l) := by rw [translate_c, add_sub_cancel]
    _ ≤ _ := (translate_le_translate _).mpr hx)

theorem exists_le_translate (x y : Em G A) : ∃ s : ℝ, 0 ≤ s ∧ y ≤ x.translate s := by
  obtain ⟨l, -, -, hx, -⟩ := x.bounded
  obtain ⟨-, u, -, -, hy⟩ := y.bounded
  exact ⟨_, le_max_left 0 _, (le_translate_of_bounds hx hy).trans
    (EmCore.translate_le x (le_max_right ..))⟩

instance : Ranked (Em G A) where
  rk x := lon x.state
  rk_strictMono := by
    intro x y h
    obtain ⟨s, hs, k⟩ := exists_le_translate x y
    have hpos := lt_of_lt_of_le (sq_pos_of_pos (dist_pos.mpr h.ne)) (EmCore.ordered_sq hs h.le k)
    exact sub_pos.mp (pos_of_mul_pos_right hpos hs)
  rk_sup_add_rk_inf x y := by
    rw [add_comm, ← quot_diff, ← ker_diff, lon_quot_add_ker, lon_pair]

theorem rk_eq (x : Em G A) : rk x = lon x.state := rfl

@[simp] theorem rk_zero : rk (0 : Em G A) = 0 := lon_zero ..
@[simp] theorem rk_c (t : ℝ) : rk (c G A t) = t * rate G A.lab := lon_anchor ..

theorem rk_pair (x : Em G A) (y : Em G B) : rk (x.pair y) = rk x + rk y :=
  lon_pair ..

theorem rk_quot_add_ker {L Q : ALab K} (f : Flag A L Q) (x : Em G L) :
    rk (x.quot f) + rk (x.ker f) = rk x :=
  lon_quot_add_ker ..

/-- Sorting is nonexpansive. -/
theorem sort_dist (x y u v : Em G A) :
    dist (x ⊓ y) (u ⊓ v)^2 + dist (x ⊔ y) (u ⊔ v)^2 ≤
      dist x u ^ 2 + dist y v ^ 2 :=
  (dist_quot_ker (.diff A) (x.pair y) (u.pair v)).trans_eq (dist_pair_sq ..)

open MeasureTheory in
instance : BT (Em G A) where
  mass := rate G A.lab
  mass_nonneg := rate_nonneg ..
  shift := translate
  shift_zero := translate_zero
  shift_shift := translate_translate
  shift_mono h k := ((translate_le_translate _).mpr h).trans (EmCore.translate_le _ k)
  rk_shift x t := by rw [rk_eq, rk_eq, state_translate, lon_warm, mul_comm t]
  integrable_gap x y := by
    obtain ⟨s, hs, h⟩ := exists_le_translate x y
    rw [← Set.Icc_union_Ici_eq_Ici hs]
    apply IntegrableOn.union
    · exact AntitoneOn.integrableOn_isCompact isCompact_Icc fun _ _ _ _ k =>
        gap_anti_right (EmCore.translate_le _ k) _
    · refine integrableOn_zero.congr_fun (fun t ht => ?_) measurableSet_Ici
      exact (gap_eq_zero.mpr (h.trans (EmCore.translate_le _ ht))).symm

theorem mass_eq : BT.mass (Em G A) = rate G A.lab := rfl
theorem shift_eq (x : Em G A) (t : ℝ) : shift x t = x.translate t := rfl

@[simp] theorem state_shift (x : Em G A) (t : ℝ) : (shift x t).state = warm x.state t := rfl

theorem shift_origin (t : ℝ) : shift (0 : Em G A) t = c G A t := rfl

theorem scalar_bound (o x : Em G A) : IsScalarBound o x := by
  obtain ⟨s, _, h⟩ := exists_le_translate x o
  obtain ⟨t, _, k⟩ := exists_le_translate o x
  refine ⟨max s t, (shift_mono le_rfl (neg_le_neg (le_max_left s t))).trans ?_,
    k.trans (shift_mono le_rfl (le_max_right ..))⟩
  exact (shift_mono h le_rfl).trans_eq (ext (warm_neg ..))

theorem ordered_sq {x y : Em G A} {s : ℝ} (hs : 0 ≤ s) (h : x ≤ y)
    (k : y ≤ shift x s) :
    dist x y ^ 2 ≤ s * (rk y - rk x) :=
  EmCore.ordered_sq hs h k

theorem dist_shift_sq (x y : Em G A) (t : ℝ) :
    dist (shift x t) y ^ 2 =
      dist x y ^ 2 + 2*t*(rk x - rk y) + t^2 * BT.mass (Em G A) :=
  dist_warm_sq ..

end OAI.NumberTheory.Langlands.EN.Em
