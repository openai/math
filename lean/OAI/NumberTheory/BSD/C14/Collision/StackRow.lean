module

public import OAI.NumberTheory.BSD.C14.Collision.Rows
public import OAI.NumberTheory.BSD.C14.Collision.Comparing

/-!
# Arrays of signals and actions

Repeat the words in disjoint rows and take weighted sums / simultaneous actions.
We work with signals divided by N.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

lemma Npos : 0 < D.N := one_pos.trans_le D.N_ge

lemma Nle : D.N ≤ p.X :=
  (D.B_size (D.z 0)).symm.trans_le (Bound.size_le (D.B_cap _) p.X_pos.le)

variable {a : ℕ} {c d : Weights} {t : ℝ}

lemma div_N (ht : 0 < t) : 0 < t / D.N := div_pos ht D.Npos

lemma div_N_le (ht : 0 < t) : t / D.N ≤ t := div_le_self ht.le D.N_ge

/-- Sector signal. -/
def signal (c : Weights) (r : R) : K.X :=
  c.stack fun a => dil D.N⁻¹ (D.H (D.x a) r)

/-- Fresh term. -/
def bass (c : Weights) : K.X :=
  c.stack fun a => dil D.N⁻¹ (D.B (D.z a))

@[simp] lemma signal_zero : D.signal 0 = fun _ => 0 := rfl

lemma signal_one (ht : 0 < t) :
    D.signal (oneRow a t) = fun r => dil (t / D.N) (D.H (D.x a) r) := by
  funext r
  simp [signal, stack_one ht, ← dil_mul ht.le (inv_pos.mpr D.Npos).le, div_eq_mul_inv]

lemma signal_add (c d) :
    D.signal (c+d) = fun r => cadd (D.signal c r) (D.signal d r) := by
  funext r
  apply stack_add (S := K.blocks D.row)
  intro a
  apply K.blocks_on _ _ (D.patch_row _)
  refine ((((D.H_inputs _).step r).dil _).supp.over).mono ?_
  rw [← D.win_x]
  exact D.win_patch (by simp) (by simp)

lemma signal_scale (ht : 0 < t) :
    D.signal (c.scale t) = fun r => dil t (D.signal c r) :=
  funext fun _ => stack_scale ht

@[simp] lemma bass_zero : D.bass 0 = 0 := rfl

lemma bass_one (ht : 0 < t) :
    D.bass (oneRow a t) = dil (t / D.N) (D.B (D.z a)) := by
  simp [bass, stack_one ht, ← dil_mul ht.le (inv_pos.mpr D.Npos).le, div_eq_mul_inv]

lemma bass_add (c d) : D.bass (c+d) = cadd (D.bass c) (D.bass d) := by
  apply stack_add (S := K.blocks D.row)
  intro a
  apply K.blocks_on _ _ (D.patch_row _)
  refine ((D.B_split _).dil _).supp.over.mono ?_
  rw [← D.win_z]
  exact D.win_patch (by simp) (by simp)

lemma bass_scale (ht : 0 < t) : D.bass (c.scale t) = dil t (D.bass c) := stack_scale ht

lemma bass_move (c π) : D.bass (c.move π) = K.move (D.rowPerm π) (D.bass c) := by
  induction c with
  | zero => simp
  | one a t ht =>
    rw [oneRow_move, D.bass_one ht, D.bass_one ht, K.move_dil, D.B_move, D.rename_z]
  | add _ _ _ ih jh =>
    rw [add_move, D.bass_add, D.bass_add, ih, jh, K.move_cadd]

lemma signal_inputs (c) :
    Inputs K D.twins (D.win c.rows ∅) (D.signal c) := by
  induction c with
  | zero => exact Inputs.const (K.step_zero _)
  | one a t ht =>
    rw [D.signal_one ht, rows_oneRow, D.win_x]
    exact (D.H_inputs _).dil _
  | add _ _ h ih jh =>
    rw [D.signal_add]
    exact (ih.mono (D.win_mono h.left.rows le_rfl)).cadd
      (jh.mono (D.win_mono h.right.rows le_rfl))

lemma bass_step (c : Weights) : K.Step (bits (D.win ∅ c.rows)) (D.bass c) := by
  induction c with
  | zero => exact K.step_zero _
  | one a t ht =>
    rw [D.bass_one ht, rows_oneRow, D.win_z]
    exact (D.B_split _).toStep.dil _
  | add _ _ h ih jh =>
    rw [D.bass_add]
    exact (ih.mono (bits_mono (D.win_mono le_rfl h.left.rows))).cadd
      (jh.mono (bits_mono (D.win_mono le_rfl h.right.rows)))

@[simp] lemma len_signal (c r) : len (D.signal c r) = 0 := by
  induction c with
  | zero => simp
  | one a t ht => simp [D.signal_one ht, len_dil (D.div_N ht).le, D.H_center]
  | add _ _ _ ih jh => rw [D.signal_add, len_cadd, ih, jh, zero_add]

@[simp] lemma len_bass (c) : len (D.bass c) = 0 := by
  induction c with
  | zero => simp
  | one a t ht => simp [D.bass_one ht, len_dil (D.div_N ht).le, D.B_center]
  | add _ _ _ ih jh => rw [D.bass_add, len_cadd, ih, jh, zero_add]

lemma bass_bound (ht : 0 < t) :
    Bound (D.bass (oneRow a t)) (t*p.X) := by
  rw [D.bass_one ht]
  exact (Bound.dil (D.B_cap _) (D.div_N ht).le).mono
    (mul_le_mul_of_nonneg_right (D.div_N_le ht) p.X_pos.le)

lemma signal_bound (ht : 0 < t) (r) :
    Bound (D.signal (oneRow a t) r) (t*p.X) := by
  rw [D.signal_one ht]
  exact (Bound.dil (D.H_cap _ _) (D.div_N ht).le).mono
    (mul_le_mul_of_nonneg_right (D.div_N_le ht) p.X_pos.le)

lemma bass_over (c) : K.Over (D.patch ∅ c.rows) (D.bass c) :=
  (D.bass_step _).supp.over.mono (D.win_patch (by simp) le_rfl)

lemma signal_over (c r) : K.Over (D.patch c.rows ∅) (D.signal c r) :=
  ((D.signal_inputs c).step r).supp.over.mono (D.win_patch le_rfl (by simp))

lemma size_bass (c) : size (D.bass c)^2 = c.budget := by
  induction c with
  | zero => simp
  | one a t ht =>
    rw [D.bass_one ht, size_dil (D.div_N ht).le, D.B_size,
      div_mul_cancel₀ _ D.Npos.ne', budget_oneRow ht]
  | add c d h ih jh =>
    rw [D.bass_add, size_sq_cadd, ih, jh, h.budget,
      K.pair_eq_over (D.patch_disj (by simp) (Finset.disjoint_coe.mpr h))
        (D.bass_over c) (D.bass_over d)]
    simp

lemma bass_envelope (c) : Envelope 0 (D.bass c) (p.X^2 * c.budget) := by
  induction c with
  | zero => simpa using (envelope_zero (K := K))
  | one a t ht =>
    rw [budget_oneRow ht, mul_comm, ← mul_pow]
    exact (D.bass_bound ht).envelope (D.len_bass _)
  | add c d h ih jh =>
    rw [D.bass_add, h.budget, mul_add]
    exact envelope_stack (D.patch_disj (by simp) (Finset.disjoint_coe.mpr h))
      (D.bass_over c) (D.bass_over d) ih jh

lemma signal_envelope (c r) : Envelope 0 (D.signal c r) (p.X^2 * c.budget) := by
  induction c with
  | zero => simpa using (envelope_zero (K := K))
  | one a t ht =>
    rw [budget_oneRow ht, mul_comm, ← mul_pow]
    exact (D.signal_bound ht r).envelope (D.len_signal ..)
  | add c d h ih jh =>
    rw [D.signal_add, h.budget, mul_add]
    exact envelope_stack (D.patch_disj (Finset.disjoint_coe.mpr h) (by simp))
      (D.signal_over c r) (D.signal_over d r) ih jh

/-- The fresh term can be added across the comparison map. We do
this one row at a time, so splitting one term suffices. -/
lemma bass_comparison {u w : Finset ℕ} {n : ℕ} {f : R → K.X}
    (M : Comparison K D.twins w n)
    (hu : u ⊆ w) (hc : D.win ∅ c.rows ⊆ w)
    (hd : Disjoint u (D.win ∅ c.rows))
    (hf : Inputs K D.twins u f) :
    M.lam (fun r => cadd (f r) (D.bass c)) = cadd (M.lam f) (D.bass c) := by
  induction c generalizing u f with
  | zero => simp
  | one a t ht =>
    rw [rows_oneRow, D.win_z] at hc hd
    rw [D.bass_one ht]
    exact M.add hu hc hd hf ((D.B_split _).dil _)
  | add c d h ih jh =>
    have l := D.win_mono (A := ∅) le_rfl h.left.rows
    have r := D.win_mono (A := ∅) le_rfl h.right.rows
    let v := u ∪ D.win ∅ c.rows
    have ul : u ⊆ v := Finset.subset_union_left
    have cl : D.win ∅ c.rows ⊆ v := Finset.subset_union_right
    have hv : v ⊆ w := Finset.union_subset hu (l.trans hc)
    have vd : Disjoint v (D.win ∅ d.rows) :=
      Finset.disjoint_union_left.mpr ⟨hd.mono_right r, D.win_disj (by simp) h⟩
    let s := insert (Addr.slot M.aux n) (bits v)
    have vs : bits v ⊆ s := Finset.subset_insert _ _
    have sd : Disjoint s (bits (D.win ∅ d.rows)) := by simp [s,vd]
    have bc := (D.bass_step c).mono (bits_mono cl)
    have assoc {y} (hy : K.On s y) :
        cadd y (D.bass (c+d)) = cadd (cadd y (D.bass c)) (D.bass d) := by
      rw [D.bass_add]
      exact (K.rotates sd hy (bc.supp.mono vs) (D.bass_step d).supp).assoc.symm
    have hf' := hf.mono ul
    simp_rw [fun k => assoc ((hf'.step k).supp.mono vs)]
    rw [assoc (M.on hv hf'),
      jh hv (r.trans hc) vd (hf'.cadd (.const bc)),
      ih hu (l.trans hc) (hd.mono_right l) hf]

/-! ## Grouped gates -/

def rowGate (a : ℕ) (i : Vertex p) : Gate := D.g (D.x a) (D.z a) i

lemma rowGate_on (a i) : (D.rowGate a i).On (D.win {a} {a}) := by
  rw [D.win_one]
  exact D.g_on (D.x_z a a) i

def spin (c : Weights) (i : Vertex p) : Gate :=
  c.rows.noncommProd (fun a => D.rowGate a i) (fun a _ b _ h => by
    have d : Disjoint ({a} : Finset ℕ) {b} := by simpa
    exact (D.rowGate_on a i).commute (D.rowGate_on b i)
      (Finset.disjoint_coe.mpr (D.win_disj d d)))

@[simp] lemma spin_zero (i) : D.spin 0 i = 1 := by simp [spin]
@[simp] lemma spin_one (i) : D.spin (oneRow a t) i = D.rowGate a i := by simp [spin]
@[simp] lemma spin_scale (i) : D.spin (c.scale t) i = D.spin c i := rfl

lemma spin_add (h : c.Sep d) (i) : D.spin (c+d) i = D.spin c i * D.spin d i :=
  Finset.noncommProd_union_of_disjoint h.rows _ _

lemma spin_move (c π i) :
    D.spin (c.move π) i = Gate.rename (D.rowPerm π).bit.toEmbedding (D.spin c i) := by
  induction c with
  | zero => simp
  | one a t ht =>
    rw [oneRow_move, D.spin_one, D.spin_one, rowGate, rowGate,
      D.g_move (D.x_z a a), D.rename_x, D.rename_z]
  | add _ _ h ih jh =>
    rw [add_move, D.spin_add (h.move π), D.spin_add h, ih, jh, map_mul]

lemma spin_on (c i) : (D.spin c i).On (D.win c.rows c.rows) := by
  induction c with
  | zero => simp
  | one a t ht => rw [D.spin_one]; exact D.rowGate_on a i
  | add _ _ h ih jh =>
    rw [D.spin_add h]
    exact (ih.mono (D.win_mono h.left.rows h.left.rows)).mul
      (jh.mono (D.win_mono h.right.rows h.right.rows))

lemma spin_commute (h : c.Sep d) (i j) : Commute (D.spin c i) (D.spin d j) :=
  (D.spin_on c i).commute (D.spin_on d j)
    (Finset.disjoint_coe.mpr (D.win_disj h h))

/-! ## Cluster legs -/

def stem (c : Weights) (y : K.X) : K.X := cadd y (D.bass c)
def leaf (c : Weights) (y : K.X) (i : Vertex p) : K.X := K.act (D.spin c i) y
def leg (c : Weights) (y : K.X) : Option (Vertex p) → K.X
| none => D.stem c y
| some i => D.leaf c y i

@[simp] lemma stem_zero (y) : D.stem 0 y = y := by simp [stem]
@[simp] lemma leaf_zero (y i) : D.leaf 0 y i = y := by simp [leaf]
@[simp] lemma leg_zero (y l) : D.leg 0 y l = y := by cases l <;> simp [leg]

@[simp] lemma len_stem (c y) : len (D.stem c y) = len y := by simp [stem,len_cadd]
@[simp] lemma len_leaf (c y i) : len (D.leaf c y i) = len y := K.len_act ..
@[simp] lemma len_leg (c y l) : len (D.leg c y l) = len y := by cases l <;> simp [leg]

lemma leg_scale (ht : 0 < t) (c y l) : D.leg (c.scale t) (dil t y) l = dil t (D.leg c y l) := by
  cases l <;> simp [leg, stem, leaf, D.bass_scale ht, dil_cadd, K.act_dil]

lemma stem_move (c π y) :
    D.stem (c.move π) (K.move (D.rowPerm π) y) = K.move (D.rowPerm π) (D.stem c y) := by
  rw [stem,stem,D.bass_move,K.move_cadd]

lemma leaf_move (c π y i) :
    D.leaf (c.move π) (K.move (D.rowPerm π) y) i = K.move (D.rowPerm π) (D.leaf c y i) := by
  rw [leaf,leaf,D.spin_move,K.move_act]

lemma leg_move (c π y l) :
    D.leg (c.move π) (K.move (D.rowPerm π) y) l = K.move (D.rowPerm π) (D.leg c y l) := by
  cases l <;> simp [leg,stem_move,leaf_move]

lemma cont_stem (c) : Continuous (D.stem c) :=
  by
    unfold stem
    have h := (continuous_cadd (X := K.X)).comp (continuous_id.prodMk (continuous_const (y := D.bass c)))
    exact h

lemma cont_leaf (c i) : Continuous (fun y => D.leaf c y i) :=
  (K.isometry_act _).continuous

lemma leaf_chord (c y y' u i) :
    D.leaf c (chord y y' u) i = chord (D.leaf c y i) (D.leaf c y' i) u :=
  K.act_chord ..

lemma dist_leaf (c y y' i) : dist (D.leaf c y i) (D.leaf c y' i) = dist y y' :=
  K.dist_act ..

variable {I J : Set ℕ} {y y' : K.X}

abbrev Home (y : K.X) := K.Over (D.patch Set.univ ∅) y

lemma home_of (hy : K.Over (D.patch I ∅) y) : D.Home y :=
  hy.mono (D.patch_mono (Set.subset_univ _) le_rfl)

lemma stem_chord (hy : D.Home y) (hy' : D.Home y') (c u) :
    D.stem c (chord y y' u) = chord (D.stem c y) (D.stem c y') u := by
  simpa [stem] using (K.chord_add_over (D.patch_cross _ _) hy (D.bass_over c)
    hy' (D.bass_over c) u).symm

lemma dist_stem (hy : D.Home y) (hy' : D.Home y') (c) :
    dist (D.stem c y) (D.stem c y') = dist y y' := by
  rw [stem,stem,cadd_comm y,cadd_comm y']
  exact K.dist_ext_over (D.patch_cross _ _).symm (D.bass_over c) hy hy'

lemma dist_leg (hy : D.Home y) (hy' : D.Home y') (c l) :
    dist (D.leg c y l) (D.leg c y' l) = dist y y' := by
  cases l
  · exact D.dist_stem hy hy' c
  · exact D.dist_leaf ..

lemma radius (hy : D.Home y) (c i) :
    dist (D.leaf c (D.stem c y) i) (D.leaf c y i) ^ 2 = c.budget := by
  have z := K.dist_ext_over (D.patch_cross _ _) hy (D.bass_over c) (over_zero K _)
  rw [dist_origin, cadd_zero] at z
  rw [D.dist_leaf, stem, z, D.size_bass]

lemma envelope_leg (c) (hy : D.Home y) (h : Envelope 0 y (p.X^2 * c.budget)) (l) :
    Envelope 0 (D.leg c y l) (2 * (p.X^2 * c.budget)) := by
  rw [two_mul]
  cases l with
  | none =>
    exact envelope_stack (D.patch_cross _ _) hy (D.bass_over c) h (D.bass_envelope c)
  | some i =>
    have k := h.act (D.spin c i)
    rw [K.act_zero] at k
    exact k.weaken (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) c.budget_nonneg))

/-! ## Concatenating legs -/

/-- Both array and flag are supported in the row set. -/
structure Here (I : Set ℕ) (c : Weights) (y : K.X) : Prop where
  rows : ↑c.rows ⊆ I
  over : K.Over (D.patch I I) y

lemma here_of (hc : ↑c.rows ⊆ I) (hy : K.Over (D.patch I ∅) y) : D.Here I c y :=
  ⟨hc,hy.mono (D.patch_mono le_rfl (Set.empty_subset _))⟩

lemma here_bass (hc : ↑c.rows ⊆ I) : D.Here I c (D.bass c) :=
  ⟨hc,(D.bass_over c).mono (D.patch_mono (Set.empty_subset _) hc)⟩

lemma here_signal (c : Weights) (r) : D.Here c.rows c (D.signal c r) :=
  D.here_of le_rfl (D.signal_over c r)

variable {D}

lemma Here.part (h : D.Here I d y) (k : c.Part d) : D.Here I c y :=
  ⟨fun _ ha => h.rows (k.rows ha), h.over⟩

lemma Here.clear (h : D.Here I c y) : D.Here I 0 y := ⟨by simp,h.over⟩

lemma Here.sep (h : D.Here I c y) (k : D.Here J d y') (hd : Disjoint I J) : c.Sep d :=
  Finset.disjoint_coe.mp (hd.mono h.rows k.rows)

lemma Here.stem (h : D.Here I c y) : D.Here I c (D.stem c y) :=
  ⟨h.rows,h.over.cadd (D.here_bass h.rows).over⟩

lemma Here.leaf (h : D.Here I c y) (i) : D.Here I c (D.leaf c y i) :=
  ⟨h.rows,h.over.act (D.spin_on c i) (by rw [← coe_bits]; exact D.win_patch h.rows h.rows)⟩

lemma Here.leg (h : D.Here I c y) (l) : D.Here I c (D.leg c y l) := by
  cases l
  · exact h.stem
  · exact h.leaf _

lemma Here.fixed (h : D.Here I c y) (hd : Disjoint ↑d.rows I) (i) :
    K.act (D.spin d i) y = y :=
  h.over.act_fix (D.spin_on d i) (by rw [← coe_bits]; exact D.win_vs_patch hd hd)

variable (D)

lemma stem_add (hd : Disjoint I J) (h : D.Here I c y) (k : D.Here J d y') :
    D.stem (c+d) (cadd y y') = cadd (D.stem c y) (D.stem d y') := by
  rw [stem,D.bass_add]
  exact K.interchange_over (D.patch_disj hd hd) h.over k.over
    (D.here_bass h.rows).over (D.here_bass k.rows).over

lemma leaf_add (hd : Disjoint I J) (h : D.Here I c y) (k : D.Here J d y') (i) :
    D.leaf (c+d) (cadd y y') i = cadd (D.leaf c y i) (D.leaf d y' i) := by
  rw [leaf, D.spin_add (h.sep k hd), K.act_mul, K.act_cadd,
    h.fixed (hd.symm.mono_left k.rows), K.act_cadd]
  exact congrArg _ ((k.leaf i).fixed (hd.mono_left h.rows) i)

lemma leg_add (hd : Disjoint I J) (h : D.Here I c y) (k : D.Here J d y') (l) :
    D.leg (c+d) (cadd y y') l = cadd (D.leg c y l) (D.leg d y' l) := by
  cases l
  · exact D.stem_add hd h k
  · exact D.leaf_add hd h k _

end Problem
end OAI.NumberTheory.BSD.C14.Collision
