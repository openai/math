module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Submodular

/-!
Trace and d₁, paralleling [Score.Trace](../Score/Trace.lean).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
open SharedCat Set Filter Topology MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]
variable (f g : SimpleScore L) {a b : ℝ}

@[expose] def trace := f.lovasz size

@[simp] theorem trace_const (a) : (const a : SimpleScore L).trace = a * size (⊤ : L) := by
  simp [trace]

@[simp] theorem trace_zero : (0 : SimpleScore L).trace = 0 := lovasz_zero _

@[simp] theorem trace_ind (x : L) : (ind x).trace = size x := by simp [trace]

theorem trace_shift (a) : (f.shift a).trace = f.trace + a * size (⊤ : L) := by
  simp [trace,lovasz_shift]

theorem trace_scale (h : 0 ≤ a) : (f.scale a).trace = a*f.trace := lovasz_scale _ _ h

theorem trace_add : (f+g).trace = f.trace + g.trace :=
  lovasz_add _ _ _ size_inf_add_size_sup

@[gcongr] theorem trace_mono : Monotone (trace (L := L)) :=
  fun _ _ h => lovasz_le rfl rfl fun _ => size_mono (h _)

theorem trace_sub :
    f.trace - g.trace = ∫ t, size (f.level t) - size (g.level t) :=
  lovasz_sub_lovasz ..

theorem trace_modular : (f ⊓ g).trace + (f ⊔ g).trace = f.trace + g.trace := by
  rw [← sub_eq_sub_iff_add_eq_add,trace_sub,trace_sub]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [level_inf,level_sup]
  linarith [size_inf_add_size_sup (f.level t) (g.level t)]

@[simp] theorem trace_op : f.op.trace = -f.trace := by
  unfold trace
  have he : (size : Lᵒᵈ → ℝ) = fun x => size (⊤ : L) - size (OrderDual.ofDual x) :=
    funext size_dual
  rw [he,lovasz_sub_fn,lovasz_const_fn,lovasz_op,zero_sub]

@[expose] def d₁ := ∫ a, dist (f.level a) (g.level a)

omit [LengthLattice L] in
theorem integrable_d₁ : Integrable (fun a => dist (f.level a) (g.level a)) :=
  (f.prod g).integrable_level (fun p => dist p.1 p.2) (dist_self _) (dist_self _)

theorem d₁_trace : f.d₁ g = (f ⊔ g).trace - (f ⊓ g).trace := by
  simp only [trace_sub,level_sup,level_inf,d₁,LengthLattice.dist_eq]

theorem d₁_trace_inf : f.d₁ g = f.trace + g.trace - 2*(f ⊓ g).trace := by
  linarith [trace_modular f g,d₁_trace f g]

theorem d₁_trace_sup : f.d₁ g = 2*(f ⊔ g).trace - f.trace - g.trace := by
  linarith [trace_modular f g,d₁_trace f g]

section
omit [LengthLattice L]

theorem d₁_comm : f.d₁ g = g.d₁ f := by simp [d₁,dist_comm]

@[simp] theorem d₁_self : f.d₁ f = 0 := by simp [d₁]

theorem d₁_nonneg : 0 ≤ f.d₁ g := integral_nonneg fun _ => dist_nonneg

theorem d₁_triangle (k : SimpleScore L) : f.d₁ k ≤ f.d₁ g + g.d₁ k := by
  rw [d₁,d₁,d₁,← integral_add (integrable_d₁ ..) (integrable_d₁ ..)]
  exact integral_mono (integrable_d₁ ..) ((f.integrable_d₁ g).add (g.integrable_d₁ k))
    fun _ => dist_triangle ..

theorem d₁_pos {f g : SimpleScore L} (h : f ≠ g) : 0 < f.d₁ g := by
  obtain ⟨a,ha⟩ : ∃ a, f.level a ≠ g.level a :=
    not_forall.mp (fun hn => h (ext hn))
  let D (p : L × L) := dist p.1 p.2
  change 0 < ∫ a, D ((f.prod g).level a)
  rw [← lovasz_eq_integral _ D (dist_self _) (dist_self _)]
  exact lovasz_pos _ D (dist_self _) (dist_self _) (fun _ => dist_nonneg) (a := a)
    (dist_pos.mpr ha)

@[simp] theorem d₁_eq_zero : f.d₁ g = 0 ↔ f = g :=
  ⟨fun h => by_contra fun hn => (d₁_pos hn).ne' h, fun h => h ▸ d₁_self _⟩

instance : MetricSpace (SimpleScore L) where
  dist := d₁
  dist_self := d₁_self
  dist_comm := d₁_comm
  dist_triangle := d₁_triangle
  eq_of_dist_eq_zero := (d₁_eq_zero ..).mp

theorem dist_eq : dist f g = f.d₁ g := rfl

theorem d₁_le_of_level {K : Type*} [Lattice K] [BoundedOrder K] [MetricSpace K]
    {f g : SimpleScore L} {u v : SimpleScore K} {c}
    (h : ∀ a, dist (f.level a) (g.level a) ≤ c * dist (u.level a) (v.level a)) :
    f.d₁ g ≤ c * u.d₁ v := by
  rw [d₁,d₁,← integral_const_mul]
  exact integral_mono (integrable_d₁ ..) ((integrable_d₁ ..).const_mul _) h

theorem d₁_eq_of_level {K : Type*} [Lattice K] [BoundedOrder K] [MetricSpace K]
    {f g : SimpleScore L} {u v : SimpleScore K} {c}
    (h : ∀ a, dist (f.level a) (g.level a) = c * dist (u.level a) (v.level a)) :
    f.d₁ g = c * u.d₁ v := by simp_rw [d₁,h,integral_const_mul]

end

theorem d₁_of_le {f g : SimpleScore L} (h : f ≤ g) : f.d₁ g = g.trace - f.trace := by
  rw [d₁_trace,sup_eq_right.mpr h,inf_eq_left.mpr h]

theorem trace_strictMono : StrictMono (trace (L := L)) := by
  intro f g h
  exact sub_pos.mp ((d₁_of_le h.le) ▸ d₁_pos h.ne)

theorem eq_of_le_of_trace_le {f g : SimpleScore L} (h : f ≤ g) (ht : g.trace ≤ f.trace) :
    f = g := by
  by_contra hn
  exact (trace_strictMono (lt_of_le_of_ne h hn)).not_ge ht

theorem abs_trace_sub_le : |f.trace - g.trace| ≤ f.d₁ g := by
  rw [d₁_trace, abs_sub_le_iff]
  exact ⟨sub_le_sub (trace_mono le_sup_left) (trace_mono inf_le_right),
    sub_le_sub (trace_mono le_sup_right) (trace_mono inf_le_left)⟩

theorem d₁_add (k : SimpleScore L) : (f+k).d₁ (g+k) ≤ f.d₁ g := by
  rw [d₁_trace,d₁_trace]
  calc
    _ ≤ ((f ⊔ g) + k).trace - ((f ⊓ g) + k).trace := sub_le_sub
      (trace_mono (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl)))
      (trace_mono (le_inf (add_mono inf_le_left le_rfl) (add_mono inf_le_right le_rfl)))
    _ = _ := by rw [trace_add,trace_add]; ring

theorem d₁_add_add (u v : SimpleScore L) : (f+u).d₁ (g+v) ≤ f.d₁ g + u.d₁ v :=
  (d₁_triangle _ (g+u) _).trans (add_le_add (d₁_add ..)
    (by rw [add_comm g,add_comm g]; exact d₁_add ..))

@[simp] theorem d₁_shift (c) : (f.shift c).d₁ (g.shift c) = f.d₁ g := by
  rw [d₁_trace,d₁_trace,← shift_sup,← shift_inf,trace_shift,trace_shift]; ring

theorem d₁_scale (h : 0 ≤ a) : (f.scale a).d₁ (g.scale a) = a * f.d₁ g := by
  rw [d₁_trace,d₁_trace,← scale_sup,← scale_inf,trace_scale _ h,trace_scale _ h,mul_sub]

@[simp] theorem d₁_op : f.op.d₁ g.op = f.d₁ g := by
  rw [d₁_trace,d₁_trace,← op_inf,← op_sup,trace_op,trace_op]; ring

theorem d₁_sup (k : SimpleScore L) : (f ⊔ k).d₁ (g ⊔ k) ≤ f.d₁ g :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => dist_sup_right_le ..

theorem d₁_inf (k : SimpleScore L) : (f ⊓ k).d₁ (g ⊓ k) ≤ f.d₁ g :=
  integral_mono (integrable_d₁ ..) (integrable_d₁ ..) fun _ => dist_inf_right_le ..

theorem d₁_sup_sup (u v : SimpleScore L) : (f ⊔ u).d₁ (g ⊔ v) ≤ f.d₁ g + u.d₁ v :=
  (d₁_triangle _ (g ⊔ u) _).trans (add_le_add (d₁_sup ..)
    (by rw [sup_comm g,sup_comm g]; exact d₁_sup ..))

theorem d₁_inf_inf (u v : SimpleScore L) : (f ⊓ u).d₁ (g ⊓ v) ≤ f.d₁ g + u.d₁ v :=
  (d₁_triangle _ (g ⊓ u) _).trans (add_le_add (d₁_inf ..)
    (by rw [inf_comm g,inf_comm g]; exact d₁_inf ..))

theorem d₁_le_of_interval {f g u v : SimpleScore L} (hu : u ≤ f ⊓ g) (hv : f ⊔ g ≤ v) :
    f.d₁ g ≤ v.trace - u.trace := by
  rw [d₁_trace]
  exact sub_le_sub (trace_mono hv) (trace_mono hu)

theorem d₁_le {f g : SimpleScore L} (hf : const a ≤ f) (hg : const a ≤ g)
    (hf' : f ≤ const b) (hg' : g ≤ const b) :
    f.d₁ g ≤ (b-a) * size (⊤ : L) := by
  simpa [sub_mul] using d₁_le_of_interval (le_inf hf hg) (sup_le hf' hg')

theorem d₁_le_of_shift {f g : SimpleScore L} (hf : f ≤ g.shift a)
    (htr : g.trace ≤ f.trace) (ha : 0 ≤ a) :
    f.d₁ g ≤ 2*a * size (⊤ : L) := by
  have hg : g ≤ g.shift a := by simpa using shift_mono (show g ≤ g from le_rfl) ha
  have h := trace_mono (sup_le hf hg)
  rw [trace_shift] at h
  rw [d₁_trace_sup]
  linarith

omit [LengthLattice L] [MetricSpace L] in
theorem scale_half_add_self : (f+f).scale (1/2) = f := by
  ext t
  rw [level_scale _ (by norm_num : (0 : ℝ) < 1/2)]
  exact le_antisymm
    ((level_add_le_sup (show t+t ≤ t/(1/2) by linarith)).trans (sup_le le_rfl le_rfl))
    ((le_inf le_rfl le_rfl).trans (inf_le_level_add (by linarith)))

@[expose] def mid := (f+g).scale (1/2)

theorem d₁_mid_mid (u v : SimpleScore L) :
    (mid f u).d₁ (mid g v) ≤ (f.d₁ g + u.d₁ v)/2 := by
  rw [mid,mid,d₁_scale _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith [d₁_add_add f g u v]

omit [LengthLattice L] [MetricSpace L] in
@[simp] theorem mid_self : mid f f = f := scale_half_add_self _

omit [LengthLattice L] [MetricSpace L] in
theorem mid_comm : mid f g = mid g f := by rw [mid,mid,add_comm]

@[simp] theorem d₁_mid : f.d₁ (mid f g) = f.d₁ g / 2 := by
  have h₁ := d₁_mid_mid f f f g
  have h₂ := d₁_mid_mid f g g g
  rw [mid_self,d₁_self] at h₁ h₂
  linarith [d₁_triangle f (mid f g) g]

@[simp] theorem d₁_mid' : (mid f g).d₁ g = f.d₁ g / 2 := by
  rw [mid_comm,d₁_comm,d₁_mid,d₁_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore
