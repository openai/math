module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeCore

/-!
# Joining cubes and affine cubes

`cjoin i x y` interpolates two faces along axis `i`. To add an axis to a box, use
`Box.extend`. For affine cubes, each axis has a constant increment over its
opposite face (`Box.aff_iff`). As a consequence we get `Box.Aff.osc_le`.

Includes basic `AxBound` API, in particular the finite-scale Lipschitz estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section
noncomputable section

open Finset

section
variable {s : Finset ℕ} {i : ℕ} {α : Sort*}

/-! ### Joining two faces -/

/-- A cube consists of two faces. -/
theorem onCube_insert {p : Cu Prop} :
    OnCube (insert i s) p ↔ OnCube s p ∧ OnCube s (cshift {i} p) := by
  constructor
  · intro h
    exact ⟨h.subset (subset_insert ..),
      (h.shift (singleton_subset_iff.mpr (mem_insert_self ..))).subset (subset_insert ..)⟩
  · rintro ⟨h, h'⟩ j hj
    have he : bits.erase i ⊆ s := by
      intro k hk
      obtain ⟨hne, hk⟩ := mem_erase.mp hk
      exact (mem_insert.mp (hj hk)).resolve_left hne
    by_cases hi : i ∈ bits
    · have := h'.vertex he
      change vertex (bits.erase i ∪ {i}) p at this
      rwa [union_comm, singleton_union, insert_erase hi] at this
    · rw [erase_eq_of_notMem hi] at he
      exact h he

theorem onCube_erase (hi : i ∈ s) {p : Cu Prop} :
    OnCube s p ↔ OnCube (s.erase i) p ∧ OnCube (s.erase i) (cshift {i} p) := by
  rw [← onCube_insert, insert_erase hi]

/-- Join two cubes along axis `i`. Each cube is evaluated with `i` erased. -/
def cjoin (i : ℕ) (x y : Cu α) [CIdx] : α :=
  if i ∈ bits then vertex (bits.erase i) y else x

theorem cjoin_zero (hi : i ∉ s) (x y : Cu α) : OnCube s (cjoin i x y = x) :=
  fun _ h => ite_eq_right (fun h' => hi (h h'))

theorem cjoin_one (hi : i ∉ s) (x y : Cu α) :
    OnCube s (cshift {i} (cjoin i x y) = y) := by
  intro j h
  have hn : i ∉ bits := fun h' => hi (h h')
  change (if i ∈ (bits ∪ {i}) then vertex ((bits ∪ {i}).erase i) y
    else vertex (bits ∪ {i}) x) = y
  rw [union_comm, singleton_union, ite_eq_left (mem_insert_self ..), erase_insert hn, vertex_bits]

theorem onCube_cjoin (hi : i ∉ s) (x y : Cu α) (P : α → Prop) :
    OnCube (insert i s) (P (cjoin i x y)) ↔ OnCube s (P x) ∧ OnCube s (P y) := by
  rw [onCube_insert]
  refine and_congr ?_ ?_
  · exact ⟨fun h _ hj => (congrArg P (cjoin_zero hi x y hj)).mp (h hj),
      fun h _ hj => (congrArg P (cjoin_zero hi x y hj)).mpr (h hj)⟩
  · change OnCube s (P (cshift {i} (cjoin i x y))) ↔ _
    exact ⟨fun h _ hj => (congrArg P (cjoin_one hi x y hj)).mp (h hj),
      fun h _ hj => (congrArg P (cjoin_one hi x y hj)).mpr (h hj)⟩

theorem cdif_map_cjoin {F : Type*} [AddCommGroup F] (hi : i ∉ s)
    (f : α → F) (x y : Cu α) :
    cdif (insert i s) (f (cjoin i x y)) = cdif s (f y - f x) := by
  rw [cdif_insert' hi]
  apply cdif_congr
  intro j hj
  exact congrArg₂ (· - ·) (congrArg f (cjoin_one hi x y hj))
    (congrArg f (cjoin_zero hi x y hj))

theorem cdif_cjoin {E : Type*} [AddCommGroup E] (hi : i ∉ s) (x y : Cu E) :
    cdif (insert i s) (cjoin i x y) = cdif s (y - x) :=
  cdif_map_cjoin hi id x y

variable {b c : Box}

namespace Box

theorem dim_erase_add_one (hi : i ∈ b.axes) : (b.erase i).dim + 1 = b.dim :=
  card_erase_add_one hi

theorem step_erase_axes (hi : i ∈ b.axes) :
    b.step b.axes = b.len i * (b.erase i).step (b.erase i).axes := by
  rw [step_erase, axes_erase, ← step_insert _ (notMem_erase _ _), insert_erase hi]

theorem mesh_mono (ha : b.axes ⊆ c.axes) (h : ∀ i ∈ b.axes, b.len i ≤ c.len i) :
    b.mesh ≤ c.mesh :=
  b.mesh_le_iff.mpr ⟨c.mesh_nonneg, fun i hi => (h i hi).trans (c.len_le_mesh (ha hi))⟩

theorem mesh_withAxes_le (ha : s ⊆ b.axes) : (b.withAxes s).mesh ≤ b.mesh :=
  mesh_mono ha (fun _ _ => le_rfl)

theorem mesh_erase_le (b : Box) (i : ℕ) : (b.erase i).mesh ≤ b.mesh :=
  mesh_withAxes_le (erase_subset ..)

theorem mesh_empty (ha : b.axes = ∅) : b.mesh = 0 := by
  exact le_antisymm (b.mesh_le_iff.mpr (by simp [ha])) b.mesh_nonneg

/-- Add (or resize) axis `i`. -/
def extend (b : Box) (i : ℕ) (h : ℝ) (hp : 0 < h) (h1 : h ≤ 1) : Box where
  axes := insert i b.axes
  len j := if j = i then h else b.len j
  pos j := by split; exact hp; exact b.pos j
  le_one j := by split; exact h1; exact b.le_one j

variable {h : ℝ} {hp : 0 < h} {h1 : h ≤ 1}

@[simp] theorem axes_extend : (b.extend i h hp h1).axes = insert i b.axes := rfl

@[simp] theorem len_extend : (b.extend i h hp h1).len i = h := ite_eq_left rfl

theorem len_extend_of_ne {j : ℕ} (hj : j ≠ i) : (b.extend i h hp h1).len j = b.len j :=
  ite_eq_right hj

theorem dim_extend (hi : i ∉ b.axes) : (b.extend i h hp h1).dim = b.dim + 1 :=
  card_insert_of_notMem hi

theorem step_extend_of_notMem (hi : i ∉ s) :
    (b.extend i h hp h1).step s = b.step s :=
  prod_congr rfl fun _ hj => len_extend_of_ne (ne_of_mem_of_not_mem hj hi)

theorem step_extend (hi : i ∉ s) :
    (b.extend i h hp h1).step (insert i s) = h * b.step s := by
  rw [step_insert _ hi, len_extend, step_extend_of_notMem hi]

theorem mesh_extend_le {η : ℝ} (hb : b.mesh ≤ η) (hh : h ≤ η) :
    (b.extend i h hp h1).mesh ≤ η := by
  refine (mesh_le_iff _).mpr ⟨b.mesh_nonneg.trans hb, ?_⟩
  intro j hj
  by_cases e : j = i
  · subst j; rwa [len_extend]
  · rw [len_extend_of_ne e]
    exact (b.len_le_mesh ((mem_insert.mp hj).resolve_left e)).trans hb

variable {E : Type*} [SeminormedAddCommGroup E]

theorem N_erase_extend (hi : i ∉ b.axes) (x : Cu E) :
    ((b.extend i h hp h1).erase i).N x = b.N x := by
  unfold N
  rw [axes_erase, axes_extend, erase_insert hi, step_erase]
  apply sum_congr rfl
  intro s hs
  rw [step_extend_of_notMem (fun h' => hi (mem_powerset.mp hs h'))]

theorem osc_erase_extend (hi : i ∉ b.axes) (x : Cu E) :
    ((b.extend i h hp h1).erase i).osc x = b.osc x := by
  rw [← N_sub_vertex, N_erase_extend hi, N_sub_vertex]

theorem N_extend (hi : i ∉ b.axes) (x : Cu E) :
    (b.extend i h hp h1).N x = b.N x + b.N (cshift {i} x - x) / h := by
  rw [N_peel _ (show i ∈ _ from mem_insert_self ..), len_extend,
    N_erase_extend hi, N_erase_extend hi]

theorem osc_extend (hi : i ∉ b.axes) (x : Cu E) :
    (b.extend i h hp h1).osc x = b.osc x + b.N (cshift {i} x - x) / h := by
  rw [osc_peel _ (show i ∈ _ from mem_insert_self ..), len_extend,
    osc_erase_extend hi, N_erase_extend hi]

theorem N_extend_map_cjoin (hi : i ∉ b.axes) (f : α → E) (x y : Cu α) :
    (b.extend i h hp h1).N (f (cjoin i x y)) = b.N (f x) + b.N (f y - f x) / h := by
  rw [N_extend hi]
  have h0 : b.At (f (cjoin i x y) = f x) :=
    fun _ hj => congrArg f (cjoin_zero hi x y hj)
  have hsub : b.At (cshift {i} (f (cjoin i x y)) - f (cjoin i x y) = f y - f x) :=
    fun _ hj => congrArg₂ (· - ·) (congrArg f (cjoin_one hi x y hj)) (h0 hj)
  rw [N_congr _ hsub, N_congr _ h0]

theorem N_extend_cjoin (hi : i ∉ b.axes) (x y : Cu E) :
    (b.extend i h hp h1).N (cjoin i x y) = b.N x + b.N (y - x) / h :=
  N_extend_map_cjoin hi id x y

theorem osc_extend_map_cjoin (hi : i ∉ b.axes) (f : α → E) (x y : Cu α) :
    (b.extend i h hp h1).osc (f (cjoin i x y)) = b.osc (f x) + b.N (f y - f x) / h := by
  rw [osc_extend hi]
  have h0 : b.At (f (cjoin i x y) = f x) :=
    fun _ hj => congrArg f (cjoin_zero hi x y hj)
  have hsub : b.At (cshift {i} (f (cjoin i x y)) - f (cjoin i x y) = f y - f x) :=
    fun _ hj => congrArg₂ (· - ·) (congrArg f (cjoin_one hi x y hj)) (h0 hj)
  rw [N_congr _ hsub, osc_congr _ h0]

theorem osc_extend_cjoin (hi : i ∉ b.axes) (x y : Cu E) :
    (b.extend i h hp h1).osc (cjoin i x y) = b.osc x + b.N (y - x) / h :=
  osc_extend_map_cjoin hi id x y

end Box

/-! ### Affine cubes -/

section

variable {G : Type*} [AddCommMonoid G]

theorem vertex_affCu (s : Finset ℕ) (z : G) (v : ℕ → G) :
    vertex s (affCu z v) = z + ∑ i ∈ s, v i := rfl

@[simp] theorem vertex_empty_affCu (z : G) (v : ℕ → G) :
    vertex ∅ (affCu z v) = z := by
  rw [vertex_affCu, sum_empty, add_zero]

theorem vertex_insert_affCu (hi : i ∉ s) (z : G) (v : ℕ → G) :
    vertex (insert i s) (affCu z v) = vertex s (affCu z v) + v i := by
  rw [vertex_affCu, sum_insert hi, add_comm (v i), ← add_assoc, vertex_affCu]

theorem cshift_affCu (hi : i ∉ s) (z : G) (v : ℕ → G) :
    OnCube s (cshift {i} (affCu z v) = affCu z v + v i) := by
  intro j hj
  rw [cshift, union_comm, singleton_union, vertex_insert_affCu (fun h => hi (hj h)), vertex_bits]

theorem affCu_congr (z : G) {v w : ℕ → G} (h : ∀ i ∈ s, v i = w i) :
    OnCube s (affCu z v = affCu z w) :=
  fun _ hj => congrArg (z + ·) (sum_congr rfl fun i hi => h i (hj hi))

end

section

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
variable {r r' : ℝ} {x y : Cu E}

namespace Box

theorem aff_affCu (z : E) {v : ℕ → E} (h : ∀ i ∈ b.axes, ‖v i‖ ≤ r * b.len i) :
    b.Aff r (affCu z v) :=
  ⟨z, v, h, fun _ _ => rfl⟩

theorem aff_empty (ha : b.axes = ∅) (x : Cu E) : b.Aff r x := by
  refine ⟨vertex ∅ x, fun _ => 0, ?_, ?_⟩
  · simp [ha]
  · apply onCube_iff.mpr
    rw [ha]
    intro s hs
    obtain rfl := subset_empty.mp hs
    exact (vertex_empty_affCu _ _).symm

theorem aff_const (b : Box) (hr : 0 ≤ r) (z : E) : b.Aff r z := by
  refine ⟨z, fun _ => 0, fun i _ => ?_, ?_⟩
  · rw [norm_zero]
    exact mul_nonneg hr (b.pos i).le
  · intro j _
    simp [affCu]

theorem Aff.congr (hx : b.Aff r x) (h : b.At (x = y)) : b.Aff r y := by
  obtain ⟨z, v, hv, hx⟩ := hx
  exact ⟨z, v, hv, fun _ hj => (h hj).symm.trans (hx hj)⟩

theorem Aff.change (hx : b.Aff r x) (ha : c.axes ⊆ b.axes)
    (h : ∀ i ∈ c.axes, r * b.len i ≤ r' * c.len i) : c.Aff r' x := by
  obtain ⟨z, v, hv, hx⟩ := hx
  exact ⟨z, v, fun i hi => (hv i (ha hi)).trans (h i hi), hx.subset ha⟩

theorem Aff.mono (hx : b.Aff r x) (hr : r ≤ r') : b.Aff r' x :=
  hx.change Subset.rfl fun i _ => mul_le_mul_of_nonneg_right hr (b.pos i).le

theorem Aff.withAxes (hx : b.Aff r x) (hs : s ⊆ b.axes) : (b.withAxes s).Aff r x :=
  hx.change hs fun _ _ => le_rfl

theorem Aff.erase (hx : b.Aff r x) (i : ℕ) : (b.erase i).Aff r x :=
  hx.withAxes (erase_subset ..)

theorem Aff.add_const (hx : b.Aff r x) (a : E) : b.Aff r (x + a) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  refine ⟨z + a, v, hv, ?_⟩
  intro j hj
  exact (congrArg (· + a) (hx hj)).trans (add_right_comm ..)

theorem Aff.add (hx : b.Aff r x) (hy : b.Aff r' y) : b.Aff (r+r') (x+y) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  obtain ⟨w, u, hu, hy⟩ := hy
  refine ⟨z+w, fun i => v i + u i, fun i hi => ?_, ?_⟩
  · rw [add_mul]
    exact (norm_add_le ..).trans (add_le_add (hv i hi) (hu i hi))
  · intro j hj
    refine (congrArg₂ (· + ·) (hx hj) (hy hj)).trans ?_
    unfold affCu
    rw [sum_add_distrib, add_add_add_comm]

theorem Aff.map (hx : b.Aff r x) {G : Type*} [FunLike G E F] [AddMonoidHomClass G E F]
    (f : G) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ z : E, ‖f z‖ ≤ c * ‖z‖) :
    b.Aff (c*r) (f x) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  refine ⟨f z, fun i => f (v i), fun i hi => ?_, ?_⟩
  · rw [mul_assoc]
    exact (hf _).trans (mul_le_mul_of_nonneg_left (hv i hi) hc)
  · intro j hj
    refine (congrArg f (hx hj)).trans ?_
    unfold affCu
    rw [map_add, map_sum]

theorem Aff.smul [NormedSpace ℝ E] (hx : b.Aff r x) (c : ℝ) : b.Aff (‖c‖*r) (c • x) :=
  hx.map (DistribSMul.toAddMonoidHom E c) (norm_nonneg c) fun _ => (norm_smul ..).le

theorem Aff.prod {y : Cu F} (hx : b.Aff r x) (hy : b.Aff r y) : b.Aff r (x, y) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  obtain ⟨w, u, hu, hy⟩ := hy
  refine ⟨(z,w), fun i => (v i, u i), fun i hi => max_le (hv i hi) (hu i hi), ?_⟩
  intro j hj
  refine (congrArg₂ Prod.mk (hx hj) (hy hj)).trans ?_
  apply Prod.ext <;> simp [affCu, Prod.fst_sum, Prod.snd_sum]

theorem Aff.edge (hx : b.Aff r x) (hi : i ∈ b.axes) :
    ∃ a : E, ‖a‖ ≤ r * b.len i ∧ (b.erase i).At (cshift {i} x = x + a) := by
  obtain ⟨z, v, hv, hx⟩ := hx
  obtain ⟨h, h'⟩ := (onCube_erase hi).mp hx
  refine ⟨v i, hv i hi, ?_⟩
  intro j hj
  have e : cshift {i} x = cshift {i} (affCu z v) := h' hj
  exact e.trans ((cshift_affCu (notMem_erase _ _) z v hj).trans
    (congrArg (· + v i) (h hj).symm))

/-- Peeling criterion. -/
theorem aff_iff (hi : i ∈ b.axes) :
    b.Aff r x ↔ (b.erase i).Aff r x ∧
      ∃ a : E, ‖a‖ ≤ r * b.len i ∧ (b.erase i).At (cshift {i} x = x + a) := by
  refine ⟨fun hx => ⟨hx.erase i, hx.edge hi⟩, ?_⟩
  rintro ⟨⟨z, v, hv, hx⟩, a, ha, he⟩
  let w j := if j = i then a else v j
  have wi : w i = a := ite_eq_left rfl
  have hc : (b.erase i).At (x = affCu z w) := by
    have h : ∀ j ∈ b.axes.erase i, v j = w j :=
      fun _ hj => (ite_eq_right (mem_erase.mp hj).1).symm
    exact fun _ hj => (hx hj).trans (affCu_congr z h hj)
  refine ⟨z, w, fun j hj => ?_, (onCube_erase hi).mpr ⟨hc, ?_⟩⟩
  · by_cases e : j = i
    · rw [e, wi]; exact ha
    · rw [show w j = v j from ite_eq_right e]
      exact hv j (mem_erase.mpr ⟨e, hj⟩)
  · intro j hj
    change cshift {i} x = cshift {i} (affCu z w)
    refine (he hj).trans (Eq.trans ?_ (cshift_affCu (notMem_erase _ _) z w hj).symm)
    exact congrArg₂ (· + ·) (hc hj) wi.symm

variable {h : ℝ} {hp : 0 < h} {h1 : h ≤ 1}

theorem Aff.extend (hx : b.Aff r x) (hi : i ∉ b.axes)
    {a : E} (ha : ‖a‖ ≤ r * h) (he : b.At (cshift {i} x = x + a)) :
    (b.extend i h hp h1).Aff r x := by
  let c := b.extend i h hp h1
  have haxes : (c.erase i).axes = b.axes := erase_insert hi
  refine (aff_iff (show i ∈ c.axes from mem_insert_self ..)).mpr ⟨?_, a, ?_, ?_⟩
  · refine hx.change haxes.subset ?_
    rw [haxes, len_erase]
    intro j hj
    rw [show c.len j = b.len j from len_extend_of_ne (ne_of_mem_of_not_mem hj hi)]
  · rwa [show c.len i = h from len_extend]
  · exact he.subset haxes.subset

theorem Aff.extend_cjoin (hx : b.Aff r x) (hi : i ∉ b.axes)
    {a : E} (ha : ‖a‖ ≤ r * h) (he : b.At (y = x + a)) :
    (b.extend i h hp h1).Aff r (cjoin i x y) := by
  have h0 : b.At (x = cjoin i x y) := fun _ hj => (cjoin_zero hi x y hj).symm
  refine (hx.congr h0).extend hi ha ?_
  intro j hj
  exact (cjoin_one hi x y hj).trans ((he hj).trans (congrArg (· + a) (h0 hj)))

theorem Aff.osc_le (hx : b.Aff r x) : b.osc x ≤ b.dim * r := by
  induction hn : b.dim using Nat.strong_induction_on generalizing b with
  | h n ih =>
    obtain ha | ⟨i, hi⟩ := b.axes.eq_empty_or_nonempty
    · rw [b.osc_empty ha, ← hn]
      simp [dim, ha]
    obtain ⟨a, ha, h⟩ := hx.edge hi
    have e : (b.erase i).At (cshift {i} x - x = a) :=
      fun _ hj => sub_eq_iff_eq_add'.mpr (h hj)
    rw [b.osc_peel hi, N_congr _ e, N_const, ← hn, ← dim_erase_add_one hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (ih _ ((dim_erase_lt b hi).trans_eq hn) (hx.erase i) rfl)
      ((div_le_iff₀ (b.pos i)).mpr ha)

theorem vertex_sub_le_mesh_osc (hs : s ⊆ b.axes) (x : Cu E) :
    ‖vertex s x - vertex ∅ x‖ ≤ b.mesh * b.osc x :=
  ((unit b.axes).vertex_sub_le hs x).trans
    (b.osc_le_mul_small (unit b.axes) b.mesh_nonneg b.mesh_le_one Subset.rfl
      (fun _ hi => by rw [len_unit, mul_one]; exact b.len_le_mesh hi) x)

end Box

end
end

/-! ### Mixed difference bounds on affine cubes -/

namespace AxBound

variable {E F : Type*} [SeminormedAddCommGroup F]
variable {n n' : ℕ} {s t : Set E} {r r' η η' : ℝ} {M M' : ℕ → ℝ} {f g : E → F}

section

variable [SeminormedAddCommGroup E]

theorem congr (hf : AxBound n s r η M f) (h : Set.EqOn f g s) :
    AxBound n s r η M g := by
  intro b hd hm x hx hs
  have he : b.At (g x = f x) := fun _ hj => (h (hs hj)).symm
  rw [cdif_congr he]
  exact hf b hd hm x hx hs

theorem mono (hf : AxBound n s r η M f) (ht : t ⊆ s) : AxBound n t r η M f :=
  fun b hd hm x hx hs => hf b hd hm x hx fun _ hj => ht (hs hj)

theorem mono_M (hf : AxBound n s r η M f) (hM : ∀ i ≤ n, M i ≤ M' i) :
    AxBound n s r η M' f :=
  fun b hd hm x hx hs => (hf b hd hm x hx hs).trans
    (mul_le_mul_of_nonneg_right (hM _ hd) (b.step_nonneg _))

theorem mono_radius (hf : AxBound n s r η M f) (hr : r' ≤ r) :
    AxBound n s r' η M f :=
  fun b hd hm x hx hs => hf b hd hm x (hx.mono hr) hs

theorem mono_mesh (hf : AxBound n s r η M f) (hη : η' ≤ η) :
    AxBound n s r η' M f :=
  fun b hd hm => hf b hd (hm.trans hη)

theorem of_le (hf : AxBound n s r η M f) (hn : n' ≤ n) :
    AxBound n' s r η M f :=
  fun b hd => hf b (hd.trans hn)

theorem norm_le (hf : AxBound n s r η M f) (hη : 0 ≤ η) {z : E} (hz : z ∈ s) :
    ‖f z‖ ≤ M 0 := by
  let b := Box.unit ∅
  have hd : b.dim = 0 := card_empty
  have h := hf b (hd.le.trans (Nat.zero_le n)) ((Box.mesh_empty (b := b) rfl).le.trans hη)
    z (Box.aff_empty rfl z) (fun _ _ => hz)
  rw [hd, show b.axes = ∅ from rfl, cdif_empty, b.step_empty, mul_one] at h
  exact h

theorem delta (hf : AxBound (n+1) s r η M f) {a : E}
    {h : ℝ} (hp : 0 < h) (hh : h ≤ min η 1) (ha : ‖a‖ ≤ r*h) :
    AxBound n {z | z ∈ s ∧ z + a ∈ s} r η (fun k => M (k+1) * h)
      (fun z => f (z+a) - f z) := by
  intro b hd hm x hx hs
  obtain ⟨hη, h1⟩ := le_min_iff.mp hh
  obtain ⟨i, hi⟩ := exists_notMem b.axes
  have he := hf (b.extend i h hp h1) (by rw [Box.dim_extend hi]; exact Nat.succ_le_succ hd)
    (Box.mesh_extend_le hm hη) (cjoin i x (x+a)) (hx.extend_cjoin hi ha (fun _ _ => rfl))
    ((onCube_cjoin hi x (x+a) (· ∈ s)).mpr
      ⟨fun _ hj => (hs hj).1, fun _ hj => (hs hj).2⟩)
  rw [Box.dim_extend hi, Box.axes_extend, Box.step_extend hi, ← mul_assoc,
    cdif_map_cjoin hi f x (x+a)] at he
  exact he

end

variable [NormedAddCommGroup E]

theorem delta_norm (hf : AxBound (n+1) s r η M f) (hr : 0 < r) {a : E}
    (ha : ‖a‖ ≤ r * min η 1) :
    AxBound n {z | z ∈ s ∧ z + a ∈ s} r η (fun k => M (k+1) * (‖a‖/r))
      (fun z => f (z+a) - f z) := by
  by_cases e : a = 0
  · subst a
    intro b _ _ x _ _
    simp
  · exact hf.delta (div_pos (norm_pos_iff.mpr e) hr) ((div_le_iff₀' hr).mpr ha)
      (mul_div_cancel₀ _ hr.ne').symm.le

theorem norm_sub_le (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 ≤ η) (hn : 1 ≤ n)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (h : ‖x-y‖ ≤ r * min η 1) :
    ‖f x - f y‖ ≤ (M 1 / r) * ‖x-y‖ := by
  have he := ((hf.of_le hn).delta_norm hr h).norm_le hη ⟨hy, by rwa [add_sub_cancel]⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  simpa only [add_sub_cancel] using he

theorem norm_add_sub_le (hf : AxBound n s r η M f) (hr : 0 < r) (hη : 0 ≤ η) (hn : 1 ≤ n)
    {x v : E} (hx : x ∈ s) (hxv : x + v ∈ s) (h : ‖v‖ ≤ r * min η 1) :
    ‖f (x+v) - f x‖ ≤ (M 1 / r) * ‖v‖ := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ((hf.of_le hn).delta_norm hr h).norm_le hη ⟨hx, hxv⟩

theorem uniformContinuousOn (hf : AxBound n s r η M f)
    (hr : 0 < r) (hη : 0 < η) (hn : 1 ≤ n) :
    UniformContinuousOn f s := by
  refine Metric.uniformContinuousOn_iff.mpr ?_
  intro ε hε
  let K := max 1 (M 1 / r)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨min (r * min η 1) (ε/K), lt_min (mul_pos hr (lt_min hη zero_lt_one)) (div_pos hε hK), ?_⟩
  intro x hx y hy h
  rw [dist_eq_norm] at h ⊢
  obtain ⟨h, h'⟩ := lt_min_iff.mp h
  exact lt_of_le_of_lt (hf.norm_sub_le hr hη.le hn hx hy h.le)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
      ((lt_div_iff₀' hK).mp h'))

end AxBound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
