module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Diagram

/-!
# Reduction to a short weight or an exceptional diagram
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu

open scoped RealInnerProductSpace
open Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {R S T : Finset V} {α β x : V} {A : Set (Finset V)}
variable {Γ : Subgroup (V ≃ₗᵢ[ℝ] V)} {X : AddSubgroup V} {g : V ≃ₗᵢ[ℝ] V}

/-- Small-vector criterion for the classical analysis, combining the minuscule
and signed-axes cases. The axis case is `⟪v,v⟫ = s`. -/
structure Small (R : Finset V) (v : V) (s : ℝ) : Prop where
  mem : v ∈ span R
  pos : 0 < ⟪v, v⟫
  le : ⟪v, v⟫ ≤ s
  integral : ∀ α ∈ R, ⟪α, v⟫ / s ∈ Z
  weight : ∀ α ∈ R, cart α v ∈ Z

lemma orth_span {s : Set V} (h : ∀ y ∈ s, ⟪y, x⟫ = 0) :
    x ∈ (Submodule.span ℝ s)ᗮ := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add _ _ _ _ i j => rw [inner_add_left, i, j, add_zero]
  | smul _ _ _ i => rw [real_inner_smul_left, i, mul_zero]

namespace Base

variable (b : Base R)

/-! ### Building the diagram -/

def edge (i j : b.simple) : ℕ := ⌊-cart i.val j.val⌋₊

lemma cart_edge {i j : b.simple} (ne : i ≠ j) : cart i.val j.val = -(b.edge i j : ℝ) := by
  have np : cart i.val j.val ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (b.pair i.property j.property (Subtype.coe_injective.ne ne)))
      real_inner_self_nonneg
  obtain ⟨z, hz⟩ := b.roots.integral (b.sub i.property) (b.sub j.property)
  rw [hz] at np
  norm_cast at np
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z = -k := ⟨(-z).toNat, by omega⟩
  simp [edge, hz, hk]

lemma edge_self (i : b.simple) : b.edge i i = 0 := by
  rw [edge, b.roots.double (b.sub i.property)]
  norm_num

def radius (i : b.simple) : ℝ := ⟪i.val, i.val⟫ / 2

lemma radius_pos (i : b.simple) : 0 < b.radius i :=
  half_pos (real_inner_self_pos.mpr (b.roots.ne (b.sub i.property)))

lemma cart_eq (i : b.simple) (x : V) :
    cart i.val x = ⟪i.val, x⟫ / b.radius i := by
  simp [cart, radius, div_div_eq_mul_div, mul_comm]

lemma inner_diag (i : b.simple) : ⟪i.val, i.val⟫ = 2 * b.radius i := by
  unfold radius; ring

lemma inner_edge {i j : b.simple} (ne : i ≠ j) :
    ⟪i.val, j.val⟫ = -(b.edge i j : ℝ) * b.radius i :=
  (div_eq_iff (b.radius_pos i).ne').mp ((b.cart_eq i _).symm.trans (b.cart_edge ne))

lemma edge_pos (i j : b.simple) :
    0 < b.edge i j ↔ i ≠ j ∧ ⟪i.val, j.val⟫ ≠ 0 := by
  by_cases h : i = j
  · subst j; simp [edge_self]
  simp [h, inner_edge b h, (b.radius_pos i).ne', Nat.pos_iff_ne_zero]

lemma gram_radius (c : b.simple → ℝ) (i : b.simple) :
    b.gram c i = b.radius i * (2 * c i - ∑ j, b.edge i j * c j) := by
  classical
  have term (j : b.simple) : c j * ⟪i.val, j.val⟫ = b.radius i *
      ((if i = j then 2 * c j else 0) - b.edge i j * c j) := by
    rcases eq_or_ne i j with rfl | ne
    · rw [inner_diag, _root_.ite_eq_left rfl, edge_self]; push_cast; ring
    · rw [inner_edge b ne, _root_.ite_eq_right ne]; ring
  rw [gram_apply, inner_vector]
  simp only [term, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

lemma slack : ∃ d : b.simple → ℝ, (∀ i, 0 < d i) ∧
    ∀ i, ∑ j, b.edge i j * d j < 2 * d i := by
  obtain ⟨d, e⟩ := b.gram_surjective (fun _ => 1)
  have nn : 0 ≤ d := b.nonneg (by rw [e]; exact fun _ => zero_le_one)
  have lt (i) : ∑ j, b.edge i j * d j < 2 * d i := by
    have p : 0 < b.gram d i := by rw [e]; exact zero_lt_one
    rw [b.gram_radius] at p
    exact sub_pos.mp (pos_of_mul_pos_right p (b.radius_pos i).le)
  exact ⟨d, fun i => pos_of_mul_pos_right
    (lt_of_le_of_lt (Finset.sum_nonneg (fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (nn j))) (lt i)) (by norm_num), lt⟩

lemma connected (ir : Irreducible R) (P : b.simple → Prop) (base : ∃ i, P i)
    (step : ∀ i j, P i → 0 < b.edge i j → P j) : ∀ i, P i := by
  let M := Submodule.span ℝ (Subtype.val '' {i | P i})
  have yes (i : b.simple) (h : P i) : i.val ∈ M :=
    Submodule.subset_span ⟨i, h, rfl⟩
  have no (i : b.simple) (h : ¬ P i) : i.val ∈ Mᗮ := by
    apply orth_span
    rintro _ ⟨j, (hj : P j), rfl⟩
    by_contra ne
    exact h (step j i hj ((b.edge_pos _ _).mpr ⟨by rintro rfl; contradiction, ne⟩))
  have init (α) (ha : α ∈ b.simple) : α ∈ M ∨ α ∈ Mᗮ :=
    (Classical.em (P ⟨α, ha⟩)).imp (yes _) (no _)
  have both : ∀ α ∈ R, α ∈ M ∨ α ∈ Mᗮ := by
    refine b.induction _ init ?_
    intro α ha β _ hβ
    rcases init α ha with hx | hx <;> rcases hβ with hy | hy
    · rw [refl_apply]
      exact .inl (M.sub_mem hy (M.smul_mem _ hx))
    · rw [refl_fixed (hy _ hx)]
      exact .inr hy
    · rw [refl_fixed ((real_inner_comm ..).trans (hx _ hy))]
      exact .inl hy
    · rw [refl_apply]
      exact .inr (Mᗮ.sub_mem hy (Mᗮ.smul_mem _ hx))
  obtain ⟨i, hi⟩ := base
  have all := ir.induction (· ∈ M) ⟨i.val, b.sub i.property, yes i hi⟩
    (fun _ _ _ h hx ne => (both _ h).resolve_right (fun hay => ne (hay _ hx)))
  intro j
  by_contra hj
  have m := b.sub j.property
  exact (real_inner_self_pos.mpr (b.roots.ne m)).ne' (no j hj _ (all _ m))

def graph (ir : Irreducible R) : Diagram b.simple where
  edge := b.edge
  sym := by
    intro i j h
    obtain ⟨ne, pos⟩ := (b.edge_pos ..).mp h
    rw [edge_pos, real_inner_comm]
    exact ⟨ne.symm, pos⟩
  conn := b.connected ir
  loop := b.edge_self
  d := b.slack.choose
  pos := b.slack.choose_spec.1
  budget := b.slack.choose_spec.2

/-! ### Checking smallness on simples -/

lemma cart_reflect (α β v : V) :
    cart (refl α β) v = cart β v - cart β α * cart α v := by
  have e : cart (refl α β) v = cart β (refl α v) := by
    simpa using cart_map (refl α) β (refl α v)
  rw [e, refl_apply]
  unfold cart
  rw [inner_sub_right, real_inner_smul_right]
  ring

lemma small {v : V} {s : ℝ} (hv : v ∈ span R)
    (hp : 0 < ⟪v, v⟫) (hl : ⟪v, v⟫ ≤ s)
    (test : ∀ i : b.simple, ⟪i.val, v⟫ / s ∈ Z ∧ ⟪i.val, v⟫ / b.radius i ∈ Z) :
    Small R v s where
  mem := hv
  pos := hp
  le := hl
  integral _ ha := b.integral v s (fun _ h => (test ⟨_, h⟩).1) (mem_lattice ha)
  weight := by
    have init (α) (h : α ∈ b.simple) : cart α v ∈ Z := by
      change cart (⟨α, h⟩ : b.simple).val v ∈ Z
      rw [cart_eq]
      exact (test ⟨α, h⟩).2
    refine b.induction _ init ?_
    intro α ha β hb ih
    rw [cart_reflect]
    exact Z.sub_mem ih (Z.mul_mem (mem_Z.mpr (b.roots.integral hb (b.sub ha))) (init α ha))

lemma nonempty (ir : Irreducible R) : Nonempty ↥b.simple := by
  obtain ⟨α, ha⟩ := ir.nonempty
  exact b.induction (fun _ => _) (fun _ h => ⟨⟨_, h⟩⟩) (fun _ _ _ _ => id) α ha

lemma path (ir : Irreducible R) (low : ∀ i, ∑ j, b.edge i j ≤ 2) :
    ∃ v s, Small R v s := by
  obtain ⟨d, p, lt⟩ := b.slack
  have := b.nonempty ir
  obtain ⟨i, _, mi⟩ := Finset.univ.exists_min_image d Finset.univ_nonempty
  have q : (∑ j, (b.edge i j : ℝ)) < 2 := by
    apply lt_of_mul_lt_mul_right _ (p i).le
    apply lt_of_le_of_lt _ (lt i)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (mi j hj) (Nat.cast_nonneg _)
  norm_cast at q
  classical
  obtain ⟨c, e⟩ := b.gram_surjective (fun j => if j = i then b.radius i else 0)
  have bound : c ≤ fun _ => 1 := by
    apply b.gram_order
    intro j
    rw [e, gram_radius]
    simp only [mul_one]
    split
    · rename_i h
      subst j
      have t : ∑ j, (b.edge i j : ℝ) ≤ 1 := by
        exact_mod_cast show ∑ j, b.edge i j ≤ 1 by omega
      exact le_mul_of_one_le_right (b.radius_pos i).le (by linarith)
    · exact mul_nonneg (b.radius_pos j).le (sub_nonneg.mpr (by exact_mod_cast low j))
  have pair (j : b.simple) :
      ⟪j.val, b.vector c⟫ = if j = i then b.radius i else 0 := congrFun e j
  have nz := (b.radius_pos i).ne'
  refine ⟨_, b.radius i, b.small (b.vector_mem c) ?_ ?_ ?_⟩
  · apply real_inner_self_pos.mpr
    intro h
    have t := pair i
    simp [h, Ne.symm nz] at t
  · have p' (j : b.simple) := (real_inner_comm ..).trans (pair j)
    rw [inner_vector]
    simpa [p'] using mul_le_mul_of_nonneg_right (bound i) (b.radius_pos i).le
  · intro j
    rw [pair]
    split
    · rename_i h; subst j; rw [div_self nz]; exact ⟨Z.one_mem, Z.one_mem⟩
    · simp

lemma ortho_leaf {i j : b.simple} (ir : Irreducible R)
    (leaf : (b.graph ir).Leaf i j) {k : b.simple} (hi : k ≠ i) (hj : k ≠ j) :
    ⟪k.val, i.val⟫ = 0 := by
  rw [real_inner_comm]
  by_contra h
  exact hj (leaf _ ((b.edge_pos ..).mpr ⟨hi.symm, h⟩))

lemma double (ir : Irreducible R) (hd : (b.graph ir).Double) :
    ∃ v s, Small R v s := by
  obtain ⟨i, j, (e : b.edge i j = 2), (e' : b.edge j i = 1), terminal⟩ := hd
  have ne := ((b.edge_pos ..).mp (by rw [e]; decide)).1
  have pi := b.radius_pos i
  have pj := b.radius_pos j
  have h : ⟪i.val, j.val⟫ = -(2 * b.radius i) := by
    rw [b.inner_edge ne, e]
    norm_num
  have h' : ⟪j.val, i.val⟫ = -b.radius j := by rw [b.inner_edge ne.symm, e']; simp
  have eq : b.radius j = 2 * b.radius i := by
    rw [real_inner_comm, h'] at h
    exact neg_injective h
  rcases terminal with left | right
  · refine ⟨i.val, b.radius j,
      b.small (mem_span (b.sub i.property)) (by rw [inner_diag]; positivity)
        (by rw [inner_diag, eq]) ?_⟩
    intro k
    rcases eq_or_ne k i with rfl | ni
    · rw [inner_diag, eq, div_self (by positivity), mul_div_cancel_right₀ _ pi.ne']
      exact ⟨Z.one_mem, by norm_num⟩
    rcases eq_or_ne k j with rfl | nj
    · rw [h', neg_div, div_self pj.ne']; simp
    rw [b.ortho_leaf ir left ni nj]; simp
  · have p : ⟪(1 / 2 : ℝ) • j.val, (1 / 2 : ℝ) • j.val⟫ = b.radius i := by
      rw [real_inner_smul_left, real_inner_smul_right, inner_diag, eq]
      ring
    refine ⟨(1 / 2 : ℝ) • j.val, b.radius i,
      b.small ((span R).smul_mem _ (mem_span (b.sub j.property))) (p.symm ▸ pi)
        p.le ?_⟩
    intro k
    rw [real_inner_smul_right]
    rcases eq_or_ne k i with rfl | ni
    · rw [h, show 1 / 2 * -(2 * b.radius k) = -b.radius k by ring, neg_div, div_self pi.ne']
      simp
    rcases eq_or_ne k j with rfl | nj
    · rw [inner_diag, show 1 / 2 * (2 * b.radius k) = b.radius k by ring, div_self pj.ne',
        eq, mul_div_cancel_right₀ _ pi.ne']
      norm_num
    rw [b.ortho_leaf ir right nj ni]; simp

lemma simple_edge {i j : b.simple} (ir : Irreducible R) (hs : (b.graph ir).Simple)
    (e : 0 < b.edge i j) : ⟪i.val, j.val⟫ = -b.radius i := by
  rw [b.inner_edge ((b.edge_pos ..).mp e).1, show b.edge i j = 1 from le_antisymm (hs i j) e]
  simp

lemma fork (ir : Irreducible R) (hf : (b.graph ir).Fork) :
    ∃ v s, Small R v s := by
  obtain ⟨hs, k, i, j, ne, ei, ej, li, lj⟩ := hf
  have eq {x : b.simple} (e : 0 < (b.graph ir).edge k x) : b.radius x = b.radius k := by
    apply neg_injective
    rw [← b.simple_edge ir hs e, ← b.simple_edge ir hs ((b.graph ir).sym e), real_inner_comm]
  have ort := b.ortho_leaf ir lj ne ((b.edge_pos ..).mp ei).1.symm
  let v := (1 / 2 : ℝ) • (i.val - j.val)
  have vi : ⟪i.val, v⟫ = b.radius k := by
    rw [real_inner_smul_right, inner_sub_right, inner_diag, ort, eq ei]
    ring
  have vj : ⟪j.val, v⟫ = -b.radius k := by
    rw [real_inner_smul_right, inner_sub_right, inner_diag, real_inner_comm, ort, eq ej]
    ring
  have p : ⟪v, v⟫ = b.radius k := by
    rw [real_inner_smul_left, inner_sub_left, vi, vj]
    ring
  have pos := b.radius_pos k
  refine ⟨v, b.radius k, b.small ((span R).smul_mem _ ((span R).sub_mem
    (mem_span (b.sub i.property)) (mem_span (b.sub j.property)))) (p.symm ▸ pos) p.le ?_⟩
  intro x
  rcases eq_or_ne x i with rfl | ni
  · rw [vi, eq ei, div_self pos.ne']; simp
  rcases eq_or_ne x j with rfl | nj
  · rw [vj, eq ej, neg_div, div_self pos.ne']; simp
  rw [real_inner_smul_right, inner_sub_right]
  rcases eq_or_ne x k with rfl | nk
  · rw [b.simple_edge ir hs ei, b.simple_edge ir hs ej]; simp
  rw [b.ortho_leaf ir li ni nk, b.ortho_leaf ir lj nj nk]
  simp

end Base

theorem classify (r : Roots R) (ir : Irreducible R) (red : Reduced R) :
    (∃ v s, Small R v s) ∨ (∃ n, ∃ a : Fin n → V, Exceptional R a) := by
  obtain ⟨b⟩ := red.base r
  rcases (b.graph ir).classify with low | hd | hf | special
  · exact .inl (b.path ir low.2)
  · exact .inl (b.double ir hd)
  · exact .inl (b.fork ir hf)
  obtain ⟨n, hn, a, ⟨inj, surj⟩, (shape : ∀ i j, b.edge (a i) (a j) = _)⟩ := special
  refine .inr ⟨n, fun i => (a i).val,
    ⟨hn, ?_, b.li.comp a inj, fun i => b.sub (a i).property, ?_⟩⟩
  · intro i j
    rcases eq_or_ne i j with rfl | ne
    · rw [r.double (b.sub (a i).property), _root_.ite_eq_left rfl]
    · rw [b.cart_edge (inj.ne ne), shape, _root_.ite_eq_right ne]
  · intro P h step
    have cover {Q : V → Prop} (q : ∀ i, Q (a i).val) : ∀ α ∈ b.simple, Q α := by
      intro α ha
      obtain ⟨i, e⟩ := surj ⟨α, ha⟩
      simpa [e] using q i
    exact b.induction P (cover h) (cover step)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
