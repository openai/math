module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu.Classify

/-!
# Small-vector orbits: simplex or signed frame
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
variable {y z v : V} {s : ℝ}

lemma weyl_sub (hg : g ∈ W R) (x : V) : g x - x ∈ span R := by
  refine w_induction (fun g => g x - x ∈ span R) ?_ ?_ _ hg
  · simp
  · intro α ha f _ ih
    change refl α (f x) - _ ∈ _
    rw [refl_apply, sub_right_comm]
    exact Submodule.sub_mem _ ih (Submodule.smul_mem _ _ (mem_span ha))

lemma Roots.finite (r : Roots R) : Finite (W R) := by
  let f : W R → R → R := fun g α => ⟨g.val α.val, r.weyl g.property α.property⟩
  refine Finite.of_injective f ?_
  intro g h e
  ext x
  let y := g.val x - h.val x
  have m : y ∈ span R := by
    simpa [y] using (span R).sub_mem (weyl_sub g.property x) (weyl_sub h.property x)
  have o : y ∈ (span R)ᗮ := by
    apply orth_span
    intro α ha
    let β : R := ⟨g.val⁻¹ α, r.weyl ((W R).inv_mem g.property) ha⟩
    have a : g.val β.val = α := by simp [β]
    have b : g.val β.val = h.val β.val := congrArg Subtype.val (congrFun e β)
    unfold y
    rw [inner_sub_right, ← a, LinearIsometryEquiv.inner_map_map, b,
      LinearIsometryEquiv.inner_map_map, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (o _ m))

def Link (R : Finset V) (x y : V) : Prop := ∃ g ∈ W R, g x = y

lemma link_refl (x : V) : Link R x x := ⟨1, (W R).one_mem, rfl⟩

lemma Link.symm (l : Link R x y) : Link R y x := by
  obtain ⟨g, hg, rfl⟩ := l
  exact ⟨_, (W R).inv_mem hg, by simp⟩

lemma Link.trans (l : Link R x y) (l' : Link R y z) : Link R x z := by
  obtain ⟨g, hg, rfl⟩ := l
  obtain ⟨f, hf, rfl⟩ := l'
  exact ⟨_, (W R).mul_mem hf hg, rfl⟩

lemma Link.square (l : Link R x y) : ⟪x, x⟫ = ⟪y, y⟫ := by
  obtain ⟨g, _, rfl⟩ := l
  simp

lemma Link.mem (l : Link R x y) (m : x ∈ span R) : y ∈ span R := by
  obtain ⟨g, hg, rfl⟩ := l
  simpa using (span R).add_mem (weyl_sub hg x) m

lemma w_mono (h : S ⊆ R) : W S ≤ W R :=
  Subgroup.closure_mono (Set.image_mono h)

lemma Link.mono (l : Link S x y) (h : S ⊆ R) : Link R x y := by
  obtain ⟨g, hg, rfl⟩ := l
  exact ⟨_, w_mono h hg, rfl⟩

lemma Roots.find_image (r : Roots R) (m : x ∈ span R) (h : ⟪x, y⟫ < 0) :
    ∃ z, Link R y z ∧ 0 < ⟪x, z⟫ := by
  have := r.finite
  let := Fintype.ofFinite (W R)
  let z := ∑ g : W R, g.val y
  have hz : z ∈ (span R)ᗮ := by
    apply orth_span
    intro α ha
    have e : refl α z = z := by
      unfold z; rw [map_sum]
      exact Equiv.sum_comp (Equiv.mulLeft (⟨_, refl_mem ha⟩ : W R)) (fun g => g.val y)
    have q := (refl α).inner_map_map α z
    rw [e, refl_self, inner_neg_left] at q
    linarith
  by_contra! hn
  have lt : ⟪x, z⟫ < 0 := by
    unfold z
    rw [inner_sum]
    exact Finset.sum_neg' (fun g _ => hn _ ⟨_, g.property, rfl⟩)
      ⟨1, Finset.mem_univ _, h⟩
  exact lt.ne (hz _ m)

lemma Small.link (p : Small R x s) (r : Roots R) (l : Link R x y) : Small R y s := by
  refine ⟨l.mem p.mem, l.square ▸ p.pos, l.square ▸ p.le, ?_, ?_⟩
  all_goals
    obtain ⟨g, hg, rfl⟩ := l
    intro α ha
    have b := r.weyl ((W R).inv_mem hg) ha
    have e : g (g⁻¹ α) = α := by simp
    rw [← e]
  · rw [LinearIsometryEquiv.inner_map_map]; exact p.integral _ b
  · rw [cart_map]; exact p.weight _ b

lemma Small.spos (p : Small R x s) : 0 < s := p.pos.trans_le p.le

/-- The non-antipodal inner product level (also possibly antipodal in the
strict, rank-one case). -/
def Near (s : ℝ) (x y : V) : Prop := ⟪x, y⟫ = ⟪x, x⟫ - s

lemma Small.trichotomy (p : Small R x s) (r : Roots R) (l : Link R x y) :
    x = y ∨ Near s x y ∨ (⟪x, x⟫ = s ∧ y = -x) := by
  have hz : (⟪x, x⟫ - ⟪x, y⟫) / s ∈ Z := by
    obtain ⟨g, hg, rfl⟩ := l
    refine w_induction (fun f => (⟪x, x⟫ - ⟪x, f x⟫) / s ∈ Z) (by simp) ?_ g hg
    intro α ha f hf ih
    have w := (p.link r ⟨f, hf, rfl⟩).weight _ ha
    have q : ⟪x, α⟫ / s ∈ Z := by rw [real_inner_comm]; exact p.integral _ ha
    change (⟪x, x⟫ - ⟪x, refl α (f x)⟫) / s ∈ Z
    rw [refl_apply, inner_sub_right, real_inner_smul_right, ← sub_add,
      add_div, mul_div_assoc]
    exact Z.add_mem ih (Z.mul_mem w q)
  obtain ⟨k, e⟩ := mem_Z.mp hz
  rcases eq_or_ne x y with rfl | ne
  · exact .inl rfl
  right
  have gt : ⟪x, y⟫ < ⟪x, x⟫ := by
    have h := real_inner_self_pos.mpr (sub_ne_zero.mpr ne)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y] at h
    linarith [l.square]
  have plus : ⟪y + x, y + x⟫ = 2 * ⟪x, x⟫ + 2 * ⟪x, y⟫ := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x]
    linarith [l.square]
  have pos : (0 : ℝ) < k := e ▸ div_pos (sub_pos.mpr gt) p.spos
  have le : (k : ℝ) ≤ 2 := by
    rw [← e, div_le_iff₀ p.spos]
    linarith [show 0 ≤ ⟪y + x, y + x⟫ from real_inner_self_nonneg, p.le]
  norm_cast at pos le
  rw [div_eq_iff p.spos.ne'] at e
  interval_cases k <;> push_cast at e
  · left; unfold Near; linarith
  · have t : 0 ≤ ⟪y + x, y + x⟫ := real_inner_self_nonneg
    right
    exact ⟨by linarith [p.le], eq_neg_of_add_eq_zero_left
      (inner_self_eq_zero.mp (show ⟪y + x, y + x⟫ = 0 by linarith [p.le]))⟩

lemma Near.ne (n : Near s x y) (ps : 0 < s) : x ≠ y := by
  rintro rfl; unfold Near at n; linarith

/-! ### Near points differ by a root -/

def Hop (R : Finset V) (x y : V) : Prop := x = y ∨ ∃ α ∈ R, refl α x = y

lemma Hop.symm (h : Hop R x y) : Hop R y x := by
  rcases h with rfl | ⟨α, ha, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨α, ha, refl_refl _ _⟩

lemma Hop.link (h : Hop R x y) : Link R x y := by
  rcases h with rfl | ⟨α, ha, rfl⟩
  · exact link_refl _
  · exact ⟨_, refl_mem ha, rfl⟩

lemma Hop.shortcut (r : Roots R) (a : Hop R x z) (b : Hop R z y)
    (e : ⟪x, z⟫ = ⟪x, y⟫) : Hop R x y := by
  by_cases h : z = y
  · rwa [← h]
  obtain ⟨β, hb, rfl⟩ := b.resolve_left h
  have fx : refl β x = x := by
    rw [refl_apply, inner_sub_right, real_inner_smul_right] at e
    rcases mul_eq_zero.mp (sub_eq_self.mp e.symm) with h0 | h0
    · exact (h (by simp [refl_apply, h0])).elim
    apply refl_fixed; rw [real_inner_comm]; exact h0
  rcases a with rfl | ⟨α, ha, rfl⟩
  · exact .inl fx.symm
  · refine .inr ⟨_, r.reflect hb ha, ?_⟩
    rw [← refl_map, fx]

lemma Hop.two (p : Small R x s) (r : Roots R) (a : Hop R x z) (b : Hop R z y)
    (n : Near s x y) : Hop R x y := by
  rcases p.trichotomy r a.link with rfl | h | ⟨e, rfl⟩
  · exact b
  · exact Hop.shortcut r a b (h.trans n.symm)
  · have h0 : ⟪y, x⟫ = 0 := by rw [real_inner_comm, n, e, sub_self]
    exact (Hop.shortcut r b.symm a.symm (by simp [h0])).symm

lemma Hop.three (p : Small R x s) (r : Roots R)
    (a : Hop R x z) (b : Hop R z (-x)) (c : Hop R (-x) y)
    (n : Near s x y) : Hop R x y := by
  have q := p.link r a.link
  rcases q.trichotomy r (b.link.trans c.link) with rfl | e | ⟨_, rfl⟩
  · exact a
  · exact Hop.two p r a (Hop.two q r b c e) n
  · rcases b.symm with rfl | ⟨α, ha, rfl⟩
    · exact .inl (by simp)
    · exact .inr ⟨_, ha, by simp⟩

lemma Small.one_reflection (p : Small R x s) (r : Roots R) (l : Link R x y)
    (n : Near s x y) : ∃ α ∈ R, refl α x = y := by
  let P (z : V) := Hop R x z ∨ (¬ Near s x z ∧ z = -x ∧ ∃ w, Hop R x w ∧ Hop R w z)
  have step (z y : V) (ly : Link R x y) (ih : P z) (b : Hop R z y) : P y := by
    by_cases ny : Near s x y
    · left
      rcases ih with a | ⟨_, rfl, w, a, c⟩
      · exact Hop.two p r a b ny
      · exact Hop.three p r a c b ny
    rcases p.trichotomy r ly with rfl | h | ⟨_, rfl⟩
    · exact .inl (.inl rfl)
    · contradiction
    · rcases ih with a | ⟨_, rfl, h⟩
      · exact .inr ⟨ny, rfl, _, a, b⟩
      · exact .inr ⟨ny, rfl, h⟩
  have hp : P y := by
    obtain ⟨g, hg, rfl⟩ := l
    refine w_induction (fun g => P (g x)) (.inl (.inl rfl)) ?_ _ hg
    intro α ha f hf ih
    exact step _ _ ⟨_, (W R).mul_mem (refl_mem ha) hf, rfl⟩ ih (.inr ⟨α, ha, rfl⟩)
  exact (hp.resolve_right (fun h => h.1 n)).resolve_left (n.ne p.spos)

lemma Small.move_eq (p : Small R x s) (ha : α ∈ R) (e : refl α x = y)
    (d : ℤ) (h : ⟪x, x⟫ - ⟪x, y⟫ = d * s) :
    ∃ k m : ℤ, k * m = d ∧ x - y = (k : ℝ) • α := by
  obtain ⟨k, hk⟩ := mem_Z.mp (p.weight _ ha)
  obtain ⟨m, hm⟩ := mem_Z.mp (p.integral _ ha)
  have q : x - y = (k : ℝ) • α := by rw [← e, refl_apply, hk]; abel
  refine ⟨k, m, ?_, q⟩
  rw [div_eq_iff p.spos.ne'] at hm
  rw [← inner_sub_right, q, real_inner_smul_right, real_inner_comm, hm, ← mul_assoc] at h
  exact_mod_cast mul_right_cancel₀ p.spos.ne' h

lemma Small.move_near (p : Small R x s) (ha : α ∈ R) (e : refl α x = y)
    (n : Near s x y) : x - y = α ∨ x - y = -α := by
  obtain ⟨k, m, km, q⟩ := p.move_eq ha e 1 (by rw [n]; push_cast; ring)
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp km with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [q]

lemma Small.root_near (p : Small R x s) (r : Roots R) (l : Link R x y)
    (n : Near s x y) : x - y ∈ R := by
  obtain ⟨α, ha, e⟩ := p.one_reflection r l n
  rcases p.move_near ha e n with h | h
  · exact h.symm ▸ ha
  · rw [h]; exact r.neg ha

lemma Small.active (p : Small R v s) (r : Roots R) (ir : Irreducible R)
    (ha : α ∈ R) : ∃ x, Link R v x ∧ x ≠ refl α x := by
  have any : ∃ α ∈ R, ⟪α, v⟫ ≠ 0 := by
    by_contra! h
    exact p.pos.ne' (orth_span h _ p.mem)
  have all : ∀ α ∈ R, ∃ x, Link R v x ∧ ⟪α, x⟫ ≠ 0 := by
    obtain ⟨a, h, n⟩ := any
    refine ir.induction _ ⟨a, h, v, link_refl _, n⟩ ?_
    rintro β hb γ _ ⟨x, l, q⟩ g
    by_cases h0 : ⟪γ, x⟫ = 0
    · refine ⟨_, l.trans ⟨_, refl_mem hb, rfl⟩, ?_⟩
      rw [refl_apply, inner_sub_right, real_inner_smul_right, h0,
        zero_sub, neg_ne_zero, real_inner_comm β γ]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) q)
        (real_inner_self_pos.mpr (r.ne hb)).ne') g
    · exact ⟨_, l, h0⟩
  obtain ⟨x, l, q⟩ := all _ ha
  refine ⟨x, l, fun e => q ?_⟩
  have h := (refl α).inner_map_map α x
  rw [← e, refl_self, inner_neg_left] at h
  linarith

lemma Small.restrict (p : Small R x s) (h : Full R S) : Small S x s :=
  ⟨by rw [h.spans]; exact p.mem, p.pos, p.le,
    fun _ e => p.integral _ (h.sub e), fun _ e => p.weight _ (h.sub e)⟩

lemma Small.unique (p : Small R v s) (r : Roots R) (ir : Irreducible R)
    (lt : ⟪v, v⟫ < s) (h : Full R S) : S = R := by
  refine Finset.Subset.antisymm h.sub ?_
  intro α ha
  obtain ⟨x, l, a⟩ := p.active r ir ha
  let y := refl α x
  have q := p.link r l
  rw [l.square] at lt
  have ly : Link R x y := ⟨_, refl_mem ha, rfl⟩
  have near : ∀ z, Link R x z → x = z ∨ Near s x z := by
    intro z lz
    rcases q.trichotomy r lz with e | e | e
    · exact .inl e
    · exact .inr e
    · exact (lt.ne e.1).elim
  have n := (near y ly).resolve_left a
  have t := q.restrict h
  obtain ⟨z, lz, hz⟩ := h.roots.find_image t.mem (y := y) (by rw [n]; linarith)
  have e : x = z := by
    apply (near z (ly.trans (lz.mono h.sub))).resolve_right
    unfold Near; linarith
  have root := t.root_near h.roots (e ▸ lz.symm) n
  rcases q.move_near ha (y := y) rfl n with r' | r'
  · exact r' ▸ root
  · simpa [r'] using h.roots.neg root

lemma Small.flip (p : Small R x s) (r : Roots R) (eq : ⟪x, x⟫ = s) :
    Link R x (-x) := by
  obtain ⟨y, l, h⟩ := r.find_image ((span R).neg_mem p.mem) (y := x)
    (by rw [inner_neg_left]; exact neg_neg_of_pos p.pos)
  rw [inner_neg_left] at h
  rcases p.trichotomy r l with rfl | n | ⟨_, rfl⟩
  · linarith [p.pos]
  · rw [n, eq] at h; linarith
  · exact l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Yu
