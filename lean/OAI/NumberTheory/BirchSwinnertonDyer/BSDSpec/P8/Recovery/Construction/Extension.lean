module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Construction.Approximation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition

/-! # Existence of symmetric extensions and marked cubics -/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery

open BSD Abelian
open scoped Classical

namespace Construction

variable {K : Base} [NumberField K] {n : ℕ}
local notation "E" => AlgebraicClosure K
local notation "H" => K.fixingSubgroup

def act (f : Poly K n) (g : GalAbs K) : Equiv.Perm (roots f) where
  toFun x := ⟨g x, perm f g x.property⟩
  invFun x := ⟨g⁻¹ x, perm f g⁻¹ x.property⟩
  left_inv x := Subtype.ext (g.symm_apply_apply x)
  right_inv x := Subtype.ext (g.apply_symm_apply x)

structure Swap (m : Mark) (f : Poly K n) : Prop where
  size : (roots f).card = n
  edge : ∃ (x y : roots f), x ≠ y ∧
    (∃ τ : H, m.I τ ∧ galAxis K τ x = y) ∧
    (∀ τ : H, m.D τ → ∀ z : roots f, z ≠ x → z ≠ y → galAxis K τ z = z)

variable {m : Mark} {v : FPlace K}

variable (v) in
lemma pad (S : Finset E) (hs : S.card ≤ n)
    (inv : ∀ (g : GalAbs K), ∀ x ∈ S, g x ∈ S) :
    ∃ P : Pattern n v, S ⊆ P.roots ∧ ∀ x ∈ P.roots, x ∉ S → ∀ g : GalAbs K, g x = x := by
  obtain ⟨T, ht, hT⟩ := ((Set.infinite_range_of_injective (Nat.cast_injective (R := E))).sdiff
    S.finite_toSet).exists_subset_card_eq (n - S.card)
  have dis : Disjoint S T := Finset.disjoint_left.mpr fun x hx h => (ht h).2 hx
  have fix (x) (h : x ∈ T) (g : GalAbs K) : g x = x := by
    obtain ⟨n, rfl⟩ := (ht h).1
    exact map_natCast _ _
  refine ⟨⟨S ∪ T, by rw [Finset.card_union_of_disjoint dis]; omega, fun g _ x hx => ?_⟩,
    Finset.subset_union_left, fun x hx h => fix x ((Finset.mem_union.mp hx).resolve_left h)⟩
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_union_left _ (inv _ _ h)
  · exact (fix x h g).symm ▸ hx

variable (m) in
lemma ramified :
    ∃ a : Ω, a ^ 2 = m.p.val ∧ ∃ τ : G, m.I τ ∧ τ a ≠ a := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (m.p.val : Ω) (by decide : 0 < 2)
  refine ⟨a, ha, ?_⟩
  by_contra! h
  have sq : m.w.abs a ^ 2 = m.size := by rw [← map_pow, ha, m.abs_p]
  have lt : m.w.abs a < 1 := by nlinarith [m.size_lt]
  have pos : 0 < m.size := by have := m.p.prop.pos; unfold Mark.size; positivity
  nlinarith [m.gap a h lt, m.w.abs.nonneg a]

lemma swap (hb : GoodBase m K) (hv : m.Above K 1 v) (hn : 3 ≤ n) :
    ∃ P : Pattern n v, ∀ f, Matches P f → Swap m f := by
  obtain ⟨σ, val⟩ := hv.align
  let conj (d : H) := σ * galAxis K d * σ⁻¹
  let u (x : Ω) := σ (axis K x)
  have equiv (d x) : conj d (u x) = u ((d : G) x) := by simp [conj, u, galAxis_axis]
  have dec (d : H) (h : m.D d) : conj d ∈ v.decomp := by
    refine v.mem_decomp_iff.mpr fun y => ?_
    obtain ⟨x, rfl⟩ := (show Function.Surjective u from σ.surjective.comp (axis K).surjective) y
    rw [equiv]
    exact (val _).symm.trans ((h x).trans (val x))

  obtain ⟨a, ha, t, ht, move⟩ := ramified m
  let d : H := ⟨t, hb.marked _ ht.1⟩
  let b := u a
  let S : Finset E := {b, -b}
  have sq : b ^ 2 = m.p.val := by simp [b, u, ← map_pow, ha]
  have mem (x) : x ∈ S ↔ x ^ 2 = m.p.val := by simp [S, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
  have sb : b ∈ S := (mem b).mpr sq
  have inv (g : GalAbs K) (x) (hx : x ∈ S) : g x ∈ S := by
    rw [mem, ← map_pow, (mem x).mp hx, map_natCast]
  have ne : b ≠ conj d b := by
    rw [show b = u a from rfl, equiv]
    exact fun h => move ((axis K).injective (σ.injective h.symm))
  have neg := (Finset.mem_singleton.mp ((Finset.mem_insert.mp (inv (conj d) b sb)).resolve_left ne.symm))
  have card : S.card = 2 := by simp [S, ne.trans_eq neg]
  -- Include the integer 1 in the marked prescription.
  obtain ⟨P, hP, hfix⟩ := pad (n := n) v (insert 1 S)
    ((Finset.card_insert_le _ _).trans (by rw [card]; exact hn))
    (fun g x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp
      exact Finset.mem_insert_of_mem (inv g x hx))
  have hs : S ⊆ P.roots := (Finset.subset_insert _ _).trans hP
  have fix (x) (hx : x ∈ P.roots) (off : x ∉ S) (g : GalAbs K) : g x = x := by
    by_cases h : x = 1
    · simp [h]
    exact hfix x hx (by simp [h, off]) g
  refine ⟨P, ?_⟩
  rintro f ⟨e, he⟩
  let j := e.trans (act f σ⁻¹)
  have hj (r : H) (h : m.D r) (x y : P.roots) (eq : conj r x = y) :
      galAxis K r (j x) = j y := by
    apply σ.injective
    change conj r (e x) = σ (σ.symm (e y))
    rw [σ.apply_symm_apply]
    exact he _ (dec _ h) x y eq

  have size : (roots f).card = n := by simpa [P.size] using Fintype.card_congr j.symm
  refine ⟨size, j ⟨b, hs sb⟩, j ⟨_, hs (inv (conj d) b sb)⟩,
    fun h => ne (congrArg Subtype.val (j.injective h)), ⟨d, ht, hj d ht.1 _ _ rfl⟩, fun r h z => ?_⟩
  obtain ⟨z, rfl⟩ := j.surjective z
  intro hl hr
  refine hj r h z z (fix z z.property (fun hz => ?_) _)
  rcases Finset.mem_insert.mp hz with h|h
  · exact hl (congrArg j (Subtype.ext h))
  · exact hr (congrArg j (Subtype.ext ((Finset.mem_singleton.mp h).trans neg.symm)))

structure Suitable (m : Mark) (f : Poly K n) : Prop extends Swap m f where
  trans : Transitive n f
  almost : Almost n f
  quiet (g τ : G) : g ∉ K.fixingSubgroup → m.I τ →
    ∀ d : K.fixingSubgroup, (d : G) = g⁻¹ * τ * g →
    ∀ x ∈ roots f, galAxis K d x = x

open Filter

lemma suitable (hb : GoodBase m K) (hn : 3 ≤ n) :
    ∃ f : Poly K n, Suitable m f := by
  obtain ⟨v, hv⟩ := m.exists_above K 1
  let S : Set (FPlace K) := {w | w.p = m.p}
  have fin : S.Finite := by
    rw [← compl_compl S]
    exact FPlace.tendsto_p.eventually (eventually_cofinite_ne m.p)
  have inf : Infinite (FPlace K) :=
    Infinite.of_surjective FPlace.p (fun p => by
      obtain ⟨w, hw⟩ := (Mark.standard p).exists_above K 1
      exact ⟨w, hw.prime⟩)
  obtain ⟨u, hu⟩ := fin.exists_notMem
  obtain ⟨w, hw⟩ := (fin.insert u).exists_notMem
  let goal (z : FPlace K) : Poly K n → Prop :=
    if z = w then Almost n
    else if z = v then Swap m else Regular z
  have aux (z) : ∃ P : Pattern n z, ∀ f, Matches P f → goal z f := by
    unfold goal
    split
    · exact almost _ hn
    split
    · subst z; exact swap hb hv (by omega)
    · exact regular _ (by omega)

  choose ps hps using aux
  have := ((fin.insert u).insert w).fintype
  obtain ⟨f, hf⟩ := simultaneous (Subtype.val : ↑(insert w (insert u S)) → _)
    Subtype.val_injective (fun z => ps z) (by omega)
  have all (z) (hz : z ∈ insert w (insert u S)) := hps z f (hf ⟨z, hz⟩)
  have middle (z) (hz : z ∈ S) : (if z = v then Swap m else Regular z) f := by
    have hm := Set.mem_insert_of_mem u hz
    have hw' : z ≠ w := by rintro rfl; exact hw hm
    simpa [goal, hw'] using all z (Set.mem_insert_of_mem w hm)
  have ne : u ≠ w := by rintro rfl; exact hw (Set.mem_insert _ _)
  have uv : u ≠ v := by rintro rfl; exact hu hv.prime
  have reg : Regular u f := by simpa [goal, ne, uv] using all u (by simp)
  refine ⟨f, by simpa using middle v hv.prime,
    reg.1,
    by simpa [goal] using all w (by simp), fun g τ hg ht d hd x hx => ?_⟩
  obtain ⟨z, hz⟩ := m.exists_above K g
  have off : z ≠ v := by rintro rfl; exact hg (hv.same hz hb)
  have quiet : Regular z f := by simpa [off] using middle z hz.prime
  obtain ⟨σ, eq⟩ := hz.inertia d τ ht hd
  apply σ.injective
  simpa using quiet.2 _ eq _ (perm f σ hx)

variable {f : Poly K n} (h : Suitable m f)

variable (f) in
structure Letters (M : Type) [Field M] [Algebra K M] where
  index : (M →ₐ[K] Ω) ≃ roots f
  move (g : H) (i) : (index (move g i)).val = galAxis K g (index i)

open IntermediateField

include h

lemma letters :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      Nonempty (Letters f M) := by
  obtain ⟨x, -⟩ := h.edge
  let M := K⟮x.val⟯
  let a : M := ⟨_, mem_adjoin_simple_self _ _⟩
  have ha : Polynomial.aeval a f.val = 0 := by
    apply M.val.injective
    change M.val _ = M.val _
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact (mem _).mp x.property

  let j : (M →ₐ[K] Ω) → roots f := fun i => ⟨axis K (i a), (mem _).mpr (by
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ha, map_zero, map_zero])⟩
  have inj : Function.Injective j := by
    intro i i' e
    apply adjoin_algHom_ext
    rintro _ rfl
    exact (axis K).injective (congrArg Subtype.val e)
  have surj : Function.Surjective j := by
    intro y
    obtain ⟨g, e⟩ := h.trans x y
    exact ⟨(axis K).symm.toAlgHom.comp (g.toAlgHom.comp M.val),
      Subtype.ext (((axis K).apply_symm_apply (g x)).trans e)⟩
  have : FiniteDimensional K M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  exact ⟨M, inferInstance, NumberField.of_module_finite K _, inferInstance,
    ⟨Equiv.ofBijective j ⟨inj, surj⟩, fun g i => (galAxis_axis K g (i a)).symm⟩⟩

omit [NumberField K] in
lemma two (a b c d : roots f) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ g : GalAbs K, g a = c ∧ g b = d := by
  obtain ⟨z, hz⟩ := h.almost
  obtain ⟨g, hg⟩ := h.trans a z
  obtain ⟨t, ht⟩ := h.trans c z
  have ha : act f g a = z := Subtype.ext hg
  have hc : act f t c = z := Subtype.ext ht
  obtain ⟨u, hu, hv⟩ := hz (act f g b) (act f t d)
    (by rw [← ha]; exact (act f g).injective.ne hab.symm)
    (by rw [← hc]; exact (act f t).injective.ne hcd.symm)
  exact ⟨t⁻¹ * u * g, t.symm_apply_eq.mpr (by change u (g a) = _; rw [hg, hu, ht]), t.symm_apply_eq.mpr hv⟩

omit h in
lemma perm_cases {X : Type} (a b : X) (s : Equiv.Perm X)
    (fix : ∀ x, x ≠ a → x ≠ b → s x = x) :
    s = 1 ∨ s = Equiv.swap a b := by
  have ha : s a = a ∨ s a = b := by
    by_contra! hn; exact hn.1 (s.injective (fix _ hn.1 hn.2))
  let t := if s a = a then (1 : Equiv.Perm X) else Equiv.swap a b
  have off (x) (hx : x ≠ b) : s x = t x := by
    unfold t
    by_cases h : x = a
    · subst x; split <;> simp <;> tauto
    · rw [fix x h hx]; split <;> simp [Equiv.swap_apply_of_ne_of_ne h hx]

  have eq : s = t := by
    ext x
    by_cases hx : x = b
    · subst x
      obtain ⟨x, hx⟩ := s.surjective (t b)
      by_cases h : x = b
      · exact h ▸ hx
      · exact (h (t.injective ((off x h).symm.trans hx))).elim
    · exact off x hx
  unfold t at eq; split at eq
  · left; exact eq
  · right; exact eq

variable {M : Type} [Field M] [NumberField M] [Algebra K M]

lemma symmetric (hb : GoodBase m K) (hn : 3 ≤ n) (s : Letters f M) :
    Module.finrank K M = n ∧ SymmetricExtension m K M ∧
      ∃ j : M →ₐ[K] Ω, Distinguished m j := by
  have size : Module.finrank K M = n := by
    have eq := Fintype.card_congr s.index
    rwa [AlgHom.card, Fintype.card_coe, h.size] at eq
  obtain ⟨x, y, hxy, ⟨t, ht, htx⟩, fixed⟩ := h.edge
  obtain ⟨i, rfl⟩ := s.index.surjective x
  obtain ⟨j, rfl⟩ := s.index.surjective y
  have ne : i ≠ j := fun he => hxy (congrArg s.index he)
  have test (d : H) (a b) (e : galAxis K d (s.index a) = s.index b) : move d a = b :=
    s.index.injective (Subtype.ext ((s.move _ _).trans e))
  have split (d : H) (hd : m.I d) :=
    perm_cases i j (play K M d) (fun k l r =>
      test d k k (fixed d hd.1 _ (s.index.injective.ne l) (s.index.injective.ne r)))

  have mv : play K M t i = j := test t i j htx
  have swap := (split t ht).resolve_left (fun e => by rw [e] at mv; exact ne mv)
  let edge : Edge m K M t := ⟨ht, t.property, i, j, ne, swap⟩
  have pair (a b : M →ₐ[K] Ω) (hab : a ≠ b) : ∃ g : H, move g i = a ∧ move g j = b := by
    obtain ⟨σ, h₁, h₂⟩ := two h _ _ _ _ hxy (s.index.injective.ne hab)
    obtain ⟨g, rfl⟩ := (galAxis K).surjective σ
    exact ⟨g, test g i a h₁, test g j b h₂⟩
  suffices sym : SymmetricExtension m K M by
    obtain ⟨k, l, r⟩ := sym.third ne
    refine ⟨size, sym, k, fun g hg => ?_⟩
    let d : H := ⟨_, hb.marked g hg⟩
    exact (move_eq d k).mp (test d k k
      (fixed d hg _ (s.index.injective.ne l) (s.index.injective.ne r)))
  refine ⟨size.symm ▸ hn, ?_, ⟨t, ht, ⟨i, j, ne, swap⟩, by rw [swap]; exact split⟩, ?_⟩
  · intro π
    obtain ⟨g, -, hg⟩ := edge.generate pair ⊤ (fun _ => trivial) π
    exact ⟨g, hg⟩
  · intro g τ hg ht k
    let d : H := ⟨_, hb.unram g τ ht⟩
    exact (move_eq d k).mp (test d k k (h.quiet g τ hg ht d rfl _ (s.index k).property))

omit h

lemma extension (hb : GoodBase m K) (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M),
      Module.finrank K M = n ∧ SymmetricExtension m K M ∧
      ∃ j : M →ₐ[K] Ω, Distinguished m j := by
  obtain ⟨f, h⟩ := suitable hb hn
  obtain ⟨M, i, no, a, ⟨s⟩⟩ := letters h
  exact ⟨M, i, no, a, symmetric h hb hn s⟩

lemma cubic (hb : GoodBase m K) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (j : M →ₐ[K] Ω), Cubic m j := by
  obtain ⟨M, i, no, alg, sz, s, j, hj⟩ := extension hb le_rfl
  obtain ⟨τ, ⟨e⟩⟩ := s.edge
  obtain ⟨g, hg⟩ := move_transitive j e.a
  refine ⟨M, i, no, alg, j, sz, hj, ⟨g, g.property, τ, e.inertia, fun h => ?_⟩,
    fun _ _ h t => s.quiet _ _ h t j⟩
  have eq := (move_eq (g⁻¹ * e.t * g) j).mpr h
  rw [move_conj_eq, hg, e.left] at eq
  exact e.ne eq.symm

end Construction
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Recovery
