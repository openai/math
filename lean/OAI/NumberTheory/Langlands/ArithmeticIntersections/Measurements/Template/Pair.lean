module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Core
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Defined
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Gauss

/-!
Pairing template programs and packets. Algebraically we have independent
variables. For readouts the only rearrangement besides this is a swap
of middle factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Literal Oscillator Filter

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L M H I : Type} {D : ProbeData.{1}}
  {f : Frame s} {r : Reader s (QpBar p) N D} {R : Reserve f r}

section Polynomial

open MvPolynomial

variable {X Y X' Y' : Type}

/-- Naturality of substitution at the second slot. -/
lemma run_rename (i : X → X') (j : Y → Y') (h : Y' → QpBar p)
    (P : Poly p (X ⊕ Y)) :
    aeval (Sum.elim MvPolynomial.X (C ∘ h)) (rename (Sum.map i j) P) =
    rename i (aeval (Sum.elim MvPolynomial.X (C ∘ h ∘ j)) P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ _
  ext (_ | _) <;> simp

end Polynomial

namespace Cap

open MvPolynomial (rename)

variable (c d : Cap s p N L)

def reparam (t : c.Program H) (j : H → I) : c.Program I :=
  fun y => rename (Sum.map id j) (t y)

lemma run_reparam (t : c.Program H) (j : H → I) (u : I → QpBar p) :
    c.run (c.reparam t j) u = c.run t (u ∘ j) := by
  funext y
  rw [run, run, reparam, run_rename, MvPolynomial.rename_id_apply]

def pairProgram (t : c.Program H) (t' : d.Program H) : (c.pair d).Program H :=
  Sum.elim (fun y => rename (Sum.map Sum.inl id) (t y))
    (fun y => rename (Sum.map Sum.inr id) (t' y))

lemma run_pairProgram (t : c.Program H) (t' : d.Program H) (u : H → QpBar p) :
    (c.pair d).run (c.pairProgram d t t') u =
      c.pairSignal d (c.run t u) (d.run t' u) := by
  funext y
  cases y <;> exact run_rename _ _ _ _

abbrev inl : c.Var → (c.pair d).Var := Sum.map Sum.inl Sum.inl

abbrev inr : d.Var → (c.pair d).Var := Sum.map Sum.inr Sum.inr

lemma weight_inl (x : c.Var) : (c.pair d).weight (c.inl d x) = c.weight x := by cases x <;> rfl

lemma weight_inr (x : d.Var) : (c.pair d).weight (c.inr d x) = d.weight x := by cases x <;> rfl

lemma plug_inl (z : c.Signal) (w : d.Signal) (P : Poly p c.Var) :
    (c.pair d).plug (c.pairSignal d z w) (rename (c.inl d) P) = rename Sum.inl (c.plug z P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ _
  ext (_ | _) <;> simp [plug, inl, pairSignal]

lemma plug_inr (z : c.Signal) (w : d.Signal) (P : Poly p d.Var) :
    (c.pair d).plug (c.pairSignal d z w) (rename (c.inr d) P) = rename Sum.inr (d.plug w P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ _
  ext (_ | _) <;> simp [plug, inr, pairSignal]

abbrev pairPack (g : c.Pack) (h : d.Pack) : (c.pair d).Pack where
  Flag := g.Flag × h.Flag
  score j := g.score j.1 + h.score j.2
  slots := g.slots.pair h.slots
  val j i := Matrix.of fun b a =>
    rename (c.inl d) (g.val j.1 i b.1 a.1) * rename (c.inr d) (h.val j.2 i b.2 a.2)

lemma extract_pairPack (g : c.Pack) (h : d.Pack) (z : c.Signal) (w : d.Signal)
    (l tc td j k i b b' b₁ b₂ a a' a₁ a₂) :
    (c.pair d).extract (c.pairSignal d z w) (c.pairPack d g h)
      l ((tc, td), j, k) i ((b, b'), b₁, b₂) ((a, a'), a₁, a₂) =
      c.extract z g l (tc, j) i (b, b₁) (a, a₁) * d.extract w h l (td, k) i (b', b₂) (a', a₂) := by
  change pairLinear _ _ ((c.pair d).plug _ (_ * _)) = _
  rw [map_mul, plug_inl, plug_inr, pairLinear_apply]
  rfl

end Cap


def swapIso (A B C E : Bundle s) : Iso ((A ⊗ᵦ B) ⊗ᵦ C ⊗ᵦ E) ((A ⊗ᵦ C) ⊗ᵦ B ⊗ᵦ E) :=
  (Iso.assoc ..).trans <|
    (.trans (.pair (.refl _) <|
      (Iso.assoc ..).symm.trans <| .trans (.pair (.comm ..) (.refl _)) (.assoc ..)) <|
    (Iso.assoc ..).symm)

section

variable [Helpers] [Finite L]

open Bundle

/-- Product rule through changed layout. -/
lemma read_tensor
    (law : r.Law (localBudget f p))
    {A B A' B' U V : Bundle s} {T T' S : Tag N}
    {x : Entries (QpBar p) L A B T} {y : Entries (QpBar p) L A' B' T'}
    {z : Entries (QpBar p) L U V S}
    (hx : Valid (localBudget f p) A B T x) (hy : Valid (localBudget f p) A' B' T' y)
    (i : Iso U (A ⊗ᵦ A')) (j : Iso V (B ⊗ᵦ B'))
    (e : S.Val ≃ (T ⊗ₜₛ T').Val)
    (fmt : ∀ h t u, S.fmt.eqAt h t u ↔ (T ⊗ₜₛ T').fmt.eqAt h (e t) (e u))
    (score : ∀ t, S.score t = (T ⊗ₜₛ T').score (e t))
    (hz : ∀ l t k b a, z l t k b a =
      x l (e t).1 k (j.row k b).1 (i.row k a).1 *
      y l (e t).2 k (j.row k b).2 (i.row k a).2) :
    r.read U V S z = r.read A B T x * r.read A' B' T' y := by
  rw [← law.tensor hx hy]
  refine (Helpers.iso law ?_ i j e fmt score (fun l t => .of_forall (hz l t))).2
  exact ⟨by rw [grade_pair, grade_pair, hx.grade, hy.grade],
    fun _ _ => .tensor (hx.runs ..) (hy.runs ..)⟩

namespace Cap

variable (c d : Cap s p N L)

lemma read_pairPack (g : c.Pack) (h : d.Pack) (z : c.Signal) (w : d.Signal)
    (law : r.Law (localBudget f p))
    (hg : c.Valid f z g) (hh : d.Valid f w h) :
    (c.pair d).read r (c.pairSignal d z w) (c.pairPack d g h) = c.read r z g * d.read r w h := by
  refine read_tensor law hg hh
    (swapIso (.ofSlots c.input) (.ofSlots d.input) (.ofSlots g.slots) (.ofSlots h.slots))
    (swapIso (.ofSlots c.output) (.ofSlots d.output) (.ofSlots g.slots) (.ofSlots h.slots))
    (Equiv.prodProdProdComm ..) ?_ ?_ ?_
  · rintro x ⟨⟨tc, td⟩, j, k⟩ ⟨⟨tc', td'⟩, j', k'⟩
    simp [pair, Deck.tag]
    rw [imp_and, and_and_and_comm]
  · intro t
    exact add_add_add_comm ..
  · intro l t i b a
    exact extract_pairPack ..

end Cap

end

/-- For finitely many variables, checking cost saves a separate growth check on norms. -/
lemma Deck.legal_of {V : Type} [Finite V] (g : Deck s p V) (w : V → ℝ)
    (time : ∀ j, g.slots.time j = 0)
    (degree : ∃ d : ℕ, ∀ᶠ i in s.U, ∀ t b a, (g.val t i b a).totalDegree ≤ d * s.K i)
    (defined : ∀ᶠ E in stages p, ∀ᶠ i in s.U, ∀ t b a, Defined E (g.val t i b a))
    (cost : ∀ ε > 0, ∀ᶠ i in s.U, ∀ t b a,
      Gauss w (g.val t i b a) ((g.score t - ε) * f.k i)) :
    g.Legal f w := by
  obtain ⟨d, hd⟩ := degree
  refine ⟨time, ⟨⟨d, ?_⟩, ?_, ?_⟩, cost⟩
  · filter_upwards [hd] with i hi
    rintro _ ⟨_, _, _, rfl⟩
    exact hi _ _ _
  · obtain ⟨C, hC⟩ := (Set.finite_range w).bddAbove
    obtain ⟨m, hm⟩ := (Set.finite_range (fun t => g.score t - 1)).bddBelow
    refine ⟨min m 0 - d * max C 0, ?_⟩
    filter_upwards [hd, cost 1 zero_lt_one] with i hi h
    rintro _ ⟨t, b, a, rfl⟩
    have wc (x) : w x ≤ (0 : V → ℝ) x + max C 0 := by
      simpa using (hC (Set.mem_range_self x)).trans (le_max_left _ _)
    apply ((h t b a).reweight (le_max_right _ _) wc (hi t b a)).mono
    rw [Nat.cast_mul, sub_mul, mul_right_comm (↑d : ℝ)]
    refine sub_le_sub ?_ le_rfl
    exact (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (f.k_le i)) (min_le_right ..)).trans
      (mul_le_mul_of_nonneg_right
        ((min_le_left ..).trans (hm (Set.mem_range_self t))) (Nat.cast_nonneg _))
  · filter_upwards [defined] with E hE
    filter_upwards [hE] with i hi
    rintro _ ⟨_, _, _, rfl⟩
    exact hi _ _ _

lemma Cap.pairPack_legal (c d : Cap s p N L) {g : c.Pack} {h : d.Pack}
    (hg : g.Legal f c.weight) (hh : h.Legal f d.weight) :
    (c.pairPack d g h).Legal f (c.pair d).weight := by
  apply Deck.legal_of
  · rintro (j | j)
    · exact hg.time j
    · exact hh.time j
  · obtain ⟨D, hD⟩ := hg.tame.degree
    obtain ⟨E, hE⟩ := hh.tame.degree
    refine ⟨D + E, ?_⟩
    filter_upwards [hD, hE] with i hi hj t b a
    rw [add_mul]
    exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add
      ((MvPolynomial.totalDegree_rename_le ..).trans (hi _ ⟨_, _, _, rfl⟩))
      ((MvPolynomial.totalDegree_rename_le ..).trans (hj _ ⟨_, _, _, rfl⟩)))
  · filter_upwards [hg.tame.defined, hh.tame.defined] with E hE jE
    filter_upwards [hE, jE] with i hi ji t b a
    exact ((hi _ ⟨_, _, _, rfl⟩).rename _).mul ((ji _ ⟨_, _, _, rfl⟩).rename _)
  · intro ε hε
    filter_upwards [hg.cost _ (half_pos hε), hh.cost _ (half_pos hε)] with i hi ji t b a
    have he : (c.pairPack d g h).score t - ε =
        (g.score t.1 - ε/2) + (h.score t.2 - ε/2) := by
      rw [sub_add_sub_comm, add_halves]
    rw [he, add_mul]
    exact ((hi t.1 b.1 a.1).rename (fun _ => (Cap.weight_inl ..).ge)).mul
      ((ji t.2 b.2 a.2).rename (fun _ => (Cap.weight_inr ..).ge))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
