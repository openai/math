module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Bit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure

/-!
# Soundness of cold payments
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Tensor OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {k : ℕ}
variable {X Y : Type}
variable {V : View (Point k) X} {W : View (Point k) Y}

variable {H : ExactPrice (Point k) ℚ}

/-- Realization by a pure-operation kernel applied to a cheap input. -/
def Trace (H : ExactPrice (Point k) ℚ) (V : View (Point k) X) (f : X → ℚ) (a : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (U : View (Point k) Z) (T : Z → ℚ) (F : X × Z → ℚ),
    H.book.vval U T ≤ bit a ∧ (V.prod U).Pure F ∧
    ∀ x, (∑ z, T z * F (x, z)) = f x

namespace Trace
variable {f g : X → ℚ} {a b : ℝ}

lemma mono (h : Trace H V f a) (hab : a ≤ b) : Trace H V f b :=
  let ⟨Z, ft, U, T, F, c, p, e⟩ := h
  ⟨Z, ft, U, T, F, c.trans (bit_le_bit.mpr hab), p, e⟩

lemma zero : Trace H V (fun _ => 0) a :=
  ⟨Unit, inferInstance, ⊥, 0, (fun _ => 0), by rw [H.rules.vval_zero]; exact bot_le,
    View.pure_const .., by simp⟩

lemma pure (p : V.Pure f) : Trace H V f 0 :=
  ⟨Unit, inferInstance, ⊥, 1, (fun x => f x.1),
    by rw [H.rules.vval_subsingleton, bit_zero]; simp,
    p.pull (f := Prod.fst) le_sup_left, by simp⟩

lemma mul (h : Trace H V f a) (j : Trace H V g b) :
    Trace H V (fun x => f x * g x) (a + b) := by
  obtain ⟨Z, ft, U, T, F, c, p, e⟩ := h
  obtain ⟨Z', ft', U', T', F', c', p', e'⟩ := j
  refine ⟨Z × Z', inferInstance, U.prod U', tmul T T',
    fun i => F (i.1, i.2.1) * F' (i.1, i.2.2), ?_, ?_, ?_⟩
  · rw [H.rules.vval_tmul, bit_add]; exact add_le_add c c'
  · refine (p.tmul p').pull (f := fun i : X × Z × Z' => ((i.1, i.2.1), (i.1, i.2.2))) ?_
    exact fun _ _ _ r => ⟨⟨r.1, r.2.1⟩, r.1, r.2.2⟩
  · intro x
    simp only [Fintype.sum_prod_type, ← e, ← e', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
      mul_mul_mul_comm (T z) (T' z') _ _

lemma pull (h : Trace H V f a) (s : Y → X) (r : V.comap s ≤ W) :
    Trace H W (fun y => f (s y)) a :=
  let ⟨Z, ft, U, T, F, c, p, e⟩ := h
  ⟨Z, ft, U, T, (fun i => F (s i.1, i.2)), c,
    p.pull (f := Prod.map s id) (fun _ _ _ j => ⟨r j.1, j.2⟩), fun y => e (s y)⟩

lemma place (h : Trace H V f a) (p : Point k) (r : ℝ) (hr : 0 < r) :
    Trace H (V.map (fun x => r • x + p)) f (r * a) := by
  obtain ⟨Z, ft, U, T, F, c, j, e⟩ := h
  refine ⟨Z, ft, U.map (fun x => r • x + p), T, F, ?_, ?_, e⟩
  · rw [H.rules.vval_map]
    change H.val (U.layout.map ((· + p) ∘ (r • ·))) _ ≤ _
    rw [Layout.map_comp, H.transl, H.hom _ _ hr, bit_mul]
    exact OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono hr.le c
  · rw [← View.map_prod]; exact j.map _

lemma extend [Finite Y] (h : Trace H V f a) (L : Layout (Point k) Y)
    (s : X → Y) (r : V ≤ L.view.comap s) :
    ∃ g, H.val L g ≤ bit a ∧ ∀ x, g (s x) = f x := by
  obtain ⟨Z, ft, U, T, F, c, j, e⟩ := h
  have p : ((L.prod U.layout).view.comap (Prod.map s U.encode)).Pure F :=
    j.mono fun _ _ _ h => ⟨r h.1, (U.rel_layout_encode ..).mp h.2⟩
  obtain ⟨G, pG, eg⟩ := p.exists_extend
  let A : Matrix Y U.Space ℚ := .of fun y z => G (y, z)
  let := Fintype.ofFinite U.Space
  refine ⟨mv A (U.expand T), ?_, ?_⟩
  · exact (H.rules.mono_mv (L := U.layout) (M := L) (A := A)
      pG (Tariff.cold_feeOp_nonpos A) _).trans c
  · intro x
    rw [mv_apply, Finset.sum_congr rfl (fun _ _ => mul_comm (A (s x) _) _),
      View.expand, View.sum_push_mul, ← e]
    exact Finset.sum_congr rfl fun z _ => congrArg _ (eg (x, z))

lemma realize [Finite Y] (L : Layout (Point k) Y)
    (s : X → Y) (r : L.view.comap s ≤ V)
    (g) (c : H.val L g ≤ bit a) (e : ∀ x, g (s x) = f x) :
    Trace H V f a := by
  let := Fintype.ofFinite Y
  refine ⟨Y, inferInstance, L.view, g, fun i => if i.2 = s i.1 then 1 else 0, ?_, ?_, ?_⟩
  · rw [H.rules.vval_view]; exact c
  · exact View.pure_eq L.separates_view le_sup_right (fun _ _ _ h => r h.1)
  · simp [e]

lemma mix [Finite X] {I : Type} [Fintype I] (g : I → X → ℚ)
    (h : ∀ i, Trace H V (g i) a) (p) (r : ℝ) (nn : 0 ≤ r)
    (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
    Trace H V (fun x => ∑ i, g i x) (a + 8 * k * r * Nat.clog 2 (Nat.card I)) := by
  choose t c e using fun i => (h i).extend V.layout V.encode
    (fun _ _ _ r => (V.rel_layout_encode ..).mp r)
  refine realize V.layout V.encode (fun _ _ _ r => (V.rel_layout_encode ..).mpr r)
    (∑ i, t i) ?_ (by simp [e])
  let s := insert p V.finite_supp.toFinset
  apply sum_le _ (s := s) (Finset.insert_nonempty ..) _ _ t c
  · rw [V.supp_layout]
    exact fun q h => Finset.mem_insert_of_mem (by simpa)
  · have wb := width_ball (s := s) (p := p) nn (by simpa [s, nn])
    suffices width s ≤ 8 * k * r by simpa [Tariff.pad]
    refine wb.trans ?_
    gcongr; norm_num

lemma erase {Z : Type} [Fintype Z] {U : View (Point k) Z} {f : X × Z → ℚ}
    (h : Trace H (V.prod U) f a) (w : H.book.vval U 1 ≤ bit b) :
    Trace H V (fun x => ∑ z, f (x, z)) (a + b) := by
  obtain ⟨Y', ft, W, T, F, c, p, e⟩ := h
  refine ⟨Z × Y', inferInstance, U.prod W, tmul 1 T, F ∘ (Equiv.prodAssoc ..).symm, ?_, ?_, ?_⟩
  · rw [H.rules.vval_tmul, add_comm a, bit_add]; exact add_le_add w c
  · exact p.pull (f := (Equiv.prodAssoc ..).symm) (fun _ _ _ r => ⟨⟨r.1, r.2.1⟩, r.2.2⟩)
  · simp [Fintype.sum_prod_type, ← e]

lemma sound [Finite X] (h : Paid V f a) : Trace H V f a := by
  induction h with
  | mono _ le ih => exact ih.mono le
  | zero => exact zero
  | here _ r => exact pure r.pure
  | mul _ _ i j => exact i.mul j
  | pull _ _ r i => exact i.pull _ r
  | wires _ _ _ ih =>
    apply ih.erase
    rw [pi_one, bit_sum]
    exact Finset.sum_le_sum fun _ _ => wire_le _ _ _ (by simp)
  | mix _ _ _ _ nn rad ih => exact mix _ ih _ _ nn rad
  | place _ _ _ pos ih => exact ih.place _ _ pos

end Trace

/-- A cold payment upper bounds the exact price. -/
lemma bound [Finite X] {L : Layout (Point k) X} {f : X → ℚ} {a : ℝ}
    (h : Paid L.view f a) : H.val L f ≤ bit a :=
  let ⟨_g, c, e⟩ := (Trace.sound (H := H) h).extend L id le_rfl
  funext e ▸ c

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
