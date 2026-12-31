module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys.Replay
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware.KitNC
import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.NCReal
import OAI.MathematicalPhysics.NewtonianGravity.Three.Exact
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

open Firmware Metric

variable {d k w : ℕ} {A : Alphabet d}

/-! ## Tape origins and padding -/

section

variable [Space d] (i : Fin d) (u : Fin w → Ink k)

@[expose] public section

def packed : Fin d → ℝ := Pi.single i (center (tape i u))

def markerDigit (k : ℕ) (i : Fin d) : Glyph k := .inl (some (decide (i ≠ home)))

/-- Fixed leading position offset on a tape. -/
def marker (k : ℕ) (i : Fin d) : Fin d → ℝ :=
  Pi.single i (center [markerDigit k i])

theorem marker_bits (k j) : Two.DyadAt (r k) (marker k i j) := by
  rw [marker, Pi.single_apply]
  split
  · simpa using center_bits [markerDigit k i]
  · exact .zero

private theorem packed_bits (j) : Two.DyadAt (aspect k w) (packed i u j) := by
  rw [packed, Pi.single_apply]
  split
  · rw [aspect, ← length_tape i u]
    exact center_bits _
  · exact .zero

end

private theorem norm_marker (k) : ‖marker k i‖ ≤ 1 := by
  rw [marker, Pi.norm_single]
  est [norm_center_le [markerDigit k i]]

private theorem norm_packed : ‖packed i u‖ ≤ 1 := by
  rw [packed, Pi.norm_single]
  est [norm_center_le (tape i u)]

private theorem blanks : ∃ l, tape i u = markerDigit k i :: (Dig.blanks w ++ l) := by
  have e : (Dig.blanks (K := Ink k) w).reverse = Dig.blanks w := by
    simp [Dig.blanks]
  rw [tape, Dig.word, markerDigit]
  by_cases h : i = home
  · simp only [h, ne_eq, not_true_eq_false, ite_true, decide_false, List.append_assoc]
    exact ⟨_, rfl⟩
  · simp only [h, ne_eq, not_false_eq_true, ite_false, decide_true, List.reverse_append,
      List.reverse_singleton, e]
    exact ⟨_, rfl⟩

private theorem center_blanks (n : ℕ) (l : List (Glyph k)) :
    center (List.replicate n (.inl none) ++ l) = center l / D k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, center, digit, Nat.cast_zero, zero_add,
      ih, div_div, D_add]

private theorem tiny (hw : 0 < w) : ‖packed i u - marker k i‖ ≤ (2 ^ w)⁻¹ := by
  obtain ⟨l, h⟩ := blanks i u
  have he : center (tape i u) - center [markerDigit k i] = center l / D k w := by
    rw [h, center, Dig.blanks, center_blanks, center, center_nil, add_zero,
      ← sub_div, add_sub_cancel_left, div_div, ← D_add, Nat.sub_add_cancel hw]
  have hb : 2 ^ w ≤ D k w := pow_le_pow_right₀ one_le_two
    (Nat.le_mul_of_pos_left w (by unfold r; omega))
  rw [packed, marker, ← Pi.single_sub, Pi.norm_single, he, norm_div,
    Real.norm_of_nonneg (D_pos k w).le]
  est [hb, one_le_pow₀ (n := w) (one_le_two (α := ℝ)), norm_center_le l]

end

/-! ## Absolute score requirements -/

variable {g : Whole A k}

@[expose] public section

structure Atlas (g : Whole A k) where
  score : Score A
  tag : Edge g → score.Tag
  base : Node g → Fin d → ℝ

namespace Atlas

variable (L : Atlas g)

def slot (e : Edge g) := L.score.slot (L.tag e)

/-- Placement in the section, from the token's given tablet. -/
def absolute (x : Annotated g) := qtrans (L.base x.1) * x.2.relative

structure Valid [Space d] : Prop where
  score : L.score.Valid
  binary (n i) : Two.IsDyad (L.base n i)
  hub : L.base .hub = 0
  mouth (l) : L.base (.mouth l (A.out l)) = L.score.origin l - marker k (dock A l)
  aff (e : Edge g) : e.lab.button = false → Aff (L.slot e).act
  step {z c} {e : Edge g} {x y} : Play (scene A z c) e x y →
    L.absolute y = (L.slot e).act * L.absolute x ∧
    (L.absolute x).f z ∈ (L.slot e).dom

end Atlas
end

/-! ## Trimming -/

private theorem gap {m n : ℕ} (ne : m ≠ n) : 1 ≤ dist (m : ℂ) n := by
  rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_sub, Complex.norm_real]
  rcases lt_or_gt_of_ne ne with h | h
  · est [show (m : ℝ) + 1 ≤ n by exact_mod_cast h]
  · est [show (n : ℝ) + 1 ≤ m by exact_mod_cast h]

namespace Mark

variable {c : ℂ} {x : Axis d} {m n : ℕ}

private theorem strip_ball :
    strip c x n = (fun z => c * z x) ⁻¹' closedBall n (1 / 4) := by
  ext
  rw [Set.mem_preimage, mem_closedBall, dist_eq_norm]
  rfl

private theorem sep (ne : m ≠ n) : Disjoint (strip c x m) (strip c x n) := by
  rw [strip_ball, strip_ball]
  exact (closedBall_disjoint_closedBall (by est [gap ne])).preimage _

private theorem strip_shape :
    IsClosed (strip c x n) ∧ Convex ℝ (strip c x n) := by
  rw [strip_ball]
  refine ⟨isClosed_closedBall.preimage (continuous_const.mul (continuous_apply _)), ?_⟩
  intro y hy z hz a b ha hb hab
  rw [Set.mem_preimage, Pi.add_apply, mul_add, Pi.smul_apply, Pi.smul_apply,
    mul_smul_comm, mul_smul_comm]
  exact convex_closedBall _ _ hy hz ha hb hab

private theorem shape (p : Mark d k) : IsClosed p.band ∧ Convex ℝ p.band := by
  cases p with
  | blank => exact ⟨isClosed_univ, convex_univ⟩
  | tape | expose => exact strip_shape

private theorem Apart.disjoint {p q : Mark d k} (h : p.Apart q) :
    Disjoint p.band q.band := by
  cases h with
  | tape h => exact sep (digit_injective.ne h)
  | expose h => exact sep h

end Mark

private theorem kick_continuous_f {f : Lift d ℂ} (hf : Kickable f) :
    Continuous f.f := continuous_iff_continuousAt.mpr fun z =>
  (hf.good.analyticAt_f z).continuousAt

/-- Common bound on instruction input, output and longitude shift. -/
private theorem family_bound {I : Type} [Finite I] {g : I → Slot d} (h : ∀ i, (g i).Valid) :
    ∃ B, 1 ≤ B ∧ ∀ i z, z ∈ (g i).dom →
      ‖z‖ ≤ B ∧ ‖(g i).act.f z‖ ≤ B ∧ ‖(g i).act.k z‖ ≤ B := by
  have bound (i) : ∃ C, ∀ z ∈ (g i).dom,
      ‖(z, (g i).act.f z, (g i).act.k z)‖ ≤ C := by
    have hk : Continuous (g i).act.k := continuous_iff_continuousAt.mpr fun z =>
      ((h i).kick.good.analyticAt_k z).continuousAt
    exact (h i).compact.exists_bound_of_continuousOn
      (continuous_id.prodMk ((kick_continuous_f (h i).kick).prodMk hk)).continuousOn
  choose C hC using bound
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨max 1 B, le_max_left .., fun i z hz => ?_⟩
  have hh := (hC i z hz).trans ((hB ⟨i, rfl⟩).trans (le_max_right 1 _))
  simpa only [Prod.norm_def, max_le_iff] using hh

namespace Stencil

variable (a : Stencil d k)

private def region := a.left.band ∩ a.act.f ⁻¹' a.right.band

private theorem closed : IsClosed a.region :=
  a.left.shape.1.inter (a.right.shape.1.preimage (kick_continuous_f a.kick))

private theorem convex : Convex ℝ a.region := by
  apply a.left.shape.2.inter
  rcases a.shape with h | h
  · rw [h.2, Mark.band, Set.preimage_univ]
    exact convex_univ
  · intro x hx y hy s t hs ht e
    rw [Set.mem_preimage, h.1.blend _ _ _ _ e]
    exact a.right.shape.2 hx hy hs ht e

private theorem real : ∃ x ∈ a.region, RealVec x := by
  rcases a.shape with ⟨hl, hr⟩ | ⟨-, x, hl, hr, hx, -⟩
  · rw [region, hl, hr]
    exact ⟨0, ⟨trivial, trivial⟩, fun _ => rfl⟩
  · exact ⟨x, ⟨hl, hr⟩, hx⟩

/-- Relative slot, with trimmed domains. -/
private def trim (b : ℝ) : Slot d :=
  ⟨closedBall 0 (max b ‖a.real.choose‖) ∩ a.region, a.act⟩

private theorem valid (b : ℝ) : (a.trim b).Valid := by
  refine ⟨(isCompact_closedBall ..).inter_right a.closed,
    (convex_closedBall ..).inter a.convex, ?_, a.kick⟩
  obtain ⟨hx, hr⟩ := a.real.choose_spec
  refine ⟨a.real.choose, ⟨?_, hx⟩, hr⟩
  rw [mem_closedBall, dist_zero_right]
  exact le_max_right ..

private theorem mem_trim {r : Scene d} {s t : State d k} (h : Local r a s t) :
    r.point s ∈ (a.trim r.B).dom := by
  refine ⟨?_, h.bandL, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    exact h.boundL.trans (le_max_left ..)
  · rw [Set.mem_preimage, ← h.point]
    exact h.bandR

end Stencil

/-! ## Absolute positions -/

private def piece (e : Edge g) := e.lab.trim (box A)

private structure Layout (g : Whole A k) where
  B : ℝ
  one : 1 ≤ B
  bound {e : Edge g} {z} : z ∈ (piece e).dom → ‖z‖ ≤ B ∧ ‖e.lab.act.f z‖ ≤ B
  number : Node g → ℕ
  injective : Function.Injective number
  hub : number .hub = 0
  stride : ℕ
  stride_lt : (B + 1) + (B + 1) < stride

private theorem layout_exists (g : Whole A k) : Nonempty (Layout g) := by
  obtain ⟨B, h1, hb⟩ := family_bound (g := @piece _ _ _ g) (fun e => e.lab.valid _)
  let f := Fin.val ∘ Finite.equivFin (Node g)
  have hi : Function.Injective f := Fin.val_injective.comp (Equiv.injective _)
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + 1) + (B + 1))
  exact ⟨{
    B := B
    one := h1
    bound := fun h => ⟨(hb _ _ h).1, (hb _ _ h).2.1⟩
    number := Equiv.swap (f .hub) 0 ∘ f
    injective := (Equiv.injective _).comp hi
    hub := Equiv.swap_apply_left ..
    stride := K
    stride_lt := hK
  }⟩

variable [Space d]

namespace Layout

variable (L : Layout g)

private def row (n : Node g) := L.stride * L.number n

private def root (n : Node g) : Fin d → ℝ := fun _ => L.row n

private def cell (n) := closedBall (qvec (L.root n)) (L.B + 1)

private theorem cells {m n} (ne : m ≠ n) : Disjoint (L.cell m) (L.cell n) := by
  apply closedBall_disjoint_closedBall
  apply L.stride_lt.trans_le
  rw [dist_eq_norm]
  apply le_trans _ (norm_le_pi_norm _ (.inl home))
  rw [Pi.sub_apply, qvec_inl, qvec_inl]
  simp only [root, row, Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_mul,
    ← mul_sub, norm_mul, Complex.norm_natCast, ← dist_eq_norm]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (gap (L.injective.ne ne))

private def adjust : Node g → Fin d → ℝ
  | .mouth l _ => marker k (dock A l)
  | .hub | .spare | .inner .. => 0

private theorem norm_adjust (n : Node g) : ‖qvec (adjust n)‖ ≤ 1 := by
  have h : ‖adjust n‖ ≤ 1 := by
    cases n with
    | mouth => exact norm_marker ..
    | _ => simp [adjust]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  rintro (i | i)
  · rw [qvec_inl, Complex.norm_real]
    exact (norm_le_pi_norm _ _).trans h
  · simp

private def base (n) := L.root n - adjust n

private theorem binary (n i) : Two.IsDyad (L.base n i) := by
  rw [base, Pi.sub_apply]
  apply Two.IsDyad.sub (.natCast _)
  cases n with
  | mouth => exact (marker_bits ..).isDyad
  | _ => exact .zero

private def tr (n) := qtrans (L.base n)

private theorem kick (n) : Kickable (L.tr n) := .qtrans _ (L.binary n)

private theorem aff (n) : Aff (L.tr n) := .qtrans _

private theorem mem {z} (hz : ‖z‖ ≤ L.B) (n) : (L.tr n).f z ∈ L.cell n := by
  rw [cell, mem_closedBall, dist_eq_norm, tr, qtrans_f, base, sub_eq_add_neg (L.root _),
    qvec_add, add_sub_assoc, add_sub_cancel_left, qvec_neg, ← sub_eq_add_neg]
  exact (norm_sub_le ..).trans (add_le_add hz (norm_adjust n))

private def zone (n) (m : Mark d k) :=
  L.cell n ∩ ((L.tr n).f '' m.band)

private theorem zones {n n'} {m m' : Mark d k} (h : n = n' → m.Apart m') :
    Disjoint (L.zone n m) (L.zone n' m') := by
  by_cases e : n = n'
  · subst n'
    exact (Set.disjoint_image_of_injective (L.tr n).f.injective (h rfl).disjoint).mono
      Set.inter_subset_right Set.inter_subset_right
  · exact (L.cells e).mono Set.inter_subset_left Set.inter_subset_left

/-! ## Installing slots -/

section

variable (e : Edge g)

/-- Place the relative slot in absolute section coordinates.
Still a nominal through instruction; nothing here about the physical
installation theorem. -/
private def install : Slot d where
  dom := (L.tr e.src).f '' (piece e).dom
  act := L.tr e.dst * e.lab.act * (L.tr e.src)⁻¹

private theorem valid : (L.install e).Valid := by
  have h : (piece e).Valid := e.lab.valid _
  constructor
  · exact h.compact.image (kick_continuous_f (L.kick e.src))
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht eq
    exact ⟨_, h.convex hx hy hs ht eq, (L.aff e.src).blend _ _ _ _ eq⟩
  · obtain ⟨z, hz, hr⟩ := h.real
    refine ⟨(L.tr e.src).f z, ⟨z, hz, rfl⟩, ?_⟩
    rintro (i | i) <;> simp [tr, hr]
  · exact .mul (.mul (L.kick _) e.lab.kick) (L.kick _).inv

private theorem compose :
    (L.install e).act * L.tr e.src = L.tr e.dst * e.lab.act := inv_mul_cancel_right ..

private theorem dom :
    (L.install e).dom ⊆ L.zone e.src e.lab.left := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨L.mem (L.bound hx).1 _, x, hx.2.1, rfl⟩

private theorem dst :
    (L.install e).image ⊆ L.zone e.dst e.lab.right := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [← Equiv.Perm.mul_apply, ← Lift.f_mul, compose, Lift.f_mul, Equiv.Perm.mul_apply]
  exact ⟨L.mem (L.bound hx).2 _, _, hx.2.2, rfl⟩

end

private def score : Score A where
  size := Nat.card (Edge g)
  slot := fun i => L.install ((Finite.equivFin _).symm i)
  port := fun l _ => L.row (.mouth l (A.out l))

private theorem hole (l) : L.score.hole l ⊆ L.cell (.mouth l (A.out l)) :=
  closedBall_subset_closedBall (by est [L.one])

private theorem score_valid : L.score.Valid where
  slots _ := L.valid _
  dom := fun _ _ ne =>
    (L.zones (Edge.split ((Finite.equivFin _).symm.injective.ne ne))).mono
      (L.dom _) (L.dom _)
  image := fun _ _ ne =>
    (L.zones (Edge.join ((Finite.equivFin _).symm.injective.ne ne))).mono
      (L.dst _) (L.dst _)
  holes := by
    intro l m ne
    exact (L.cells (fun e => ne (Node.mouth.inj e).1)).mono (L.hole _) (L.hole _)
  depart l h i := by
    have hh := L.hole l
    rw [h] at hh
    exact (L.cells (Edge.src_ne _ _).symm).mono hh ((L.dom _).trans Set.inter_subset_left)
  arrive l h i := by
    have hh := L.hole l
    rw [h] at hh
    exact (L.cells (Edge.dst_ne _ _).symm).mono hh ((L.dst _).trans Set.inter_subset_left)

private def atlas : Atlas g where
  score := L.score
  tag := Finite.equivFin _
  base := L.base

private theorem slot (e) : L.atlas.slot e = L.install e :=
  congrArg L.install ((Finite.equivFin _).symm_apply_apply e)

private theorem atlas_valid : L.atlas.Valid where
  score := L.score_valid
  binary := L.binary
  hub := by
    change L.base .hub = 0
    funext i; simp [base, adjust, root, row, L.hub]
  mouth _ := rfl
  aff e h := by
    rw [slot]
    exact .mul (.mul (L.aff _) (e.lab.aff h)) (L.aff _).inv
  step {z c e x y} h := by
    rw [slot, Atlas.absolute, Atlas.absolute, h.src, h.dst]
    constructor
    · change L.tr e.dst * _ = (L.install e).act * (L.tr e.src * _)
      rw [← mul_assoc _ (L.tr e.src), compose, mul_assoc, h.localOK.relative]
    · exact ⟨_, e.lab.mem_trim h.localOK, rfl⟩

end Layout

public theorem atlas_exists (g : Whole A k) : ∃ L : Atlas g, L.Valid := by
  obtain ⟨u⟩ := layout_exists g
  exact ⟨u.atlas, u.atlas_valid⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys

open Firmware

variable {d k : ℕ} {A : Alphabet d}

/-! ## Bounds -/

private structure Limits (S : Score A) (B V : ℝ) : Prop where
  one : 1 ≤ B
  nonneg : 0 ≤ V
  slot (i) {z} : z ∈ (S.slot i).dom →
    ‖z‖ ≤ B ∧ ‖(S.slot i).act.f z‖ ≤ B ∧ ‖(S.slot i).act.k z‖ ≤ B
  pq {x y : Pairs d ℂ} : ‖x‖ ≤ B → ‖y‖ ≤ B →
    ‖(1 / 2 : ℚ) • Pairs.pq x y‖ ≤ V

private theorem limits {S : Score A} (h : S.Valid) : ∃ B V, Limits S B V := by
  obtain ⟨B, hB, hb⟩ := family_bound h.slots
  refine ⟨B, ‖(1 / 2 : ℚ)‖ * (‖Pairs.pqCLM d ℂ‖ * B * B), hB, by est [hB],
    fun i z => hb i z, ?_⟩
  intro x y hx hy
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ((Pairs.pqCLM d ℂ).le_opNorm₂ x y).trans
  est [hx, hy]

namespace Limits

variable {S : Score A} {B V : ℝ} {x y : Pairs d ℂ}

private theorem bracket (l : Limits S B V) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖(1 / 2 : ℚ) • Pairs.bracket x y‖ ≤ 2 * V := by
  rw [Pairs.bracket_apply, smul_sub]
  est [l.pq hx hy, l.pq hy hx]

private theorem correction (l : Limits S B V) (f : Lift d ℂ)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hx' : ‖f.f x‖ ≤ B) (hy' : ‖f.f y‖ ≤ B) :
    ‖defect f x y - (f.k x - f.k y)‖ ≤ 4 * V := by
  rw [defect, add_sub_cancel_left, smul_sub]
  est [l.bracket hx hy, l.bracket hx' hy']

private theorem slot_defect (l : Limits S B V) (i)
    (hx : x ∈ (S.slot i).dom) (hy : y ∈ (S.slot i).dom) :
    ‖defect (S.slot i).act x y‖ ≤ 2 * B + 4 * V := by
  obtain ⟨bx, fx, kx⟩ := l.slot i hx
  obtain ⟨by', fy, ky⟩ := l.slot i hy
  apply (norm_le_norm_add_norm_sub' _ _).trans
  exact add_le_add (by est [kx, ky]) (l.correction _ bx by' fx fy)

private theorem initial (l : Limits S B V) (f : Lift d ℂ)
    (h : f.cot x = 0) (hx : ‖x‖ ≤ B) (hx' : ‖f.f x‖ ≤ B) :
    ‖f.k x‖ ≤ 2 * V := by
  rw [Lift.cot] at h
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, smul_sub]
  est [l.pq hx hx, l.pq hx' hx']

end Limits

/-- A single correct execution up to bounds, with fees at non-affine steps. -/
private structure Raw (E : Engine A) (s : Step A) (z) (fees : ℕ → ℕ) : Prop where
  on : E.On s z
  pos : 0 < E.time s.w
  start : E.loc s 0 = E.src s
  stop : E.loc s (E.time s.w) = E.dst s
  step (i) : i < E.time s.w → E.loc s (i + 1) = (E.slot s i).act * E.loc s i
  mem (i) : i < E.time s.w → (E.loc s i).f z ∈ (E.slot s i).dom
  mono : Monotone fees
  small : fees (E.time s.w) ≤ 1
  pay (i) : i < E.time s.w → Aff (E.slot s i).act ∨ fees i < fees (i + 1)

namespace Raw

variable {E : Engine A} {s : Step A} {z z' : Pairs d ℂ} {fees : ℕ → ℕ}
variable {B V : ℝ}

private theorem initial (E : Engine A) (s) :
    Aff (E.src s) ∧ ∀ z, (E.src s).cot z = 0 := by
  rw [Engine.src]
  cases s.op with
  | inl => exact ⟨.place .., cot_place _ _⟩
  | inr g =>
    dsimp only
    cases A.out g.label <;> exact ⟨.place .., cot_place _ _⟩

private theorem unit (h : E.On s z) : ‖z‖ ≤ 1 := by
  apply le_trans _ (E.fmt s.w).eps_le_one
  rw [Engine.On] at h
  cases e : s.op with
  | inl =>
    rw [e, Op.Valid] at h
    exact h.small
  | inr =>
    rw [e, Op.Valid] at h
    exact h.small

private theorem bound (r : Raw E s z fees) (l : Limits E.score B V) {i}
    (hi : i ≤ E.time s.w) : ‖(E.loc s i).f z‖ ≤ B := by
  cases i with
  | zero => exact (l.slot _ (r.mem 0 r.pos)).1
  | succ i =>
    rw [r.step i hi]
    exact (l.slot _ (r.mem i hi)).2.1

private theorem shift (r : Raw E s z fees) (l : Limits E.score B V) {i}
    (hi : i ≤ E.time s.w) : ‖(E.loc s i).k z‖ ≤ 2 * V + i * B := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, zero_mul, add_zero]
    apply l.initial _ _ ((unit r.on).trans l.one) (r.bound l hi)
    rw [r.start]; exact (initial E s).2 z
  | succ i ih =>
    rw [r.step i hi, Lift.k_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (norm_add_le ..).trans
      (add_le_add (ih (Nat.le_of_lt hi)) (l.slot _ (r.mem i hi)).2.2)

private theorem track (r : Raw E s z fees) (r' : Raw E s z' fees)
    (l : Limits E.score B V) {i} (hi : i ≤ E.time s.w) :
    ‖defect (E.loc s i) z z'‖ ≤ fees i * (2 * B + 4 * V) := by
  induction i with
  | zero =>
    rw [r.start, (initial E s).1.defect, norm_zero]
    est [l.one, l.nonneg]
  | succ i ih =>
    specialize ih (Nat.le_of_lt hi)
    rw [r.step i hi, defect_mul]
    rcases r.pay i hi with h | h
    · rw [h.defect, add_zero]
      est [ih, l.one, l.nonneg, Nat.cast_le (α := ℝ) |>.mpr (r.mono (Nat.le_succ i))]
    · apply (norm_add_le ..).trans
      apply (add_le_add ih (l.slot_defect _ (r.mem i hi) (r'.mem i hi))).trans
      est [l.one, l.nonneg, show (fees i : ℝ) + 1 ≤ fees (i + 1) by exact_mod_cast h]

private theorem run (l : Limits E.score B V) (hC : 2 * B + 8 * V ≤ E.C)
    (h : ∀ x, E.On s x → Raw E s x fees) (hz : E.On s z) :
    E.Run s z := by
  have r := h z hz
  have bp := l.one
  have vp := l.nonneg
  refine ⟨r.start, r.stop, r.step, r.mem, ?_, ?_, ?_⟩
  · intro i hi
    est [bp, vp, hC, r.bound l hi]
  · intro i hi
    have ht : (1 : ℝ) ≤ E.time s.w := by exact_mod_cast r.pos
    have hi' : (i : ℝ) ≤ E.time s.w := Nat.cast_le.mpr hi
    est [bp, vp, hC, ht, hi', r.shift l hi]
  · intro i hi z' hz'
    have r' := h z' hz'
    have v := l.correction _ ((unit hz).trans bp) ((unit hz').trans bp)
      (r.bound l hi) (r'.bound l hi)
    apply (norm_le_norm_add_norm_sub ..).trans
    apply (add_le_add (r.track r' l hi) v).trans
    have hfees : (fees i : ℝ) ≤ 1 := by exact_mod_cast (r.mono hi).trans r.small
    est [bp, vp, hC, hfees]

end Raw

/-! ## Engine -/

public theorem cost_duration (A : Alphabet d) (M : NC.Machine) : Cost (duration A M) :=
  have sweep := (Cost.const 2).mul Cost.tape
  have route : Cost routeTime := sweep.add sweep
  have drive : Cost driveTime := (Cost.const 2).mul (Cost.scaler.add Cost.tape)
  have body : Cost bodyTime :=
    (((Cost.const 2).mul route).add ((Cost.const 3).mul drive)).add (.const 1)
  ((Cost.const 2).mul ((Cost.service A M).add (.const 1))).add body

variable [Space d]

@[expose] public section

def mainCenter (k : ℕ) (b : Boot) (c : Clock) (m : ℕ) : Fin d → ℝ :=
  if 0 < b.width then packed home (head k b c m) else 0

def portPad (k : ℕ) (b : Boot) (c : Clock) (g : Gateway A) (m : ℕ) : Fin d → ℝ :=
  if 0 < b.width then
    packed (dock A g.label) (portCells k b c g m) - marker k (dock A g.label)
  else 0

variable {g : Whole A k}

/-- Our engine; the last constants will be chosen sufficiently large. -/
def Atlas.engine (L : Atlas g) (M : NC.Machine) (K : ℕ) (C : ℝ) : Engine A where
  score := L.score
  K := K
  C := C
  a := coeff k
  min := cutoff k
  time := duration A M
  ecc := Pi.single home (gain k)
  center := mainCenter k
  pad := portPad k
  Decodes := decodes M k
  tag s i := L.tag (Replay.edge g s (min i (duration A M s.w)))
  loc s i := L.absolute (Replay.state g s (min i (duration A M s.w)))

end

namespace Atlas

variable {g : Whole A k} {L : Atlas g}
variable (M : NC.Machine) (K : ℕ) (C : ℝ)

local notation "E" => L.engine M K C

/-! ### Endpoint agreement -/

private theorem cabin_formula (h : L.Valid) {b : Boot} (hb : 0 < b.width)
    (c m f out) :
    L.absolute (attach g out (.inl (), cabin k b c m f)) = (E).head b c m * f := by
  change qtrans (L.base .hub) * ((store home (head k b c m)).frame * f) = _
  rw [h.hub, qtrans_zero, one_mul, store_frame, Engine.head]
  dsimp only [engine]
  rw [mainCenter, ite_eq_left hb, packed, aspect_pos_width k hb]
  have e : (Pi.single home (gain k * b.width) : Fin d → ℕ) =
      fun i => (Pi.single home (gain k) : Fin d → ℕ) i * b.width := by
    funext i
    by_cases hi : i = home <;> simp [hi]
  rw [e]

private theorem quay_formula (h : L.Valid) {b : Boot} (hw : Wide k b.width)
    (c) (p : Gateway A) (hf : p.Fits (fmt A k b.width)) (m) (out)
    (ho : A.out p.label = out) :
    L.absolute (attach g out (.inr p.label, quay k b c p m)) =
      (E).port b c p m := by
  subst out
  let i := dock A p.label
  let u := portCells k b c p (p.erase m)
  let v := L.score.origin p.label
  change qtrans (L.base (.mouth _ _)) *
      ((store i u).frame * sail (aspect k b.width) (clip b.width p) m) =
    place (v + (portPad k b c p (p.erase m) + p.shift m)) _
  rw [h.mouth, clip_eq hf, frame_sail _ _ _ ((hw.exp_le A).trans hf.1),
    place, ← mul_assoc, ← qtrans_add, portPad, ite_eq_left hw.pos]
  have e : v - marker k i + (packed i u + p.shift m) =
      v + (packed i u - marker k i + p.shift m) := by
    rw [sub_eq_add_neg, add_assoc, add_left_comm (-(marker k i)), ← add_assoc (packed i u),
      sub_eq_add_neg]
  change place (v - marker k i + (packed i u + p.shift m)) _ = _
  rw [e]

private theorem endpoints (h : L.Valid) (s : Step A) (hw : Wide k s.w)
    (hf : s.op.Fits (fmt A k s.w)) :
    L.absolute (attach g false (src k s)) = (E).src s ∧
    L.absolute (attach g true (dst k s)) = (E).dst s := by
  have hc (c m out) :
      L.absolute (attach g out (.inl (), cabin k s.boot c m 1)) = (E).head s.boot c m :=
    (cabin_formula M K C h hw.pos _ _ _ _).trans (mul_one _)
  rw [src, dst, Engine.src, Engine.dst]
  revert hf
  cases s.op with
  | inl t => exact fun _ => ⟨hc .., cabin_formula M K C h hw.pos ..⟩
  | inr p =>
    intro hf
    dsimp only
    cases e : A.out p.label
    · exact ⟨quay_formula M K C h hw _ _ hf _ _ e, hc ..⟩
    · exact ⟨hc .., quay_formula M K C h hw _ _ hf _ _ e⟩

/-! ### Execution in the section -/

private theorem loc (s) {i} (hi : i ≤ (E).time s.w) :
    (E).loc s i = L.absolute (Replay.state g s i) :=
  congrArg (fun j => L.absolute (Replay.state g s j)) (min_eq_left hi)

private theorem slot_eq (s : Step A) {i} (hi : i ≤ (E).time s.w) :
    (E).slot s i = L.slot (Replay.edge g s i) :=
  congrArg (fun j => L.slot (Replay.edge g s j)) (min_eq_left hi)

private theorem raw (h : L.Valid) (hg : Works M g) (s z)
    (ok : (E).OK s) (on : (E).On s z) :
    Raw (E) s z (Replay.presses g s) := by
  have hw : Wide k s.w := .of_ge ok.large
  obtain ⟨hsrc, hdst⟩ := endpoints M K C h s hw ok.fits
  obtain ⟨hend, hp, hf⟩ := Replay.correct g s (n := (E).time s.w)
    (hg s z hw ok.boot ok.idx ok.mem ok.fits ok.decode on)
  refine ⟨on, duration_pos .., ?_, ?_, ?_, ?_, Replay.presses_mono .., hp, ?_⟩
  · rw [loc _ _ _ _ (Nat.zero_le _), Replay.state_zero, hsrc]
  · rw [loc _ _ _ _ le_rfl, hend, hdst]
  · intro i hi
    rw [loc _ _ _ _ hi, loc _ _ _ _ hi.le, slot_eq _ _ _ _ hi.le]
    exact (h.step (hf i hi)).1
  · intro i hi
    rw [loc _ _ _ _ hi.le, slot_eq _ _ _ _ hi.le]
    exact (h.step (hf i hi)).2
  · intro i hi
    rw [slot_eq _ _ _ _ hi.le, Replay.presses_succ]
    cases e : (Replay.edge g s i).lab.button
    · exact .inl (h.aff _ e)
    · exact .inr (Nat.lt_succ_self _)

omit [Space d] in
private theorem aspect_bound {w} (hw : 0 < w) (h : gain k ≤ K) :
    aspect k w ≤ K * w := by
  rw [aspect_pos_width k hw]
  exact Nat.mul_le_mul_right _ h

private theorem valid (h : L.Valid) (hg : Works M g)
    (hK : gain k ≤ K)
    (ht : ∀ w, cutoff k ≤ w → duration A M w ≤ 2 ^ (K * w))
    {B V} (l : Limits L.score B V) (hc : 2 * B + 8 * V ≤ C) :
    (E).Valid where
  score := h.score
  a := two_le_coeff k
  min := (by decide : 2 ≤ 5).trans (Wide.cutoff_ge k)
  ecc i := by
    dsimp only [engine]
    rw [Pi.single_apply]
    split
    · exact Nat.le_add_right ..
    · exact Nat.zero_le _
  time_pos w _ := duration_pos ..
  time_le := ht
  center b c m := by
    dsimp only [engine]
    apply le_trans _ (by est [hc, l.one, l.nonneg] : 1 ≤ C)
    rw [mainCenter]
    split
    · exact norm_packed ..
    · simp
  pad b c p m := by
    dsimp only [engine]
    rw [portPad]
    split
    · rename_i hw
      exact tiny _ _ hw
    · rw [norm_zero]; positivity
  center_bits b c m i := by
    change Two.DyadAt (K * b.width) (mainCenter k b c m i)
    rw [mainCenter]
    split
    · rename_i hw
      exact (packed_bits ..).mono (aspect_bound K hw hK)
    · exact .zero
  pad_bits b c p m i := by
    change Two.DyadAt (K * b.width) (portPad k b c p m i)
    rw [portPad]
    split
    · rename_i hw
      rw [Pi.sub_apply]
      apply Two.DyadAt.mono _ (aspect_bound K hw hK)
      have hr : r k ≤ aspect k b.width := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      exact (packed_bits ..).sub ((marker_bits ..).mono hr)
    · exact .zero
  run s _ ok on :=
    Raw.run l hc (fun z => raw M K C h hg s z ok) on

public theorem valid_large (h : L.Valid) (hg : Works M g) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ C, (L.engine M K C).Valid := by
  obtain ⟨B, V, l⟩ := limits h.score
  obtain ⟨k', ht⟩ := (cost_duration A M).bound
  refine ⟨max (gain k) (k' * 2), fun K hK => ?_⟩
  obtain ⟨hgain, htime⟩ := max_le_iff.mp hK
  refine ⟨_, valid M K _ h hg hgain ?_ l le_rfl⟩
  intro w hw
  have hp := (Wide.of_ge hw).pos
  apply (ht w).trans
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Nat.mul_le_mul_right w htime)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end Atlas
end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Phys
