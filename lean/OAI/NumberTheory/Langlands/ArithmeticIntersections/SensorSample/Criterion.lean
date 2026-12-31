module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Compatible

/-!
# Criterion on frame geometry
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.NumberField _root_.Filter Sensors Topology Real

variable {ι : Type} [Fintype ι] {F : Type} [Field F] [NumberField F]
  {N : ℕ} [NeZero N]

open FinLaw in
private lemma rough {A X Y : Type} [Finite A] [Nonempty A] (f : A → X) (g : X → Y) :
    ent (g ∘ f) ≤ (Set.range f).ncard := by
  let p := (unif A).map (g ∘ f)
  calc
    p.shannon ≤ ∑ _y ∈ p.support, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hp := p.pos hy
      change p y * -log (p y) ≤ 1
      rw [mul_comm, ← le_div_iff₀ hp, one_div, ← log_inv]
      exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le, ← Set.ncard_coe_finset]
      refine le_trans (Set.ncard_le_ncard ?_ ((Set.finite_range f).image g)) Set.ncard_image_le
      intro y hy
      obtain ⟨a,-,rfl⟩ := ((unif A).mem_support_map _ y).mp hy
      exact ⟨_, ⟨a,rfl⟩, rfl⟩

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample.Frame

private def cost (ι : Type) [Fintype ι] : ℕ :=
  2 ^ Fintype.card ι * 9 ^ Fintype.card ι * 9 ^ Fintype.card (Bool × ι)

private lemma subtract {E : ℝ} (h : (cost ι : ℝ) ≤ E) {w : FinPlace F} (T : Frame ι w)
    {b} (c : Code ι N b) : (T.grid c).CanSubtract E := by
  let f := fun p : Cells ι w N × Cells ι w N =>
    (T.grid c).point (p.2 - p.1) - ((T.grid c).point p.2 - (T.grid c).point p.1)
  have hf : ((Set.range f).ncard : ℝ) ≤ E := le_trans (by exact_mod_cast T.subtract_count c) h
  let e : Cells ι w N × Cells ι w N ≃ Cells ι w N × Cells ι w N :=
    Equiv.prodCongrRight fun a => Equiv.subRight a
  exact ⟨e, fun _ => rfl, (rough f Prod.fst).trans hf, (rough f Prod.snd).trans hf⟩

local notation "EndR" => (ι → ℝ) →L[ℝ] (ι → ℝ)

/-- Test frames at a multiple of γ. -/
@[expose] public def Family.Split (H : Family F ι) (γ : Additive (PicZero F)) : Prop :=
  ∃ R : EndR, Transversal R ∧ ∀ U ∈ 𝓝 R, ∃ k : ℕ, 0 < k ∧ ∀ᶠ z in horizon F,
    ∃ (T : Frame ι (H.v z)) (R' : EndR), R' ∈ U ∧ (H.t (z+(0,k • γ))).I = T.I ∧
      ∀ y, T.x y = R' ((H.t (z+(0,k • γ))).x y)

private def size (ι : Type) [Fintype ι] (N : ℕ) : ℝ :=
  Fintype.card ι * log N

private lemma log_card {w : FinPlace F} (T : Frame ι w) {b} (c : Code ι N b)
    {L : ℝ} (h : log w.q - L ≤ 1) :
    log (Nat.card (T.grid c).A) ≤ L + size ι N + 1 := by
  change log (T.grid c).amount ≤ _
  have hp : (0 : ℝ) < w.q := by exact_mod_cast w.q_pos
  have : N ≠ 0 := NeZero.ne _
  rw [T.amount, log_mul hp.ne' (by positivity), log_pow]
  unfold size
  linarith

public theorem Normal.system [Nonempty ι] {H : Family F ι} {Good : FinPlace F → Prop}
    (h : Normal H Good) {γ} (hs : H.Split γ) :
    ∃ E : ℝ, 0 < E ∧ ∀ r, Nonempty (System Good γ E r) := by
  obtain ⟨R,hR,hs⟩ := hs
  obtain ⟨B,hB⟩ := exists_nat_gt ‖R‖
  refine ⟨max (cost ι) (Sample.fee (coef ι B)), lt_of_lt_of_le ?_ (le_max_right ..), ?_⟩
  · unfold Sample.fee; positivity
  intro r
  have ht : Tendsto (size ι) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨N,hN,hr⟩ := ((eventually_gt_atTop 0).and (ht.eventually (eventually_ge_atTop r))).exists
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨c,d,hc⟩ := compatible_pair R hR B hB N
  obtain ⟨k,hk,hk'⟩ := hs {R' | Compatible B c d R'} hc
  obtain ⟨C,hC⟩ := h.height N
  have hb : ∀ᶠ z in horizon F, ∀ i, house (((H.t z).grid c).y i : F) ≤
      exp (z.1 / Module.finrank ℚ F + max 7 C) := by
    filter_upwards [hC] with z hz i
    exact (hz _ ((H.t z).bound_letter i)).trans
      (exp_le_exp.mpr (add_le_add_right (le_max_right ..) _))
  have hg := h.gap_le 1 one_pos
  refine ⟨{
    V := output ι N
    R := size ι N
    C := max 7 C
    k := k
    le_R := hr
    output := ?_
    C_pos := by positivity
    k_pos := hk
    S := fun z => (H.t z).grid c
    normal := ?_
    near := fun _ => h.match_near c
    separate := ?_
    translate := h.translate c (le_max_left ..) hb
  }⟩
  · rw [card_output, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
    norm_num [size]
  · filter_upwards [hg, hb, h.good] with z hg hb hz
    exact ⟨log_card (H.t z) c hg, hb, H.v z, hz.1, (H.t z).ready c hz.2⟩
  · let p : Z F := (0, k • γ)
    filter_upwards [hg, hk', h.good, (shift_high p).eventually h.good,
      h.gap_le _ (log_pos (by norm_num : (1:ℝ) < 2))] with z hg hk hz hz' hq
    obtain ⟨T,R',hc',hi,hx⟩ := hk
    change Compatible B c d R' at hc'
    refine ⟨T.grid d, H.v z, hz.1, (H.t z).cross T c d hz.2, log_card T d hg,
      subtract (le_max_left ..) _ _, subtract (le_max_left ..) _ _,
      (hc'.match_grid _ _ hi hx ?_).mono (le_max_right ..)⟩
    rw [T.amount, amount, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have pos (x) : (0 : ℝ) < (H.v x).q := by exact_mod_cast (H.v x).q_pos
    rw [← log_le_log_iff (pos _) (mul_pos (by norm_num) (pos _)),
      log_mul (by norm_num) (pos _).ne']
    have hl := hz'.2
    rw [Prod.fst_add, show p.1 = 0 from rfl, add_zero] at hl
    change _ ≤ log 2 + log (H.v (z+p)).q
    linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
