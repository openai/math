module

public import OAI.NumberTheory.ABC.Cost.StackBoundSpec
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Stack bounds

We use ERH's `val_le_of_pull_contract` for the network operations:
to bound tensor U in terms of tensor T, allow some summed-over variables z
also placed around the plane. Then produce U(y) = ∑ z, T(f(y, z)) * g(y, z)
with "local" map f (the tuple entries at each site read variables only there)
and g depending only on variables at one site. The price here uses the trivial
absolute value, so we are free to use any field-valued g.

The contraction proofs below follow a pattern: bound by wires via
`val_le_of_pull_contract`; show f local and g pure; then check the
identity by evaluating the sum, often constrained by wire indicators to
a single contributing index.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Cost.StackBound

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {K α D V δ R C E : Type} [Field K] (P : PlanePrice (trivAV K))
  (A L M T : Plane)

private lemma val_wire_dist (A T : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire A T X) (wire X K) = ↑(dist A T * Real.log (Nat.card X)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

/-- Wire network upper bound. LM supplies x at both ends. L sends mask to A.
M computes tensor entry and sends b and i to T. -/
private lemma upper [Finite α] [Nonempty α] [Finite D] [Nonempty D] [Finite V]
    [Finite δ] [Nonempty δ] [Finite R] [Nonempty R]
    (z : Shape α D V δ R → K) (mask : D → α) (hc : Copied z mask) :
    P.val (layout A L M T α D V δ R) z ≤ ↑(benchmark A L M T α D δ R) := by
  unfold benchmark fee
  rw [WithBot.coe_add, WithBot.coe_add, WithBot.coe_add,
    ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P, ← val_wire_dist P,
    ← P.val_tmul, ← P.val_tmul, ← P.val_tmul]
  let := Fintype.ofFinite (D × δ × R)
  refine P.val_le_of_pull_contract (.atom M (D × δ × R))
    (fun (((a, x, _, b), i), y, c, j) => ((((a, mask x), (x, y)), (c, b)), (j, i)))
    (fun (((_, _, v, _), _), y, c, j) => z ((mask y, y, v, c), j))
    ?_ (Layout.At.pure (s := M) ?_) (fun _ => trivAV_le_one _) ?_
  -- The dummy (y, c, j) at M specifies the triple (x, b, i)
  -- since wire supports enforce equality. The first wire
  -- enforces that a really is the mask of x.
  · rintro s p q ⟨⟨⟨ha, hx, -, hb⟩, hi⟩, hs⟩
    exact ⟨⟨⟨⟨ha, fun h => congrArg mask (hx h)⟩,
        hx, fun h => congrArg Prod.fst (hs h)⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.1) (hs h)), hb⟩,
        (fun h => congrArg (fun a : D × δ × R => a.2.2) (hs h)), hi⟩
  · intro p q hpq
    change z ((mask p.2.1, p.2.1, p.1.1.2.2.1, p.2.2.1), p.2.2.2)
      = z ((mask q.2.1, q.2.1, q.1.1.2.2.1, q.2.2.1), q.2.2.2)
    rw [hpq.1.1.2.2.1 rfl, hpq.2 rfl]
  · rintro ⟨⟨a, x, v, b⟩, i⟩
    rw [Finset.sum_eq_single (x, b, i)]
    · by_cases h : a = mask x
      · simp [wire, h]
      · simp [wire, h]
        exact not_not.mp fun hz => h (hc _ _ _ _ _ hz)
    · rintro ⟨y, c, j⟩ - h
      simp only [ne_eq, Prod.mk.injEq, not_and] at h
      by_cases hxy : y = x
      · by_cases hbc : c = b
        · simp [wire, h hxy hbc]
        · simp [wire, hbc]
      · simp [wire, Ne.symm hxy]
    · simp

private abbrev carrierLayout {S : Type} (A L M T : S) (α D E δ : Type) :
    Layout S (α × D × E × δ) :=
  (Layout.atom A α).prod ((Layout.atom L D).prod ((Layout.atom M E).prod (.atom T δ)))

/-- W_i in the manuscript. -/
private def carrier (mask : D → α) (out : E → δ) (e : Matrix E D K)
    (x : α × D × E × δ) : K :=
  if x.1 = mask x.2.1 ∧ x.2.2.2 = out x.2.2.1 then e x.2.2.1 x.2.1 else 0

/-- Select a block and invert its probe to recover carrier and column wire. -/
private lemma extract [Finite α] [Finite D] [Finite V] [Finite δ]
    [Fintype R] [Fintype E] [Finite C] [Nonempty C]
    {z : Shape α D V δ R → K} {mask : D → α} {out : E → δ}
    {e : Matrix E D K} {p : Matrix R C K} {idx : E → C → V}
    (h : Block z mask out e p idx) :
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist M T * Real.log (Nat.card C)) ≤
    P.val (layout A L M T α D V δ R) z := by
  rw [← val_wire_dist P, ← P.val_tmul]
  obtain ⟨q, hq⟩ := h.full_probe
  refine P.val_le_of_pull_contract (.atom T R)
    (fun (((a, x, y, b), c, _), i) => ((a, x, idx y c, b), i))
    (fun ((_, _, c'), i) => q c' i)
    ?_ (Layout.At.pure (s := T) ?_) (fun _ => trivAV_le_one _) ?_
  · rintro s u v ⟨⟨⟨ha, hx, hy, hb⟩, hc, -⟩, hi⟩
    exact ⟨⟨ha, hx, (fun hs => congrArg₂ idx (hy hs) (hc hs)), hb⟩, hi⟩
  · intro u v huv
    exact congrArg₂ q (huv.1.2.2 rfl) (huv.2 rfl)
  · rintro ⟨⟨a, x, y, b⟩, c, c'⟩
    simp only [tmul_apply, carrier, wire, h.entry]
    split
    · rw [eq_comm (a := c), ← Matrix.one_apply, ← hq, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp

/-- Retrieve transport between A, T from carrier and auxiliary wires
sized to the mask fibres. -/
private lemma retrieve [Finite α] [Fintype D] [Fintype E] [Finite δ]
    (mask : D → α) (out : E → δ) (e : Matrix E D K)
    {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    (eqi : D ≃ α × I) (eqj : E ≃ δ × J)
    (hi : ∀ x, (eqi x).1 = mask x) (hj : ∀ y, (eqj y).1 = out y) :
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) ≤
      P.val (carrierLayout A L M T α D E δ) (carrier mask out e) +
      ↑(dist A L * Real.log (Nat.card I)) +
      ↑(dist M T * Real.log (Nat.card J)) := by
  rw [← val_wire_dist P, ← val_wire_dist P, ← P.val_tmul, ← P.val_tmul]
  refine P.val_le_of_pull_contract ((Layout.atom L D).prod (.atom M E))
    (fun ((x, y), u, v) =>
     (((mask x, u, v, out y), (eqi x).2, (eqi u).2), (eqj v).2, (eqj y).2))
    (fun _ => 1)
    ?_ (Layout.pure_const ..) (fun _ => trivAV_le_one _) ?_
  -- Outer variables (x, y) live at A, T and compute their masks.
  -- Dummies (u, v) at L, M input to the carrier. On carrier
  -- support these have the claimed masks, and wire support
  -- makes their fibre indices match too, so (u, v) = (x, y).
  · rintro s z z' ⟨⟨hx, hy⟩, hu, hv⟩
    exact ⟨⟨⟨(fun h => congrArg mask (hx h)), hu, hv, (fun h => congrArg out (hy h))⟩,
      (fun h => congrArg (fun u => (eqi u).2) (hx h)),
      (fun h => congrArg (fun u => (eqi u).2) (hu h))⟩,
      (fun h => congrArg (fun v => (eqj v).2) (hv h)),
      (fun h => congrArg (fun v => (eqj v).2) (hy h))⟩
  · rintro ⟨x, y⟩
    rw [Finset.sum_eq_single (x, y)]
    · simp [carrier, wire]
    · rintro ⟨u, v⟩ - h
      simp only [tmul_apply, carrier, wire, ← hi, ← hj, mul_one]
      split
      · rename_i h₀
        split
        · rename_i h₁
          split
          · rename_i h₂
            exact (h (Prod.ext
              (eqi.injective (Prod.ext h₀.1 h₁)).symm
              (eqj.injective (Prod.ext h₀.2.symm h₂)))).elim
          · rw [mul_zero]
        · rw [mul_zero, zero_mul]
      · rw [zero_mul, zero_mul]
    · simp

private lemma val_inj [Finite D] [Nonempty D] [Fintype E]
    {e : Matrix E D K} (he : HasLeftInv e) :
    ↑(dist A T * Real.log (Nat.card D)) ≤
    P.val ((Layout.atom A D).prod (.atom T E)) (fun (x, y) => e y x) := by
  obtain ⟨q, hq⟩ := he
  rw [← val_wire_dist P]
  refine P.val_le_of_pull_contract (.atom T E)
    (fun ((x, _), i) => (x, i))
    (fun ((_, y), i) => q y i)
    (fun _ _ _ h => ⟨h.1.1, h.2⟩)
    (Layout.At.pure (s := T) (fun _ _ h => congrArg₂ q (h.1.2 rfl) (h.2 rfl)))
    (fun _ => trivAV_le_one _) ?_
  rintro ⟨x, y⟩
  simp only [wire]
  rw [eq_comm (a := x), ← Matrix.one_apply, ← hq, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- In the flat placement, the lower bound follows by recovery and is
exact: to get a full wire at AT, we add wires precisely sized for
the mask fibres. -/
private lemma flat [Finite α] [Nonempty α] [Finite D] [Nonempty D]
    [Fintype E] [Finite δ] [Nonempty δ]
    (path : dist A T = dist A L + dist L M + dist M T)
    {mask : D → α} {out : E → δ} {e : Matrix E D K}
    (hmask : Balanced mask) (hout : Balanced out)
    (hcard : Nat.card D = Nat.card E) (he : HasLeftInv e) :
    ↑(fee A L M T α D δ) ≤
    P.val (carrierLayout A L M T α D E δ) (carrier mask out e) := by
  obtain ⟨I, _, _, eqi, hi⟩ := hmask
  obtain ⟨J, _, _, eqj, hj⟩ := hout
  let := Fintype.ofFinite D
  have h := (val_inj P A T he).trans
    (retrieve P A L M T mask out e eqi eqj hi hj)
  suffices hlog : fee A L M T α D δ + dist A L * Real.log (Nat.card I) +
      dist M T * Real.log (Nat.card J) = dist A T * Real.log (Nat.card D) by
    rw [← hlog, WithBot.coe_add, WithBot.coe_add] at h
    simpa only [WithBot.add_le_add_iff_right (WithBot.coe_ne_bot)] using h
  unfold fee
  rw [path, add_mul, add_mul]
  have li : Real.log (Nat.card D) = Real.log (Nat.card α) + Real.log (Nat.card I) := by
    rw [Nat.card_congr eqi, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  have lj : Real.log (Nat.card D) = Real.log (Nat.card δ) + Real.log (Nat.card J) := by
    rw [hcard, Nat.card_congr eqj, Nat.card_prod, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast Nat.card_pos.ne')]
  linear_combination -dist A L * li - dist M T * lj

private lemma convex
    [Finite α] [Finite D] [Finite E] [Finite δ]
    {A L M T L' M' L₀ M₀ : Plane} (hm : Mirror A L M T L' M' L₀ M₀)
    (W : α × D × E × δ → K) :
    P.real (carrierLayout A L₀ M₀ T α D E δ) W ≤
    (1 / 2) * P.real (carrierLayout A L M T α D E δ) W +
    (1 / 2) * P.real (carrierLayout A L' M' T α D E δ) W := by
  have h := (P.convexOn_real (carrierLayout (0 : Fin 4) 1 2 3 α D E δ) W).2
    (Set.mem_univ ![A, L, M, T]) (Set.mem_univ ![A, L', M', T])
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hid (x : Plane) : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    rw [← add_smul]; norm_num
  simpa [-one_div, carrierLayout, Layout.map_prod, Layout.map_atom, hid, hm.l_mid, hm.m_mid]
    using h

/-- Uniform bounds for stacks (abstract form). -/
public theorem stackBound : Spec := by
  intro K α D V δ R _ _ _ _ _ _ _ _ _ _ P A L M T z mask hc
  refine ⟨upper P A L M T z mask hc, ?_⟩
  intro E C _ _ _ out e p idx L' M' L₀ M₀ hm hb

  -- Flat placement fee lower bound, in particular carrier nonzero.
  have flat0 := flat P A L₀ M₀ T hm.path hb.bal_in hb.bal_out hb.card_eq hb.full_transport
  have hne : carrier mask out e ≠ 0 := by
    intro h
    rw [h, P.val_zero] at flat0
    exact WithBot.coe_ne_bot (bot_unique flat0)
  rw [P.val_eq_real _ hne, WithBot.coe_le_coe] at flat0

  -- Upper bound at mirror placement. Include probe-column wire.
  have reflUpper := (extract P A L' M' T hb).trans (upper P A L' M' T z mask hc)
  have heq : benchmark A L' M' T α D δ R = benchmark A L M T α D δ R := by
    rw [benchmark, fee, hm.al, hm.lm, hm.mt]; rfl
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe, heq, hm.mt] at reflUpper

  -- Carrier expensive at actual placement by midpoint convexity.
  refine le_trans ?_ (extract P A L M T hb)
  rw [P.val_eq_real _ hne, ← WithBot.coe_add, WithBot.coe_le_coe]
  unfold benchmark at *
  linarith only [flat0, convex P hm (carrier mask out e), reflUpper]

end OAI.NumberTheory.ABC.Cost.StackBound
