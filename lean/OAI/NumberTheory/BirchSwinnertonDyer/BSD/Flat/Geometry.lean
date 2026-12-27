module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Ordinary

/-! Teleportation and geometry. Wires move local indices from an input box
to an output box; testing labels at the two endpoints gives an integral
gate. Thus prices vary Lipschitzly with placements. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
open BSD.H

variable {P Q K L M : Type}

namespace Ten

variable [CommMonoidWithZero K] [Finite L]

/-- A bundle of wires -/
@[instance_reducible] def wires (K : Type) [CommMonoidWithZero K]
    (x y : L → P) (A : L → Type) [∀ l, Finite (A l)] : Ten P K :=
  pi (fun l => wire K (x l) (y l) (A l))

variable (x y : L → P) (A : L → Type) [∀ l, Finite (A l)]

theorem wires_diagonal (f : ∀ l, A l) :
    (wires K x y A).val (fun l => (f l,f l)) = 1 := by
  classical
  simp [wires,wire_val]

theorem wires_diagonal_of_ne (i) (h : (wires K x y A).val i ≠ 0) :
    ∀ l, (i l).1 = (i l).2 := by
  classical
  let := Fintype.ofFinite L
  intro l
  by_contra hn
  apply h
  unfold wires
  rw [pi_val,finprod_eq_prod_of_fintype]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [wire_val,_root_.ite_eq_right hn])

end Ten

section
variable [Finite L] {I : Type} [Finite I] {f g : Format P I}
    {A : L → Type} [∀ l, Finite (A l)] {x y : L → P}

namespace Ten

/-- Transmit a complete set of labels. -/
theorem teleport [CommSemiring K]
    (a : I → ∀ l, A l) (ha : Function.Injective a)
    (hx : f.Morph (Format.legs x) a)
    (hy : g.Morph (Format.legs y) a) :
    let w := wires K x y A
    ∃ k : Ker ((Box.of f).prod w.toBox) (Box.of g) K,
      (∀ i j, k.val i j = 0 ∨ k.val i j = 1) ∧
      ∀ u, k.act (of f u * w).val = u := by
  classical
  intro w
  let test (i j : I) : w.I := fun l => (a i l, a j l)
  refine ⟨⟨fun i j => if i.2 = test i.1 j then 1 else 0, ?_⟩, ?_, ?_⟩
  · exact Format.Sep.delta (G := w.fmt) _ _
      (fun _ _ _ h => h.1.2) (fun _ _ _ h l => ⟨hx h.1.1 l, hy h.2 l⟩)
  · intro i j; dsimp; split <;> simp
  · intro u
    funext j
    let := Fintype.ofFinite ((Box.of f).prod w.toBox).I
    rw [Ker.act_apply, finsum_eq_sum_of_fintype,
      Finset.sum_eq_single_of_mem (ι := ((Box.of f).prod w.toBox).I)
        (j,test j j) (Finset.mem_univ _)]
    · rw [mul_val]
      change u j * w.val (test j j) * (if test j j = test j j then 1 else 0) = _
      rw [_root_.ite_eq_left rfl,show w.val (test j j) = 1 from wires_diagonal .., mul_one,mul_one]
    rintro ⟨i,l⟩ _ h
    rw [mul_val]
    change u i * w.val l * (if l = test i j then 1 else 0) = _
    split
    · subst l
      suffices w.val (test i j) = 0 by simp [this]
      by_contra hn
      have : i = j := ha (funext (wires_diagonal_of_ne _ _ _ _ hn))
      subst i; exact h rfl
    · rw [mul_zero]

end Ten

namespace TF
variable [Field K] (F : TF P K)

theorem teleport
    (a : I → ∀ l, A l) (ha : Function.Injective a)
    (hx : f.Morph (Format.legs x) a)
    (hy : g.Morph (Format.legs y) a)
    (u : I → K) :
    F.on g u ≤ F.on f u + ↑(∑ᶠ l, F.dist (x l) (y l) * Real.log (Nat.card (A l))) := by
  let := Fintype.ofFinite L
  obtain ⟨k,hk,h⟩ := Ten.teleport (K := K) a ha hx hy
  apply le_trans (F.gate_le (u := Ten.of f u * Ten.wires K x y A) ⟨k,?_,h u⟩)
  · rw [F.mul,Ten.wires,F.pi]
    refine add_le_add le_rfl ?_
    rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,WithBot.coe_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    cases isEmpty_or_nonempty (A l)
    · rw [(F.eq_bot_iff _).mpr (by rwa [Ten.wire_nz_iff, not_nonempty_iff])]
      exact bot_le
    · exact (F.wire ..).le
  · intro i j
    rcases hk i j with e|e <;> simp [e]

theorem real_teleport
    (a : I → ∀ l, A l) (ha : Function.Injective a)
    (hx : f.Morph (Format.legs x) a)
    (hy : g.Morph (Format.legs y) a)
    (u : I → K) :
    F.real (Ten.of g u) ≤ F.real (Ten.of f u) +
      ∑ᶠ l, F.dist (x l) (y l) * Real.log (Nat.card (A l)) := by
  by_cases h : u ≠ 0
  · rw [← WithBot.coe_le_coe,WithBot.coe_add,
      F.coe_real (t := Ten.of g u) h,F.coe_real (t := Ten.of f u) h]
    exact F.teleport a ha hx hy u
  rw [
      F.real_eq_zero (t := Ten.of g u) h,F.real_eq_zero (t := Ten.of f u) h,zero_add]
  let := Fintype.ofFinite L
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (F.dist_nonneg ..) (log_card_nonneg _)

theorem real_legs_le (x y : L → P) (u : (∀ l, A l) → K) :
    F.real ((Box.legs y A).tensor u) ≤ F.real ((Box.legs x A).tensor u) +
      ∑ᶠ l, F.dist (x l) (y l) * Real.log (Nat.card (A l)) :=
  F.real_teleport id Function.injective_id (fun _ _ _ h => h) (fun _ _ _ h => h) u

end TF
end

theorem Ten.push_legs [Finite L] (x : L → P) (A : L → Type) [∀ l, Finite (A l)]
    (u : (∀ l, A l) → K) (f : P → Q) :
    ((Box.legs x A).tensor u).push f = (Box.legs (fun l => f (x l)) A).tensor u :=
  of_fmt_eq (Format.map_legs x f) _

namespace TF

variable [Field K] (F : TF P K)

theorem width_image_le [DecidableEq P] (s : Finset Q) (x y : Q → P) :
    F.width (s.image y) ≤ F.width (s.image x) + ∑ q ∈ s, F.dist (x q) (y q) := by
  rw [← pull_width, ← pull_width]
  unfold width
  rw [div_le_iff₀ log_two_pos,add_mul,div_mul_cancel₀ _ log_two_pos.ne',pull_real,pull_real]
  unfold Ten.diag
  rw [Ten.push_legs,Ten.push_legs]
  apply le_trans (F.real_legs_le (fun q : s => x q) (fun q => y q) _)
  rw [finsum_eq_sum_of_fintype,← Finset.sum_mul]
  simp [Nat.card_eq_fintype_card, Finset.sum_attach s (fun q => F.dist (x q) (y q))]

theorem width_le_sum (s : Finset P) (p : P) :
    F.width s ≤ ∑ q ∈ s, F.dist p q := by
  classical
  have h : F.width (s.image (fun _ => p)) ≤ 0 := by
    rw [← F.width_singleton p]
    exact F.width_mono (Finset.image_subset_iff.mpr fun _ _ => by simp)
  have := F.width_image_le s (fun _ => p) id
  rw [Finset.image_id] at this
  exact this.trans (add_le_of_nonpos_left h)

theorem dist_triangle (p q r : P) : F.dist p r ≤ F.dist p q + F.dist q r := by
  classical
  by_cases h : p = r
  · rw [h,dist_self]
    exact add_nonneg (F.dist_nonneg ..) (F.dist_nonneg ..)
  simpa [h,width_pair,F.dist_comm q p] using F.width_le_sum {p,r} q

@[instance_reducible] def pseudoMetricSpace : PseudoMetricSpace P where
  dist := F.dist
  dist_self := F.dist_self
  dist_comm := F.dist_comm
  dist_triangle := F.dist_triangle

end TF

/-- Log size of an alphabet. -/
def Box.rate (b : Box P) (p : P) : ℝ := Real.log (Nat.card (b.alphabet p))

theorem Box.rate_nonneg (b : Box P) (p : P) : 0 ≤ b.rate p := log_card_nonneg _

theorem Box.coord_morph (b : Box Q) (s : Finset Q) (x : Q → P) :
    (b.push x).fmt.Morph (Format.legs (fun q : s => x q))
      (fun i q => b.coord q i) :=
  fun _ _ _ h _ e => coord_eq.mpr (h _ e)

variable [Field K]

theorem Ten.push_gate (t : Ten Q K) {s} (ht : t.On s) (G : Gate K) (x y : Q → P) :
    let w := wires K (fun q : s => x q) (fun q => y q) (fun q => t.alphabet q)
    ∃ k : Ker (t.push x * w).toBox (t.push y).toBox K, k.In G ∧
      k.act (t.push x * w).val = (t.push y).val := by
  obtain ⟨k,hk,h⟩ := teleport (K := K) _ (Format.On.inject ht)
    (t.coord_morph s x) (t.coord_morph s y)
  exact ⟨k,fun i j => by rcases hk i j with e|e <;> simp [e], h t.val⟩

namespace TF

variable (F : TF P K)

theorem real_push_le (t : Ten Q K) {s} (ht : t.On s) (x y : Q → P) :
    F.real (t.push y) ≤ F.real (t.push x) + ∑ q ∈ s, F.dist (x q) (y q) * t.rate q := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
  exact F.real_teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val

theorem abs_real_push_sub (t : Ten Q K) {s} (ht : t.On s) (x y : Q → P) :
    |F.real (t.push x) - F.real (t.push y)| ≤ ∑ q ∈ s, F.dist (x q) (y q) * t.rate q := by
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  refine ⟨?_, F.real_push_le t ht x y⟩
  simpa only [fun q => F.dist_comm (y q) (x q)] using F.real_push_le t ht y x

theorem push_le (t : Ten Q K) {s} (ht : t.On s) (x y : Q → P) :
    F (t.push y) ≤ F (t.push x) + ↑(∑ q ∈ s, F.dist (x q) (y q) * t.rate q) := by
  rw [← Finset.sum_attach,Finset.attach_eq_univ,← finsum_eq_sum_of_fintype]
  exact F.teleport _ (Format.On.inject ht) (t.coord_morph s x) (t.coord_morph s y) t.val

theorem pull_eq (x y : Q → P) (h : ∀ q, F.dist (x q) (y q) = 0) :
    F.pull x = F.pull y := by
  ext t
  rw [pull_apply,pull_apply]
  exact le_antisymm
    (by simpa [fun q => F.dist_comm (y q) (x q),h] using F.push_le t t.on_support y x)
    (by simpa [h] using F.push_le t t.on_support x y)

open Filter Topology

variable {α : Type*} {l : Filter α}

theorem tendsto_real_iff {F : TF P K} {f : α → TF P K} :
    Tendsto f l (𝓝 F) ↔ ∀ t, Tendsto (fun i => (f i).real t) l (𝓝 (F.real t)) := by
  refine ⟨fun h t => ((continuous_real t).tendsto _).comp h, fun h => tendsto_iff.mpr fun t => ?_⟩
  by_cases ht : t.NZ
  · simpa only [Function.comp_def,fun F => coe_real F ht] using
      (WithBot.continuous_coe.tendsto _).comp (h t)
  · simp_rw [fun F => (eq_bot_iff F t).mpr ht]
    exact tendsto_const_nhds

theorem tendsto_of_close {f : α → TF P K} {x y : α → Q → P}
    {H : TF Q K} (h : Tendsto (fun i => (f i).pull (x i)) l (𝓝 H))
    (hd : ∀ q, Tendsto (fun i => (f i).dist (x i q) (y i q)) l (𝓝 0)) :
    Tendsto (fun i => (f i).pull (y i)) l (𝓝 H) := by
  rw [tendsto_real_iff] at *
  simp only [pull_real] at *
  intro t
  have ht : Tendsto (fun i => (f i).real (t.push (x i)) - (f i).real (t.push (y i))) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun i => (f i).abs_real_push_sub t t.on_support ..)
    simpa using tendsto_finsetSum t.support (fun q _ => (hd q).mul_const (t.rate q))
  simpa using (h t).sub ht

theorem tendsto_pull {F : TF P K} {f : α → TF P K}
    (h : Tendsto f l (𝓝 F)) {x : α → Q → P} {y : Q → P}
    (hd : ∀ q, Tendsto (fun i => (f i).dist (x i q) (y q)) l (𝓝 0)) :
    Tendsto (fun i => (f i).pull (x i)) l (𝓝 (F.pull y)) := by
  apply tendsto_of_close (x := fun _ => y) (((continuous_pull y).tendsto _).comp h)
  intro q
  simpa only [fun i => (f i).dist_comm (x i q) (y q)] using hd q

end TF
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
