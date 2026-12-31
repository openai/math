module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Scale

/-!
# Fine tests and jet bounds

We can subdivide a window w further by replacing its increments
altogether: use nodes on **one** fine layer, with increments equal
to w times the partition bumps. Principal supports are now tiny.
This lets us use the same subdivision induction for tiny detection
as for grids.

Prove uniform jet bounds both for sums of neutral increments and
for these further subdivisions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


open Real
open scoped ContDiff

variable {D : Deck}

def Deck.batch (D : Deck) := D.stock.filter (fun p => p.s = D.fine)

lemma Deck.batch_stock : D.batch ⊆ D.stock := Finset.filter_subset _ _

namespace Node

/-- The partition bump alone. -/
def tile (p : Node D) (x : ℝ) := bump (x / D.mesh p.s - p.z)

lemma tile_nonneg (p : Node D) (x : ℝ) : 0 ≤ p.tile x := bump_nonneg _

lemma tile_smooth (p : Node D) : ContDiff ℝ ∞ p.tile :=
  bump_smooth.comp (by fun_prop)

variable {p q : Node D} {x : ℝ}

lemma batch_layer (hp : p ∈ D.batch) : p.s = D.fine :=
  (Finset.mem_filter.mp hp).2

lemma layer_pos (hp : p.s = D.fine) (x : ℝ) : 0 < D.layer p.s x := by
  rw [hp, Deck.layer, ite_eq_right D.fine_pos.ne']
  exact mul_pos D.σ_pos (exp_pos _)

lemma tile_ne (hp : p ∈ D.batch) (h : p.tile x ≠ 0) : p.inc x ≠ 0 :=
  mul_ne_zero (layer_pos (batch_layer hp) x).ne' h

lemma batch_sum (hl : 0 ≤ x) (hu : x ≤ Free.T + 1) :
    ∑ p ∈ D.batch, p.tile x = 1 := by
  have hne : 0 < D.layer D.fine x := by
    rw [Deck.layer, ite_eq_right D.fine_pos.ne']
    exact mul_pos D.σ_pos (exp_pos _)
  apply mul_left_cancel₀ hne.ne'
  rw [mul_one, Finset.mul_sum]
  calc
    _ = ∑ p ∈ D.batch, p.inc x :=
      Finset.sum_congr rfl fun _ hp => by rw [← batch_layer hp]; rfl
    _ = _ := sum_layer_eq (fun _ => batch_layer) (fun p hp hn => by
      refine Finset.mem_filter.mpr ⟨mem_rack.mpr ⟨hp.le, abs_le.mpr ?_⟩,hp⟩
      constructor <;> linarith [abs_le.mp (focus hn), D.mesh_le p.s, D.scales, Free.T_ge])

lemma tiny (hp : p ∈ D.batch) (hq : q ∈ D.batch) (h : p ≤ q) (hx : p.tile x ≠ 0) :
    |x - q.center| ≤ 3 * D.mesh D.fine := by
  have hf := abs_le.mp (focus (tile_ne hp hx))
  have hr := right_mono h
  have hl := left_anti h
  have ps : p.s ≠ 0 := by rw [batch_layer hp]; exact D.fine_pos.ne'
  have qs : q.s ≠ 0 := by rw [batch_layer hq]; exact D.fine_pos.ne'
  unfold right at hr
  rw [left,left,ite_eq_right ps,ite_eq_right qs] at hl
  have hp' := p.radius_bounds
  have hq' := q.radius_bounds
  rw [batch_layer hp] at hp' hf
  rw [batch_layer hq] at hq'
  rw [abs_le]
  constructor <;> linarith [D.mesh_pos D.fine]

end Node

namespace Jet

private lemma fixed_exp (k : ℕ) :
    ∃ f : ℝ → ℝ, (∀ x, -1 ≤ x → x ≤ Free.T+2 → f x = exp (-x)) ∧
      ∃ M, 1 ≤ M ∧ Jet k M f := by
  refine ⟨fun x => smoothTransition (x+2) * smoothTransition (Free.T+3-x) * exp (-x),
    fun x hl hu => ?_, exists_tail k (a:= -2) (b:=Free.T+3) (l:=0) (r:=0)
      (by fun_prop) (fun x h => ?_) (fun x h => ?_)⟩
  · dsimp only
    rw [smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
  · rw [smoothTransition.zero_of_nonpos (by linarith),zero_mul,zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x:=Free.T+3-x) (by linarith),mul_zero,zero_mul]

private lemma layer (k : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ (D : Deck) (s : ℕ), ∃ f, Jet k M f ∧
      ∀ x, -1 ≤ x → x ≤ Free.T + 2 → f x = D.layer s x := by
  obtain ⟨g,hg,N,hN,hg'⟩ := fixed_exp k
  obtain ⟨L,hL,hf⟩ := exists_compact k Free.smooth Free.compact
  have : 0 ≤ L := zero_le_one.trans hL
  have : 0 ≤ N := zero_le_one.trans hN
  refine ⟨L + 2^k*1*N, by positivity, fun D s => ?_⟩
  by_cases hs : s = 0
  · subst s
    exact ⟨Free.leaf,hf.mono (le_add_of_nonneg_right (by positivity)),fun _ _ _ => rfl⟩
  · have hσ : |D.σ| ≤ 1 := by rw [abs_of_pos D.σ_pos]; linarith [D.scales]
    exact ⟨_,(((const k _).mono hσ).mul hg').mono (le_add_of_nonneg_left ‹0 ≤ L›),
      fun x hl hu => by rw [Deck.layer, ite_eq_right hs, hg x hl hu]⟩

private lemma tile (k : ℕ) :
    ∃ M, Slow M ∧ ∀ (D : Deck) (p : Node D), p.s ≤ D.fine → Jet k (M D) p.tile := by
  obtain ⟨L,hL,hb⟩ := exists_compact k bump_smooth bump_compact
  refine ⟨_,(Slow.mesh_inv.pow k).mul (Slow.const (zero_le_one.trans hL)), fun D p hp => ?_⟩
  have hl : 1 ≤ (D.mesh D.fine)⁻¹ := by
    rw [one_le_inv₀ (D.mesh_pos _)]
    linarith [D.mesh_le D.fine, D.scales]
  have hu : |(D.mesh p.s)⁻¹| ≤ (D.mesh D.fine)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (D.mesh_pos _))]
    simpa only [one_div] using one_div_le_one_div_of_le (D.mesh_pos _) (D.mesh_anti hp)
  exact (hb.affine hu hl (-p.z)).congr
    (fun x => by rw [Node.tile, div_eq_inv_mul, sub_eq_add_neg])

private lemma inc (k : ℕ) :
    ∃ M, Slow M ∧ ∀ (D : Deck) (p : Node D), p.Neutral → Jet k (M D) p.inc := by
  obtain ⟨B,hB,hb⟩ := tile k
  obtain ⟨L,hL,hl⟩ := layer k
  refine ⟨fun D => 2^k*L*B D, (Slow.const (by positivity)).mul hB, fun D p hp => ?_⟩
  obtain ⟨f,hf,he⟩ := hl D p.s
  refine (hf.mul (hb D p (hp.layer.trans D.limit_le_fine))).congr (fun x => ?_)
  change _ = D.layer p.s x * p.tile x
  by_cases ht : p.tile x = 0
  · simp [ht]
  have hx := D.center_gap (bump_focus ht)
  change |x - p.center| ≤ _ at hx
  rw [he x]
  · linarith [hp.pos _ p.center_mem,D.scales,D.mesh_le p.s, abs_le.mp hx]
  · linarith [hp.le _ p.center_mem,D.scales,D.mesh_le p.s, abs_le.mp hx]

structure Button (k : ℕ) (D : Deck) (M : ℝ) : Prop where
  ge : 1 ≤ M
  inc : ∀ S : Finset (Node D), (∀ p ∈ S, p.Neutral) →
    Jet k M (fun x => ∑ p ∈ S, p.inc x)
  tile : ∀ S : Finset (Node D), (∀ p ∈ S, p.Neutral) →
    ∀ G ⊆ D.batch,
    Jet k M (fun x => ∑ q ∈ G, (∑ p ∈ S, p.inc x) * q.tile x)

lemma exists_button (k : ℕ) : ∃ M, Slow M ∧ ∀ D, Button k D (M D) := by
  obtain ⟨B,hB,hb⟩ := tile k
  obtain ⟨L,hL,hl⟩ := inc k
  let I (D : Deck) := D.stock.card * L D
  let P (D : Deck) := 2^k * I D * B D
  let M (D : Deck) := D.stock.card * P D
  have hI : Slow I := Slow.stock.mul hL
  have hP : Slow P := ((Slow.const (by positivity)).mul hI).mul hB
  have hM : Slow M := Slow.stock.mul hP
  refine ⟨_,(Slow.one.add hI).add hM,fun D => ?_⟩
  have := hI.nonneg D
  have := hM.nonneg D
  have hi (S : Finset (Node D)) (h : ∀ p ∈ S, p.Neutral) :
      Jet k (I D) (fun x => ∑ p ∈ S, p.inc x) :=
    (sum S _ (fun p hp => hl D p (h p hp))).mono
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (Finset.card_le_card (fun _ hp => (h _ hp).stock))) (hL.nonneg D))
  refine ⟨by linarith, fun S h => (hi S h).mono (by linarith), fun S h G hg => ?_⟩
  refine (sum G _ (fun q hq => (hi S h).mul (hb D q (Node.batch_layer (hg hq)).le))).mono ?_
  have hc := Finset.card_le_card (hg.trans Deck.batch_stock)
  have : (G.card : ℝ) * P D ≤ M D :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hP.nonneg D)
  exact this.trans (by linarith)

end Jet

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
