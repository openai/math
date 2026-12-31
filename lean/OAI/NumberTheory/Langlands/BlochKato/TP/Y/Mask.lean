module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Coats.Rebase
public import OAI.NumberTheory.Langlands.BlochKato.TP.CapLabel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Trunc
public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Cost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Profiles

/-!
# Static wall mask and actor-label correction

TP Y5. Initial cap for the discrepancy between an actor and a wall branch,
multiplied by a bounded input label. Raw actor provided with column vanishing property.
Rebase integer multiples individually so positive slices of their lookup cap land in
wall shape with no loss. All fees independent of the label's own rectangle cost.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED ED.Torsion Cap Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]

namespace Y

/-- Static letters with cost p. -/
def cache (B : Budget R U) (p : U) : AddSubgroup R :=
  B.static.toAddSubgroup ⊓ B.box p

variable {B : Budget R U} {X : Shape B ℝ} {p q : U} {x y : R}

/-- Static wall vanishing via all positive wire tests. -/
def mask (X : Shape B ℝ) (p : U) : AddSubgroup R where
  carrier := {x | x ∈ cache B p ∧ ∀ (I : Band), I.Pos → ∀ q y, y ∈ B.wire I q →
    x * y ∈ X.level I (p + q) 1}
  zero_mem' := ⟨zero_mem _, by intros; rw [zero_mul]; exact zero_mem _⟩
  add_mem' := fun hx hy => ⟨add_mem hx.1 hy.1, fun I hi q y hy' => by
    rw [add_mul]
    exact add_mem (hx.2 I hi q y hy') (hy.2 I hi q y hy')⟩
  neg_mem' := fun hx => ⟨neg_mem hx.1, fun I hi q y hy' => by
    rw [neg_mul]
    exact neg_mem (hx.2 I hi q y hy')⟩

theorem mem_cache : x ∈ cache B p ↔ B.Static x ∧ x ∈ B.box p := Iff.rfl

theorem cache_mono (B : Budget R U) (h : p ≤ q) : cache B p ≤ cache B q :=
  inf_le_inf_left _ (B.box_mono h)

theorem cache_mul (hx : x ∈ cache B p) (hy : y ∈ cache B q) :
    x * y ∈ cache B (p + q) :=
  ⟨(mem_cache.mp hx).1.mul (mem_cache.mp hy).1, B.mul_mem hx.2 hy.2⟩

theorem cache_scalar (B : Budget R U) [Algebra K0 R] [B.Scalar] (z : K0) :
    algebraMap K0 R z ∈ cache B 0 :=
  ⟨B.scalar_static z, B.scalar_mem z⟩

theorem mask_mul (hx : x ∈ cache B p) (hy : y ∈ mask X q) :
    x * y ∈ mask X (p + q) := by
  refine ⟨cache_mul hx hy.1, fun I hi r z hz => ?_⟩
  rw [add_comm p, add_assoc, mul_comm x, mul_assoc]
  exact hy.2 I hi _ _ (B.static_mul_mem_wire hx.1 hx.2 hz)

variable [Module ℝ U] [IsOrderedAddMonoid U] [PosSMulMono ℝ U]

theorem mask_mono (h : X.Regular) (hp : p ≤ q) :
    mask X p ≤ mask X q :=
  fun _ hx => ⟨cache_mono B hp hx.1, fun I hi r z hz =>
    h.mono le_rfl (add_le_add_left hp _) le_rfl (hx.2 I hi r z hz)⟩

variable {u : U}

theorem mask_mul_strip (h : X.Regular) (hx : x ∈ mask X p)
    (hy : y ∈ B.family .unit (fun r => r • u)) :
    x * y ∈ X.strip .unit u p 1 0 := by
  obtain ⟨s, b⟩ := mem_cache.mp hx.1
  refine ⟨s.mul_mem_part hy.1, fun I hi q t hq ht => ?_⟩
  have w : B.slice I y ∈ B.wire I (q - p) :=
    hy.2 I hi _ (fun r hr => le_sub_iff_add_le.mpr (hq r hr))
  rw [s.slice_mul, ← add_sub_cancel p q]
  have hl : t ≤ I.lo := by
    simpa only [smul_eq_mul, mul_one, add_zero, posPart_of_nonneg I.lo_nonneg]
      using ht I.lo I.lo_mem
  rcases I.lo_nonneg.eq_or_lt with h0 | h0
  · rw [h.nonpos (hl.trans_eq h0.symm)]
    exact B.static_mul_mem_wire s b w
  · exact h.mono le_rfl le_rfl (hl.trans (Band.range_mono hi I.lo_mem).2)
      (hx.2 I h0 _ _ w)

variable [Algebra K0 R] [B.Scalar]

theorem coatsMask (h : X.Regular) (hp : 0 ≤ p) :
    Coats (fun d => cache B ((d : ℝ) • p)) (fun d => mask X ((d : ℝ) • p)) where
  mono _ _ he := cache_mono _ (smul_le_smul_of_nonneg_right (by exact_mod_cast he) hp)
  wall _ _ he := mask_mono h (smul_le_smul_of_nonneg_right (by exact_mod_cast he) hp)
  const z := by simpa using cache_scalar B z
  le _ _ hx := hx.1
  mul a b := by rw [Nat.cast_add, add_smul]; exact cache_mul a b
  right a b := by rw [Nat.cast_add, add_smul]; exact mask_mul a b

omit [Algebra K0 R] [B.Scalar] in
private theorem lookup_strip (h : X.Regular) {α : Type} {n : Label B.Trunc α}
    (hn : ∀ k, (Label.cell n k).val ∈ B.family .unit (fun r => r • u))
    (D : α → R) {O : R}
    (o : O ∈ cache B p)
    (hd : ∀ k ∈ Set.range n, D k - O ∈ mask X p) :
    Label.lookup _ (n.map fun k => B.truncate (D k)) ∈
      (X.strip .unit u p 1 0).comap B.truncVal := by
  let s := n.range_finite.toFinset
  have hs (q) : n q ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨q,rfl⟩
  rw [Label.lookup_map _ _ hs]
  rw [← sub_add_cancel (∑ k ∈ s, Label.cell n k * B.truncate (D k)) (B.truncate O)]
  refine add_mem ?_ ?_
  · rw [← one_mul (B.truncate O)]
    rw [← Label.sum_cell n hs, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun k hk => ?_
    have w := hd k ((Set.Finite.mem_toFinset _).mp hk)
    rw [← mul_sub, ← map_sub, mul_comm]
    change (B.truncate _ * Label.cell n k).val ∈ X.strip .unit u p 1 0
    rw [B.val_truncate_mul w.1.1]
    exact mask_mul_strip h w (hn k)
  · obtain ⟨s,b⟩ := mem_cache.mp o
    change (B.truncate O).val ∈ X.strip .unit u p 1 0
    rw [B.val_truncate, (s.below one_pos).eq]
    exact h.below_mem_family (fun _ => s.below) (by simpa) (by simp) _ _

variable [Quartic] [Package]

/-- A controlled cap, vanishing against the wall on all positive tests, for an actor
minus wall branch point. -/
def Ground (X : Shape B ℝ) (p : U) (a : Line R) : Prop :=
  ∃ (O A : Mat R), Caps O 0 ∧ Caps A a ∧ In (cache B 0) O ∧
    In (cache B p) A ∧ In (mask X p) ((1 - O) * A)

theorem Ground.lookup {a : Line R} (ha : Ground X p a) (h : X.Regular) (hp : 0 ≤ p)
    {t : ℝ} (ht : 1 ≤ t) {n : Label B.Trunc ℤ}
    (hn : ∀ k, (Label.cell n k).val ∈ B.family .unit (fun r => r • u))
    (htn : ∀ s, |(n s : ℝ)| ≤ t) :
    Under ((X.strip .unit u ((12*t^2) • p) 1 0).comap B.truncVal)
      (Cap.lookup _ (n.map fun k => k • map B.truncateAlg a)) := by
  obtain ⟨O,A,co,ca,o,b,m⟩ := ha
  choose D d e using (coatsMask h hp).rebase_times co ca
    (by simp only [Nat.cast_zero, zero_smul]; exact o)
    (by simp only [Nat.cast_one, one_smul]; exact b)
    (by simp only [Nat.cast_one, one_smul]; exact m)
  refine ⟨_, caps_lookup_map n (fun k => (D k).map B.truncateAlg) _
    (fun k => by rw [← map_zsmul]; exact (d k).map _), ?_⟩
  intro i j
  rw [lookupMat_map_apply]
  apply lookup_strip h hn (fun k => D k i j) (O := O i j)
  · exact cache_mono B (smul_nonneg (by positivity) hp) (o i j)
  rintro k ⟨s,rfl⟩
  refine mask_mono h (smul_le_smul_of_nonneg_right ?_ hp) (e (n s) i j)
  push_cast
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) (htn s) 2]

end Y

end OAI.NumberTheory.Langlands.BlochKato.TP
