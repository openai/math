module

public import OAI.NumberTheory.HeckeWeil.T.Coffer.Local
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev Accept (K S : Type) [Field K] := Obj K S → ℤ → Prop

/-- Vault with tax mass `a`, overhead `b`, payout eligibility `W`. -/
def Vault (L : Layout S X) (v : X → K) (a b : ℝ) (W : Accept K S) : Prop :=
  IntegralEntries v ∧ ∃ u : Till K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2 : ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, Fits t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))

/-- Liquid: spanned by not too many vaults. Allow the vaults extra
mass according to log dimension of the output. -/
def Flow (L : Layout S X) (v : X → K) (a b : ℝ) (W : Accept K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2 : ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, Vault L (y i) (a + bits X) b W

/-- Liquid, object version. -/
def Liquid (r : Obj K S) (a b : ℝ) (W : Accept K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → Flow L v a b W

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : Accept K S}

namespace Vault

theorem mono (h : Vault L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Vault L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩

theorem trivial (hv : IntegralEntries v) (h : ∀ t, Fits t v a)
    (hw : W (Raw.of L v).obj 0) : Vault L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩

theorem prod (hv : Vault L v a b W) (hz : Vault M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Vault (L.prod M) (tmul v z) (a + a') (b + b') W'' := by
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn

theorem comap (h : Vault L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    Vault M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2

end Vault

namespace Flow

theorem zero : Flow L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simpa using Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b,
    Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩

theorem mono (h : Flow L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Flow L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩

theorem prod [Nonempty X] [Nonempty Y]
    (hv : Flow L v a b W) (hz : Flow M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Flow (L.prod M) (tmul v z) (a + a') (b + b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw

theorem comap (h : Flow L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    Flow M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he

theorem liquid (h : Flow L v a b W) :
    Liquid (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩ | ⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero

end Flow

namespace Liquid

variable {x y : Obj K S}

theorem mono (h : Liquid x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Liquid x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew

theorem zero : Liquid (0 : Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact Flow.zero

theorem one (hw : W 1 0) : Liquid (1 : Obj K S) 0 0 W := by
  apply Flow.liquid (L := (Raw.one K S).lay) (v := (Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact Vault.trivial (fun _ => isIntegral_one) (fun _ => Fits.unit _) hw

theorem mul (hx : Liquid x a b W) (hy : Liquid y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Liquid (x * y) (a + a') (b + b') W'' := by
  by_cases e : x * y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid

end Liquid

section LocalFinite

open Filter

variable {I : Type*} {V : I → Accept K S} {l : Filter I}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem Vault.finite_mono (h : Vault L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, Vault L v a b (V i) := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩

theorem Liquid.finite_mono {x : Obj K S} (h : Liquid x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, Liquid x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact Flow.liquid (L := r.lay) (v := r.val) ⟨J, tJ, hi, c, y, e, gi⟩

end LocalFinite

section Exit

variable {c : ℝ} {A : Set (Obj K S)}

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem Vault.exit (h : Vault L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (Till K) + b) L v := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : Till K, (2 : ℝ) ^ b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ Fits t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h | h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b + c + bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t : Till K := .inr σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2 : ℝ) ^ (bits X) * (2 ^ c * 2 ^ (u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h | h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2 : ℝ) ^ c * 2 ^ (u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ.embedding) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2 : ℝ) ^ b * (2 ^ (bits X) * (2 ^ c * 2 ^ (u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t]; ring
    · intro w
      rw [eq (.inl w)]
      apply Small.sum
      intro i _
      rcases hterm (.inl w) i with h | h
      · rw [h]; exact Small.zero
      refine Small.sum _ _ fun x _ =>
        ((Small.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]

theorem Flow.exit (h : Flow L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (Till K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2 : ℝ) ^ (bits (Till K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

end Exit

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
