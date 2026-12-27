module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Probability
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law

open Common BSDSpec BSDSpec.Abelian BSDSpec.P8.Law BSDSpec.Conductor
open CategoryTheory Filter Function Set

open MeasureTheory

variable (p : Nat.Primes)

private def root (i : ℕ) : AlgebraicClosure ℚ :=
  (IsAlgClosed.exists_pow_nat_eq ((i+1 : ℕ) : AlgebraicClosure ℚ) p.property.pos).choose

private theorem root_pow (i : ℕ) :
    root p i ^ p.val = ((i+1 : ℕ) : AlgebraicClosure ℚ) :=
  (IsAlgClosed.exists_pow_nat_eq _ p.property.pos).choose_spec

private theorem root_ne (i : ℕ) : root p i ≠ 0 := by
  intro h
  have h' := root_pow p i
  rw [h, zero_pow p.property.ne_zero] at h'
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i) h'.symm

/-- Motion on a p-th root of i+1. -/
def motion (i : ℕ) (f : GalAbs ℚ) : ZMod p.val :=
  (exists_motion f (root_pow p i)).choose

private theorem motion_eqn (i : ℕ) (f : GalAbs ℚ) :
    f (root p i) = micro ℚ (motion p i f) * root p i :=
  (exists_motion f (root_pow p i)).choose_spec

private theorem motion_eq (i : ℕ) (f : GalAbs ℚ) (x : ZMod p.val)
    (h : f (root p i) = micro ℚ x * root p i) :
    motion p i f = x :=
  micro_injective ℚ <| Units.ext <| mul_right_cancel₀ (root_ne p i)
    ((motion_eqn ..).symm.trans h)

theorem lc_motion (i : ℕ) : IsLocallyConstant (motion p i) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  exact fun f => ((gal_isLocallyConstant (root p i)).eventually_eq f).mono fun g h =>
    motion_eq p i g _ (h.trans (motion_eqn p i f))

theorem motion_mul (i : ℕ) (f g : GalAbs ℚ) :
    motion p i (f*g) = motion p i f + (cycMod ℚ p.val f).val * motion p i g := by
  apply motion_eq
  change f (g _) = _
  rw [motion_eqn p i g, map_mul, galois_micro, motion_eqn p i f, micro_add, Units.val_mul]
  ring

theorem motion_shift (i : ℕ) (f : GalAbs ℚ) (hf : f ∈ split p) (g : GalAbs ℚ) :
    motion p i (f*g) = motion p i f + motion p i g := by
  simp [motion_mul, (mem_split _ _).mp hf]

theorem motion_conj (i : ℕ) (f : GalAbs ℚ) (hf : f ∈ split p) (σ : GalAbs ℚ) :
    motion p i (σ*f*σ⁻¹) = (cycMod ℚ p.val σ).val * motion p i f := by
  have h := motion_shift p i _ ((split_conj p σ f).mpr hf) σ
  rw [mul_assoc, inv_mul_cancel, mul_one, motion_mul p i σ f, add_comm] at h
  exact (add_right_cancel h).symm

/-- First nonzero motion in the initial segment 1,…,N. -/
def mark : ℕ → GalAbs ℚ → ZMod p.val
  | 0, _ => 0
  | n+1, f => if mark n f = 0 then motion p n f else mark n f

theorem lc_mark (n : ℕ) : IsLocallyConstant (mark p n) := by
  induction n with
  | zero =>
    exact IsLocallyConstant.const _
  | succ n ih =>
    exact (ih.prodMk (lc_motion p n)).comp (fun x => if x.1 = 0 then x.2 else x.1)

theorem mark_conj (n : ℕ) (f : GalAbs ℚ) (hf : f ∈ split p) (σ : GalAbs ℚ) :
    mark p n (σ*f*σ⁻¹) = (cycMod ℚ p.val σ).val * mark p n f := by
  induction n with
  | zero => simp [mark]
  | succ n ih => simp [mark, ih, motion_conj p n f hf σ, mul_ite]

theorem mark_stable (n : ℕ) {A : AV ℚ} {a : GalAbs ℚ} (ha : Stable A p a) (f : GalAbs ℚ) :
    mark p n (a*f) = mark p n f := by
  induction n with
  | zero => simp [mark]
  | succ n ih =>
    have h := ha.2.1 (motion p n) fun g hg k _ => motion_shift p n g hg k
    simp [mark, ih, motion_shift p n a ha.1, h]

theorem mark_zero (n : ℕ) (f : GalAbs ℚ) :
    mark p n f = 0 ↔ ∀ i < n, motion p i f = 0 := by
  induction n with
  | zero => simp [mark]
  | succ n ih =>
    rw [Nat.forall_lt_succ_right, ← ih, mark]
    by_cases h : mark p n f = 0 <;> simp [h]

theorem mark_ne_zero (n : ℕ) (f : GalAbs ℚ) (h : mark p n f ≠ 0) :
    ∃ i < n, motion p i f = mark p n f ∧ ∀ k < i, motion p k f = 0 := by
  induction n with
  | zero => simp [mark] at h
  | succ n ih =>
    rw [mark]
    split
    · rename_i hz
      exact ⟨n, n.lt_succ_self, rfl, (mark_zero ..).mp hz⟩
    · obtain ⟨i,hi,h'⟩ := ih (by assumption)
      exact ⟨i, Nat.lt_succ_of_lt hi, h'⟩

theorem mark_prime (n : ℕ) (q : Nat.Primes) (hq : 2*p.val ∣ q.val - 1)
    (χ : Character q p.val) (hor : χ.Oriented) (hn : n < q.val)
    (h : mark p n (ratPlace q).arithFrob ≠ 0) :
    (χ.ratio (power q p.val hq)).val * mark p n (ratPlace q).arithFrob = 1 := by
  let f := (ratPlace q).arithFrob
  let ψ := power q p.val hq
  have aux (k : ℕ) (hk : k < n) :
      ∃ x : (ZMod q.val)ˣ, x.val = ((k+1 : ℕ) : ZMod q.val) ∧ ψ x = motion p k f := by
    have hx : IsUnit ((k+1 : ℕ) : ZMod q.val) := by
      rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact ⟨hx.unit, hx.unit_spec, (motion_eq p k f _ (power_frob hq (k+1) hx.unit
      hx.unit_spec (root p k) (root_pow p k))).symm⟩
  obtain ⟨i,hi,he,hlt⟩ := mark_ne_zero p n f h
  obtain ⟨x,hx,hψ⟩ := aux i hi
  have hl : LeastNr q p (i+1) := by
    constructor
    · intro z hz
      exact h (he.symm.trans <| hψ.symm.trans <| (ψ.eq_zero_iff x).mpr ⟨z,hz.trans hx.symm⟩)
    intro m hm
    cases m with
    | zero => exact ⟨0, by simp [p.property.ne_zero]⟩
    | succ k =>
      obtain ⟨y,hy,hψ⟩ := aux k (by omega)
      rw [←hy, ← ψ.eq_zero_iff, hψ]
      exact hlt k (by omega)
  obtain ⟨b,u,hb,hu,hχ⟩ := hor
  obtain rfl := hb.unique hl
  obtain rfl : u = x := Units.ext (hu.trans hx.symm)
  rw [χ.ratio_eq ψ, hψ, he] at hχ
  exact hχ

variable [MeasurableSpace (GalAbs ℚ)] [BorelSpace (GalAbs ℚ)]
    (μ : Measure (GalAbs ℚ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Independent motions at a finite collection of primes. -/
theorem measure_motion (s : Finset Nat.Primes) (b : s → ZMod p.val) :
    μ.real (split p ∩ {f | (fun i : s => motion p (i.val.val-1) f) = b}) =
      μ.real (split p) * (1 / (p.val : ℝ)^s.card) := by
  let d (f : GalAbs ℚ) (i : s) := motion p (i.val.val-1) f
  have free (x : s → ZMod p.val) : ∃ g ∈ split p, d g = x := by
    have hr (i : s) : root p (i.val.val-1) ^ p.val = i.val.val := by
      rw [root_pow, Nat.sub_add_cancel i.val.property.one_lt.le]
    obtain ⟨g,hg,h⟩ := kummer_freedom p s _ hr x
    exact ⟨g,hg, funext fun i => motion_eq p _ g _ (h i)⟩
  have lc : IsLocallyConstant d := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro f
    simp only [funext_iff, eventually_all]
    exact fun i => (lc_motion p _).eventually_eq f
  choose g hg he using free
  refine shift_eq μ ?_ (fun x f => g x * f) (fun _ => measurePreserving_mul_left _ _)
    (fun x => shifted_split p (hg x)) (clopen_split p).isOpen.measurableSet _ ?_
  · exact ((clopen_split p).inter (clopen_of_lc lc (· = b))).isOpen.measurableSet
  intro f hf
  have de (x) : d (g x * f) = x + d f := by
    calc
      _ = d (g x) + d f := funext fun i => motion_shift p _ _ (hg x) f
      _ = _ := by rw [he]
  change (Nat.card {x // d (g x * f) = b} : ℝ) / _ = _
  simp only [de, ←eq_sub_iff_add_eq]
  simp [Nat.card_eq_fintype_card]

theorem small_tail (ε : ℝ) (hε : 0 < ε) :
    ∃ n, μ.real (split p ∩ {f | mark p n f = 0}) < ε := by
  have hv : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε ((div_lt_one (by linarith)).mpr hv)
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq Nat.Primes k
  let n := s.sup (fun q => q.val)
  refine ⟨n, lt_of_le_of_lt ?_ hk⟩
  have sub : {f | mark p n f = 0} ⊆
      {f | (fun i : s => motion p (i.val.val-1) f) = 0} := by
    intro f hf
    apply funext
    intro i
    exact (mark_zero p n f).mp hf _ ((Nat.sub_lt i.val.property.pos (by decide)).trans_le
      (Finset.le_sup (f := fun q => q.val) i.property))
  refine (measureReal_mono (μ := μ) (inter_subset_inter_right (split p) sub)).trans ?_
  rw [measure_motion, hs, div_pow, one_pow]
  exact mul_le_of_le_one_left (by positivity) measureReal_le_one

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law
