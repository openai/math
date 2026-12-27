module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Place
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber

/-!
# Flight parameters
-/

@[expose] public noncomputable section

-- We repeat the prime growth calculation used in [Cash](P3/Odd/Cash.lean) to avoid that import.

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P2

private lemma AbsPlace.abs_residue_prime75 (x : AbsPlace) {p : Nat.Primes} (hx : x.base = .finite p) :
    x.abs p.val = (p.val:ℝ)⁻¹ := by
  obtain ⟨F⟩ : Nonempty Level := inferInstance
  have hb := (x.below F).trans hx
  cases h : x.res F with
  | infinite => rw [h] at hb; cases hb
  | finite v =>
    rw [h] at hb
    have hp : v.p = p := (FPlace.p_below ℚ v).symm.trans (Place.finite.inj hb)
    rw [← hp, ← show ((↑v.p.val : F) : Qbar) = ↑v.p.val from
      map_natCast F.toIntermediateField.val _, x.abs_coe, h, map_natCast]
    change ‖(v.p.val : v.Completion)‖ = _
    rw [← map_natCast (algebraMap ℚ_[v.p.val] v.Completion), norm_algebraMap', Padic.norm_p]

namespace Pole

private lemma growth_prime75 (p : Nat.Primes) :
    growth p.val = Real.log p.val • (H - atBase (.finite p)) := by
  refine eq_of_le_of_width_ge ?_ (by simp)
  rintro (x|t)
  · rw [growth_inl, smul_apply, sub_apply, H_inl, atBase_inl]
    split
    · rename_i hx
      simp [hx.abs_natCast,show x.base = _ from hx]
    · rename_i hx
      split
      · rename_i hp; simp [x.abs_residue_prime75 hp]
      · simpa using Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_natCast_le_one hx p.val)
  · simp [H]

end BSD.P2.Pole

namespace BSD.P4.Columns

open Common P2 Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

abbrev sector : PlaceOver arch ≃ₜ ArchSector := ArchSector.toPlace.symm

lemma here_sector (x : PlaceOver arch) : Here x (sector x) := ArchSector.symm_norm_emb x

def pp (p : Nat.Primes) (n : ℕ) : ℕ+ := ⟨p.val ^ n,pow_pos p.prop.pos _⟩

/-- Profile of level charge. -/
def levy (m : ℕ+) : Pole := (Pole.growth m)⁻

lemma levy_nonneg (m) : 0 ≤ levy m := negPart_nonneg _

lemma log_nonneg (p : Nat.Primes) : 0 ≤ Real.log p.val :=
  Real.log_nonneg (by exact_mod_cast p.prop.pos)

lemma levy_pp (p : Nat.Primes) (n : ℕ) :
    levy (pp p n) = (n * Real.log p.val) • Pole.atBase (.finite p) := by
  change (Pole.growth ((p.val ^ n : ℕ) : Qbar))⁻ = _
  rw [Nat.cast_pow, Pole.growth_pow, Pole.growth_prime75,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h := mul_nonneg (Nat.cast_nonneg n) (log_nonneg p)
  ext (x|y)
  · rw [Pole.negPart_apply,Pole.smul_apply,Pole.smul_apply,Pole.sub_apply,
      Pole.H,Pole.atBase_inl,Pole.atBase_inl]
    split
    · rename_i hx; simp [hx,h]
    · split
      · simp [h]
      · simp
  · simp [Pole.H]

def Clear (v : Place ℚ) (m : ℕ+) : Prop :=
  ∀ y : PlaceOver v, levy m y.lab = 0

lemma clear_pp {q p : Nat.Primes} (hne : p ≠ q) (n) :
    Clear (.finite q) (pp p n) := by
  intro y
  rw [levy_pp,Pole.smul_apply,y.atBase_lab_of_ne (fun h => hne (Place.finite.inj h.symm)),
    mul_zero]

lemma clear_arch (m) : Clear arch m := by
  intro y
  have hy : y.val.IsArch := y.property
  rw [levy,Pole.negPart_apply,PlaceOver.lab,Pole.growth_inl,hy.abs_natCast,negPart_eq_zero]
  exact Real.log_nonneg (by exact_mod_cast m.pos)


/-- Parameters of a flight: axis, scale, echo-duration, modulus. -/
structure Trial where
  x : ℝ
  w : ℚ
  pos : 0 < w
  h : ℝ
  nonneg : 0 ≤ h
  N : ℕ+

namespace Trial

variable (t : Trial) {B B' : Pole} {c d : ℝ}

lemma real_pos : 0 < (t.w : ℝ) := by exact_mod_cast t.pos

/-- Local arch price. -/
def α (c : ℝ) : Pole := (c * t.w) • Pole.H

/-- Global price at coarser level. -/
def β (c : ℝ) (B : Pole) (m : ℕ+) : Pole := (t.w : ℝ) • (B + c • levy m)

@[simp] lemma α_zero : t.α 0 = 0 := by simp [α]

lemma α_add (c d) : t.α (c+d) = t.α c + t.α d := by
  rw [α, add_mul, add_smul]; rfl

lemma α_mono (h : c ≤ d) : t.α c ≤ t.α d :=
  smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right h t.real_pos.le) (Pole.atBase_nonneg _)

lemma α_nonneg (h : 0 ≤ c) : 0 ≤ t.α c :=
  (t.α_zero).ge.trans (t.α_mono h)

@[simp] lemma α_apply (c) (y : PlaceOver arch) : t.α c y.lab = c * t.w := by
  simp [α, Pole.H, arch]

@[simp] lemma β_zero (m) : t.β 0 0 m = 0 := by simp [β]

lemma β_add (c B d B' m) : t.β (c+d) (B+B') m = t.β c B m + t.β d B' m := by
  rw [β, add_smul, add_add_add_comm, smul_add]; rfl

lemma β_mono (h : c ≤ d) (hb : B ≤ B') (m) : t.β c B m ≤ t.β d B' m :=
  smul_le_smul_of_nonneg_left
    (add_le_add hb (smul_le_smul_of_nonneg_right h (levy_nonneg m))) t.real_pos.le

lemma β_nonneg (h : 0 ≤ c) (hb : 0 ≤ B) (m) : 0 ≤ t.β c B m :=
  (t.β_zero m).ge.trans (t.β_mono h hb m)

@[simp] lemma β_apply (c B m) (y : PlaceOver arch) : t.β c B m y.lab = t.w * B y.lab := by
  simp [β, clear_arch m y]

end Trial

/-- Size predicate on trials in experiments that test the
transport costs on arch slots. -/
structure Budgeted {I : Type} (b : Budget I) (t : I → Trial) : Prop where
  w : ScaledModerate b.v b.T (fun i => ((t i).w : ℝ))
  inv : ScaledModerate b.v b.T (fun i => ((t i).w : ℝ)⁻¹)
  exp : ScaledModerate b.v b.T (fun i => Real.exp ((t i).h / (t i).w))

lemma Budgeted.comp {I J : Type} {b : Budget I} {t : I → Trial}
    (h : Budgeted b t) (f : J → I) : Budgeted (b.comp f) (fun j => t (f j)) :=
  ⟨h.w.comp f, h.inv.comp f, h.exp.comp f⟩

/-- Cost-moderate counts for all budgeted families. -/
def Few (n : Trial → ℕ) : Prop :=
  ∀ ⦃I : Type⦄ ⦃b : Budget I⦄ ⦃t : I → Trial⦄, Budgeted b t →
    ScaledModerate b.v b.T (fun i => (n (t i) : ℝ))

namespace Few

variable {n m : Trial → ℕ}

lemma const (k : ℕ) : Few (fun _ => k) :=
  fun _ _ _ _ => .const ..

lemma of_le (h : Few n) (le : ∀ t, m t ≤ n t) : Few m :=
  fun _ _ _ hb => (h hb).of_le' (fun i => by rw [abs_of_nonneg (Nat.cast_nonneg ..)]; exact_mod_cast le _)

lemma add (h : Few n) (k : Few m) : Few (fun t => n t + m t) :=
  fun _ _ _ hb => ((h hb).add (k hb)).congr fun _ => (Nat.cast_add ..).symm

lemma mul (h : Few n) (k : Few m) : Few (fun t => n t * m t) :=
  fun _ _ _ hb => ((h hb).mul (k hb)).congr fun _ => (Nat.cast_mul ..).symm

lemma of_exp {c : ℝ} (h : ∀ t, (n t : ℝ) ≤ Real.exp (c * (1 + t.h / t.w))) : Few n := by
  intro I b t hb
  obtain ⟨k,hk⟩ := exists_nat_gt c
  refine ((ScaledModerate.const _ _ (Real.exp c)).mul (hb.exp.pow k)).of_le' fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg ..)]
  refine (h (t i)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, mul_add, mul_one]
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk.le
    (div_nonneg (t i).nonneg (t i).real_pos.le)))

end Few
end BSD.P4.Columns

end OAI.NumberTheory.BirchSwinnertonDyer
