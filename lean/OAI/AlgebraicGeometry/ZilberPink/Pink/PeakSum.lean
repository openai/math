module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.PeakCoefficients
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Poincaré summability from the peak estimate
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set OAI.NumberTheory.Transcendence.MumfordTate PurePeriod Filter Topology Analytic

open scoped Matrix.Norms.Operator

variable {s : PureDomain}

lemma size_positive (s : PureDomain) (g) : 0 < s.size g :=
  lt_of_lt_of_le zero_lt_two (s.two_le_size g)

structure SummableAction (Γ : Subgroup s.G) : Prop where
  free (g) : g ∈ Γ → ∀ x : s.D, g • x = x → g = 1
  sum : ∃ d : ℕ, Summable (fun g : Γ => (s.size g.val ^ d)⁻¹)

lemma dust_int (Γ : Subgroup s.G)
    (free : ∀ g ∈ Γ, ∀ x : s.D, g • x = x → g = 1)
    (inj : Function.Injective s.r)
    (h : ∀ g ∈ Γ, ∀ i j, ∃ z : ℤ, ↑z = s.r g i j) :
    SummableAction Γ := by
  let R := (Int.castRingHom ℂ).range
  let M := AddSubgroup.toIntSubmodule (R.matrix (n := s.n)).toAddSubgroup
  let f (a : M) (i j) : R := ⟨a.val i j,a.property i j⟩
  have : DiscreteTopology R :=
    isDiscrete_iff_discreteTopology.mp (IsInducing.isDiscrete_range Complex.isClosedEmbedding_intCast.isInducing)
  have : DiscreteTopology M :=
    .of_continuous_injective (f := f)
      (continuous_pi fun _ => continuous_pi fun _ => (continuous_subtype_val.matrix_elem _ _).subtype_mk _)
      (fun a b e => Subtype.ext (Matrix.ext fun _ _ => congrArg Subtype.val (congrFun (congrFun e _) _)))
  let d := Module.finrank ℤ M + 1
  let j (g : Γ) : M := ⟨_,h g.val g.property⟩
  have i : Function.Injective j :=
    fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  have z := (@ZLattice.summable_norm_zpow _ _ _ _ M this (-d) (by unfold d; omega)).comp_injective i
  refine ⟨free,d,z.of_nonneg_of_le (fun g => inv_nonneg.mpr (pow_nonneg (s.size_nonneg _) _)) ?_⟩
  intro g
  change _ ≤ ‖s.r g.val‖ ^ (-(d:ℤ))
  rw [_root_.zpow_neg,_root_.zpow_natCast]
  exact inv_anti₀ (pow_pos (norm_pos_iff.mpr (s.runit _).ne_zero) _)
    (pow_le_pow_left₀ (norm_nonneg _) (s.norm_le_size _) _)

namespace Peak
variable {L : FlagLine s} (p : Peak L) {Γ : Subgroup s.G}

abbrev eta (g : s.G) := p.c (spark L g)

lemma eta_one : p.eta 1 = 1 := by rw [eta,spark_one,p.one]

lemma eta_ne (g) : p.eta g ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (p.le g))

def term (h : s.G) (d : ℕ) (b : Γ → ℂ) (g : s.G) (k : Γ) :=
  b k / p.eta (h⁻¹ * k.val * g) ^ d

def raw (h : s.G) (d : ℕ) (b : Γ → ℂ) (g : s.G) :=
  ∑' k, p.term h d b g k

def Small (b : Γ → ℂ) : Prop := ∀ k, ‖b k‖ ≤ s.size k.val

lemma small_one (Γ : Subgroup s.G) : Small (fun _ : Γ => 1) := fun k => by
  rw [norm_one]; exact one_le_two.trans (s.two_le_size _)

structure Major (Γ : Subgroup s.G) (h : s.G) where
  m : ℕ
  u : Γ → ℝ
  sum : Summable u
  un (k) : 0 ≤ u k
  r : ℕ
  bound {d} : m ≤ d → ∀ {b}, Small b → ∀ g k, ‖p.term h d b g k‖ ≤ u k * s.size g ^ r

lemma major (w : SummableAction Γ) (h : s.G) : Nonempty (p.Major Γ h) := by
  obtain ⟨n,ns⟩ := w.sum
  obtain ⟨C,t,c,z⟩ := p.growth
  let A := s.size h * C
  have a : 0 ≤ A := mul_nonneg (s.size_nonneg _) c
  refine ⟨⟨t*(n+1),_,ns.mul_left (A^(n+1)),fun k =>
    mul_nonneg (pow_nonneg a _) (inv_nonneg.mpr (pow_nonneg (s.size_nonneg _) _)),n+1,?_⟩⟩
  intro d hd b hb g k
  let j := h⁻¹ * k.val * g
  have key : s.size k.val ≤ (A * s.size g) * ‖p.eta j‖ ^ t := by
    calc
      _ ≤ s.size (h*j) * s.size g⁻¹ := by simpa [j,← mul_assoc] using s.size_mul (h*j) g⁻¹
      _ ≤ s.size h * (C * ‖p.eta j‖ ^ t) * s.size g := by
        rw [s.size_inv]
        exact mul_le_mul_of_nonneg_right ((s.size_mul ..).trans
          (mul_le_mul_of_nonneg_left (z j) (s.size_nonneg _))) (s.size_nonneg _)
      _ = _ := by unfold A; ring
  rw [mul_right_comm, ← mul_pow, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (size_positive ..) _), term,norm_div,norm_pow,
    div_mul_eq_mul_div,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (p.eta_ne _)) _)]
  refine (mul_le_mul_of_nonneg_right (hb k) (pow_nonneg (s.size_nonneg _) _)).trans ?_
  rw [← pow_succ']
  refine (pow_le_pow_left₀ (s.size_nonneg _) key _).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (p.le j) hd)
    (pow_nonneg (mul_nonneg a (s.size_nonneg _)) _)

variable {h : s.G} {b : Γ → ℂ}

namespace Major
variable {p} (q : p.Major Γ h) {d : ℕ}

lemma hasSum (hd : q.m ≤ d) (hb : Small b) (g) :
    HasSum (p.term h d b g) (p.raw h d b g) :=
  ((q.sum.mul_right _).of_norm_bounded (q.bound hd hb g)).hasSum

lemma raw_bd (hd : q.m ≤ d) (hb : Small b) (g) :
    ‖p.raw h d b g‖ ≤ (∑' k, q.u k) * s.size g ^ q.r :=
  (q.hasSum hd hb g).norm_le_of_bounded (q.sum.hasSum.mul_right _) (q.bound hd hb g)

end Major

lemma tendsto (w : SummableAction Γ) (hb : Small b) (g) (v : Γ → ℂ)
    (t : ∀ k, Tendsto (fun d => p.term h d b g k) atTop (𝓝 (v k))) :
    Tendsto (fun d => p.raw h d b g) atTop (𝓝 (∑' k, v k)) := by
  obtain ⟨q⟩ := p.major w h
  exact tendsto_tsum_of_dominated_convergence (q.sum.mul_right _) t
    ((eventually_ge_atTop q.m).mono fun _ hd => q.bound hd hb g)

lemma fades (g : s.G) (k : Γ)
    (ne : k.val • g • s.o ≠ h • s.o) :
    Tendsto (fun d => p.term h d b g k) atTop (𝓝 0) := by
  have z : ‖(p.eta (h⁻¹ * k.val * g))⁻¹‖ < 1 := by
    rw [norm_inv]
    apply inv_lt_one_of_one_lt₀ (p.strict _ ?_)
    rwa [mul_smul,mul_smul,Ne,inv_smul_eq_iff]
  simpa only [term,div_eq_mul_inv, inv_pow,mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one z).const_mul (b k)

lemma fades_off (w : SummableAction Γ) (hb : Small b) (g)
    (off : ∀ k ∈ Γ, k • g • s.o ≠ h • s.o) :
    Tendsto (fun d => p.raw h d b g) atTop (𝓝 0) := by
  simpa only [tsum_zero] using p.tendsto w hb g (fun _ => 0)
    (fun k => p.fades g k (off _ k.property))

lemma flashes (w : SummableAction Γ) (hb : Small b) (h) :
    Tendsto (fun d => p.raw h d b h) atTop (𝓝 (b 1)) := by
  classical
  have t (k : Γ) :
      Tendsto (fun d => p.term h d b h k) atTop (𝓝 (if 1 = k then b 1 else 0)) := by
    split_ifs with e
    · subst k; simp [term,p.eta_one]
    · exact p.fades h k (fun hx => e (Subtype.ext (w.free _ k.property _ hx).symm))
  simpa using p.tendsto w hb h _ t
