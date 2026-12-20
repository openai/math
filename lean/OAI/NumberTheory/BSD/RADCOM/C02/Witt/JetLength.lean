module

import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Coordinates
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetRowAPI
public import OAI.NumberTheory.RankCircuits.W.Branch
public import OAI.NumberTheory.RankCircuits.Place.Basic

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Real

variable {p : Nat.Primes} {F : Type} [Field F]
local notation "T" => Over F (Ainf p)

variable (σ : F →+* Cp p) (j : ℤ)

/-- Cut the q-jet by z. -/
def spray (q : ℕ) (z : T) : Ideal T :=
  W.branch σ j ^ q ⊔ Ideal.span {z}

/-- Its underlying module. -/
abbrev sprayLat (q : ℕ) (z : T) : Lat p (𝓞 F) :=
  (spray σ j q z).restrictScalars (Ainf p)

lemma branch_pow_le_spray (q : ℕ) (z : T) :
    W.branch σ j ^ q ≤ spray σ j q z :=
  le_sup_left

lemma spray_last (q : ℕ) (z : T) : z ∈ spray σ j q z :=
  (Ideal.span_singleton_le_iff_mem _).mp le_sup_right

lemma spray_le {q : ℕ} {z : T} {I : Ideal T}
    (hq : W.branch σ j ^ q ≤ I) (hz : z ∈ I) :
    spray σ j q z ≤ I :=
  sup_le hq ((Ideal.span_singleton_le_iff_mem _).mpr hz)

lemma spray_anti (z : T) {q q' : ℕ} (h : q ≤ q') :
    spray σ j q' z ≤ spray σ j q z :=
  sup_le_sup_right (Ideal.pow_le_pow_right h) _

lemma spray_zero (z : T) : spray σ j 0 z = ⊤ := by
  rw [spray, pow_zero (W.branch σ j (A := Cp p)), Ideal.one_eq_top, top_sup_eq]

variable {σ j} {q : ℕ} {a b : ℝ}
variable {x y z : Over F (Ainf p)}

lemma mem_spray : x ∈ spray σ j q z ↔ ∃ u, x - z * u ∈ W.branch σ j ^ q := by
  simp only [spray, Submodule.mem_sup, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw, _, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, by simpa⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,hu,_,⟨u,rfl⟩, sub_add_cancel ..⟩

lemma spray_of_dvd (h : y ∣ z) :
    spray σ j q z ≤ spray σ j q y :=
  spray_le _ _ (branch_pow_le_spray _ _ _ _) ((spray σ j q y).mem_of_dvd h (spray_last _ _ _ _))

variable (σ j)

lemma ev_L (r : Ainf p) : W.branchEval σ j (Over.ofL F r) = W.ghost j r := by
  simp [Over.ofL_apply]

lemma ev_R (r : 𝓞 F) : W.branchEval σ j (Over.ofR (Ainf p) r) = σ r := by
  simp [Over.ofR_apply]

lemma ev_smul (r : Ainf p) (x : T) :
    W.branchEval σ j (r • x) = W.ghost j r * W.branchEval σ j x := by
  rw [Algebra.smul_def r x, map_mul, ← ev_L σ j]
  rfl

lemma ev_norm (x : T) : ‖W.branchEval σ j x‖ ≤ 1 := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)
  | tmul x y =>
    simp only [W.branchEval_tmul, Algebra.algebraMap_self, RingHom.id_apply, norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (W.norm_ghost_le ..) (norm_nonneg _) (finEmb_norm_le_one ..)

variable {σ j}

lemma exists_ghost_factor (j : ℤ) {x y : Cp p} (h : ‖x‖ ≤ ‖y‖) :
    ∃ r : Ainf p, x = W.ghost j r * y := by
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simpa using h⟩
  obtain ⟨t,-,ht⟩ := W.teich_exists (x/y)
    (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hy)).mpr h)
  exact ⟨W.phi (-j) t, by rw [W.ghost_phi, add_neg_cancel, ht, div_mul_cancel₀ _ hy]⟩

lemma mem_spray_one :
    x ∈ spray σ j 1 z ↔ ‖W.branchEval σ j x‖ ≤ ‖W.branchEval σ j z‖ := by
  rw [mem_spray, pow_one (W.branch σ j (A := Cp p))]
  simp only [W.mem_branch, map_sub, map_mul, sub_eq_zero]
  constructor
  · rintro ⟨u,hu⟩
    rw [hu, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (ev_norm _ _ _)
  · intro h
    obtain ⟨r, hr⟩ := exists_ghost_factor j h
    exact ⟨Over.ofL F r, by rw [ev_L, hr, mul_comm]⟩

lemma mem_sprayLat : x ∈ sprayLat σ j q z ↔ x ∈ spray σ j q z := .rfl

variable (σ j)

/-- Branch depth on the absolute scale, i.e. already divided by p^j. -/
def Value (x : T) (a : ℝ) : Prop :=
  ‖W.branchEval σ j x‖ = Real.exp (-((p.val : ℝ)^j * a))

lemma value_theta (ha : Attain p a) : Value σ j (Over.ofL F (theta p a)) a := by
  rw [Value,ev_L]
  exact ha.teich.ghost_norm ha.norm _

variable {σ j}

lemma Value.ne (hx : Value σ j x a) : W.branchEval σ j x ≠ 0 :=
  norm_pos_iff.mp (hx.symm ▸ exp_pos _)

lemma Value.attain (hx : Value σ j x a) : Attain p a := by
  have hn : 0 ≤ (p.val : ℝ)^j * a := by
    rw [← neg_nonpos, ← exp_le_one_iff, ← hx]
    exact ev_norm _ _ _
  have := (Attain.of_point hn hx).phi (-j)
  rwa [← mul_assoc, zpow_neg, inv_mul_cancel₀ (W.qpow_pos _ _).ne', one_mul] at this

lemma Value.mul (hx : Value σ j x a) (hy : Value σ j y b) :
    Value σ j (x * y) (a + b) := by
  rw [Value, map_mul, norm_mul, hx, hy, mul_add, neg_add, exp_add]

lemma Value.pow (hx : Value σ j x a) (n : ℕ) : Value σ j (x^n) (a*n) := by
  rw [Value, map_pow, norm_pow, hx, ← Real.exp_nat_mul]
  congr 1; ring

lemma Value.spray_one_layer {c : ℝ} (hx : Value σ j x a) (hz : Value σ j z (a+c))
    (hc : Attain p c) (h : (p.val : ℝ)^j * c ≤ Real.log p.val) :
    Layer True (sprayLat σ j 1 z) (sprayLat σ j 1 x) c := by
  have e : ‖W.branchEval σ j z‖ =
      exp (-((p.val : ℝ)^j*c)) * ‖W.branchEval σ j x‖ := by
    rw [hz, hx, mul_add, neg_add, exp_add, mul_comm]
  refine Basic.layer (x := x) ⟨?_, (spray_last σ j _ _), ?_, ?_⟩ hc.nonneg (fun _ => hc)
  · intro y hy
    rw [mem_sprayLat, mem_spray_one] at hy ⊢
    refine hy.trans ?_
    rw [e]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (W.qpow_pos _ _).le hc.nonneg))
  · intro y hy
    rw [mem_sprayLat, mem_spray_one] at hy
    obtain ⟨r,hr⟩ := exists_ghost_factor j hy
    refine ⟨r, ?_⟩
    rw [mem_sprayLat, mem_spray_one, map_sub, ev_smul, hr, sub_self, norm_zero]
    exact norm_nonneg _
  · intro r
    rw [mem_sprayLat, mem_spray_one, ev_smul, norm_mul, e,
      mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx.ne), W.deep_succ, W.high_ghost h]
    simp

lemma Value.spray_one_zero (hx : Value σ j x 0) : sprayLat σ j 1 x = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  rw [mem_sprayLat, mem_spray_one, hx, mul_zero, neg_zero, exp_zero]
  exact ev_norm σ j y

lemma Value.spray_one_chain (hx : Value σ j x a) :
    Chain True (sprayLat σ j 1 x) ⊤ a := by
  have aux (c : ℝ) (hc : Attain p c) (h : (p.val : ℝ)^j * c ≤ Real.log p.val)
      (n : ℕ) (z : T) (hz : Value σ j z (c*n)) :
      Chain True (sprayLat σ j 1 z) ⊤ (c*n) := by
    induction n generalizing z with
    | zero =>
      rw [Nat.cast_zero, mul_zero] at hz ⊢
      rw [hz.spray_one_zero]
      exact .refl
    | succ n ih =>
      have hy := value_theta σ j (hc.mul_nat n)
      rw [Nat.cast_succ, mul_add, mul_one] at hz ⊢
      rw [add_comm]
      exact (hy.spray_one_layer hz hc h).chain.trans (ih _ hy)
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((p.val : ℝ)^j * a / Real.log p.val) 0)
  have hn' := (lt_of_le_of_lt (le_max_right _ _) hn)
  have hle := (div_lt_iff₀ (W.log_pos p)).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  rw [mul_comm _ (Real.log p.val)] at hle
  rw [← div_mul_cancel₀ a hn'.ne']
  apply aux _ (hx.attain.div_nat n)
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ hn').mpr hle.le
  · rwa [div_mul_cancel₀ _ hn'.ne']

variable (σ j)

/-- A choice of regular generator for the branch. -/
structure Generator (b : T) : Prop where
  regular : IsRegular b
  span : W.branch σ j = Ideal.span {b}

lemma generator_exists [NumberField F] [IsGalois ℚ F] [PrismAPI] :
    ∃ b, Generator σ j b := by
  obtain ⟨P,-⟩ := PrismAPI.fine σ j 1 one_pos
  let i : WPrism.Node F j := (⟨j,le_rfl⟩,1)
  exact ⟨_, P.overMap_beta_regular i, P.branch_eq i⟩

variable {σ j}

namespace Generator
variable {g : Over F (Ainf p)} (hg : Generator σ j g)
include hg

lemma pow_mem : x ∈ W.branch σ j ^ q ↔ g ^ q ∣ x := by
  rw [hg.span, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

lemma dvd : g ∣ x ↔ W.branchEval σ j x = 0 := by
  rw [← W.mem_branch, hg.span, Ideal.mem_span_singleton]

lemma cancel_one (hz : W.branchEval σ j z ≠ 0) (h : g ∣ z * x) : g ∣ x := by
  rw [hg.dvd] at h ⊢
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hz

lemma step_dvd : g^(q+1) ∣ g*x ↔ g^q ∣ x := by
  rw [pow_succ']
  constructor
  · rintro ⟨u,hu⟩
    rw [mul_assoc] at hu
    exact ⟨u,hg.regular.left hu⟩
  · exact mul_dvd_mul_left _

lemma cancel (hz : W.branchEval σ j z ≠ 0)
    (h : g^q ∣ z*x) : g^q ∣ x := by
  induction q generalizing x with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ q ih =>
    obtain ⟨y,rfl⟩ := hg.cancel_one hz ((dvd_pow_self _ q.succ_ne_zero).trans h)
    rw [mul_left_comm, hg.step_dvd] at h
    exact hg.step_dvd.mpr (ih h)

lemma spray_step (hz : W.branchEval σ j z ≠ 0) :
    g*x ∈ spray σ j (q+1) z ↔ x ∈ spray σ j q z := by
  simp only [mem_spray, hg.pow_mem]
  constructor
  · rintro ⟨u,hu⟩
    have hd := (dvd_pow_self _ q.succ_ne_zero).trans hu
    have : g ∣ z*u := by
      simpa using dvd_sub (dvd_mul_right g x) hd
    obtain ⟨v,rfl⟩ := hg.cancel_one hz this
    rw [mul_left_comm, ← mul_sub, hg.step_dvd] at hu
    exact ⟨v,hu⟩
  · rintro ⟨u,hu⟩
    refine ⟨g*u,?_⟩
    rwa [mul_left_comm, ← mul_sub, hg.step_dvd]

lemma mem_one : x ∈ spray σ j 1 z ↔ ∃ u, g ∣ x - z*u := by
  simp only [mem_spray, hg.pow_mem, pow_one]

def step_link (hz : W.branchEval σ j z ≠ 0) (q : ℕ) :
    Link (sprayLat σ j q z) ⊤ (sprayLat σ j (q+1) z) (sprayLat σ j 1 z) := by
  refine Link.linear (LinearMap.mulLeft _ g) le_top (spray_anti _ _ _ (by omega)) ?_ ?_ ?_
  · intro x _
    exact hg.mem_one.mpr ⟨0, by simp⟩
  · intro x _
    exact (hg.spray_step hz).symm
  · intro y hy
    obtain ⟨u,x,hx⟩ := hg.mem_one.mp hy
    have : y - g*x = z*u := (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp hx))
    refine ⟨x, trivial, ?_⟩
    rw [LinearMap.mulLeft_apply, this, mem_sprayLat]
    exact Ideal.mul_mem_right _ _ (spray_last _ _ _ _)

end Generator

variable [NumberField F] [IsGalois ℚ F] [PrismAPI]

lemma Value.spray_chain (hz : Value σ j z a) (q : ℕ) :
    Chain True (sprayLat σ j q z) ⊤ (q*a) := by
  obtain ⟨g,hg⟩ := generator_exists σ j
  induction q with
  | zero =>
    rw [sprayLat, spray_zero, Submodule.restrictScalars_top, Nat.cast_zero, zero_mul]
    exact .refl
  | succ q ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ((hg.step_link hz.ne _).chain ih).trans hz.spray_one_chain

lemma branch_cancel (hz : W.branchEval σ j z ≠ 0) :
    z*x ∈ W.branch σ j ^ q ↔ x ∈ W.branch σ j ^ q := by
  obtain ⟨g,hg⟩ := generator_exists σ j
  rw [hg.pow_mem, hg.pow_mem]
  exact ⟨hg.cancel hz, fun h => dvd_mul_of_dvd_right h _⟩

lemma spray_cancel (hz : W.branchEval σ j z ≠ 0) :
    z*x ∈ spray σ j q (z*y) ↔ x ∈ spray σ j q y := by
  simp only [mem_spray, mul_assoc, ← mul_sub, branch_cancel hz]

end OAI.NumberTheory.BSD.RADCOM.Witt

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Real

variable {p : Nat.Primes} {F : Type} [Field F]
local notation "T" => Over F (Ainf p)

variable {σ : F →+* Cp p} {j : ℤ} {q : ℕ} {a b : ℝ}
variable {x : Over F (Ainf p)}

lemma jet_pow_mono {q' : ℕ} (h : q ≤ q') :
    jet σ j q' a ≤ jet σ j q a := by
  intro x hx
  simp only [mem_jet, jetIdeal, Ideal.mem_iInf] at hx ⊢
  intro b hb hb'
  exact spray_anti _ _ _ h (hx b hb hb')

lemma branch_pow_le_jet : W.branch σ j ^ q ≤ jetIdeal σ j q a :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_sup_left

lemma jet_pow_zero : jet σ j 0 a = ⊤ :=
  eq_top_iff.mpr fun x _ => branch_pow_le_jet (by
    rw [pow_zero (W.branch σ j (A := Cp p)), Ideal.one_eq_top]
    trivial)

lemma jetIdeal_eq (ha : Attain p a) :
    jetIdeal σ j q a = spray σ j q (Over.ofL F (theta p a)) := by
  refine le_antisymm (iInf_le_of_le a (iInf_le_of_le le_rfl (iInf_le _ ha))) ?_
  exact le_iInf fun b => le_iInf fun h => le_iInf fun hb =>
    spray_of_dvd (map_dvd _ (hb.dvd ha h))

lemma jet_eq (ha : Attain p a) :
    jet σ j q a = sprayLat σ j q (Over.ofL F (theta p a)) := by
  rw [jet, jetIdeal_eq ha]

lemma mem_jet_all :
    x ∈ jet σ j q a ↔ ∀ b, Attain p b → b ≤ a → x ∈ jet σ j q b := by
  refine ⟨fun h b _ hb => jet_anti _ _ _ hb h, fun h => ?_⟩
  simp only [mem_jet, jetIdeal, Ideal.mem_iInf]
  intro b hb hb'
  have hx := h b hb' hb
  rw [mem_jet, jetIdeal_eq hb'] at hx
  exact hx

lemma L_mul (r : Ainf p) (x : T) : Over.ofL F r * x = r • x :=
  (Algebra.smul_def ..).symm

lemma shift_top_le_jet (ha : Attain p a) :
    shift ⊤ a ≤ jet σ j q a := by
  rw [shift_le_iff]
  intro x _
  rw [mem_jet, jetIdeal_eq ha, ← L_mul]
  exact Ideal.mul_mem_right _ _ (spray_last _ _ _ _)

lemma jet_nonpos (ha : a ≤ 0) : jet σ j q a = ⊤ := by
  refine eq_top_iff.mpr (le_trans ?_ (jet_anti _ _ _ ha))
  exact (shift_zero _).symm.le.trans (shift_top_le_jet (Attain.zero p))

lemma jet_max : jet σ j q (max a 0) = jet σ j q a := by
  rcases le_total a 0 with h|h
  · rw [max_eq_right h, jet_nonpos h, jet_nonpos le_rfl]
  · rw [max_eq_left h]

lemma jet_add_shift (ha : Attain p a) (h : a ≤ b) :
    jet σ j q b ⊔ shift ⊤ a = jet σ j q a := by
  refine le_antisymm (sup_le (jet_anti _ _ _ h) (shift_top_le_jet ha)) ?_
  intro x hx
  rw [mem_jet, jetIdeal_eq ha] at hx
  obtain ⟨y,hy⟩ := mem_spray.mp hx
  rw [L_mul] at hy
  exact Submodule.mem_sup.mpr ⟨_, branch_pow_le_jet hy, _, smul_mem_shift trivial,
    sub_add_cancel _ _⟩

section
variable [NumberField F] [IsGalois ℚ F] [PrismAPI]

lemma smul_mem_jet (ha : Attain p a) (hb : Attain p b) :
    theta p a • x ∈ jet σ j q (a+b) ↔ x ∈ jet σ j q b := by
  rw [mem_jet, mem_jet, jetIdeal_eq (ha.add hb), jetIdeal_eq hb, ← L_mul]
  have h := (ha.assoc_add hb).map (Over.ofL F)
  rw [map_mul] at h
  rw [show spray σ j q (Over.ofL F (theta p (a+b))) = _ from
    le_antisymm (spray_of_dvd h.symm.dvd) (spray_of_dvd h.dvd)]
  exact spray_cancel (value_theta _ _ ha).ne

lemma jet_chain (ha : Attain p a) : Chain True (jet σ j q a) ⊤ (q*a) := by
  rw [jet_eq ha]
  exact (value_theta _ _ ha).spray_chain _

lemma jet_sized : Sized (jet σ j q a) ⊤ := by
  obtain ⟨b,hb,hab⟩ := Attain.above p a
  exact (jet_chain hb).sized.up (jet_anti _ _ _ hab.le)

lemma jet_length (σ : F →+* Cp p) (j : ℤ) (q : ℕ) (a : ℝ) :
    colength (jet σ j q a) = q * max a 0 := by
  rw [← jet_max]
  refine Attain.mono_ext p (f := fun x => colength (jet σ j q x)) (g := fun x => q*x)
    ?_ (by fun_prop) (fun x hx => (jet_chain hx).len_eq) (le_max_right _ _)
  exact fun _ _ h => jet_sized.colength_le (jet_anti _ _ _ h)
end

lemma raised_inclusion {R : Type*} [CommSemiring R] {I J : Ideal R}
    {k q n : ℕ} (h : q+n ≤ k+1) :
    (I ⊔ J)^k ≤ I^q ⊔ J^n := by
  -- sharper version; same argument as Mathlib Ideal.sup_pow_add_le_pow_sup_pow
  rw [← Ideal.add_eq_sup, add_pow, Ideal.sum_eq_sup]
  exact Finset.sup_le fun i _ => Ideal.mul_le_left.trans (by
    rcases le_or_gt q i with hqi | hqi
    · exact Ideal.mul_le_left.trans ((Ideal.pow_le_pow_right hqi).trans le_sup_left)
    · exact Ideal.mul_le_right.trans ((Ideal.pow_le_pow_right (by omega)).trans le_sup_right))

lemma spray_pow_le (z : T) {k n : ℕ} (h : q+n ≤ k+1) :
    (spray σ j 1 z)^k ≤ spray σ j q (z^n) := by
  rw [spray, spray, pow_one (W.branch σ j (A := Cp p)), ← Ideal.span_singleton_pow]
  exact raised_inclusion h

lemma Attain.assoc_pow (ha : Attain p a) (n : ℕ) :
    Associated (theta p (a*n)) (theta p a ^ n) := by
  apply (ha.mul_nat n).assoc (ha.teich.power n)
  rw [map_pow, norm_pow, ha.norm, ← Real.exp_nat_mul]
  congr 1
  ring

lemma jet_pow_le (ha : Attain p a) {k n : ℕ} (h : q+n ≤ k+1) (hb : b ≤ a*n) :
    (jetIdeal σ j 1 a)^k ≤ jetIdeal σ j q b := by
  refine le_trans ?_ (show jetIdeal σ j q (a*n) ≤ _ from jet_anti _ _ _ hb)
  rw [jetIdeal_eq ha, jetIdeal_eq (ha.mul_nat n)]
  refine (spray_pow_le _ h).trans (spray_of_dvd ?_)
  rw [← map_pow]
  exact map_dvd _ (ha.assoc_pow n).dvd

/-- Depth of p at a branch. -/
def pitch (p : Nat.Primes) (j : ℤ) : ℝ :=
  (p.val : ℝ)^(-j) * Real.log p.val

lemma attain_pitch (p : Nat.Primes) (j : ℤ) : Attain p (pitch p j) :=
  (Attain.log p).phi _

lemma pitch_pos (p : Nat.Primes) (j : ℤ) : 0 < pitch p j :=
  mul_pos (W.qpow_pos _ _) (W.log_pos _)

lemma value_p (σ : F →+* Cp p) (j : ℤ) : Value σ j (p.val : T) (pitch p j) := by
  rw [Value, pitch, map_natCast, ← mul_assoc, zpow_neg, mul_inv_cancel₀ (W.qpow_pos _ _).ne',
    one_mul, Real.exp_neg, Real.exp_log (W.q_pos _)]
  rw [cp_norm_p]

lemma mem_jet_one (ha : Attain p a) :
    x ∈ jetIdeal σ j 1 a ↔ ‖W.branchEval σ j x‖ ≤ exp (-((p.val : ℝ)^j*a)) := by
  rw [jetIdeal_eq ha, mem_spray_one, value_theta _ _ ha]

lemma p_pow_mem_jet {k : ℕ} (ha : a ≤ pitch p j * ((k:ℝ)-q+1)) :
    (p.val:T)^k ∈ jet σ j q a := by
  by_cases h : q ≤ k+1
  · rw [mem_jet]
    apply jet_pow_le (attain_pitch p j) (k := k) (n := k+1-q) (by omega)
    · rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_one, add_sub_right_comm]
      exact ha
    · apply Ideal.pow_mem_pow
      rw [mem_jet_one (attain_pitch ..), value_p]
  · have : (k:ℝ)+1 < q := by exact_mod_cast (not_le.mp h)
    have ha' := ha.trans (mul_nonpos_of_nonneg_of_nonpos (pitch_pos _ _).le (by linarith))
    rw [jet_nonpos ha']
    trivial

lemma jet_le_p_spray {k : ℕ} (ha : pitch p j * (q + (k:ℝ)) ≤ a) :
    jetIdeal σ j q a ≤ spray σ j q ((p.val:T)^k) := by
  rw [← Nat.cast_add] at ha
  refine le_trans (show jetIdeal _ _ _ _ ≤ jetIdeal σ j q _ from jet_anti _ _ _ ha) ?_
  have hc := attain_pitch p j
  rw [jetIdeal_eq (hc.mul_nat _)]
  apply spray_le _ _ (branch_pow_le_spray _ _ _ _)
  apply spray_pow_le _ (k := q+k) (by omega)
  apply Ideal.mem_of_dvd _ (map_dvd (Over.ofL F) (hc.assoc_pow _).symm.dvd)
  rw [map_pow]
  apply Ideal.pow_mem_pow
  rw [mem_spray_one, value_p, value_theta _ _ hc]

lemma jet_map_of {G : Type} [Field G] {τ : G →+* Cp p} {j' : ℤ}
    (f : T →+* Over G (Ainf p))
    (he : ∀ y, W.branchEval τ j' (f y) = W.branchEval σ j y)
    (ha : Attain p a) (hb : Attain p b)
    (hd : Over.ofL G (theta p b) ∣ f (Over.ofL F (theta p a)))
    (hx : x ∈ jet σ j q a) :
    f x ∈ jet τ j' q b := by
  have h : Ideal.map f (W.branch σ j) ≤ W.branch τ j' := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, W.mem_branch, he]
    exact hy
  rw [mem_jet, jetIdeal_eq ha] at hx
  rw [mem_jet, jetIdeal_eq hb]
  revert hx
  suffices spray σ j q (Over.ofL F (theta p a)) ≤
      Ideal.comap f (spray τ j' q (Over.ofL G (theta p b))) from fun hx => this hx
  apply spray_le
  · rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono h q).trans (branch_pow_le_spray _ _ _ _)
  · rw [Ideal.mem_comap]
    exact Ideal.mem_of_dvd _ hd (spray_last _ _ _ _)

end OAI.NumberTheory.BSD.RADCOM.Witt

namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits
open NumberField Length Real

variable {p : Nat.Primes} {F : Type} [Field F]
local notation "T" => Over F (Ainf p)

section

variable {M : Type*} [AddCommGroup M] [Module (Ainf p) M]
variable {L : Submodule (Ainf p) M}

lemma Sized.colength_comap (h : Sized L ⊤) (f : M →ₗ[Ainf p] M) :
    colength (L.comap f) = colength L - colength (L ⊔ LinearMap.range f) := by
  rw [LinearMap.range_eq_map, h.colength_sub le_sup_left]
  simpa only [top_inf_eq, colength] using
    (Link.image f ⊤ L).len_eq_of_right (h.below le_sup_left)

variable {N : Type*} [AddCommGroup N] [Module (Ainf p) N]

lemma comap_map_eq (f : M →ₗ[Ainf p] N) (h : LinearMap.ker f ≤ L) :
    (L.map f).comap f = L := by
  rw [Submodule.comap_map_eq, sup_eq_left.mpr h]

def Length.Link.mapSurj (f : M →ₗ[Ainf p] N) (hf : Function.Surjective f)
    (h : LinearMap.ker f ≤ L) : Link L ⊤ (L.map f) ⊤ := by
  have r := Link.comap f hf (L.map f)
  rwa [comap_map_eq f h] at r

lemma Tight.map_surj [Module.Finite (Ainf p) M] (h : Tight L ⊤)
    (f : M →ₗ[Ainf p] N) (hf : Function.Surjective f) (hk : (LinearMap.ker f).FG) :
    Tight (L.map f) ⊤ := by
  apply (Link.comap f hf _).tight
  rw [Submodule.comap_map_eq]
  exact h.upper le_sup_left le_top (h.fg.sup hk)

end

section
variable {D E : Type} [AddCommGroup D] [AddCommGroup E] {a : ℝ}

lemma map_shift (f : Amb p D →ₗ[Ainf p] Amb p E) (L : Lat p D) (a : ℝ) :
    (shift L a).map f = shift (L.map f) a := by
  rw [shift, shift, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x => f.map_smul _ x

lemma amb_map_top (f : Amb p D →ₗ[Ainf p] Amb p E) (hf : Function.Surjective f) :
    Submodule.map f ⊤ = ⊤ := by
  rw [← LinearMap.range_eq_map]
  exact LinearMap.range_eq_top.mpr hf

lemma map_shift_top (f : Amb p D →ₗ[Ainf p] Amb p E) (hf : Function.Surjective f) :
    (shift ⊤ a).map f = shift ⊤ a := by rw [map_shift, amb_map_top _ hf]

lemma map_smul_iff (f : Amb p D →ₗ[Ainf p] Amb p E) (hf : Function.Surjective f)
    {L U : Lat p D} (h : ∀ x, theta p a • x ∈ L ↔ x ∈ U) (hker : LinearMap.ker f ≤ L)
    (y : Amb p E) : theta p a • y ∈ L.map f ↔ y ∈ U.map f := by
  constructor
  · obtain ⟨x,rfl⟩ := hf y
    intro hy
    refine ⟨x, (h x).mp ?_, rfl⟩
    rw [← comap_map_eq f hker, Submodule.mem_comap, map_smul]
    exact hy
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, (h x).mpr hx, map_smul _ _ _⟩

lemma suffix_eq {L U : Lat p D} (h : ∀ x, theta p a • x ∈ L ↔ x ∈ U) :
    L ⊓ shift ⊤ a = shift U a := by
  refine le_antisymm ?_ (le_inf ?_ (shift_mono le_top))
  · rintro _ ⟨hy,x,-,rfl⟩
    exact ⟨x,(h x).mp hy,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x).mpr hx
end

open OAI.NumberTheory.HeckeWeil.Tile (code)
variable [NumberField F] {n k : ℕ}

abbrev codeMap (p : Nat.Primes) (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  ambMap p (code F n)

lemma code_onto : Function.Surjective (code F n) :=
  fun y => ⟨_, OAI.NumberTheory.HeckeWeil.Tile.code_read y⟩

lemma code_surj : Function.Surjective (codeMap p F n) :=
  ambMap_surj _ _ code_onto

lemma code_box_kill (y : OAI.NumberTheory.HeckeWeil.Tile.Box F n) : n • y = 0 := by
  funext i
  simp [nsmul_eq_mul]

lemma code_ker : LinearMap.ker (codeMap p F n) =
    LinearMap.range (n • (LinearMap.id : T →ₗ[Ainf p] T)) := by
  have h : Function.Exact (n • (LinearMap.id : 𝓞 F →ₗ[ℤ] 𝓞 F))
      (code F n).toIntLinearMap := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,rfl⟩ := OAI.NumberTheory.HeckeWeil.Tile.code_ker hx
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩
      rw [LinearMap.smul_apply, map_nsmul]
      exact code_box_kill _
  have ht := lTensor_exact (Ainf p) h code_onto
  rw [← natCast_zsmul, LinearMap.lTensor_smul, LinearMap.lTensor_id, natCast_zsmul] at ht
  exact Submodule.ext fun x => ht x

lemma code_ker_fg : (LinearMap.ker (codeMap p F n)).FG := by
  rw [code_ker, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

lemma Tight.code {L : Lat p (𝓞 F)} (h : Tight L ⊤) (n : ℕ) :
    Tight (L.map (codeMap p F n)) ⊤ :=
  h.map_surj _ code_surj code_ker_fg

lemma code_primary (hn : n = p.val^k) : Primary p (OAI.NumberTheory.HeckeWeil.Tile.Box F n) := by
  subst n
  exact fun y => ⟨_, code_box_kill y⟩

lemma code_neZero (hn : n = p.val^k) : NeZero n := by
  subst n
  exact ⟨pow_ne_zero _ p.property.ne_zero⟩

lemma code_weight (hn : n = p.val^k) :
    weight p (OAI.NumberTheory.HeckeWeil.Tile.Box F n) = Module.finrank ℚ F * (k:ℝ) := by
  subst n
  have := code_neZero (k := k) (p := p) rfl
  rw [weight, OAI.NumberTheory.HeckeWeil.Tile.log_card_box, Nat.cast_pow, Real.log_pow, ← mul_assoc,
    mul_div_cancel_right₀ _ (W.log_pos p).ne']
  rfl

variable {σ : F →+* Cp p} {j : ℤ} {q : ℕ} {a : ℝ}

lemma code_ker_le_jet (hn : n = p.val^k) (ha : a ≤ pitch p j * ((k:ℝ)-q+1)) :
    LinearMap.ker (codeMap p F n) ≤ jet σ j q a := by
  rw [code_ker, hn]
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow, mem_jet]
  exact Ideal.mul_mem_right _ _ (p_pow_mem_jet ha)

/-- Exact colength loss formula before code reduction, for large depth. -/
lemma colength_jet_pull [IsGalois ℚ F] [PrismAPI] (hn : n = p.val^k)
    (ha : pitch p j * (q+(k:ℝ)) ≤ a) :
    colength ((jet σ j q a).comap (n • LinearMap.id)) =
      q * (a - pitch p j * k) := by
  have ha0 : 0 ≤ a := (mul_nonneg (pitch_pos ..).le (by positivity)).trans ha
  let S := sprayLat σ j q ((p.val:T)^k)
  have hsup : jet σ j q a ⊔ LinearMap.range (n • LinearMap.id) = S := by
    rw [hn]
    refine le_antisymm (sup_le (jet_le_p_spray ha) ?_) ?_
    · rintro _ ⟨x,rfl⟩
      rw [LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      exact Ideal.mul_mem_right _ _ (spray_last _ _ _ _)
    · intro x hx
      obtain ⟨y,hy⟩ := mem_spray.mp hx
      refine Submodule.mem_sup.mpr ⟨_, branch_pow_le_jet hy, _, ⟨y,rfl⟩, ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, nsmul_eq_mul, Nat.cast_pow, sub_add_cancel]
  have hlen : colength S = q * (pitch p j * k) :=
    (((value_p σ j).pow k).spray_chain q).len_eq
  rw [jet_sized.colength_comap, hsup, jet_length, hlen, max_eq_left ha0, mul_sub]

end OAI.NumberTheory.BSD.RADCOM.Witt
