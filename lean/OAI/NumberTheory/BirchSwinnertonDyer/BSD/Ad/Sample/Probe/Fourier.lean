module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample.Probe
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# DFT for Laurent tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H Filter Topology
open scoped Classical

namespace Probe

/-- Laurent degree bound. -/
def Band (X : Probe) (N : ℕ) : Prop :=
  ∀ a i j, (X.G a i).coeff j ≠ 0 → j.natAbs ≤ N

theorem exists_band (X : Probe) : ∃ N, X.Band N :=
  ⟨Finset.univ.sup fun a => Finset.univ.sup fun i => (X.G a i).coeff.support.sup Int.natAbs,
    fun a i _ h => Finset.le_sup_of_le (Finset.mem_univ a)
      (Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (Finsupp.mem_support_iff.mpr h)))⟩

variable {X Y : Probe} {N M : ℕ}

theorem Band.ten (h : X.Band N) (k : Y.Band M) :
    (X.ten Y).Band (N+M) := by
  intro a i j hj
  change (X.G a.1 i.1 * Y.G a.2 i.2).coeff j ≠ 0 at hj
  rw [AddMonoidAlgebra.coeff_mul] at hj
  obtain ⟨u,hu,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  obtain ⟨v,hv,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  beta_reduce at ne
  split at ne
  · subst j
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h _ _ _ (Finsupp.mem_support_iff.mp hu))
      (k _ _ _ (Finsupp.mem_support_iff.mp hv)))
  · contradiction

def J (N : ℕ) := Finset.Icc (-(N:ℤ)) N
def size (N : ℕ) := 2*N+1

instance (N) : NeZero (size N) := ⟨Nat.succ_ne_zero _⟩

instance (N) : Nonempty ↥(J N) := ⟨0,Finset.mem_Icc.mpr (by omega)⟩

theorem card_J : Nat.card ↥(J N) = size N := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, J, Int.card_Icc, size]
  omega

local notation "Ω" => AlgebraicClosure ℚ

def coeff (X : Probe) (j : ℤ) : Matrix X.A X.I Ω := fun a i => (X.G a i).coeff j

def part (X : Probe) (g : GalAbs ℚ) (j : ℤ) := (X.coeff j).map (emb g)

variable {g : GalAbs ℚ} {z : ℂ}

theorem part_ne {j} : X.part g j ≠ 0 ↔ X.coeff j ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    refine Matrix.ext fun a i => (emb g).injective ?_
    rw [Matrix.zero_apply, map_zero]
    exact congrArg (fun W => W a i) h
  · intro h; simp [part,h]

theorem Band.expand (h : X.Band N) (g) (hz : z ≠ 0) :
    X.matrix g z = ∑ j : J N, z^(j:ℤ) • X.part g j := by
  rw [show (∑ j : J N, z^(j:ℤ) • X.part g j) =
    ∑ j ∈ J N, z^j • X.part g j from Finset.sum_attach _ (fun j => z^j • X.part g j)]
  ext a i
  simp only [matrix,part,coeff,Matrix.sum_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,ev_sum g hz]
  rw [Finset.sum_subset (s₂:=J N) ?_ ?_]
  · exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · intro j hj
    have := h a i j (Finsupp.mem_support_iff.mp hj)
    exact Finset.mem_Icc.mpr (by omega)
  · intro j _ hj
    simp [Finsupp.notMem_support_iff.mp hj]

def root (N) := Complex.exp (2 * Real.pi * Complex.I / size N)

private theorem prim (N) : IsPrimitiveRoot (root N) (size N) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)

def step (i : Fin (size N)) := root N ^ (i:ℕ)

@[simp] theorem norm_step (i : Fin (size N)) : ‖step i‖ = 1 := by
  simp [step, (prim N).norm'_eq_one (NeZero.ne _)]

@[simp] theorem step_ne (i : Fin (size N)) : step i ≠ 0 :=
  norm_ne_zero_iff.mp (by simp)

private theorem orth (j k : J N) :
    ∑ i : Fin (size N), step i ^ ((k:ℤ) - (j:ℤ)) =
      if k = j then (size N : ℂ) else 0 := by
  split
  · subst j; simp
  rename_i ne
  let r := (k:ℤ) - (j:ℤ)
  have sw (n : ℕ) : (root N ^ n) ^ r = (root N ^ r) ^ n := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h : root N ^ r ≠ 1 := by
    intro e
    have d := ((prim N).zpow_eq_one_iff_dvd _).mp e
    have ab := Int.le_of_dvd (show 0 < |r| from abs_pos.mpr
      (sub_ne_zero.mpr (Subtype.coe_injective.ne ne))) (show (size N : ℤ) ∣ |r| by simpa using d)
    have := Finset.mem_Icc.mp j.prop
    have := Finset.mem_Icc.mp k.prop
    unfold size at ab
    rw [le_abs] at ab; omega
  change ∑ i : Fin (size N), step i ^ r = 0
  simp only [step,sw]
  rw [Fin.sum_univ_eq_sum_range (fun n => (root N ^ r)^n), geom_sum_eq h,
    ← sw, (prim N).pow_eq_one, one_zpow, sub_self, zero_div]

theorem Band.dft (h : X.Band N) (j : J N) (g) (hz : z ≠ 0) :
    ((size N : ℂ)*z^(j:ℤ)) • X.part g j =
      ∑ i : Fin (size N), step i ^ (-(j:ℤ)) • X.matrix g (z * step i) := by
  symm
  simp_rw [h.expand g (mul_ne_zero hz (step_ne _)), Finset.smul_sum,
    smul_smul, mul_zpow]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [← Finset.sum_smul]
    arg 1
    arg 2; ext i
    rw [mul_comm (z ^ (k:ℤ)), ← mul_assoc, ← zpow_add₀ (step_ne i), neg_add_eq_sub]
  simp_rw [← Finset.sum_mul, orth]
  simp

theorem Band.opNorm_part (h : X.Band N) {a} (t : Trim X.G a) (j : J N) (g) :
    (X.part g j).opNorm ≤ Real.exp (a (.infinite ratInf)) := by
  refine le_of_mul_le_mul_left ?_
    (show 0 < (size N : ℝ) by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne (size N))))
  have e := congrArg Matrix.opNorm (h.dft j g one_ne_zero)
  rw [one_zpow, mul_one, Matrix.opNorm_smul, Complex.norm_natCast] at e
  rw [e]
  refine (Matrix.opNorm_sum_le ..).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => Real.exp (a (.infinite ratInf))) ?_).trans (by simp)
  intro i _
  rw [Matrix.opNorm_smul, norm_zpow, norm_step, one_zpow, one_mul, one_mul]
  exact t.arch g _ (norm_step i)

variable {l : ℝ} (P : Price Base l) {s : Finset Base} {r : ℝ}

theorem pick_summary (on : X.R.box.On s) (hr : coord r 0 ∈ s)
    {L : Type} [Fintype L] [Nonempty L]
    {c : ℂ} (hc : c ≠ 0) {A : Matrix X.A X.I ℂ} (hA : A ≠ 0)
    {d : L → ℂ} (hd : ∀ i, d i ≠ 0) (B : L → Matrix X.A X.I ℂ)
    (e : c • A = ∑ i, d i • B i) :
    ∃ i, B i ≠ 0 ∧
      P.cost X.R A r + l * Real.log ‖c‖ ≤
      P.cost X.R (B i) r + l * Real.log ‖d i‖ + P.slope s * Real.log (Nat.card L) := by
  let b := (Box.leg (coord r 0) X.A).prod X.R.box
  let t (W : Matrix X.A X.I ℂ) : b.I → ℂ := fun j => X.R.pad W j.1 j.2
  have bo : b.On s := Box.On.prod (Format.leg_on hr _) on
  obtain ⟨i,le⟩ := P.exists_finsum_le bo (fun i => d i • t (B i))
  have e' : ∑ᶠ i, d i • t (B i) = c • t A := by
    rw [finsum_eq_sum_of_fintype]
    funext ⟨a,j⟩
    rw [Finset.sum_apply]
    by_cases hj : j ∈ Set.range X.R.code
    · obtain ⟨j,rfl⟩ := hj
      simpa [t, Matrix.sum_apply] using congrArg (fun W => W a j) e.symm
    · simp [t, X.R.pad_of_not _ _ hj]
  rw [e',P.apply_tensor_smul,P.apply_tensor_smul, fee_of_pos l (norm_pos_iff.mpr hc),
    fee_of_pos l (norm_pos_iff.mpr (hd i))] at le
  change (↑(l*Real.log ‖c‖) : WithBot ℝ) + P (X.R.tensor A (coord r 0)) ≤
    ↑(l*Real.log ‖d i‖) + P (X.R.tensor (B i) (coord r 0)) + _ at le
  rw [← P.coe_real (tensor_nz _ hA _), ← WithBot.coe_add] at le
  have hi : B i ≠ 0 := by
    intro hi
    have : P (X.R.tensor (B i) (coord r 0)) = ⊥ := by
      rw [P.eq_bot_iff,Ten.NZ,not_ne_iff]
      funext ⟨a,j⟩
      rw [Rack.tensor_val,Pi.zero_apply]
      by_cases hj : j ∈ Set.range X.R.code
      · obtain ⟨_,rfl⟩ := hj; simp [hi]
      · exact X.R.pad_of_not _ _ hj
    rw [this] at le
    rw [WithBot.add_bot, WithBot.bot_add, le_bot_iff] at le
    exact WithBot.coe_ne_bot le
  rw [← P.coe_real (tensor_nz _ hi _), ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_le_coe] at le
  exact ⟨i,hi,by unfold Price.cost; linarith only [le]⟩

theorem Band.lower (h : X.Band N)
    (on : X.R.box.On s) (hr : coord r 0 ∈ s)
    (f : X.Full g z) (hz : z ≠ 0) :
    ∃ j : J N, X.coeff j ≠ 0 ∧
      X.cost P g z r ≤
        P.cost X.R (X.part g j) r + l * Real.log (‖z‖^(j:ℤ)) + P.slope s * Real.log (size N) := by
  obtain ⟨j,ne,le⟩ := pick_summary P on hr one_ne_zero f.ne
    (fun j : J N => show z^(j:ℤ) ≠ 0 from zpow_ne_zero _ hz) _
    ((one_smul ℂ _).trans (h.expand g hz))
  rw [card_J] at le
  exact ⟨j,part_ne.mp ne,by simpa [cost] using le⟩

theorem Band.upper (h : X.Band N)
    (on : X.R.box.On s) (hr : coord r 0 ∈ s)
    (j : J N) (hj : X.coeff j ≠ 0) (g) (hz : z ≠ 0) :
    ∃ y : ℂ, ‖y‖ = ‖z‖ ∧
      P.cost X.R (X.part g j) r + l * Real.log (‖z‖^(j:ℤ)) ≤
        X.cost P g y r + P.slope s * Real.log (size N) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne (size N))
  obtain ⟨i,-,le⟩ := pick_summary P on hr
    (mul_ne_zero (by exact_mod_cast hn.ne') (zpow_ne_zero _ hz)) (part_ne.mpr hj)
    (fun i => zpow_ne_zero _ (step_ne i)) _ (h.dft j g hz)
  refine ⟨z*step i, by simp, ?_⟩
  simp only [norm_mul,norm_zpow,Complex.norm_natCast,norm_step,one_zpow,Real.log_one,
    mul_zero,add_zero,Nat.card_eq_fintype_card,Fintype.card_fin] at le
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log
    (zpow_pos (norm_pos_iff.mpr hz) _) (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast hn))) P.pos.le)).trans le

end Probe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Sample
