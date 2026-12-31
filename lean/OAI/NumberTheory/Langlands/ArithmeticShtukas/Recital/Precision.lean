module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import Mathlib.NumberTheory.Padics.RingHoms

import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Cyc.CycloBasic

/-! Uniform rational precision. Identification of the relative digit
variable, and precision bounds for painted packets. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open LatticeModifications
open Cyc Digit Fr Period

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "emb" => algebraMap A R

open Function Matrix

private theorem relate {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : X →+ Z) (hf : Surjective f) (hg : Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
    ∃ e : Y ≃+ Z, ∀ x, e (f x) = g x := by
  choose a ha using hf
  have r (x y : X) : f x = f y ↔ g x = g y := by simpa [sub_eq_zero] using h (x-y)
  have e (x : X) : g (a (f x)) = g x := (r ..).mp (ha _)
  let k : Y →+ Z :=
    { toFun := g ∘ a
      map_add' := fun y z => by
        change g _ = g _ + g _; rw [← map_add, ← r, ha, map_add, ha, ha]
      map_zero' := by simp [← h, ha] }
  refine ⟨AddEquiv.ofBijective k ⟨?_,?_⟩, e⟩
  · exact fun x y hxy => by simpa [ha] using (r ..).mpr hxy
  · rintro z
    obtain ⟨x,rfl⟩ := hg z
    exact ⟨f x,e x⟩

variable (p)
def mesh (m : ℕ) := uniform p Ix ^ m

abbrev Duo (m : ℕ) := ZMod (p^m) × ZMod (p^m)
abbrev Note := lat (1 : GL Ix ℚ_[p])

variable {p}

theorem note_mem {x : Ix → ℚ_[p]} : x ∈ Note p ↔ ∀ i, ‖x i‖ ≤ 1 := by
  simp [Note, mem_lat, lin_symm, lin_apply, pi_norm_le_iff_of_nonneg]

def coord (i : Ix) : Note p →+ ℤ_[p] where
  toFun x := ⟨x.1 i,note_mem.mp x.2 i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def key (p : ℕ) [Fact p.Prime] (a b : ℕ) : Note p :=
  ⟨![a,b], note_mem.mpr (by
    intro i; fin_cases i <;> exact IsUltrametricDist.norm_natCast_le_one _ _)⟩

variable (m : ℕ)

theorem mesh_val : (mesh p m).val = ((p^m : ℕ) : Matrix Ix Ix ℚ_[p]) := by
  simp [mesh, uniform_val]

theorem mesh_le : lat (mesh p m) ≤ Note p := by
  simpa [mesh] using (lat_uniform_pow (1 : GL Ix ℚ_[p]) m)

theorem rat_mesh : Fr.rat (mesh p m) = tri 0 ((p:A)^m) ((p:A)^m) := by
  apply Units.ext
  rw [tri_val (ok_num m) (ok_num m)]
  change (mesh p m).val.map _ = _
  rw [mesh_val]
  ext i j
  rw [Matrix.map_apply, Matrix.natCast_apply]
  fin_cases i <;> fin_cases j <;> simp

def redact : Note p →+ Duo p m where
  toFun x := (PadicInt.toZModPow m (coord 0 x), PadicInt.toZModPow m (coord 1 x))
  map_add' _ _ := by simp
  map_zero' := by simp

set_option backward.isDefEq.respectTransparency.types false in
theorem redact_key (a b : ℕ) : redact m (key p a b) = (↑a,↑b) := by
  have x : coord 0 (key p a b) = a := Subtype.ext (by simp [coord, key])
  have y : coord 1 (key p a b) = b := Subtype.ext (by simp [coord, key])
  simp [redact, x, y]

theorem redact_surj : Surjective (redact (p:=p) m) := by
  rintro ⟨a,b⟩
  exact ⟨key _ a.val b.val, by simp [redact_key]⟩

theorem redact_zero (x : Note p) :
    redact m x = 0 ↔ ∀ i, (p : ℤ_[p])^m ∣ coord i x := by
  simp only [redact, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Fin.forall_fin_two]

theorem digit_zero (x : Note p) :
    digit 1 (mesh p m) x = 0 ↔ redact m x = 0 := by
  rw [← LinearMap.mem_ker, digit, Submodule.ker_mkQ, Submodule.mem_comap, mem_lat, redact_zero]
  let f := lin (mesh p m)
  have fe (y) (i : Ix) : f y i = (p : ℚ_[p])^m * y i := by
    rw [lin_apply, mesh_val, natCast_mulVec]
    simp
  constructor
  · intro h i
    refine ⟨⟨_,(pi_norm_le_iff_of_nonneg zero_le_one).mp h i⟩, ?_⟩
    apply Subtype.ext
    simpa [coord] using! (fe (f.symm x.1) i)
  · intro h
    choose y hy using h
    have he : x.1 = f (fun i => y i) := by
      ext i; rw [fe]
      simpa [coord] using! congrArg Subtype.val (hy i)
    change ‖f.symm x.1‖ ≤ 1
    rw [he, LinearEquiv.symm_apply_apply, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (y i).2

variable (p)
theorem rel_ex :
    ∃ e : Period.Rel 1 (mesh p m) ≃+ Duo p m, ∀ x, e (digit _ _ x) = redact m x :=
  relate (digit ..).toAddMonoidHom _ (Submodule.mkQ_surjective _) (redact_surj _) (digit_zero _)

def rel : Period.Rel 1 (mesh p m) ≃+ Duo p m :=
  Classical.choose (rel_ex p m)

variable {p}

theorem rel_digit (x : Note p) : rel p m (digit _ _ x) = redact m x :=
  Classical.choose_spec (rel_ex p m) x

theorem rel_key (a b : ℕ) : rel p m (digit _ _ (key p a b)) = (↑a,↑b) := by
  rw [rel_digit, redact_key]

theorem col₀ : ratCol (1 : GL Ix ℚ_[p]) 0 = key p 1 0 := by
  apply Subtype.ext
  ext i; fin_cases i <;> simp [ratCol, lin_apply, key]

theorem col₁ : ratCol (1 : GL Ix ℚ_[p]) 1 = key p 0 1 := by
  apply Subtype.ext
  ext i; fin_cases i <;> simp [ratCol, lin_apply, key]

theorem rel_col₀ : rel p m (digit _ _ (ratCol 1 0)) = (1,0) := by
  simp [col₀, rel_key]

theorem rel_col₁ : rel p m (digit _ _ (ratCol 1 1)) = (0,1) := by
  simp [col₁, rel_key]

/-- Precision suffices for all taps of a fixed modulus on a band up to time t. -/
def Clear (I : Finset ℕ) (z : K p) (t : ℝ) : Prop :=
  ∀ u ∈ slit p, (p : A)^m ∈ J (t*Real.exp (-u)) (modulus I z)

variable {m} {I : Finset ℕ} {z : K p} {t : ℝ}

theorem clear_small (hz : Good z) (hm : I.card ≤ m) :
    ∃ t > 0, Clear m I z t := by
  refine ⟨_, div_pos hz.vpos (ppos p), fun u hu => ?_⟩
  have hd : v z / p * Real.exp (-u) ≤ v z := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (ppos p)]
    exact mul_le_mul_of_nonneg_left (exp_neg_bounds p hu).2.le hz.vpos.le
  rw [J_short I hz hd]
  exact J_le.mp (J_dvd (pow_dvd_pow _ hm))

theorem clear_uniform (p : ℕ) [Fact p.Prime] (I : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ {z : K p}, Good z → ∀ {t : ℝ}, t ≤ s * v z → Clear m I z t := by
  obtain ⟨k,hk⟩ := exists_nat_gt (s * p)
  have hk0 : 0 < k := by exact_mod_cast (mul_pos hs (ppos p)).trans hk
  refine ⟨I.card * k, fun m hm z hz t ht u hu => J_long I hz hk0 ?_ hm⟩
  calc
    _ ≤ (s * v z) * p := mul_le_mul ht (exp_neg_bounds p hu).2.le
      (Real.exp_pos _).le (mul_pos hs hz.vpos).le
    _ = s * p * v z := by ring
    _ ≤ _ := by gcongr; exact hz.vpos.le

theorem clear_high (I) (hz : Good z) (t : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Clear m I z t := by
  have hs := div_pos (zero_lt_one.trans_le (le_max_right t _)) hz.vpos
  obtain ⟨m₀,h⟩ := clear_uniform p I hs
  refine ⟨m₀, fun m hm => h m hm hz ?_⟩
  rw [div_mul_cancel₀ _ hz.vpos.ne']; exact le_max_left ..

theorem Clear.low (h : Clear m I z t) (β : Band p) (hz : Disk z) :
    Bounds 1 (mesh p m) (β.low I z) t := by
  refine β.bounds (β.low_in _ hz) (mesh_le m) (fun u hu => ?_)
  rw [rat_mesh]
  exact diag_sub (ok_num _) (ok_modulus _ hz) (h _ (β.sub hu))

theorem Clear.packet (h : Clear m I z t) (β : Band p) (n : ℕ) (hz : Disk z) :
    Bounds 1 (mesh p m) (β.packet n I z) t := by
  refine β.bounds (β.packet_in _ _ hz) (mesh_le m) (fun u hu => ?_)
  rw [rat_mesh]
  exact diag_row (ok_num _) (ok_modulus _ hz) (h _ (β.sub hu))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
