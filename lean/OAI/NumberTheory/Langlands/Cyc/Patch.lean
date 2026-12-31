module

public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Unit truncation and patches
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Cyc

variable (p : ℕ) [Fact p.Prime]

@[expose] def trunc (n : ℕ) : ℤ_[p]ˣ →* (ZMod (p^n))ˣ :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

@[simp] lemma trunc_val (n : ℕ) (u : ℤ_[p]ˣ) :
    (trunc p n u).val = PadicInt.toZModPow n u.val := rfl

variable {p} {n m : ℕ}

lemma trunc_mono {u w : ℤ_[p]ˣ} (h : trunc p n u = trunc p n w)
    (hm : m ≤ n) : trunc p m u = trunc p m w := by
  have hv := congrArg Units.val h
  rw [trunc_val, trunc_val] at hv
  apply Units.ext
  rw [trunc_val, trunc_val, ← PadicInt.cast_toZModPow m n hm,
    ← PadicInt.cast_toZModPow m n hm w.val, hv]

lemma wrap_unit (u : (ZMod (p^n))ˣ) (h : n ≠ 0) : IsUnit (u.val.val : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  apply Nat.Coprime.symm
  apply Nat.Coprime.of_dvd_right (dvd_pow_self p h)
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
  exact u.isUnit

/-- The natural representative (level zero: 1). -/
def wrap (u : (ZMod (p^n))ˣ) : ℤ_[p]ˣ :=
  if h : n ≠ 0 then (wrap_unit u h).unit else 1

lemma wrap_val (h : n ≠ 0) (u : (ZMod (p^n))ˣ) :
    (wrap u).val = u.val.val := by rw [wrap, dite_eq_left h, IsUnit.unit_spec]

@[simp] lemma wrap_one : wrap (1 : (ZMod (p^n))ˣ) = 1 := by
  by_cases h : n = 0
  · rw [wrap, dite_eq_right (not_not.mpr h)]
  have hp : Fact (1 < p^n) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt h⟩
  apply Units.ext
  rw [wrap_val h, Units.val_one, ZMod.val_one, Nat.cast_one, Units.val_one]

@[simp] lemma trunc_wrap (u : (ZMod (p^n))ˣ) : trunc p n (wrap u) = u := by
  by_cases h : n = 0
  · have : Subsingleton (ZMod (p^n)) := by rw [h, pow_zero]; infer_instance
    exact Units.ext (Subsingleton.elim ..)
  apply Units.ext
  rw [trunc_val, wrap_val h, map_natCast, ZMod.natCast_zmod_val]

lemma trunc_surj : Function.Surjective (trunc p n) := fun u => ⟨_, trunc_wrap u⟩

lemma wrap_above (h : m ≤ n) (u : (ZMod (p^m))ˣ) :
    wrap (trunc p n (wrap u)) = wrap u := by
  by_cases hm : m = 0
  · have he : wrap u = 1 := dite_eq_right (not_not.mpr hm)
    rw [he, map_one, wrap_one]
  apply Units.ext
  rw [wrap_val (by omega : n ≠ 0), trunc_val, wrap_val hm, map_natCast,
    ZMod.val_natCast_of_lt]
  exact (u.val.val_lt).trans_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)

variable (p) in
open Classical in
/-- Representatives through level n. -/
def patch (n : ℕ) : Finset ℤ_[p]ˣ :=
  Finset.univ.image (wrap (p := p) (n := n))

lemma wrap_mem (u : (ZMod (p^n))ˣ) : wrap u ∈ patch p n := by
  classical
  exact Finset.mem_image_of_mem wrap (Finset.mem_univ u)

lemma mem_patch {w : ℤ_[p]ˣ} :
    w ∈ patch p n ↔ wrap (trunc p n w) = w := by
  refine ⟨fun h => ?_, fun h => h ▸ wrap_mem _⟩
  classical
  obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp h
  rw [trunc_wrap]

@[simp] lemma one_mem_patch : 1 ∈ patch p n := mem_patch.mpr (by rw [map_one, wrap_one])

lemma patch_mono : Monotone (patch p) :=
  fun _ _ h _ hw => mem_patch.mpr (by rw [← mem_patch.mp hw]; exact wrap_above h _)

lemma patch_bij : Set.BijOn (trunc p n) ↑(patch p n) Set.univ :=
  ⟨fun _ _ => Set.mem_univ _, fun _ h _ h' e =>
    (mem_patch.mp h).symm.trans ((congrArg wrap e).trans (mem_patch.mp h')),
    fun u _ => ⟨_,wrap_mem u, trunc_wrap _⟩⟩

end OAI.NumberTheory.Langlands.Cyc
