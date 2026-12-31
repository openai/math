module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Ladder

/-!
# A string calculation
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open Function
open scoped RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (E F : Module.End ℂ V) (v : V) (m : ℂ)

private theorem string_formula
    (rel : ∀ n : ℕ, F (E ((E^n) v)) =
      E (F ((E^n) v)) - (m + 2*n) • ((E^n) v))
    (n : ℕ) :
    F ((E^(n+1)) v) = (E^(n+1)) (F v) - (((n:ℂ)+1)*(m+n)) • ((E^n) v) := by
  induction n with
  | zero => simpa using rel 0
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,rel,ih,map_sub,map_smul,Module.End.mul_apply,
      ← Module.End.mul_apply E (E^n), ← pow_succ', sub_sub, ← add_smul]
    push_cast
    ring_nf

/-- The length above a lowest vector determines the label, also modulo
an invariant subspace. -/
theorem string_end
    (rel : ∀ n : ℕ, F (E ((E^n) v)) =
      E (F ((E^n) v)) - (m + 2*n) • ((E^n) v))
    (W : Submodule ℂ V) (e : ∀ x ∈ W, E x ∈ W) (f : ∀ x ∈ W, F x ∈ W)
    (low : F v ∈ W) (n : ℕ) (nz : (E^n) v ∉ W) (top : E ((E^n) v) ∈ W) :
    m = -(n : ℂ) := by
  have inE (i : ℕ) : (E^i) (F v) ∈ W := by
    induction i with
    | zero => simpa using low
    | succ i ih => rw [pow_succ']; exact e _ ih
  have h : (((n:ℂ)+1)*(m+n)) • ((E^n) v) ∈ W := by
    have hF : F ((E^(n+1)) v) ∈ W := f _ (by rwa [pow_succ'])
    have h := W.sub_mem (inE (n+1)) hF
    rwa [string_formula E F v m rel, sub_sub_cancel] at h
  by_contra ne
  have hv : ((n:ℂ)+1)*(m+n) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast n.succ_ne_zero) (fun z => ne (eq_neg_of_add_eq_zero_left z))
  exact nz ((W.smul_mem_iff hv).mp h)

/-- Last index before killing. -/
theorem last_power {P : ℕ → Prop} (h : P 0) (hh : ∃ n, ¬ P n) :
    ∃ n, (∀ i ≤ n, P i) ∧ ¬ P (n+1) := by
  classical
  have z := Nat.find_spec hh
  cases e : Nat.find hh with
  | zero => exact (z (by rw [e]; assumption)).elim
  | succ n =>
    rw [e] at z
    exact ⟨n,fun i hi => not_not.mp (Nat.find_min hh (m:=i) (by omega)),z⟩

theorem mem_nil : v ∈ F.maxGenEigenspace 0 ↔ ∃ n : ℕ, (F^n) v = 0 := by
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]

def commuteWith (A : Module.End ℂ V) : Module.End ℂ V :=
  F*A-A*F

theorem nil_map (n : ℕ) (h : (commuteWith F)^[n] E = 0) :
    ∀ w ∈ F.maxGenEigenspace 0, E w ∈ F.maxGenEigenspace 0 := by
  induction n generalizing E with
  | zero =>
    change E = 0 at h
    rw [h]
    intro w _
    exact zero_mem _
  | succ n ih =>
    intro w hw
    obtain ⟨k,hk⟩ := (mem_nil F w).mp hw
    induction k generalizing w with
    | zero =>
      have : w = 0 := by simpa using hk
      simp [this]
    | succ k ihk =>
      rw [pow_succ,Module.End.mul_apply] at hk
      have h1 := ihk (F w) ((mem_nil ..).mpr ⟨_,hk⟩) hk
      have h2 : F (E w) - E (F w) ∈ _ := ih (commuteWith F E) h w hw
      have h3 := add_mem h2 h1
      rw [sub_add_cancel] at h3
      obtain ⟨l,hl⟩ := (mem_nil ..).mp h3
      exact (mem_nil ..).mpr ⟨l+1, by rw [pow_succ]; exact hl⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
