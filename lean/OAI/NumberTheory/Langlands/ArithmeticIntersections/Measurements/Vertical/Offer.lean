module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kit

/-! Auxiliary formulae for waves and offers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open OC Oscillator Filter
open scoped NNRat

variable {s : Scale} {p : ℕ} [Fact p.Prime] {N L L' : Type}

section power

variable (f : Frame s) (q : ℚ≥0) (Y Z : Signal p L)

theorem power_apply (l i) : power f q Z l i = Z l ^ f.len q i := rfl

@[simp] theorem power_len_zero : power f 0 Z = 1 := by
  funext l i; simp [power_apply]

@[simp] theorem power_one : power f q (1 : Signal p L) = 1 := by
  funext l i; simp [power_apply]

theorem power_mul : power f q (Y * Z) = power f q Y * power f q Z := by
  funext l i; simp [power_apply, mul_pow]

theorem power_pow (n : ℕ) : power f q (Z ^ n) = power f q Z ^ n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [pow_succ, power_mul, ih, pow_succ]

theorem rename_power (e : Var → Var) (l i) :
    MvPolynomial.rename e (power f q Z l i) =
    power f q (fun l => MvPolynomial.rename e (Z l)) l i := by
  rw [power_apply, power_apply, map_pow]

theorem power_len_add (r : ℚ≥0) :
    ∀ᶠ i in s.U, ∀ l, power f (q+r) Z l i = (power f q Z * power f r Z) l i := by
  filter_upwards [f.len_add q r] with i hi l
  simp [power_apply, hi, pow_add]

theorem power_len_mul_natCast (n : ℕ) :
    ∀ᶠ i in s.U, ∀ l, power f (q*n) Z l i = (power f q Z ^ n) l i := by
  filter_upwards [f.len_mul_natCast q n] with i hi l
  simp [power_apply, hi, pow_mul]

end power

section bit

variable (p)

@[simp] theorem bit_empty : (bit ∅ : Signal p L) = 0 := by funext; simp [bit]
@[simp] theorem bit_univ : (bit Set.univ : Signal p L) = 1 := by funext; simp [bit]

theorem bit_of_mem {l : L} {u : Set L} (h : l ∈ u) : bit (p := p) u l = 1 := by simp [bit,h]
theorem bit_of_not_mem {l : L} {u : Set L} (h : l ∉ u) : bit (p := p) u l = 0 := by simp [bit,h]

@[simp] theorem bit_preimage (g : L' → L) (u : Set L) (l) :
    bit (p := p) (g ⁻¹' u) l = bit u (g l) := rfl

theorem bit_compl (u : Set L) : (bit (uᶜ) : Signal p L) = 1 - bit u := by
  funext l; by_cases h : l ∈ u <;> simp [bit,h]

theorem bit_inter (u v : Set L) : (bit (u ∩ v) : Signal p L) = bit u * bit v := by
  funext l; by_cases h : l ∈ u <;> by_cases k : l ∈ v <;> simp [bit,h,k]

@[simp] theorem rename_bit (e : Var → Var) (u : Set L) (l) :
    MvPolynomial.rename e (bit (p := p) u l) = bit u l := by
  by_cases h : l ∈ u <;> simp [bit,h]

end bit

namespace Offer

variable (a : Offer s p N L)

@[simp] theorem pull_id : a.pull id = a := rfl
theorem pull_comp {L'' : Type} (g : L' → L) (h : L'' → L') :
    a.pull (g ∘ h) = (a.pull g).pull h := rfl

@[simp] theorem rename_refl : a.rename (Equiv.refl _) = a := by
  refine Offer.ext rfl rfl ?_
  funext
  simp

theorem rename_trans (e e' : Equiv.Perm Var) :
    a.rename (e.trans e') = (a.rename e).rename e' := by
  refine Offer.ext rfl rfl ?_
  funext
  simp [MvPolynomial.rename_rename]

@[simp] theorem shift_zero : a.shift 0 = a := by
  refine Offer.ext ?_ rfl rfl
  apply Prod.ext <;> simp

theorem shift_add (t t' : ℝ) : a.shift (t+t') = (a.shift t).shift t' := by
  refine Offer.ext ?_ rfl rfl
  apply Prod.ext <;> simp [add_assoc]

theorem pull_rename (e : Equiv.Perm Var) (g : L' → L) :
    (a.rename e).pull g = (a.pull g).rename e := rfl

theorem pull_shift (t) (g : L' → L) : (a.shift t).pull g = (a.pull g).shift t := rfl

variable (f : Frame s) (x : Book N)

@[simp] theorem pull_record (g : L' → L) (u : Set L) :
    (record x u : Offer s p N L).pull g = record x (g ⁻¹' u) := rfl

@[simp] theorem rename_record (e : Equiv.Perm Var) (u : Set L) :
    (record x u : Offer s p N L).rename e = record x u := by
  refine Offer.ext rfl rfl ?_
  funext
  simp

@[simp] theorem shift_record (t) (u : Set L) :
    (record x u : Offer s p N L).shift t = record (x.1, x.2+t) u := rfl

variable (Z : Signal p L) (b : ℝ) (q : ℚ≥0)

@[simp] theorem pull_step (g : L' → L) :
    (step f x Z b q).pull g = step f x (Z ∘ g) b q := rfl

@[simp] theorem rename_step (e : Equiv.Perm Var) :
    (step f x Z b q).rename e = step f x (fun l => MvPolynomial.rename e (Z l)) b q := by
  refine Offer.ext rfl rfl ?_
  funext
  simp [rename_power]

@[simp] theorem shift_step (t) :
    (step f x Z b q).shift t = step f (x.1, x.2+t) Z b q := rfl

end Offer

section full

variable (f : Frame s) (x : Book N) (Z : Signal p L) (b : ℝ)

theorem step_mem_full (q) : Offer.step f x Z b q ∈ full f x Z b := Set.mem_range_self _

theorem pull_full (g : L' → L) :
    (fun a => a.pull g) '' full f x Z b = full f x (Z ∘ g) b :=
  (Set.range_comp _ _).symm

theorem shift_full (t) :
    (fun a => a.shift t) '' full f x Z b = full f (x.1, x.2+t) Z b :=
  (Set.range_comp _ _).symm

theorem rename_full (e : Equiv.Perm Var) :
    (fun a => a.rename e) '' full f x Z b =
      full f x (fun l => MvPolynomial.rename e (Z l)) b := by
  simp only [full, ← Set.range_comp, Function.comp_def, Offer.rename_step]

end full

namespace Kit

variable {K : Kit s p N L} {x : Book N} {t : ℝ} {l l' : L} {Z : Signal p L}

@[simp] theorem Rel.refl (K : Kit s p N L) (x l) : K.Rel x l l := fun _ _ => Iff.rfl

theorem Rel.symm (h : K.Rel x l l') : K.Rel x l' l :=
  fun u hu => (h u hu).symm

theorem Rel.trans {l''} (h : K.Rel x l l') (k : K.Rel x l' l'') : K.Rel x l l'' :=
  fun u hu => (h u hu).trans (k u hu)

/-- Canonical code for records at a site. -/
def code (K : Kit s p N L) (x : Book N) (l : L) : Set L := {l' | K.Rel x l l'}

@[simp] theorem code_eq : K.code x l = K.code x l' ↔ K.Rel x l l' := by
  constructor
  · intro h
    show l' ∈ K.code x l
    rw [h]
    exact Rel.refl K x l'
  · intro h
    exact Set.ext fun _ => ⟨h.symm.trans, h.trans⟩

theorem control_code (K : Kit s p N L) (x : Book N) : K.Control x (K.code x) :=
  fun _ _ => code_eq.mpr

theorem Sub.rel {K' : Kit s p N L} (h : K.Sub K') (hr : K'.Rel x l l') : K.Rel x l l' :=
  fun u hu => hr u (h.stock hu)

theorem pull_rel {g : L' → L} {l l' : L'} (h : (K.pull g).Rel x l l') :
    K.Rel x (g l) (g l') :=
  fun u hu => h (g ⁻¹' u) ⟨_, hu, Offer.pull_record ..⟩

theorem rename_rel {e} (h : (K.rename e).Rel x l l') : K.Rel x l l' :=
  fun u hu => h u ⟨_, hu, Offer.rename_record ..⟩

theorem shift_rel {t} (h : (K.shift t).Rel (x.1,x.2+t) l l') : K.Rel x l l' :=
  fun u hu => h u ⟨_, hu, Offer.shift_record ..⟩

theorem Live.isHere (h : K.Live t Z) : K.Here t Z := h.here
theorem Here.isOpen (h : K.Here t Z) : K.Open Z := ⟨_,h⟩
theorem Live.isOpen (h : K.Live t Z) : K.Open Z := h.isHere.isOpen

variable {f : Frame s} {b : ℝ}

theorem Full.step (h : K.Full f x Z b) (q) : Offer.step f x Z b q ∈ K.stock :=
  h (step_mem_full ..)

theorem full_iff :
    K.Full f x Z b ↔ ∀ q, Offer.step f x Z b q ∈ K.stock := Set.range_subset_iff

theorem Full.mono {K' : Kit s p N L} (h : K.Full f x Z b) (hK : K.Sub K') :
    K'.Full f x Z b := Set.Subset.trans h hK.stock

theorem Full.pull (h : K.Full f x Z b) (g : L' → L) :
    (K.pull g).Full f x (Z ∘ g) b :=
  full_iff.mpr fun q => ⟨_, h.step q, rfl⟩

theorem Full.rename (h : K.Full f x Z b) (e : Equiv.Perm Var) :
    (K.rename e).Full f x (fun l => MvPolynomial.rename e (Z l)) b :=
  full_iff.mpr fun q => ⟨_, h.step q, Offer.rename_step ..⟩

theorem Full.shift (h : K.Full f x Z b) (t) :
    (K.shift t).Full f (x.1, x.2+t) Z b :=
  full_iff.mpr fun q => ⟨_, h.step q, rfl⟩

theorem full_add (K : Kit s p N L) (f x Z b) :
    (K.add (full f x Z b)).Full f x Z b := fun _ => Or.inr

end Kit
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
