module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever.Incidence

/-!
# Changes of lattice charts in prime-degree isogenies
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever

open CategoryTheory Plate Common Garden Spray Polar Edge
open scoped Common.Analytic

open _root_.Matrix Matrix

variable {D L ℓ : ℕ}

def turn : Mob := ⟨!![0,1; -1,0], by simp [det_fin_two]⟩

def shift (n : ℤ) : Mob := ⟨!![1,n; 0,1], by simp [det_fin_two]⟩

lemma shift_inv (n : ℤ) : (shift n)⁻¹ = shift (-n) := by
  rw [inv_eq_iff_mul_eq_one]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift, Matrix.mul_apply, Fin.sum_univ_two]

def spoke : Link ℓ → Mob
  | none => turn
  | some i => shift (-i.val)

def rez (D : ℕ) : Mob →* Label D := (incl D).comp (red D)

lemma val_rez (D) (γ) : (rez D γ).val = matCast (ZMod D) γ := rfl

def front (ℓ : ℕ) (γ : Mob) : Tile ℓ := (rez ℓ γ).val 0

lemma front_mul (ℓ) (γ δ) : front ℓ (γ*δ) = display (rez ℓ δ) (front ℓ γ) := by
  rw [front,map_mul]; rfl

lemma front_one (ℓ) : front ℓ 1 = ![1,0] := by
  rw [front,map_one]; ext i; fin_cases i <;> rfl

section
variable [Fact ℓ.Prime]

lemma front_spoke (i : Link ℓ) : front ℓ (spoke i) = dir i := by
  rw [front,val_rez]; ext k
  cases i <;> fin_cases k <;> simp [spoke, turn, shift, dir]

lemma front_ne (γ : Mob) : front ℓ γ ≠ 0 := by
  rw [← one_mul γ, front_mul, front_one]
  simp only [ne_eq, EmbeddingLike.map_eq_zero_iff]
  intro e; simpa using congrFun e 0

lemma align (γ δ : Mob) :
    box (front ℓ γ) (front ℓ δ) = 0 ↔ (rez ℓ (γ*δ⁻¹)).val 0 1 = 0 := by
  rw [← box_pair _ _ (rez ℓ δ⁻¹), ← front_mul, ← front_mul, mul_inv_cancel, front_one]
  simp [box, front]

lemma adapt_ready (M : Label ℓ) (j : Link ℓ) : ∃ γ, Ready j (tag γ M) := by
  obtain ⟨i,hi,-⟩ := dir_unique (x := display M (dir j)) (by simpa using dir_ne j)
  rw [← front_spoke, ← box_pair _ _ (rez ℓ (spoke i)⁻¹), ← front_mul, mul_inv_cancel,
    front_one] at hi
  simp [box] at hi
  refine ⟨turn⁻¹ * spoke i, ?_⟩
  change Ready j (M * (rez ℓ _)⁻¹)
  rw [← map_inv, _root_.mul_inv_rev, inv_inv, map_mul, Ready, display_mul, display_mul]
  rw [display_def,val_rez]
  simp [turn,vecMul,dotProduct,Fin.sum_univ_two]
  assumption

lemma Ready.tag {M : Label ℓ} {j} (h : Ready j M) (γ : Mob) :
    Ready j (tag γ M) ↔ (rez ℓ γ).val 1 0 = 0 := by
  change Ready j (M * (rez ℓ γ)⁻¹) ↔ _
  rw [h.mul, ← map_inv, val_rez, val_rez]
  simp [adjugate_fin_two]

def disc (ℓ : ℕ) : Mat ℤ := !![ℓ,0; 0,1]

lemma disc_det (n) : (disc n).det = n := by simp [disc,det_fin_two]

lemma disc_mz (n z) : mz (disc n) z = n*z := by simp [disc,mz,md]

def Pair (ℓ : ℕ) (γ δ : Mob) : Prop := disc ℓ * γ.val = δ.val * disc ℓ

omit [Fact ℓ.Prime] in
lemma pair (γ δ : Mob) :
    Pair ℓ γ δ ↔
      ((ℓ : ℤ) * γ 0 0 = δ 0 0 * ℓ ∧ (ℓ : ℤ) * γ 0 1 = δ 0 1) ∧
      γ 1 0 = δ 1 0 * ℓ ∧ γ 1 1 = δ 1 1 := by
  rw [Pair,← Matrix.ext_iff]
  simp only [Fin.forall_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  simp [disc]

lemma send {γ : Mob} (h : (rez ℓ γ).val 1 0 = 0) : ∃ δ, Pair ℓ γ δ := by
  rw [val_rez,matCast_apply,CharP.intCast_eq_zero_iff _ ℓ] at h
  obtain ⟨n,e⟩ := h
  refine ⟨⟨!![γ 0 0, ℓ*γ 0 1; n, γ 1 1], ?_⟩, ?_⟩
  · have f := γ.prop
    rw [det_fin_two,e] at f
    simp [det_fin_two]
    linear_combination f
  · rw [pair]
    simp [e,mul_comm]

lemma receive {δ : Mob} (h : (rez ℓ δ).val 0 1 = 0) : ∃ γ, Pair ℓ γ δ := by
  rw [val_rez,matCast_apply,CharP.intCast_eq_zero_iff _ ℓ] at h
  obtain ⟨n,e⟩ := h
  refine ⟨⟨!![δ 0 0, n; ℓ * δ 1 0, δ 1 1], ?_⟩, ?_⟩
  · have f := δ.prop
    rw [det_fin_two,e] at f
    simp [det_fin_two]
    linear_combination f
  · rw [pair]
    simp [e,mul_comm]

variable {γ δ : Mob}

lemma Pair.left (p : Pair ℓ γ δ) : (rez ℓ γ).val 1 0 = 0 := by
  simp [val_rez, ((pair _ _).mp p).2.1]

lemma Pair.right (p : Pair ℓ γ δ) : (rez ℓ δ).val 0 1 = 0 := by
  simp [val_rez, ← ((pair _ _).mp p).1.2]

lemma Pair.transform (p : Pair ℓ γ δ) (z : ℂ) (hz : 0 < z.im) :
    mz δ (ℓ*z) = ℓ * mz γ z := by
  have h : 0 < (disc ℓ).det := by rw [disc_det]; exact_mod_cast (Fact.out : ℓ.Prime).pos
  rw [← disc_mz, ← mz_mul _ h hz, ← p, mz_mul _ (det_pos _) hz, disc_mz]

end
variable {γ δ : Mob}

abbrev blade (D ℓ : ℕ) : Label D := label D (disc ℓ)

lemma val_blade (c : ℓ.Coprime D) : (blade D ℓ).val = !![(ℓ : ZMod D),0; 0,1] := by
  rw [blade,coe_label (unit_of_coprime (disc_det _) c)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [disc]

def rim (d : D ∣ L) (ℓ : ℕ) (M : Label L) : Label D := redLabel d M / blade D ℓ

lemma Pair.change (p : Pair ℓ γ δ) (c : ℓ.Coprime D) (d : D ∣ L) (M : Label L) :
    rim d ℓ (tag γ M) = tag δ (rim d ℓ M) := by
  have u := unit_of_coprime (disc_det _) c
  rw [rim, redLabel_tag, rim, tag, tag, ← label_mob, ← label_mob]
  simp only [div_eq_mul_inv, mul_assoc]
  congr 1
  rw [← _root_.mul_inv_rev, ← _root_.mul_inv_rev, blade, ← label_mul u (unit_mob _ _),
    ← label_mul (unit_mob _ _) u, p]

def start (i : Link ℓ) (N : Label D) : Label D := tag (spoke i) N * blade D ℓ
def initial (i : Link ℓ) (z : ℂ) : ℂ := mz (spoke i) z / ℓ

variable [Fact ℓ.Prime]

lemma initial_pos (i : Link ℓ) {z : ℂ} (hz : 0 < z.im) : 0 < (initial i z).im := by
  have h : (0:ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  rw [initial, Complex.div_natCast_im]
  exact div_pos (mz_pos (det_pos _) hz) h

lemma initial_eq (i : Link ℓ) (z) : ℓ * initial i z = mz (spoke i) z :=
  mul_div_cancel₀ _ (NeZero.ne _)

lemma grow {z : ℂ} (hz : 0 < z.im) : 0 < (ℓ*z).im := by
  rw [Complex.mul_im, Complex.natCast_im, Complex.natCast_re, zero_mul, add_zero]
  exact mul_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) hz

variable [Tall D] {E : EC ℚ} {φ : PoseD D E} {a : ℤ}

lemma Eigen.spokes (h : Eigen φ ℓ a) (c : ℓ.Coprime D) (N : Label D)
    (z : ℂ) (hz : 0 < z.im) :
    ∑ i : Link ℓ, image φ (start i N) (initial i z) = a • image φ N z := by
  let A (n : ℕ) := rez D (shift n) * blade D ℓ
  let B := (rez D turn)⁻¹ * blade D ℓ * rez D turn
  rw [Fintype.sum_option, ← h.law N z hz A B, add_comm]
  · congr 1
    · refine Finset.sum_bij' (fun i _ ↦ i.val) (fun n _ ↦ (n:ZMod ℓ)) ?_ ?_ ?_ ?_ ?_
      · exact fun i _ ↦ Finset.mem_range.mpr (ZMod.val_lt i)
      · simp
      · simp
      · intro n hn
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]
      · intro i _
        congr 1
        · change N * (rez D (shift (-i.val)))⁻¹ * _ = _
          rw [← map_inv, shift_inv, neg_neg, mul_assoc]
        · simp [initial,mz,md,spoke,shift,sub_eq_add_neg]
    · have l : tag turn (N * B) = start (none : Link ℓ) N := by
        change (N * B) * (rez D turn)⁻¹ = N * (rez D turn)⁻¹ * _
        unfold B; group
      have w : mz turn (ℓ*z) = initial (none : Link ℓ) z := by
        simp [initial,mz,spoke,turn,md,div_eq_mul_inv]
      rw [← l, ← w, image, rootPt_switch _ _ _ (grow hz)]
  · intro n; unfold A
    rw [Units.val_mul,val_blade c,val_rez]
    ext i j
    rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two,shift]
  · unfold B
    rw [← map_inv, Units.val_mul, Units.val_mul,val_blade c,val_rez,val_rez]
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [turn,adjugate_fin_two]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lever
