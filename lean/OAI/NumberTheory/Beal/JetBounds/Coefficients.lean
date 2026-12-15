module

public import OAI.NumberTheory.Beal.JetBounds.Frame

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}

namespace ProbeCalculus.BProbe

/-- Closed under pull by arbitrary sequences of scalars. -/
def Stable (P : BProbe L I X) : Prop :=
  ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P

theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))

theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) :
    (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)

theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) :
    (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le

theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le

end ProbeCalculus.BProbe

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by
  simpa using C.add 0 0

omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl

/-- Pull by a coefficient. -/
def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)

theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q :=
  pull_mono _ h

theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P :=
  h _

theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable :=
  h.pull_mul _

@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ :=
  pull_bot _

theorem star_sup (a : R) (P Q : BProbe L I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..

theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) :=
  pull_finset_sup ..

theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) :
    (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..

@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]

theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply,
    h, mul_assoc]

theorem star_swap (a b : R) (P : BProbe L I X) :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]

theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _

theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]

theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)

theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]

@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ :=
  C.star_zero_of P C.zero

theorem star_add (a b : R) (P : BProbe L I X) :
    C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le ..)
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]

theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add ..).trans (sup_le_sup le_rfl ih)

theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum ..).trans (Finset.sup_le fun i hi => (h i hi).le)

theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))

/-! ## Kernel -/

/-- Largest subprobe killed by a coefficient. -/
def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff _ _ _ le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le ..)⟩

theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) :=
  World.has_transfer

theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff _ _ _ le_rfl

theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P :=
  (C.le_ker.mp le_rfl).1

@[simp] theorem kill_ker (a : R) (P : BProbe L I X) :
    C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2

theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le ..).trans h, C.kill_ker ..⟩

theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) :
    C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker ..⟩)

theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le .., C.kill_dvd (C.kill_ker ..) hd⟩

/-! ## Loss -/

def loss (a : R) (P : BProbe L I X) : ℝ :=
  P.cap - (C.star a P).cap

theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm

theorem cap_ker (a : R) (P : BProbe L I X) :
    (C.ker a P).cap = C.loss a P := by
  unfold loss
  rw [← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer _ _ le_rfl

theorem cap_add (a : R) (P : BProbe L I X) :
    (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]

@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]

theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]

theorem loss_eq_defect (a : R) (h : P.Stable) :
    C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm

theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]

theorem loss_mul (h : P.Stable) (a b : R) :
    C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))

theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]

theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) :
    C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)

theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X)
    (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)

/-! ## Full rank -/

/-- A nilpotent attaining full rank (morally, with all Jordan blocks
of maximal size). -/
structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P

namespace Full

variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h

theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))

theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]

/-- In the lower half the kernel is contained in the image. -/
theorem ker_le_star (hi : 2*i ≤ n) : C.ker (x^i) P ≤ C.star (x^i) P := by
  rw [h.ker_pow (by omega : i ≤ n)]
  exact C.star_anti h.stable (pow_dvd_pow _ (by omega))

theorem loss_mul_eq_of_dvd (hi : 2*i ≤ n) (hd : a*b ∣ x^i) :
    C.loss (a*b) P = C.loss a P + C.loss b P :=
  C.loss_mul_of_le h.stable <| calc
    _ ≤ C.ker (x^i) P := C.ker_dvd (dvd_of_mul_left_dvd hd) _
    _ ≤ _ := (h.ker_le_star hi).trans (C.star_anti h.stable (dvd_of_mul_right_dvd hd))

theorem loss_prod_eq_of_dvd (hi : 2*i ≤ n) (s : Finset κ) (f : κ → R)
    (hd : (∏ i ∈ s, f i) ∣ x^i) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hi hd, ih (dvd_of_mul_left_dvd hd)]

/-- Formula for the kernel of a factor. -/
theorem ker_factor (hi : 2*i ≤ n) (he : b*a = x^i) :
    C.ker a P = C.star (x^(n-i)*b) P := by
  have hi' : i ≤ n := by omega
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, mul_assoc, he, ← pow_add, Nat.sub_add_cancel hi', h.nilp]
  rw [cap_ker, cap_star, le_sub_iff_add_le', h.rank]
  refine (add_le_add (C.loss_mul h.stable ..) le_rfl).trans ?_
  rw [add_assoc, ← h.loss_mul_eq_of_dvd hi (dvd_of_eq he), he,
    h.loss_pow_eq hi', h.loss_pow_eq (Nat.sub_le ..), Nat.cast_sub hi',
    sub_mul, sub_add_cancel]

end Full

end Jets.Coeff

end OAI.NumberTheory.Beal
