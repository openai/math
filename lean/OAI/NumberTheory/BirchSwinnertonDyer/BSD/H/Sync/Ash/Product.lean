module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync.Ash
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Finite-mean geometry

Literal product over the finite support with root mean squared metric.
This is an auxiliary construction on the way to mixtures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync

open _root_.Filter Filter Topology CategoryTheory MonoidalCategory CAT H2

variable {Ω : Type} {R : Rig} {A B C : R}

namespace Ash
variable (m : Ash Ω)

/-! ### Root mean square -/

def rms (f : Ω → ℝ) := √(m (fun w => f w ^ 2))

lemma rms_nonneg (f) : 0 ≤ m.rms f := Real.sqrt_nonneg _

lemma rms_sq (f) : m.rms f ^ 2 = m (fun w => f w ^ 2) :=
  Real.sq_sqrt (m.nonneg (fun _ => sq_nonneg _))

lemma rms_mono {f g} (hf : 0 ≤ f) (h : f ≤ g) : m.rms f ≤ m.rms g :=
  Real.sqrt_le_sqrt (m.mono fun w => pow_le_pow_left₀ (hf w) (h w) _)

@[simp] lemma rms_zero : m.rms (fun _ => 0) = 0 := by simp [rms]

lemma rms_add (f g) : m.rms (fun w => f w + g w) ≤ m.rms f + m.rms g := by
  have h : m (fun w => f w * g w) ≤ m.rms f * m.rms g := by
    apply le_of_sq_le_sq _ (mul_nonneg (m.rms_nonneg _) (m.rms_nonneg _))
    have d : discrim (m.rms f ^ 2) (2 * m (fun w => f w * g w)) (m.rms g ^ 2) ≤ 0 := by
      refine discrim_le_zero fun x => ?_
      rw [mul_comm, mul_comm (2*_) x, ← cmul m 2, rms_sq, rms_sq, ← cmul, ← cmul, ← add, ← add]
      refine m.nonneg fun w => ?_
      rw [Pi.zero_apply]
      linarith only [sq_nonneg (x*f w + g w)]
    rw [discrim] at d
    linarith only [d]
  apply le_of_sq_le_sq _ (add_nonneg (m.rms_nonneg _) (m.rms_nonneg _))
  rw [rms_sq, add_sq (m.rms _), rms_sq, rms_sq]
  simp_rw [add_sq, mul_assoc, add, cmul]
  linarith only [h]

/-! ### Product -/

variable (X : Ω → Raw R)

structure Bin (A : R) where
  val : ∀ w : m.support, (X w).pt A

variable {m X}

namespace Bin

instance : CoeFun (m.Bin X A) (fun _ => ∀ w : m.support, (X w).pt A) := ⟨val⟩

@[ext] theorem ext {x y : m.Bin X A} (h : ∀ w, x w = y w) : x = y := by
  cases x; cases y; congr; funext; apply h

instance : Zero (m.Bin X A) := ⟨⟨fun _ => 0⟩⟩

instance : Lattice (m.Bin X A) :=
  Equiv.lattice ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance : Dist (m.Bin X A) := ⟨fun x y => m.focus.rms fun w => dist (x w) (y w)⟩

theorem dist_sq (x y : m.Bin X A) : dist x y ^ 2 = m.focus (fun w => dist (x w) (y w) ^ 2) :=
  m.focus.rms_sq _

theorem coord (w : m.support) (x y : m.Bin X A) :
    dist (x w) (y w) ≤ (√(m.focus.coeff w))⁻¹ * dist x y := by
  rw [le_inv_mul_iff₀ (Real.sqrt_pos.mpr (m.focus_full w))]
  apply le_of_sq_le_sq _ (m.focus.rms_nonneg _)
  rw [mul_pow, Real.sq_sqrt (m.focus.coeff_nonneg _), rms_sq]
  exact m.focus.bite (f := fun w => dist (x w) (y w) ^ 2) (fun _ => sq_nonneg _) w

theorem dist_eq (x y : m.Bin X A) :
    dist x y = m.focus.rms (fun w => dist (x w) (y w)) := rfl

instance : MetricSpace (m.Bin X A) where
  dist_self x := by simp [dist_eq]
  dist_comm x y := by simp only [dist_eq, dist_comm]
  dist_triangle x y z :=
    (m.focus.rms_mono (fun _ => dist_nonneg) (fun w => dist_triangle (x w) (y w) (z w))).trans
      (m.focus.rms_add ..)
  eq_of_dist_eq_zero {x y} h :=
    ext fun w => dist_le_zero.mp (by simpa [h] using coord w x y)

instance : Shifted (m.Bin X A) where
  mass := 1
  vol x := m.focus fun w => vol (x w)
  shift t x := ⟨fun w => shift t (x w)⟩
  mass_nonneg := zero_le_one
  vol_mono _ _ h := m.focus.mono fun w => vol_mono (h w)
  vol_modular x y := by
    rw [← add, ← add]
    exact congrArg _ (funext fun w => vol_modular (x w) (y w))
  shift_zero x := ext fun w => shift_zero (x w)
  shift_shift _ _ x := ext fun w => shift_shift _ _ (x w)
  vol_shift t x := by simp [add]
  shift_mono h k w := shift_mono h (k w)

instance : Based (m.Bin X A) where
  vol_zero := by
    change m.focus (fun _ => vol 0) = _
    simp

theorem vol_eq (x : m.Bin X A) : vol x = m.focus (fun w => vol (x w)) := rfl

theorem shift_apply (x : m.Bin X A) (t w) : shift t x w = shift t (x w) := rfl

instance : Loose (m.Bin X A) where
  dist_sq_sort x y z u := by
    rw [dist_sq, dist_sq, dist_sq, dist_sq, ← add, ← add]
    exact m.focus.mono fun w => dist_sq_sort (x w) (y w) (z w) (u w)
  dist_sq_shift t x y := by
    simp only [dist_sq, shift_apply, dist_sq_shift, Raw.mass_eq, add, cmul, sub, const]
    rfl

theorem isometry (x y : m.Bin X A) (z u : m.Bin X B)
    (h : ∀ w, dist (x w) (y w) = dist (z w) (u w)) :
    dist x y = dist z u := congrArg m.focus.rms (funext h)

variable [∀ w, (X w).Geo]

instance : CompleteSpace (m.Bin X A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf => ?_
  have h (w) : CauchySeq (fun n => f n w) :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_,by positivity⟩) (coord w)).uniformContinuous.comp_cauchySeq hf
  choose x hx using fun w => cauchySeq_tendsto_of_complete (h w)
  refine ⟨⟨x⟩, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have : ∀ᶠ n in atTop, ∀ w, dist (f n w) (x w) < ε/2 :=
    eventually_all.mpr fun w => Metric.tendsto_nhds.mp (hx w) _ (half_pos hε)

  filter_upwards [this] with n hn
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_sq_le_sq _ (half_pos hε).le
  rw [dist_sq]
  exact m.focus.le fun w => pow_le_pow_left₀ dist_nonneg (hn w).le _

instance : CAT0 (m.Bin X A) where
  exists_strong {t} ht x y := by
    refine ⟨⟨fun w => mix t (x w) (y w)⟩, fun a => ?_⟩
    rw [dist_sq, dist_sq, dist_sq, dist_sq, ← cmul, ← cmul, ← cmul, ← add, ← sub]
    exact m.focus.mono fun _ => dist_mix_sq_le ht ..

theorem mix_formula (t) (x y : m.Bin X A) :
    mix t x y = ⟨fun w => mix t (x w) (y w)⟩ := by
  refine (isMix_mix_clip ..).unique (clip_mem t) ⟨?_, ?_⟩
  · apply le_of_sq_le_sq _ (mul_nonneg (clip_mem t).1 dist_nonneg)
    rw [mul_pow, dist_sq, dist_sq, ← cmul]
    exact m.focus.mono fun w => by
      change dist _ (mix ..) ^ 2 ≤ _
      rw [(isMix_mix_clip ..).left, mul_pow]
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr (clip_mem t).2) dist_nonneg)
    rw [mul_pow, dist_sq, dist_sq, ← cmul]
    exact m.focus.mono fun w => by
      change dist (mix ..) _ ^ 2 ≤ _
      rw [(isMix_mix_clip ..).right, mul_pow]

end Bin

variable (m X)

/-- Product with mean-square metric. -/
def product : Raw R where
  pt := m.Bin X
  act e x := ⟨fun w => e ◃ x w⟩
  ten x y := ⟨fun w => x w ⊗ₛ y w⟩
  blk s x y := ⟨fun w => s⟬x w,y w⟭⟩
  proj s z := ⟨fun w => prj s (z w)⟩
  restr s z := ⟨fun w => rst s (z w)⟩
  act_refl x := Bin.ext fun w => Device.act_refl ..
  act_trans _ _ _ := Bin.ext fun _ => Device.act_trans ..
  dist_act _ _ _ := Bin.isometry _ _ _ _ fun _ => Device.dist_act ..
  dist_ten_left _ _ _ := Bin.isometry _ _ _ _ fun _ => Device.dist_ten_left ..
  dist_ten_right _ _ _ := Bin.isometry _ _ _ _ fun _ => Device.dist_ten_right ..
  act_tensor _ _ _ _ := Bin.ext fun _ => Device.act_tensor ..
  act_assoc _ _ _ := Bin.ext fun _ => Device.act_assoc ..
  act_braid _ _ := Bin.ext fun _ => Device.act_braid ..
  mass_eq _ := rfl
  act_zero _ := Bin.ext fun _ => Raw.act_zero ..
  act_sup _ _ _ := Bin.ext fun _ => Raw.act_sup ..
  act_shift _ _ _ := Bin.ext fun _ => Raw.act_shift ..
  ten_zero_zero _ _ := Bin.ext fun _ => Raw.ten_zero_zero ..
  sup_ten _ _ _ := Bin.ext fun _ => Raw.sup_ten ..
  inf_ten _ _ _ := Bin.ext fun _ => Raw.inf_ten ..
  shift_ten _ _ _ := Bin.ext fun _ => Raw.shift_ten ..
  blk_zero _ := Bin.ext fun _ => Raw.blk_zero ..
  blk_sup _ _ _ _ _ := Bin.ext fun _ => Raw.blk_sup ..
  blk_inf _ _ _ _ _ := Bin.ext fun _ => Raw.blk_inf ..
  blk_shift _ _ _ _ := Bin.ext fun _ => Raw.blk_shift ..
  dist_blk_sq _ _ _ _ _ := by
    rw [Bin.dist_sq, Bin.dist_sq, Bin.dist_sq, ← cmul, ← cmul, ← add]
    exact congrArg _ (funext fun _ => Raw.dist_blk_sq ..)
  blk_swap _ _ _ := Bin.ext fun _ => Raw.blk_swap ..
  blk_assoc _ _ _ _ _ _ := Bin.ext fun _ => Raw.blk_assoc ..
  act_mapIso_blk _ _ _ _ _ _ := Bin.ext fun _ => Raw.act_mapIso_blk ..
  blk_ten _ _ _ _ := Bin.ext fun _ => Raw.blk_ten ..
  shear_id _ _ _ h := Bin.ext fun w => Raw.shear_id _ _ (h w)
  le_upper _ _ _ := Raw.le_upper ..
  upper_le _ _ _ _ := Raw.upper_le ..
  lower_le _ _ _ := Raw.lower_le ..
  le_lower _ _ _ _ := Raw.le_lower ..

instance [∀ w, (X w).Geo] : (m.product X).Geo where
  complete _ := inferInstanceAs (CompleteSpace (m.Bin X _))
  cat _ := inferInstanceAs (CAT0 (m.Bin X _))

def pile (x : ∀ w, (X w).pt A) : (m.product X).pt A :=
  Bin.mk fun w => x w

variable {X}

theorem pile_dist (x y : ∀ w, (X w).pt A) :
    dist (m.pile X x) (m.pile X y) ^ 2 = m (fun w => dist (x w) (y w) ^ 2) :=
  (Bin.dist_sq ..).trans (m.focus_apply (fun w => dist (x w) (y w) ^ 2))

theorem pile_vol (x : ∀ w, (X w).pt A) :
    vol (m.pile X x) = m (fun w => vol (x w)) :=
  m.focus_apply (fun w => vol (x w))

theorem pile_mix [∀ w, (X w).Geo] (t) (x y : ∀ w, (X w).pt A) :
    m.pile X (fun w => mix t (x w) (y w)) = mix t (m.pile X x) (m.pile X y) :=
  (Bin.mix_formula t (m.pile X x) (m.pile X y)).symm

theorem pile_surj (a : (m.product X).pt A) : ∃ x, m.pile X x = a := by
  classical
  refine ⟨fun w => if h : w ∈ m.support then Bin.val a ⟨w,h⟩ else 0, ?_⟩
  exact Bin.ext fun w => _root_.dite_eq_left w.2

theorem pile_cross (x x' : ∀ w, (X w).pt A) (y y' : ∀ w, (X w).pt B) :
    cross (m.pile X x) (m.pile X x') (m.pile X y) (m.pile X y') =
      m (fun w => cross (x w) (x' w) (y w) (y' w)) := by
  unfold cross
  rw [pile_dist, pile_dist]
  rw [show dist (m.pile X x ⊗ₛ m.pile X y) (m.pile X x' ⊗ₛ m.pile X y') ^ 2 = _
    from m.pile_dist (fun w => x w ⊗ₛ y w) (fun w => x' w ⊗ₛ y' w)]
  simp_rw [div_eq_inv_mul, cmul, sub]

theorem product_obeys {L : Law} (h : ∀ w, (X w).Obeys L) : (m.product X).Obeys L := by
  let T : SpanLaws (m.product X) X := {
    F := fun _ => 𝟭 R
    r := fun _ => 1
    pos := fun _ => zero_lt_one
    good := fun _ => True
    rel := fun a x => m.pile X x = a
    sup := by rintro _ _ _ _ _ rfl rfl; rfl
    inf := by rintro _ _ _ _ _ rfl rfl; rfl
    move := by rintro _ _ _ _ rfl; simp only [one_mul]; rfl
    act := by rintro _ _ _ _ _ rfl; rfl
    blk := by rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    proj := by rintro _ _ _ _ _ _ rfl; rfl
    gap := by
      rintro _ _ _ _ _ _ rfl rfl g
      erw [pile_vol, pile_vol, ← sub]
      exact m.le (fun w => (g w trivial).trans_eq (one_mul _))
  }
  exact T.obeys _ (fun w _ => h w) (fun a => m.pile_surj a)

end Ash
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Sync
