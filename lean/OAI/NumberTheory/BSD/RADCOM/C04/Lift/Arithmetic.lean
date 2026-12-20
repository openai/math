module

public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.Drop
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.MapsHN
public import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ECost
public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.Push
import OAI.NumberTheory.HeckeWeil.JM.Bank

/-!
# Arithmetic component: charge and support inequality

Average over a nonempty finite set of places, with AR weight constant there.
The support inequality is obtained directly from the HN identity via the
drop inequality `OAI.NumberTheory.HeckeWeil.JM.Supports.drop`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR.Arith
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.BSD.RADCOM.C04.Lift
open scoped BigOperators

universe u
variable {ι : Type*} {ν : ι → ℝ} (A : Arith.{u} ν)

private def send (v : ι) (f : F A.L) : A.Y v :=
  A.R v ((canonicalEquiv _).symm f)

private def single (v : ι) (x : A.L) (f : F A.L) : ℝ :=
  charge (A.R v) (ind x) (A.send v f)

/-- Average sector charge. -/
def sectorJ (s : Finset ι) (x : A.L) (f : F A.L) : ℝ :=
  𝔼 v ∈ s, charge (A.R v) (ind x) (A.R v ((canonicalEquiv _).symm f))

private theorem pair_canon (x : A.L) (f : A.X) :
    pair (indic x) (canonical f) = pair (ind x) f := by
  rw [← canonical_ind, pair_canonical]

private theorem cap_canon (f : A.X) (a b : ℝ) :
    InCap a b (canonical f) ↔ InCap a b f := by
  unfold InCap
  simp only [← canonical_anchor (X := A.X), canonical_le_canonical]

section Single
variable (v : ι) {f g : F A.L} {a b : ℝ}

private theorem send_canon (f : A.X) :
    A.send v (canonical f) = A.R v f :=
  congrArg _ ((canonicalEquiv _).symm_apply_apply f)

private theorem send_mono : Monotone (A.send v) :=
  (A.arith.mono v).comp (canonicalEquiv _).symm.monotone

private theorem send_anchor (a : ℝ) : A.send v (anchor a) = anchor a := by
  rw [← canonical_anchor, A.send_canon, (A.arith.solar v).anchor]

private theorem send_len (f : F A.L) : len (A.send v f) = len f := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  rw [A.send_canon, len_canonical, (A.arith.solar v).len]

private theorem send_spike (x : A.L) (t : ℝ) :
    A.send v (spike t x) = A.spec v x t := by
  rw [spike, ← canonical_ind, ← canonical_dil, A.send_canon]
  rfl

private theorem send_inCap (hf : InCap a b f) : InCap a b (A.send v f) :=
  ⟨(A.send_anchor v _).ge.trans (A.send_mono v hf.1),
    (A.send_mono v hf.2).trans (A.send_anchor v _).le⟩

private theorem send_cap (f : F A.L) (a : ℝ) :
    A.send v (f ⊓ anchor a) = A.send v f ⊓ anchor a := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  rw [← canonical_anchor, ← canonical_inf, A.send_canon, A.send_canon, (A.arith.ordered v).inf_anchor]

private theorem single_len (x : A.L) (hb : 0 ≤ b) (hf : InCap 0 b f) :
    A.single v x f = len (A.send v f ⊓ A.send v (spike b x)) := by
  rw [A.send_spike]
  exact (A.arith.ordered v).charge_ind _ hb (A.send_inCap v hf)

private theorem single_bot (f : F A.L) : A.single v ⊥ f = 0 := by
  rw [single, ind_bot, (A.arith.solar v).charge_zero_left]

private theorem single_incr {x y : A.L} (h : x ≤ y) (k : f ≤ g) :
    A.single v y f - A.single v x f ≤ A.single v y g - A.single v x g :=
  (A.arith.ordered v).charge_mono_diff (ind_mono h) (A.send_mono v k)

private theorem single_loss (x : A.L) (hb : 0 ≤ b) (hf : InCap 0 b f) (ha : 0 ≤ a) :
    A.single v x f - A.single v x (f ⊓ anchor a) =
      gap (A.send v f ⊓ A.send v (spike b x)) (anchor a) := by
  have k : InCap 0 b (f ⊓ anchor a) :=
    ⟨le_inf hf.1 (anchor_mono ha), inf_le_left.trans hf.2⟩
  rw [A.single_len v x hb hf, A.single_len v x hb k, gap_eq, A.send_cap,
    inf_right_comm]

private theorem single_law : IsWide (A.single v) where
  bot _ := A.single_bot v _
  top {f} hf := by
    obtain ⟨b,hb,k⟩ := hf.bound
    have h : InCap 0 b f := ⟨anchor_zero.le.trans hf.nn,k⟩
    rw [A.single_len v _ hb.le h, spike_top hb.le, A.send_anchor,
      inf_eq_left.mpr (A.send_inCap v h).2, A.send_len]
  scalar x ht := by
    rw [A.single_len v x ht ⟨anchor_mono ht,le_rfl⟩,
      inf_eq_right.mpr (A.send_mono v (spike_le ht x)), A.send_len, len_spike ht]
  diag x ht := by
    rw [A.single_len v x ht.le ⟨anchor_zero.le.trans (day_spike ..).nn,spike_le ht.le x⟩,
      inf_idem, A.send_len, len_spike ht.le]
  incr h _ _ k := A.single_incr v h k
  cap {f g} x _ ha hf hg h := by
    obtain ⟨b,hb,k⟩ := hg.bound
    rw [A.single_loss v x hb.le ⟨anchor_zero.le.trans hf.nn,h.trans k⟩ ha,
      A.single_loss v x hb.le ⟨anchor_zero.le.trans hg.nn,k⟩ ha]
    exact gap_mono_left (inf_le_inf (A.send_mono v h) le_rfl) _
  bottom := A.single_bot v
  ge x f := by
    obtain ⟨f,rfl⟩ := canonical_surjective f
    rw [single, A.send_canon, A.pair_canon]
    exact (A.arith.solar v).pair_le_charge ..
  increasing h k := A.single_incr v h k

end Single

variable {s : Finset ι}

theorem sectorJ_spike (s : Finset ι) {t : ℝ} (ht : 0 ≤ t) (x y : A.L) :
    A.sectorJ s x (spike t y) = 𝔼 v ∈ s, len (A.spec v x t ⊓ A.spec v y t) := by
  unfold sectorJ
  refine Finset.expect_congr rfl fun v _ => ?_
  change A.single v _ _ = _
  rw [A.single_len v x ht ⟨anchor_zero.le.trans (day_spike ..).nn,spike_le ht y⟩,
    A.send_spike, A.send_spike, inf_comm]

private theorem sectorJ_eq (hs : s.Nonempty) {x : A.L} {f : F A.L}
    {a : ℝ} (h : ∀ v, A.single v x f = a) :
    A.sectorJ s x f = a := by
  refine Eq.trans ?_ (Finset.expect_const hs a)
  exact Finset.expect_congr rfl fun v _ => h v

private theorem sectorJ_rect {x y z u : A.L} {f g p q : F A.L}
    (h : ∀ v, A.single v x f - A.single v y g ≤ A.single v z p - A.single v u q) :
    A.sectorJ s x f - A.sectorJ s y g ≤ A.sectorJ s z p - A.sectorJ s u q := by
  unfold sectorJ
  rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
  exact Finset.expect_le_expect fun v _ => h v

theorem sectorJ_wide (hs : s.Nonempty) : IsWide (A.sectorJ s) where
  bot hf := A.sectorJ_eq hs fun v => (A.single_law v).bot hf
  top hf := A.sectorJ_eq hs fun v => (A.single_law v).top hf
  scalar x ht := A.sectorJ_eq hs fun v => (A.single_law v).scalar x ht
  incr h _ _ k := A.sectorJ_rect fun v => (A.single_law v).increasing h k
  diag x ht := A.sectorJ_eq hs fun v => (A.single_law v).diag x ht
  cap x _ ha hf hg h := A.sectorJ_rect fun v => (A.single_law v).cap x ha hf hg h
  bottom f := A.sectorJ_eq hs fun v => (A.single_law v).bottom f
  ge x f := by
    refine (Finset.expect_const hs _).ge.trans ?_
    exact Finset.expect_le_expect fun v _ => (A.single_law v).ge x f
  increasing h k := A.sectorJ_rect fun v => (A.single_law v).increasing h k

/-- A sector with total weight ω and constant weight per place. -/
structure FlatWeight (ν : ι → ℝ) (s : Finset ι) (ω : ℝ) : Prop where
  nonempty : s.Nonempty
  eq : ∀ v ∈ s, ν v = ω / s.card

variable {ω : ℝ} (fw : FlatWeight ν s ω)
include fw

private theorem weighted (g : ι → ℝ) :
    ∑ v ∈ s, ν v * g v = ω * 𝔼 v ∈ s, g v := by
  rw [Finset.expect_eq_sum_div_card, mul_div_left_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [fw.eq v hv, mul_comm]

private theorem mass (t : ℝ) : ∑ v ∈ s, ν v * t = ω * t := by
  rw [weighted fw, Finset.expect_const fw.nonempty]

/-- HN minimizer in canonical flags. -/
def sectorHN (s : Finset ι) (f z : F A.L) : F A.L :=
  canonical (A.hnRef s ((canonicalEquiv _).symm f) ((canonicalEquiv _).symm z))

omit fw in
theorem sectorHN_canonical (s : Finset ι) (f z : A.X) :
    A.sectorHN s (canonical f) (canonical z) = canonical (A.hnRef s f z) := by
  unfold sectorHN
  change canonical (A.hnRef s
    ((canonicalEquiv _).symm ((canonicalEquiv _) f))
    ((canonicalEquiv _).symm ((canonicalEquiv _) z))) = _
  rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply]

theorem sectorHN_len (f z : F A.L) :
    len (A.sectorHN s f z) = len f + ω * len z := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  obtain ⟨z,rfl⟩ := canonical_surjective z
  rw [sectorHN_canonical, len_canonical, len_canonical, len_canonical, hnRef,
    A.arith.toGoodHeight.hn_len, ← mass fw]
  exact congrArg _ (Finset.sum_congr rfl fun v _ => by rw [(A.arith.solar v).len])

theorem sectorHN_cap (hω : 0 ≤ ω) {f z : F A.L} {a b : ℝ} (hb : 0 ≤ b)
    (hf : InCap (-a) a f) (hz : InCap 0 b z) :
    InCap (-(a + ω*b)) (a + ω*b) (A.sectorHN s f z) := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  obtain ⟨z,rfl⟩ := canonical_surjective z
  rw [A.cap_canon] at hf hz
  rw [A.sectorHN_canonical, A.cap_canon]
  have h := A.arith.hn_inCap (z := fun v => A.R v z) (l := fun _ => 0) (u := fun _ => b) s
    (fun v _ => (A.arith.ordered v).inCap hz) hf
  rw [mass fw, mass fw, mul_zero, add_zero] at h
  exact h.mono (neg_le_neg (le_add_of_nonneg_right (mul_nonneg hω hb))) le_rfl

private theorem sector_reward (f z : A.X) (x : A.L) :
    reward ν A.R s (fun v => A.R v z) f (ind x) =
      pair (indic x) (canonical f) + ω * A.sectorJ s x (canonical z) := by
  rw [reward, A.pair_canon, weighted fw]
  congr 2
  unfold sectorJ
  exact Finset.expect_congr rfl fun v _ =>
    congrArg (charge (A.R v) (ind x)) (A.send_canon v z).symm

omit fw in
private theorem cast_add_le {x y : WithTop ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {a : ℝ} (h : x + ↑a ≤ y) :
    (↑(toENN x) : EReal) + ↑a ≤ ↑(toENN y) := by
  cases y
  · simp [toENN_top]
  cases x
  · simp at h
  rw [toENN_coe, toENN_coe, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left (WithTop.coe_le_coe.mp hx), max_eq_left (WithTop.coe_le_coe.mp hy),
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact WithTop.coe_le_coe.mp h

theorem sectorHN_drop (f z : F A.L) (t : ℝ) :
    Drop A.eht (A.sectorJ s) ω f z (A.sectorHN s f z) t 1 0 := by
  obtain ⟨f,rfl⟩ := canonical_surjective f
  obtain ⟨z,rfl⟩ := canonical_surjective z
  rw [A.sectorHN_canonical]
  let Rz := fun v => A.R v z
  let p := A.hnRef s f z
  intro y
  let x := y ⊓ cut p t
  refine ⟨x,inf_le_left,?_⟩
  rw [A.eht_eq, A.eht_eq, sub_zero, one_mul,
    ← sector_reward A fw, ← sector_reward A fw,
    ← canonical_anchor, ← canonical_inf, pair_canon]
  apply cast_add_le (A.ht_nonneg _) (A.ht_nonneg _)
  have h : aug ν A.R A.h s Rz f (ind x) ≤ aug ν A.R A.h s Rz f (ind y) +
      ↑(pair (ind y) (p ⊓ anchor t) - t * len x : ℝ) :=
    (JM.supports_of_cost (A.arith.aug_bt s Rz f)).drop y t
  rw [aug, aug, add_assoc, ← WithTop.coe_add, WT.le_slide, add_assoc,
    ← WithTop.coe_add] at h
  refine le_trans (add_le_add le_rfl (WithTop.coe_le_coe.mpr ?_)) h
  unfold Rz p
  exact le_of_eq (by ring)

end OAI.NumberTheory.HeckeWeil.AR.Arith
