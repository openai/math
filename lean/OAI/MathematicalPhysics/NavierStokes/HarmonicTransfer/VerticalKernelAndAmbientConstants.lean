module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slides
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.Long.ChartsAndJetBoundsForPillow

/-!
# Vertical kernel and ambient constants

Tools for a schedule-independent setup. We develop periodization,
then build a compactly supported seed bump with periodization 1.
By a cat rescaling trick this gives a vertical cohomological kernel with
good *horizontal* derivative control. Finally we package the constants for
this kernel and the pillow collar bound in `Settings`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FoldingLayer.Geo

open Analysis.AsymptoticField Meridian Pricing Long Set
open scoped FastNormed FastCol FastAv Topology

variable [Scale]

/-!
## Periodization over the deck lattice

Only needed for functions vanishing outside a fixed disk. Pointwise this is a
finite sum over an ordinary finite number of terms. To check joint
near-internality, use four charts on which wrapping reduces the sum to a
fixed finite index set.
-/

section

def lattice : AddSubgroup Plane where
  carrier := {k | Deck k}
  zero_mem' := deck_zero
  add_mem' := Deck.add
  neg_mem' := Deck.neg

/-- Lattice periodization (used for `Short` kernels). -/
def per {X : Type} [AddCommGroup X] (f : Plane → X) (x : Plane) :=
  ∑ᶠ k : lattice, f (x + k)

section
variable {X : Type} [AddCommGroup X] {f : Plane → X}

lemma per_deck (f : Plane → X) (x) {p} (hp : Deck p) :
    per f (x + p) = per f x := by
  symm
  rw [per, ← finsum_comp_equiv (Equiv.addLeft (⟨p, hp⟩ : lattice))]
  simp only [per, add_assoc]
  rfl

lemma per_neg (f : Plane → X) (x) :
    per f (-x) = per (fun y => f (-y)) x := by
  rw [per, ← finsum_comp_equiv (Equiv.neg _)]
  exact finsum_congr fun k => by dsimp only; rw [neg_add]; rfl

lemma per_even (h : ∀ x, f (-x) = f x) (x) : per f (-x) = per f x := by
  simp only [per_neg, h]

lemma per_odd (h : ∀ x, f (-x) = -f x) (x) : per f (-x) = -per f x := by
  rw [per_neg]
  simp only [h, per, finsum_neg_distrib]

lemma per_zero {x} (h : ∀ k, Deck k → f (x + k) = 0) : per f x = 0 := by
  rw [per, finsum_eq_single _ 0 (fun k _ => h _ k.prop)]
  exact h _ (0 : lattice).prop

lemma per_single (hf : ∀ x, 1 / 2 < rad x → f x = 0)
    {x} (hx : rad x < 1 / 2) : per f x = f x := by
  rw [per, finsum_eq_single _ 0]
  · simp
  intro k hk
  have h : 1 ≤ rad k := Deck.rad k.prop (fun e => hk (Subtype.ext e))
  have h' := rad_sub_le (x + k) x
  rw [add_sub_cancel_left] at h'
  exact hf _ (by linear_combination hx + h + h')

end

/-! ### Finite formula -/

private lemma int_finite (n : ℕ) :
    {a : 𝓡 | a ∈ cInt ∧ |a| ≤ n}.Finite := by
  apply ((finite_Icc (-(n : ℤ)) n).image (Int.cast : ℤ → 𝓡)).subset
  rintro a ⟨ha, h⟩
  obtain ⟨m, rfl⟩ := cInt_standard ha h
  exact ⟨m, abs_le.mp (by exact_mod_cast h), rfl⟩

lemma lattice_finite :
    {k : lattice | cmag (k : Plane) ≤ 8}.Finite := by
  refine (((int_finite 8).prod (int_finite 8)).preimage
    (f := fun k : lattice => k.val) Subtype.val_injective.injOn).subset ?_
  intro k (h : cmag (k : Plane) ≤ 8)
  rw [cmag_plane, max_le_iff] at h
  exact ⟨⟨k.prop.1, by simpa using h.1⟩, ⟨k.prop.2, by simpa using h.2⟩⟩

def box := lattice_finite.toFinset

lemma mem_box (k : lattice) : k ∈ box ↔ cmag (k : Plane) ≤ 8 := by simp [box]

def Short {X : Type} [Zero X] (f : Plane → X) : Prop :=
  ∀ x, 4 < rad x → f x = 0

lemma per_formula {X : Type} [AddCommGroup X] {f : Plane → X}
    (hf : Short f) {x} (hx : rad x ≤ 3) :
    per f x = ∑ k ∈ box, f (x + k) := by
  refine finsum_eq_sum_of_support_subset _ (fun k hk => (mem_box k).mpr ?_)
  have h : rad (x + k) ≤ 4 := le_of_not_gt (fun h => hk (hf _ h))
  apply (cmag_le_rad _).trans
  have h' := rad_sub_le (x + k) x
  rw [add_sub_cancel_left] at h'
  linear_combination h' + h + hx

/-! ### Regularity -/

variable {X : Type} {X₀ : ℕ → Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X X₀] [ModelVectorSpace X X₀]

variable {s : Set 𝓡}

lemma Program.periodize {f : 𝓡 → Plane → X} (hf : Program s f) (hs : OpenRep s)
    (hc : ∀ t ∈ s, Short (f t)) : Program s (fun t => per (f t)) := by
  let C i := s ×ˢ {x | gap i x < 1 / 2}
  have ho i : OpenRep (C i) := hs.prod (gap_lt_open ..)
  have he : s ×ˢ (univ : Set Plane) ⊆ ⋃ i, C i := by
    intro p h
    obtain ⟨i, hi⟩ := gap_cover p.2
    exact mem_iUnion.mpr ⟨i, h.1, hi⟩
  refine (regularOn_iUnion ho (fun i => ?_)).mono he
  let g (p : 𝓡 × Plane) := off i p.2 + post i
  have hg : RegularOn g (C i) :=
    ((off_reg i).comp RegularOn.id.snd (fun _ h => h.2)).add (.const _)
  have ht : RegularOn (fun p => ∑ k ∈ box, f p.1 (g p + k)) (C i) :=
    RegularOn.sum (fun _ _ =>
      hf.comp (RegularOn.id.fst.prod (hg.add (.const _))) (fun _ h => ⟨h.1, trivial⟩))
  refine ht.congr (fun p h => ?_)
  have hd : Deck (p.2 - g p) := by rw [show g p = _ from rfl, sub_add_eq_sub_sub]; exact off_deck ..
  dsimp only
  rw [← per_deck _ _ hd.neg, ← sub_eq_add_neg, sub_sub_cancel]
  apply per_formula (hc _ h.1)
  apply (rad_add_le ..).trans
  have : rad (off i p.2) < 1 / 2 := h.2
  linear_combination this + rad_post i

lemma regular_per {f : Plane → X} (hf : Regular f) (hc : Short f) : Regular (per f) :=
  (Program.periodize (f := fun _ => f) (hf.after RegularOn.id.snd)
    .univ (fun _ _ => hc)).regSlice (mem_univ 0)

end

/-!
## Linear calculus for periodization
-/

section

variable {f g : Plane → 𝓡}

lemma deck_small (x) : ∃ k, Deck k ∧ rad (x + k) ≤ 1 := by
  obtain ⟨p, hp, h⟩ := deck_reduce x
  refine ⟨-p, hp.neg, ?_⟩
  rw [← sub_eq_add_neg]
  linear_combination 2 * h + rad_le_cmag (x - p)

lemma per_germ (hf : Short f) {x p} (hp : Deck p) (h : rad (x + p) ≤ 1) :
    per f =ᶠ[𝓝 x] fun y => ∑ k ∈ box, f (y + p + k) := by
  have hc : ContinuousAt (fun y => rad (y + p)) x :=
    (continuous_rad.comp (continuous_id.add continuous_const)).continuousAt
  have hx : rad (x + p) < 3 := h.trans_lt (by norm_num)
  filter_upwards [hc.eventually (gt_mem_nhds hx)] with y hy
  rw [← per_deck f y hp]
  exact per_formula hf hy.le

lemma per_formula_shift (hf : Short f) {x p} (hp : Deck p) (h : rad (x + p) ≤ 1) :
    per f x = ∑ k ∈ box, f (x + p + k) :=
  (per_germ hf hp h).eq_of_nhds

lemma abs_per (hf : Short f) {c} (hc : ∀ x, |f x| ≤ c) (x) :
    |per f x| ≤ box.card * c := by
  obtain ⟨p, hp, h⟩ := deck_small x
  rw [per_formula_shift hf hp h]
  exact (Finset.abs_sum_le_sum_abs ..).trans (by
    simpa using Finset.sum_le_sum (s := box) (fun k _ => hc (x + p + k)))

lemma per_mul_left (c x) :
    per (fun y => c * f y) x = c * per f x := (mul_finsum ..).symm

lemma per_sub (hf : Short f) (hg : Short g) (x) :
    per (fun y => f y - g y) x = per f x - per g x := by
  have hs : Short (fun y => f y - g y) := fun y h => by dsimp only; rw [hf y h, hg y h, sub_self]
  obtain ⟨p, hp, h⟩ := deck_small x
  rw [per_formula_shift hs hp h, per_formula_shift hf hp h, per_formula_shift hg hp h,
    Finset.sum_sub_distrib]

lemma Short.cd (hf : Short f) (d) : Short (dirDerivWithin univ d f) := by
  intro x hx
  have h : f =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_rad.continuousAt.eventually (lt_mem_nhds hx)).mono
      (fun _ hy => hf _ hy)
  rw [dirDerivWithin_univ, h.fderiv_eq]; simp

lemma per_dirDerivWithin (hf : Short f) (hr : Regular f) (d x) :
    dirDerivWithin univ d (per f) x = per (dirDerivWithin univ d f) x := by
  obtain ⟨p, hp, h⟩ := deck_small x
  rw [dirDerivWithin_univ, (per_germ hf hp h).fderiv_eq, ← dirDerivWithin_univ,
    per_formula_shift (hf.cd d) hp h]
  apply (HasRegularDerivAlongAt.sum box _).eqn
  intro k
  simpa only [add_zero] using
    (((HasRegularDerivAlongAt.id (x := x) (v := d)).add (.const p)).add (.const (k : Plane))).after f
      hr.atPoint

lemma bill_disk {r A b} (hf : ∀ x, b < rad x → f x = 0) (hb : b ≼ₐ 1)
    (hc : ∀ x, cmag x ≼ₐ 1 → JetBill r f x A) (x) :
    JetBill r f x A := by
  rcases le_or_gt (rad x) b with h|h
  · exact hc _ (by ptrop [h, hb])
  refine VJet.zero.congr ?_
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact hf y hy

lemma Short.per_bill {r A} (hf : Short f) (hc : ∀ x, JetBill r f x A) (x) :
    JetBill r (per f) x A := by
  obtain ⟨p, hp, h⟩ := deck_small x
  have hg : JetBill r (fun y => ∑ k ∈ box, f (y + p + k)) x A :=
    .sum (fun _ _ => (hc _).comp
      (((VJetOffset.id (Subset.refl _)).add (.const _)).add (.const _)).map)
  exact hg.congr (per_germ hf hp h)

end

/-!
## Compact source and its vertical primitive

Use a seed supported on the radius-two disk, bounded below on the unit disk,
with *constant* periodization. Then a single primitive will transfer the uniform
debt into a concentrated bump.
-/

section

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJet.euCoin
    {P : Set Plane} {x : Plane} :
    VJet .arch P (fun _ => eu) x 1 := .const eu_small

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJet.evCoin
    {P : Set Plane} {x : Plane} :
    VJet .arch P (fun _ => ev) x 1 := .const ev_small

variable {x : Plane}

variable {f : Plane → Plane} {r A : 𝓡}

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJet.axisU
    (h : JetBill r f x A) :
    JetBill r (fun y => u (f y)) x A :=
  (Asymptotic.VJet.dot Asymptotic.VJet.euCoin h).mono (by ctrop)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJet.axisV
    (h : JetBill r f x A) :
    JetBill r (fun y => v (f y)) x A :=
  (Asymptotic.VJet.dot Asymptotic.VJet.evCoin h).mono (by ctrop)

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.VJet.packPoint
    {a b : Plane → 𝓡}
    (ha : JetBill r a x A) (hb : JetBill r b x A) :
    JetBill r (fun y => point (a y) (b y)) x A :=
  ((ha.smul Asymptotic.VJet.euCoin).add (hb.smul Asymptotic.VJet.evCoin)).mono (by ctrop)

end

namespace Seed

def hat (x) := cstep (2 - rsq x)

/-- Normalized seed: even, supported on radius two, with periodization 1. -/
def eta (x) := hat x / per hat x

lemma hat_one {x} (h : rad x ≤ 1) : hat x = 1 := by
  apply cstep_one_of_one_le
  rw [← sq_rad]
  linear_combination pow_le_pow_left₀ (rad_nonneg x) h 2

lemma hat_out {x} (h : 2 ≤ rad x) : hat x = 0 := by
  apply cstep_zero_of_nonpos
  rw [← sq_rad]
  linear_combination pow_le_pow_left₀ (by norm_num) h 2

lemma hat_short : Short hat := fun _ h => hat_out (by linear_combination h)

lemma hat_even (x) : hat (-x) = hat x := by simp [hat]

lemma hat_regular : Regular hat := ((RegularOn.const 2).sub regular_rsq).cstep

lemma hat_bill (x) : JetBill 1 hat x 1 := by
  refine bill_disk hat_short (by ctrop) (fun x hx => ?_) x
  have h : JetBill 1 rsq x 1 := (Asymptotic.VJet.rsq (VJet.id hx (Subset.refl _))).mono (by ctrop)
  exact ((VJet.const (by ptrop)).sub h).offset.cstep

lemma per_hat_lower (x) : 1 ≤ per hat x := by
  obtain ⟨p, hp, h⟩ := deck_small x
  rw [per_formula_shift hat_short hp h]
  have h₀ : (0 : lattice) ∈ box := by rw [mem_box]; norm_num
  simpa [hat_one h] using Finset.single_le_sum
    (f := fun k : lattice => hat (x + p + k)) (fun _ _ => cstep_nonneg _) h₀

lemma per_hat_pos (x) : 0 < per hat x := zero_lt_one.trans_le (per_hat_lower x)

lemma per_hat_upper (x) : per hat x ≤ box.card := by
  have : |per hat x| ≤ box.card * 1 :=
    abs_per hat_short (fun _ => by rw [hat, abs_of_nonneg (cstep_nonneg _)]; exact cstep_le_one _) x
  rwa [mul_one, abs_of_pos (per_hat_pos x)] at this

lemma eta_nonneg (x) : 0 ≤ eta x :=
  div_nonneg (cstep_nonneg _) (per_hat_pos x).le

lemma eta_upper (x) : eta x ≤ 1 :=
  div_le_one_of_le₀ ((cstep_le_one _).trans (per_hat_lower _)) (per_hat_pos x).le

lemma eta_lower {x} (h : rad x ≤ 1) : (box.card : 𝓡)⁻¹ ≤ eta x := by
  rw [eta, hat_one h, one_div]
  exact inv_anti₀ (per_hat_pos _) (per_hat_upper _)

lemma eta_out {x} (h : 2 ≤ rad x) : eta x = 0 := by
  rw [eta, hat_out h, zero_div]

lemma eta_short : Short eta := fun _ h => eta_out (by linear_combination h)

lemma eta_even (x) : eta (-x) = eta x := by
  rw [eta, eta, hat_even, per_even hat_even]

lemma eta_regular : Regular eta :=
  hat_regular.div (regular_per hat_regular hat_short) (fun _ _ => (per_hat_pos _).ne')

lemma eta_bill (x) : JetBill 1 eta x 1 :=
  ((hat_bill x).div (hat_short.per_bill hat_bill x) (per_hat_pos _).ne'
    (by ptrop [per_hat_lower x])).mono (by ctrop)

lemma per_eta (x) : per eta x = 1 := by
  calc
    _ = per (fun y => (per hat x)⁻¹ * hat y) x := by
      refine finsum_congr fun k => ?_
      simp only [eta, per_deck _ _ k.prop, div_eq_mul_inv, mul_comm]
    _ = 1 := by rw [per_mul_left, inv_mul_cancel₀ (per_hat_pos _).ne']

/-! ### Saturating primitive -/

def integrand (a b) := eta (point a b)

/-- Vertical primitive of the seed, vanishing on the horizontal axis. -/
def prim (x) := intervalIntegral 0 (v x) (integrand (u x))

lemma ni_integrand (a) {S} : NearlyInternalOn (integrand a) S :=
  (eta_regular.after (by unfold point; fun_prop)).ni

lemma prim_unit (x) :
    prim x = v x * intervalIntegral 0 1 (fun t => integrand (u x) (t * v x)) := by
  simpa [prim] using (intervalIntegral_affine (a := 0) (b := 1) (c := 0) (d := v x)
    (ni_integrand (u x))).symm

lemma integral_regular :
    Regular (fun p : Plane × 𝓡 => integrand (u p.1) (p.2 * v p.1)) :=
  eta_regular.after (by unfold point; fun_prop)

lemma prim_regular : Regular prim := by
  rw [funext prim_unit]
  exact (RegularOn.id.clm v).mul (RegularOn.intervalIntegral_const_open
    (integral_regular.mono (subset_univ _)) isOpen_univ)

lemma prim_bill {x} (hx : cmag x ≼ₐ 1) : JetBill 1 prim x 1 := by
  have h : JetBill 1 (fun y => y) x 1 := VJet.id hx (Subset.refl _)
  rw [funext prim_unit]
  refine ((Asymptotic.VJet.axisV h).mul
    (ciBill (C := 1) integral_regular (fun t ht => ?_))).mono (by ctrop)
  exact (eta_bill _).comp_ball (Asymptotic.VJet.packPoint (Asymptotic.VJet.axisU h)
    (((VJet.const (A := 1) (by ptrop [ht.1, ht.2])).mul (Asymptotic.VJet.axisV h)).mono (by ctrop)))

lemma prim_odd (x) : prim (-x) = -prim x := by
  simp [prim_unit, integrand, point_neg, eta_even]

lemma dv_prim (x) : dv prim x = eta x := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, point a b = x := ⟨_, _, point_uv x⟩
  have hd : HasRegularDerivAlongAt b 1 (point a) ev := by unfold point; jets; simp
  rw [dv, ← (hd.after prim prim_regular.atPoint).eqn]
  simp only [prim, v_point, u_point, dirDerivWithin_univ]
  exact (hasDerivWithinAt_intervalIntegral ordConnected_univ (ni_integrand a)
    (mem_univ 0) (mem_univ b)).hasDerivAt Filter.univ_mem |>.deriv

lemma prim_out {x} (h : 2 ≤ |u x|) : prim x = 0 := by
  have e : integrand (u x) = fun _ => 0 := by
    funext t
    exact eta_out (le_trans (by rwa [u_point]) (abs_u _))
  simp [prim, e]

lemma saturate (a) {b c} (h : (2 ≤ b ∧ 2 ≤ c) ∨ (b ≤ -2 ∧ c ≤ -2)) :
    prim (point a c) = prim (point a b) := by
  simp only [prim, v_point, u_point]
  rw [← intervalIntegral_add_adjacent (b := b) (ni_integrand _) (ni_integrand _)]
  have hz : intervalIntegral b c (integrand a) = 0 := by
    rw [intervalIntegral_congr (g := fun _ => 0)]
    · simp
    intro y hy
    apply eta_out
    refine le_trans ?_ (abs_v _)
    rw [v_point, le_abs]
    rcases h with ⟨hb, hc⟩|⟨hb, hc⟩
    · exact Or.inl ((le_min hb hc).trans hy.1)
    · exact Or.inr (le_neg.mp (hy.2.trans (max_le hb hc)))
  rw [hz, add_zero]

-- Transport the primitive's bounds from a fixed box, by translations on saturated tails.
private lemma shrink (x : Plane) :
    (prim =ᶠ[𝓝 x] fun _ => 0) ∨
      ∃ z, cmag (x + z) ≤ 5 ∧ prim =ᶠ[𝓝 x] fun y => prim (y + z) := by
  rcases lt_or_ge 2 |u x| with hu|hu
  · exact .inl (((u.continuous.abs.continuousAt).eventually (lt_mem_nhds hu)).mono
      (fun _ hy => prim_out hy.le))
  right
  rcases le_or_gt |v x| 2 with hv|hv
  · refine ⟨0, ?_, by simp⟩
    rw [add_zero]
    linear_combination cmag_le_rad x + rad_uv x + hu + hv
  obtain ⟨a, ha, h⟩ : ∃ a : 𝓡, |a| ≤ 3 ∧ ((2 < a ∧ 2 < v x) ∨ (a < -2 ∧ v x < -2)) := by
    rcases lt_abs.mp hv with h | h
    · exact ⟨3, by norm_num, .inl ⟨by norm_num, h⟩⟩
    · exact ⟨-3, by norm_num, .inr ⟨by norm_num, lt_neg.mp h⟩⟩
  let z := point 0 (a - v x)
  have uz y : u (y + z) = u y := by simp [z]
  have vz : v (x + z) = a := by simp [z]
  rw [← vz] at h
  refine ⟨z, ?_, ?_⟩
  · refine (cmag_le_rad _).trans ((rad_uv _).trans ?_)
    rw [uz, vz]
    linear_combination hu + ha
  let S : Set Plane :=
    {y | 2 < v (y + z)} ∩ {y | 2 < v y} ∪
    ({y | v (y + z) < -2} ∩ {y | v y < -2})
  have hs : IsOpen S := by
    apply IsOpen.union <;> apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  filter_upwards [hs.mem_nhds h] with y hy
  have e : point (u y) (v (y + z)) = y + z := by rw [← uz y, point_uv]
  refine (congrArg prim (point_uv y).symm).trans
    ((saturate (b := v (y + z)) _ ?_).trans (by rw [e]))
  exact Or.imp (fun h => ⟨h.1.le, h.2.le⟩) (fun h => ⟨h.1.le, h.2.le⟩) hy

lemma prim_jet (x) : JetBill 1 prim x 1 := by
  rcases shrink x with h | ⟨z, hz, h⟩
  · exact VJet.zero.congr h
  · exact ((prim_bill (by ptrop [hz])).comp
      ((VJetOffset.id (Subset.refl _)).add (.const z)).map).congr h

lemma bound : ∃ K, K ≼ₐ 1 ∧ ∀ x, |prim x| + |du prim x| ≤ K := by
  let s : Set Plane := Icc (-5) 5 ×ˢ Icc (-5) 5
  have hs : KSet s := kSet_Icc.prod kSet_Icc
  have mem x : x ∈ s ↔ cmag x ≤ 5 := by rw [cmag_plane, max_le_iff, abs_le, abs_le]; rfl
  have hn : s.Nonempty := ⟨0, (mem _).mpr (by norm_num)⟩
  have hg : Regular (du prim) := prim_regular.cd uniqueDiffOn_univ _
  obtain ⟨p, hp, h⟩ := hs.exists_isMaxOn hn
    (prim_regular.ni.abs.add hg.ni.abs).onSet
  refine ⟨|prim p| + |du prim p|, ?_, ?_⟩
  · have : JetBill 1 (du prim) p 1 := (prim_jet p).cd eu_small
    ptrop [(prim_jet p).eval, this.eval]
  intro x
  rcases shrink x with hz | ⟨z, hz, he⟩
  · rw [hz.eq_of_nhds, du, dirDerivWithin_univ, hz.fderiv_eq]
    simp; positivity
  · have hd : du prim x = du prim (x + z) := by
      unfold du
      rw [dirDerivWithin_univ, dirDerivWithin_univ, he.fderiv_eq, fderiv_comp_add_right]
    rw [he.eq_of_nhds, hd]
    exact h ((mem _).mpr hz)

end Seed

/-!
## A polylog cat power
-/

lemma exists_scale : ∃ c, CatSize c ∧ c ≤ clogN ∧ clogN ≼ₐ c := by
  obtain ⟨t, ht, hi, hu, hl⟩ := exists_advance clogN_pos
  exact ⟨advance t, ⟨t, ht, hi, rfl⟩, hu, by ctrop [base_pos, base_ub, hl]⟩

def L := exists_scale.choose

lemma L_cat : CatSize L := exists_scale.choose_spec.1
lemma L_le : L ≤ clogN := exists_scale.choose_spec.2.1
lemma L_big : clogN ≼ₐ L := exists_scale.choose_spec.2.2
lemma L_pos : 0 < L := L_cat.pos
lemma L_one : 1 ≤ L := by ctrop [L_pos, L_big]

def width (a : 𝓡) := a / L ^ 6
def mass (a : 𝓡) := a * width a

/-!
## Vertical kernel

Solve the vertical cohomological equation for the periodized compressed seed
minus its mean, with horizontal derivative controlled by aspect ratio.

The key is to change variables by a cat power. In cat coordinates the two
sources (original seed and its density compression in just the vertical direction)
have the same marginal upon integrating vertically. So their vertical primitive difference is
compactly supported, and can be periodized **after** taking the primitive.
-/

/-- Bump radius of the special form needed by the kernel construction. -/
structure Radius (a : 𝓡) : Prop where
  power : CatSize a
  small : a < 1 / 8

namespace Radius
variable {a : 𝓡}

lemma pos (ha : Radius a) : 0 < a := ha.power.pos

lemma cat (ha : Radius a) : CatSize (width a) := by
  rw [width, div_eq_mul_inv]
  exact ha.power.mul (L_cat.pow 6).inv

lemma narrow (ha : Radius a) : width a ≤ a :=
  div_le_self ha.pos.le (one_le_pow₀ L_one)

lemma mass_pos (ha : Radius a) : 0 < mass a := mul_pos ha.pos ha.cat.pos

lemma small_mass (ha : Radius a) : mass a ≤ 1 := by
  have h : a ≤ 1 := by linear_combination ha.small
  exact ProductBound.le_one h ha.cat.pos.le (ha.narrow.trans h)

end Radius

namespace Kernel
open Seed

def zoom (a : 𝓡) := Long.stretch (width a)⁻¹ a⁻¹

/-- The periodization of the compressed seed. -/
def source (a : 𝓡) := per (fun x => eta (zoom a x))

def squeeze (a : 𝓡) := Long.stretch 1 ((mass a)⁻¹)

/-- In cat coordinates: now compactly supported, since `prim` saturates. -/
def flux (a : 𝓡) (x) := prim (squeeze a x) - prim x

/-- Kernel solving ∂ᵥ H = source - mass a. -/
def H (a : 𝓡) (x) := a * per (flux a) (expand (width a)⁻¹ x)

variable {a : 𝓡} {x : Plane}

lemma source_deck (a x) {p} (hp : Deck p) : source a (x + p) = source a x :=
  per_deck _ _ hp

lemma compressed_out (ha : Radius a) (hx : 2 * a ≤ rad x) : eta (zoom a x) = 0 := by
  apply eta_out
  have e : Long.stretch (width a) a (zoom a x) = x := by
    apply uv_ext <;> simp [zoom, ha.cat.pos.ne', ha.pos.ne']
  have h := rad_stretch (zoom a x)
    ((abs_of_pos ha.cat.pos).le.trans ha.narrow) (abs_of_pos ha.pos).le
  rw [e] at h
  exact le_of_mul_le_mul_left ((mul_comm ..).le.trans (hx.trans h)) ha.pos

lemma source_local (ha : Radius a) (hx : rad x < 1 / 2) :
    source a x = eta (zoom a x) :=
  per_single (fun _ h => compressed_out ha (by linear_combination 2 * ha.small + h)) hx

lemma source_away (ha : Radius a) (hx : ∀ p, Deck p → 2 * a ≤ rad (x - p)) :
    source a x = 0 :=
  per_zero fun p hp => compressed_out ha (by simpa using hx _ hp.neg)

lemma source_range (ha : Radius a) (x) : source a x ∈ Icc 0 1 := by
  by_cases h : ∃ p, Deck p ∧ rad (x - p) < 2 * a
  · obtain ⟨p, hp, h⟩ := h
    rw [← source_deck a x hp.neg, ← sub_eq_add_neg,
      source_local ha (by linear_combination h + 2 * ha.small)]
    exact ⟨eta_nonneg _, eta_upper _⟩
  · push Not at h
    rw [source_away ha h]
    exact left_mem_Icc.mpr zero_le_one

lemma H_deck (ha : Radius a) (x) {p} (hp : Deck p) : H a (x + p) = H a x := by
  rw [H, H, map_add, per_deck _ _ (ha.cat.inv.deck hp)]

lemma H_odd (a x) : H a (-x) = -H a x := by
  have ho y : flux a (-y) = -flux a y := by simp [flux, prim_odd]; ring
  rw [H, H, map_neg, per_odd ho, mul_neg]

@[simp] lemma u_squeeze (a x) : u (squeeze a x) = u x := by simp [squeeze]

@[simp] lemma v_squeeze (a x) : v (squeeze a x) = (mass a)⁻¹ * v x := by simp [squeeze]

lemma squeeze_point (a x) : squeeze a x = point (u x) ((mass a)⁻¹ * v x) :=
  uv_ext (by simp) (by simp)

lemma squeeze_expand (ha : Radius a) (x) : squeeze a (expand (width a)⁻¹ x) = zoom a x := by
  apply uv_ext
  · simp [zoom]
  · simp [zoom, mass]; field_simp [ha.cat.pos.ne']

lemma big (ha : Radius a) : 1 ≤ (mass a)⁻¹ :=
  (one_le_inv₀ ha.mass_pos).mpr ha.small_mass

lemma flux_short (ha : Radius a) : Short (flux a) := by
  intro x h
  rcases le_or_gt 2 |u x| with hu|hu
  · rw [flux, prim_out hu, prim_out (by rwa [u_squeeze]), sub_zero]
  have hv : 2 ≤ |v x| := by linear_combination h + hu + rad_uv x
  rw [flux, squeeze_point]
  refine sub_eq_zero.mpr ((saturate (u x) (b := v x) ?_).trans (by rw [point_uv]))
  rcases le_abs.mp hv with h|h
  · exact .inl ⟨h, h.trans (le_mul_of_one_le_left (by linear_combination h) (big ha))⟩
  · right; refine ⟨by linear_combination h, ?_⟩
    rw [← le_neg, ← mul_neg]
    exact h.trans (le_mul_of_one_le_left (by linear_combination h) (big ha))

lemma flux_regular (a) : Regular (flux a) :=
  (prim_regular.after (RegularOn.id.clm _)).sub prim_regular

lemma per_regular (ha : Radius a) : Regular (per (flux a)) :=
  regular_per (flux_regular _) (flux_short ha)

lemma reg (ha : Radius a) : Regular (H a) := by
  unfold H
  exact RegularOn.mul (by fun_prop) ((per_regular ha).after (RegularOn.id.clm _))

lemma du_flux (a x) : du (flux a) x = du prim (squeeze a x) - du prim x := by
  have hd := (cdat_eigen prim_regular (stretch_eu 1 ((mass a)⁻¹)) x).sub
    (prim_regular.atPoint.cdat _)
  rw [one_mul] at hd
  exact hd.eqn

lemma dv_flux (a x) : dv (flux a) x = (mass a)⁻¹ * eta (squeeze a x) - eta x := by
  rw [← dv_prim, ← dv_prim]
  exact ((cdat_eigen prim_regular (stretch_ev 1 ((mass a)⁻¹)) x).sub
    (prim_regular.atPoint.cdat _)).eqn

lemma per_expand (ha : CatSize a) (f : Plane → 𝓡) (x) :
    per f (expand a x) = per (fun y => f (expand a y)) x := by
  let e : lattice ≃ lattice :=
    Equiv.subtypeEquiv (Equiv.ofBijective _ ha.bij) (fun _ => ha.deck_iff.symm)
  rw [per, ← finsum_comp_equiv e]
  exact finsum_congr (fun k => by dsimp only; rw [map_add]; rfl)

lemma du_H (ha : Radius a) (x) :
    du (H a) x = L ^ 6 * per (du (flux a)) (expand (width a)⁻¹ x) := by
  have he : expand (width a)⁻¹ eu = (width a)⁻¹ • eu := stretch_eu ..
  have hd := (HasRegularDerivAlongAt.const a).mul (cdat_eigen (per_regular ha) he x)
  have e : a * (width a)⁻¹ = L ^ 6 := by rw [width]; field_simp [ha.pos.ne']
  rw [zero_mul, zero_add, ← mul_assoc, e,
    per_dirDerivWithin (flux_short ha) (flux_regular _)] at hd
  exact hd.eqn

lemma per_dv (ha : Radius a) (x) :
    per (dv (flux a)) (expand (width a)⁻¹ x) = (mass a)⁻¹ * source a x - 1 := by
  have h : Short (fun y => (mass a)⁻¹ * eta (squeeze a y)) := by
    intro y hy
    have hz : dv (flux a) y = 0 := (flux_short ha).cd ev _ hy
    rwa [dv_flux, eta_short y hy, sub_zero] at hz
  rw [funext (dv_flux a), per_sub h eta_short, per_eta, per_expand ha.cat.inv]
  simp only [squeeze_expand ha]
  rw [per_mul_left, source]

lemma dv_H (ha : Radius a) (x) :
    dv (H a) x = source a x - mass a := by
  have he : expand (width a)⁻¹ ev = width a • ev := by rw [expand, stretch_ev, inv_inv]
  have hd := (HasRegularDerivAlongAt.const a).mul (cdat_eigen (per_regular ha) he x)
  rw [zero_mul, zero_add, per_dirDerivWithin (flux_short ha) (flux_regular _), ← dv, per_dv ha] at hd
  unfold dv H
  rw [hd.eqn]
  rw [← mul_assoc, ← mass]
  field_simp [ha.mass_pos.ne']

/-- Uniform constant. -/
structure Bounds (K : 𝓡) : Prop where
  large : (box.card : 𝓡) ≤ K
  abs {a : 𝓡} (ha : Radius a) (x : Plane) : |H a x| ≤ K * a
  abs_du {a : 𝓡} (ha : Radius a) (x : Plane) : |du (H a) x| ≤ K * L ^ 6

lemma bounds : ∃ K₀, K₀ ≼ₐ 1 ∧ ∀ K, K₀ ≤ K → Bounds K := by
  obtain ⟨C, hC, h⟩ := Seed.bound
  have hf y : |prim y| ≤ C := (le_add_of_nonneg_right (abs_nonneg _)).trans (h y)
  have hg y : |du prim y| ≤ C := (le_add_of_nonneg_left (abs_nonneg _)).trans (h y)
  have hc : (box.card : 𝓡) ≼ₐ 1 := by ctrop
  refine ⟨max box.card (box.card * (C + C)),
    by rw [max_def]; split <;> ctrop [hC, hc], fun K hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hk
  refine ⟨h₁, ?_, ?_⟩
  · intro a ha x
    rw [H, abs_mul, abs_of_pos ha.pos, mul_comm K]
    exact mul_le_mul_of_nonneg_left ((abs_per (flux_short ha)
      (fun _ => (abs_sub ..).trans (add_le_add (hf _) (hf _))) _).trans h₂) ha.pos.le
  · intro a ha x
    rw [du_H ha]
    rw [abs_mul, abs_of_pos (pow_pos L_pos _), mul_comm K]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg L_pos.le _)
    refine (abs_per ((flux_short ha).cd eu) ?_ _).trans h₂
    intro y
    rw [← du, du_flux]
    exact (abs_sub ..).trans (add_le_add (hg _) (hg _))

lemma Bounds.source_lower {K} (hk : Bounds K) (ha : Radius a)
    (hu : u x = 0) (hx : rad x ≤ a) :
    K⁻¹ ≤ source a x := by
  rw [source_local ha (by linear_combination hx + ha.small)]
  have hc := (per_hat_pos x).trans_le (per_hat_upper _)
  refine (inv_anti₀ hc hk.large).trans (eta_lower ?_)
  have e : zoom a x = a⁻¹ • x := uv_ext (by simp [zoom, hu]) (by simp [zoom])
  rw [e]
  rwa [rad_smul, abs_of_pos (inv_pos.mpr ha.pos), inv_mul_le_iff₀ ha.pos, mul_one]

end Kernel

/-!
## Ambient settings for the master schedule

Before choosing the schedule we fix some limited constants.
In particular K must control depth distortion out to the edge.
-/

class Settings where
  pillow : Pillow
  pillow_good : pillow.Good
  K : 𝓡
  large : 2 ^ 10 ≤ K
  K_finite : K ≼ₐ 1
  depth : pillow.Depth K
  kernel : Kernel.Bounds K

lemma settings {p : Pillow} (hp : p.Good) : ∃ _ : Settings, Settings.pillow = p := by
  obtain ⟨D, hD, hD'⟩ := hp.depth_large
  obtain ⟨C, hC, hC'⟩ := Kernel.bounds
  let k := max (2 ^ 10) (max C D)
  have hk : k ≼ₐ 1 := by
    unfold k
    simp only [max_def]
    split_ifs <;> ptrop [hC, hD]
  exact ⟨⟨p, hp, k, le_max_left .., hk,
    hD' _ ((le_max_right ..).trans (le_max_right ..)),
    hC' _ ((le_max_left ..).trans (le_max_right ..))⟩, rfl⟩

open Settings

variable [Settings]

lemma K_one : 1 < K := by ctrop (mode := sharp) [large]
lemma K_pos : 0 < K := zero_lt_one.trans K_one

section
omit [Settings]

lemma two4 : (4 : 𝓡) = 2 ^ 2 := by norm_num
lemma two8 : (8 : 𝓡) = 2 ^ 3 := by norm_num
lemma two100 : (100 : 𝓡) ≤ 2 ^ 7 := by norm_num

end

/-- Sharp comparisons using the lower bound on K. -/
scoped macro &"kst" " [" h:term,* "]" : tactic =>
  `(tactic| ctrop (mode := sharp) [Settings.large, $h,*])

end HarmonicTransfer.FoldingLayer.Geo

end

end OAI.MathematicalPhysics.NavierStokes
