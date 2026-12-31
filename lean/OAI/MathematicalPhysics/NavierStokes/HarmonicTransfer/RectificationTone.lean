module

public import OAI.Analysis.AsymptoticField.Ultrametric
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction

/-!
# Tone algebra for rectification

A tone is one carrier times an envelope; the angular dependence is
encoded in the label. They multiply by adding labels (carriers multiply
accordingly) and multiplying envelopes, `tone_mul_tone`. Only tones of
opposite temporal labels beat into `lowPart`. Here we also compute this
low temporal band of self/cross products of pure temporal grades paired
with their conjugates (`Grade.self`, `Grade.cross`).

No localization/differentiation estimates here; `Slab` handles envelope
rates and constructing macro packets from tones.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-! ## Demodulating one field -/

section

open TrigonometricField

/-- Horizontal demodulation at a label. -/
def demod (l : Label) : TrigonometricField slab →L[𝓒] TrigonometricField slab :=
  (TrigonometricField.zenv .narrow l).comp (TrigonometricField.tenv l)

variable {x : 𝓡 × 𝓡}

lemma demod_apply (l) (u : TrigonometricField slab) (hx : x ∈ slab.dom) :
    demod l u x = wave (-Label.k l * x.2) * (wave (Label.ω l * x.1) * u x) := by
  rw [demod, ContinuousLinearMap.comp_apply, zenv_apply _ _ _ hx, tenv_apply _ _ hx]
  rfl

lemma demod_apply' (l) (u : TrigonometricField slab) (hx : x ∈ slab.dom) :
    demod l u x = wave (Label.ω l * x.1 - Label.k l * x.2) * u x := by
  rw [demod_apply l u hx, ← mul_assoc, ← wave_add, neg_mul, add_comm (-_),
    ← sub_eq_add_neg]

@[simp] lemma norm_demod_apply (l) (u : TrigonometricField slab) (x) :
    ‖demod l u x‖ = ‖u x‖ := by simp [demod]

@[simp] lemma norm_demod (l) (u : TrigonometricField slab) : ‖demod l u‖ = ‖u‖ := by simp [demod]

@[simp] lemma demod_zero (u : TrigonometricField slab) : demod 0 u = u := by simp [demod]

lemma demod_add (l l') (u : TrigonometricField slab) : demod (l + l') u = demod l (demod l' u) := by
  simp only [demod, ContinuousLinearMap.comp_apply, tenv_add, zenv_add, tenv_comm]

lemma demod_mul (l l') (u v : TrigonometricField slab) :
    demod (l + l') (u * v) = demod l u * demod l' v := by
  rw [demod, ContinuousLinearMap.comp_apply, tenv_mul, zenv_mul]
  rfl

lemma demod_mul_right (l) (u v : TrigonometricField slab) :
    demod l (u * v) = u * demod l v := by simpa using demod_mul 0 l u v

lemma demod_star (l) (u : TrigonometricField slab) :
    demod l (star u) = star (demod (-l) u) := by
  obtain ⟨i, rfl⟩ := (show ∃ i, l = -i from ⟨_, (neg_neg l).symm⟩)
  simp only [neg_neg, demod, ContinuousLinearMap.comp_apply, tenv_neg_star, zenv_neg_star]

@[simp] lemma demod_neg (l) (u : TrigonometricField slab) : demod (-l) (demod l u) = u := by
  rw [← demod_add, neg_add_cancel, demod_zero]

@[simp] lemma demod_neg' (l) (u : TrigonometricField slab) : demod l (demod (-l) u) = u := by
  rw [← demod_add, add_neg_cancel, demod_zero]

lemma demod_comm (l) (u : TrigonometricField slab) : demod l u = tenv l (zenv .narrow l u) :=
  (tenv_comm _ _ _ u).symm

@[simp] lemma demod_eq_zero (i) (u : TrigonometricField slab) (x) : demod i u x = 0 ↔ u x = 0 := by
  rw [← norm_eq_zero, norm_demod_apply, norm_eq_zero]

end

namespace Rectification

/-! ## Tones -/

/-- One label with narrow carrier restored; see `tone_apply`. -/
def tone (l : Label) (f : TrigonometricField slab) : Skt :=
  Pack.single l (demod (-l) f)

/-- Zero-label term (no carrier). -/
def dc (f : TrigonometricField slab) : Skt := Pack.single 0 f

/-- Together with opposite. -/
def both (p : Skt) := p + star p

/-! ## Arithmetic and differentiation -/

section

open Pack Packet

variable (i j : Label) (f g : TrigonometricField slab)

/-! ### DC -/

lemma dc_add : dc (f + g) = dc f + dc g := single_add _ ..

lemma dc_sub : dc (f - g) = dc f - dc g := single_sub _ ..

lemma dc_zero : dc 0 = 0 := single_zero _

lemma dc_one : dc 1 = 1 := single_zero_one

lemma dc_smul (r : 𝓡) : dc (r • f) = r • dc f := single_smul _ ..

lemma dc_mul : dc (f * g) = dc f * dc g := by
  rw [dc, dc, dc, single_mul_single, add_zero]

lemma star_dc : star (dc f) = dc (star f) := by rw [dc, star_single, neg_zero, dc]

lemma dc_sum {ι : Type*} (s : Finset ι) (f : ι → TrigonometricField slab) :
    dc (∑ i ∈ s, f i) = ∑ i ∈ s, dc (f i) :=
  map_sum (singleL 𝓒 0) _ _

lemma dc_apply : dc f 0 = f := single_self ..

lemma dc_of_ne {i : Label} (hi : i ≠ 0) : dc f i = 0 := single_of_ne hi _

lemma norm_dc : ‖dc f‖ = ‖f‖ := norm_single ..

/-! ### Modulation -/

lemma tone_self : tone i f i = demod (-i) f :=
  single_self ..

lemma tone_of_ne {i j : Label} (h : j ≠ i) : tone i f j = 0 :=
  single_of_ne h _

lemma tone_apply {x} (hx : x ∈ slab.dom) :
    tone i f i x = wave (-Label.ω i * x.1 + Label.k i * x.2) * f x := by
  rw [tone_self, demod_apply' _ _ hx, map_neg, map_neg, neg_mul (Label.k _),
    sub_neg_eq_add]

lemma norm_tone_self (x) : ‖tone i f i x‖ = ‖f x‖ := by
  rw [tone_self, norm_demod_apply]

lemma norm_tone : ‖tone i f‖ = ‖f‖ := by
  rw [tone, norm_single, norm_demod]

lemma tone_add : tone i (f + g) = tone i f + tone i g := by
  unfold tone
  rw [map_add, single_add]

lemma tone_sub : tone i (f - g) = tone i f - tone i g := by
  unfold tone
  rw [map_sub, single_sub]

lemma tone_zero : tone i 0 = 0 := by rw [tone, map_zero, single_zero]

lemma tone_smul (r : 𝓡) : tone i (r • f) = r • tone i f := by
  unfold tone
  rw [ContinuousLinearMap.map_smul_of_tower, single_smul]

lemma tone_dc : tone 0 f = dc f := by rw [tone, neg_zero, demod_zero]; rfl

lemma star_tone : star (tone i f) = tone (-i) (star f) := by
  unfold tone
  rw [star_single, neg_neg, demod_star]

lemma tone_mul_tone : tone i f * tone j g = tone (i + j) (f * g) := by
  unfold tone
  rw [single_mul_single, neg_add, demod_mul]

lemma dc_mul_tone : dc f * tone i g = tone i (f * g) := by
  rw [← tone_dc, tone_mul_tone, zero_add]

/-! ### Operators -/

lemma dt_tone :
    dt (tone i f) = tone i (TrigonometricField.dt f - (cI * Label.ω i) • f) := by
  unfold tone
  simp only [demod_comm]
  rw [dt, pd_single, ← TrigonometricField.dt,
    TrigonometricField.dt_tenv, TrigonometricField.dt_zenv, map_neg,
    map_neg, mul_neg, neg_smul, ← sub_eq_add_neg, ← map_smul, ← map_sub]

lemma dz_tone :
    dz (tone i f) = tone i (TrigonometricField.dz f + (cI * Label.k i) • f) := by
  unfold tone
  simp only [demod_comm]
  rw [dz, pd_single, ← TrigonometricField.dz,
    TrigonometricField.dz_tenv, TrigonometricField.dz_zenv, map_neg,
    map_neg, mul_neg, neg_smul, sub_neg_eq_add]; rfl

lemma gz_tone :
    gz (tone i f) = if Label.m i = 0 then Label.cr i • tone i f else dz (tone i f) := by
  refine Pack.ext fun j => ?_
  rw [gz_apply]
  rcases eq_or_ne j i with rfl | h
  · split <;> rfl
  · split <;> split <;> simp [dz, Packet.pd_apply, tone_of_ne _ h]

lemma gz_dc : gz (dc f) = dc f := by
  rw [← tone_dc, gz_tone, map_zero, ite_eq_left rfl, Label.cr_zero, one_smul]

/-! ### Pairing opposite labels -/

variable (p q : Skt)

lemma both_add : both (p + q) = both p + both q := by
  rw [both, star_add, add_add_add_comm]; rfl

lemma both_sub : both (p - q) = both p - both q := by
  rw [both, both, both, star_sub, add_sub_add_comm]

lemma both_zero : both 0 = 0 := by rw [both, star_zero, add_zero]

lemma both_smul (r : 𝓡) : both (r • p) = r • both p := by
  rw [both, star_smul, star_trivial, ← smul_add]; rfl

lemma star_both : star (both p) = both p := by
  rw [both, star_add, star_star, add_comm]

lemma norm_both : ‖both p‖ ≤ ‖p‖ :=
  um_add le_rfl (norm_star p).le

lemma both_mul : both p * both q = both (p * q) + both (p * star q) := by
  rw [both, both, both, both, star_mul', star_mul', star_star,
    add_mul, mul_add, mul_add]
  abel

lemma mul_both (h : star p = p) : p * both q = both (p * q) := by
  rw [both, both, mul_add, star_mul', h]

lemma dt_both : dt (both p) = both (dt p) := by
  rw [both, dt, map_add, pd_star]; rfl

lemma dz_both : dz (both p) = both (dz p) := by
  rw [both, dz, map_add, pd_star]; rfl

lemma gz_both : gz (both p) = both (gz p) := by
  rw [both, map_add, gz_star]; rfl

lemma both_tone :
    both (tone i f) = tone i f + tone (-i) (star f) := by rw [both, star_tone]

lemma both_tone_of_ne (h : j ≠ i) (h' : j ≠ -i) : both (tone i f) j = 0 := by
  rw [both_tone, Pack.add_apply, tone_of_ne _ h, tone_of_ne _ h', add_zero]

lemma norm_tone_apply_le (x) : ‖tone i f j x‖ ≤ ‖f x‖ := by
  rcases eq_or_ne j i with rfl | h
  · rw [norm_tone_self]
  rw [tone_of_ne _ h, TrigonometricField.zero_apply, norm_zero]
  exact norm_nonneg _

lemma norm_both_tone (x) : ‖both (tone i f) j x‖ ≤ ‖f x‖ := by
  rw [both_tone, Pack.add_apply, TrigonometricField.add_apply]
  refine um_add (norm_tone_apply_le ..) ((norm_tone_apply_le ..).trans ?_)
  rw [TrigonometricField.star_apply, norm_star]

end

/-! ## Band support for packets -/

section

open Packet

/-- Selecting packet bands. We use this linear notation extensively for
the subspace of low (temporal) beats. -/
def band (p : Label → Prop) : Skt →L[𝓡] Skt := Pack.partL 𝓡 p

/-- The packet's label support is contained in the given band. -/
def On (p : Label → Prop) (f : Skt) : Prop :=
  ∀ i, ¬p i → f i = 0

variable (p : Label → Prop) (f : Skt)

lemma band_pos {i} (h : p i) : band p f i = f i := Pack.part_pos _ _ h

lemma band_neg {i} (h : ¬p i) : band p f i = 0 := Pack.part_neg _ _ h

lemma on_band : On p (band p f) := fun _ => band_neg _ _

lemma norm_band : ‖band p f‖ ≤ ‖f‖ := Pack.norm_part_le ..

lemma band_gz : band p (gz f) = gz (band p f) := (gz_part p f).symm

lemma band_da : band p (da f) = da (band p f) := (da_part ..).symm

variable {p f} {g : Skt} {q r : Label → Prop}

lemma On.eq (hf : On p f) : band p f = f := by
  refine Pack.ext fun i => ?_
  by_cases h : p i
  · exact band_pos _ _ h
  · rw [band_neg _ _ h, hf i h]

lemma On.disjoint (hf : On p f) (h : ∀ i, p i → ¬q i) : band q f = 0 := by
  refine Pack.ext fun i => ?_
  by_cases hi : q i
  · exact (band_pos _ _ hi).trans (hf i (fun hp => h i hp hi))
  · exact band_neg _ _ hi

lemma On.mono (hf : On p f) (h : ∀ i, p i → q i) : On q f :=
  fun i hi => hf i fun hp => hi (h i hp)

lemma On.add (hf : On p f) (hg : On p g) : On p (f + g) := by
  intro i hi
  rw [Pack.add_apply, hf i hi, hg i hi, add_zero]

lemma On.sub (hf : On p f) (hg : On p g) : On p (f - g) := by
  intro i hi
  rw [Pack.sub_apply, hf i hi, hg i hi, sub_zero]

lemma On.smul (hf : On p f) (c : 𝓡) : On p (c • f) := by
  intro i hi
  rw [Pack.smul_apply, hf i hi, smul_zero]

lemma On.sum {ι : Type*} (s : Finset ι) {f : ι → Skt} (hf : ∀ i ∈ s, On p (f i)) :
    On p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => On.add) (fun _ _ => rfl) hf

lemma On.star (hf : On p f) (h : ∀ i, p i → q (-i)) : On q (star f) := by
  intro i hi
  have hj : ¬p (-i) := fun hp => hi (neg_neg i ▸ h (-i) hp)
  rw [Pack.star_apply, hf _ hj, star_zero]

lemma On.both (hf : On p f) (h : ∀ i, p i → p (-i)) : On p (both f) :=
  hf.add (hf.star h)

lemma On.gz (hf : On p f) : On p (gz f) := by
  rw [← hf.eq, ← band_gz]
  exact on_band _ _

lemma On.mul (hf : On p f) (hg : On q g) (h : ∀ i j, p i → q j → r (i + j)) :
    On r (f * g) := by
  intro k hk
  apply Pack.mul_apply_eq_zero
  rintro i j rfl
  by_cases hi : p i
  · rw [hg j (fun hj => hk (h i j hi hj)), mul_zero]
  · rw [hf i hi, zero_mul]

lemma on_single {i} (h : p i) (u : TrigonometricField slab) : On p (Pack.single i u) := by
  intro j hj
  exact Pack.single_of_ne (fun e : j = i => hj (e ▸ h)) _

lemma On.dc (h : p 0) (u : TrigonometricField slab) : On p (dc u) := on_single h _

lemma On.tone {i} (h : p i) (u : TrigonometricField slab) : On p (tone i u) := on_single h _

abbrev lowPart := band Label.low

abbrev IsLow := On Label.low

lemma low_dc (u : TrigonometricField slab) : IsLow (dc u) := .dc (show Label.low 0 from rfl) _

lemma low_one : IsLow 1 := low_dc _

lemma IsLow.mul (hf : IsLow f) (hg : IsLow g) : IsLow (f * g) :=
  On.mul hf hg fun i j hi hj => by
    rw [Label.low, map_add, hi, hj, add_zero]

/-- Only a single temporal label present. -/
abbrev Grade (l : TL) := On (fun i => Label.tl i = l)

variable {k l : TL}

lemma Grade.mul (hf : Grade k f) (hg : Grade l g) : Grade (k + l) (f * g) :=
  On.mul hf hg fun i j hi hj => by rw [map_add, hi, hj]

lemma Grade.star (hf : Grade k f) : Grade (-k) (star f) :=
  On.star hf fun i hi => by rw [map_neg, hi]

lemma Grade.low_eq_zero (hf : Grade k f) (hk : k ≠ 0) : lowPart f = 0 :=
  hf.disjoint fun _ hi h0 => hk (hi.symm.trans h0)

lemma Grade.low_mul_star (hf : Grade k f) : IsLow (f * Star.star f) :=
  show Grade 0 _ from (add_neg_cancel k) ▸ hf.mul hf.star

lemma Grade.low_both (hf : Grade k f) (hk : k ≠ 0) : lowPart (both f) = 0 := by
  rw [both, map_add, hf.low_eq_zero hk, hf.star.low_eq_zero (neg_ne_zero.mpr hk), add_zero]

lemma Grade.cross (hf : Grade k f) (hg : Grade l g) (hne : k ≠ l) (hne' : k ≠ -l) :
    lowPart (both f * both g) = 0 := by
  rw [both_mul, map_add, (hf.mul hg).low_both (by rwa [Ne, add_eq_zero_iff_eq_neg]),
    (hf.mul hg.star).low_both (by rwa [← sub_eq_add_neg, sub_ne_zero]), add_zero]

lemma Grade.self (hf : Grade k f) (hne : k ≠ -k) :
    lowPart (both f * both f) = (2 : 𝓡) • (f * Star.star f) := by
  rw [both_mul, map_add, (hf.mul hf).low_both (by rwa [Ne, add_eq_zero_iff_eq_neg]),
    zero_add, both, star_mul, star_star, map_add, hf.low_mul_star.eq, two_smul]

lemma low_cross (hf : On Label.isD f) (hg : On Label.isK g) : lowPart (f * g) = 0 := by
  have hf' : On Label.isK (f * g) := hf.mul hg fun i j hi hj => by
    rw [Label.isK_iff, map_add, (Label.isD_iff.mp hi).1, zero_add]; exact hj
  exact hf'.disjoint fun _ hi => hi.not_low

end

end Rectification

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
