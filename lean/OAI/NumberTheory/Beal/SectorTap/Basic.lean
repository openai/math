module
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

public import OAI.NumberTheory.Beal.SectorTap.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.World

open Cone Filter NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {K : Type} [Field K]
variable {c : Cut} {d e : ℝ} {m n : ℕ}
variable {x y : W.Val (fun _ => 𝓞 K)}

theorem hasTapMod_const (W : World L) (c : Cut) (d : ℝ) (m : ℕ) (x : ι → 𝓞 K) :
    W.HasTapMod c d m (fun i _ => x i) where
  typed := typed_const ..
  floor := at_const ..
  send _ _ := has_const ..

@[simp] theorem hasTapMod_zero : W.HasTapMod c d m (0 : W.Val (fun _ => 𝓞 K)) :=
  hasTapMod_const _ _ _ _ 0

theorem HasTapMod.congr (hx : W.HasTapMod c d m x) (h : ∀ᶠ i in u, x i = y i) :
    W.HasTapMod c d m y where
  typed := hx.typed.congr h
  floor := hx.floor.congr h
  send φ hφ := (hx.send φ hφ).congr <| h.mono fun _ hi => by simp [hi]

theorem HasTapMod.mono (hx : W.HasTapMod c d m x) (h : e ≤ d) :
    W.HasTapMod c e m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := (hx.send φ hφ).mono <| Probe.mask_mono c.le (by simp [h])

theorem HasTapMod.dvd (hx : W.HasTapMod c d m x) (h : n ∣ m) :
    W.HasTapMod c d n x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := hx.send φ <| by
    obtain ⟨k, rfl⟩ := h
    intro i z
    rw [mul_smul, hφ]

theorem HasTapMod.send_exact {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    (hx : W.HasTapMod c d 0 x) (φ : ∀ i, 𝓞 K →+ G i) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => φ i (x i w)) :=
  hx.send φ (by simp)

theorem HasTapMod.add (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x + y) where
  typed := hx.typed.add hy.typed
  floor := hx.floor.add hy.floor
  send φ hφ := by
    simp only [Pi.add_apply, map_add]
    exact (hx.send φ hφ).add (hy.send φ hφ)

theorem HasTapMod.map {K' : Type} [Field K']
    (hx : W.HasTapMod c d m x) (f : ι → (𝓞 K →+ 𝓞 K')) :
    W.HasTapMod c d m (fun i w => f i (x i w)) where
  typed := hx.typed.map _
  floor := hx.floor.map _
  send φ hφ := hx.send (fun i => (φ i).comp (f i)) (by
    intro i z
    rw [AddMonoidHom.comp_apply, map_nsmul, hφ])

theorem HasTapMod.neg (hx : W.HasTapMod c d m x) :
    W.HasTapMod c d m (-x) :=
  hx.map fun _ => -AddMonoidHom.id _

theorem HasTapMod.sub (hx : W.HasTapMod c d m x) (hy : W.HasTapMod c d m y) :
    W.HasTapMod c d m (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem HasTapMod.mul_left (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => a * x i w) :=
  hx.map fun _ => AddMonoidHom.mulLeft a

theorem HasTapMod.mul_right (hx : W.HasTapMod c d m x) (a : 𝓞 K) :
    W.HasTapMod c d m (fun i w => x i w * a) :=
  hx.map fun _ => AddMonoidHom.mulRight a

theorem hasTapMod_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj hs =>
    rw [Finset.sum_insert hj]
    exact (h j (by simp)).add <| hs (fun k hk => h k (by simp [hk]))

theorem hasTapMod_pointwise_sum {κ : Type*} {x : κ → W.Val (fun _ => 𝓞 K)} {s : Finset κ}
    (h : ∀ j ∈ s, W.HasTapMod c d m (x j)) :
    W.HasTapMod c d m (fun i w => ∑ j ∈ s, x j i w) := by
  simpa only [← Finset.sum_apply] using hasTapMod_sum h

/-- Masked homomorphism readings are ordered by kernels. -/
theorem has_mask_of_ker_le
    {X G H : ι → Type} [∀ i, AddGroup (X i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (H i)] [∀ i, AddCommGroup (H i)]
    {I J : Sector} (hle : J ≤ I) {a b : Plane} {x : W.Val X}
    (p : ∀ i, X i →+ G i) (q : ∀ i, X i →+ H i)
    (h : ∀ i z, p i z = 0 → q i z = 0)
    (hp : W.Has (Probe.mask (I := I) J a b) (fun i w => p i (x i w))) :
    W.Has (Probe.mask (I := I) J a b) (fun i w => q i (x i w)) := by
  have hr : W.Has (Probe.mask (I := I) J a b) (fun i w => (p i).rangeRestrict (x i w)) :=
    has_mask_of_injective hle (fun i => (p i).range.subtype)
      (.of_forall fun _ => Subtype.val_injective) hp
  let f (i : ι) : (p i).range →+ H i :=
    (p i).rangeRestrict.liftOfSurjective (p i).rangeRestrict_surjective
      ⟨q i, fun z hz => h i z <| congrArg Subtype.val hz⟩
  refine (hr.mask_map hle f).congr <| .of_forall fun i => funext fun _ => ?_
  exact AddMonoidHom.liftOfRightInverse_comp_apply ..

/-- Exact sector taps allow division by any nonzero scalar.
To recover a finite image, choose an auxiliary quotient in which the scaled
residue distinguishes that image. -/
theorem HasTapMod.of_mul [NumberField K] {a : 𝓞 K}
    (hx : W.HasTapMod c d 0 (fun i w => a * x i w)) (ha : a ≠ 0) :
    W.HasTapMod c d 0 x where
  typed := hx.typed.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  floor := hx.floor.of_factors <| .of_forall fun _ _ _ => mul_left_cancel₀ ha
  send {G} _ _ φ _ := by
    let p (i : ι) := Ideal.span {a * Nat.card (G i)}
    have (i : ι) : Finite (𝓞 K ⧸ p i) :=
      Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p, ha, Nat.card_pos.ne'])
    let q (i : ι) := (Ideal.Quotient.mk (p i)).toAddMonoidHom
    refine has_mask_of_ker_le c.le
      (fun i => (q i).comp (AddMonoidHom.mulLeft a)) φ ?_ (hx.send_exact q)
    intro i z hz
    have : a * Nat.card (G i) ∣ a * z :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left ha).mp this
    rw [← nsmul_eq_mul, map_nsmul, card_nsmul_eq_zero']

section

variable [NumberField K] [NeZero m]

theorem HasTapMod.send_mod (hx : W.HasTapMod c d m x) :
    W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) :=
  hx.send (fun _ => (modO m).toAddMonoidHom) (by simp)

theorem hasTapMod_iff_mod (ht : W.Typed c.I x) (hf : W.At 0 x) :
    W.HasTapMod c d m x ↔
      W.Has (Probe.mask (I := c.I) c.J 0 (up d)) (fun i w => modO m (x i w)) := by
  refine ⟨HasTapMod.send_mod, fun h => ⟨ht, hf, fun φ hφ =>
    has_mask_of_ker_le c.le (fun _ => (modO m).toAddMonoidHom) φ ?_ h⟩⟩
  intro i z hz
  obtain ⟨t, rfl⟩ := modO_eq_zero.mp hz
  rw [← nsmul_eq_mul, hφ]

end

theorem hasTapMod_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {a : Plane} (ha : W.At a x) (hd : ∀ r ∈ c.J, d ≤ temp r a) :
    W.HasTapMod c d m x where
  typed := ht
  floor := hf
  send φ _ := by
    have htx := ht.map fun i => φ i
    refine (has_sup.mpr ⟨has_tap.mpr ⟨htx, hf.map _⟩,
      has_tap.mpr ⟨htx, ha.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff c.le le_sup_left, Probe.res_sup _ _ c.le,
      Probe.res_tap a c.le]
    exact le_sup_of_le_right (Probe.tap_mono (by simpa))

theorem hasTapMod_of_nonpos (ht : W.Typed c.I x) (hf : W.At 0 x) (hd : d ≤ 0) :
    W.HasTapMod c d m x :=
  hasTapMod_of_at ht hf hf (by simp [hd])

theorem at_of_mask
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane}
    (h : J ≤ I) (ht : W.Typed J x)
    (hx : W.Has (Probe.mask (I := I) J a b) x) :
    W.At b x := by
  have hr := (has_res h).mpr ⟨ht, hx⟩
  rw [Probe.res_mask _ _ h] at hr
  exact (has_tap.mp hr).2

theorem HasTapMod.at_mod [NumberField K] [NeZero m]
    (hx : W.HasTapMod c d m x) (ht : W.Typed c.J x) :
    W.At (up d) (fun i w => modO m (x i w)) :=
  at_of_mask c.le (ht.map _) hx.send_mod

/-- Changing the exterior tap of a focus when the new tap is known. -/
theorem Has.change_focus
    {G : ι → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : W.Val G} {I J : Sector} {a b : Plane} {P : Probe L J G}
    (hx : W.Has (P.focus I a) x) (h : J ≤ I) (hb : W.At b x) :
    W.Has (P.focus I b) x := by
  refine (has_sup.mpr ⟨hx, has_tap.mpr ⟨hx.typed, hb⟩⟩).mono ?_
  rw [Probe.focus_le_iff h le_sup_right, Probe.res_sup _ _ h, Probe.res_focus _ _ h]
  exact le_sup_left

/-- Moving the floor. -/
theorem HasTapMod.shift {t : ℝ}
    (hx : W.HasTapMod c d m x) (hf : W.At (-up t) x) :
    (W.shift (up t)).HasTapMod c (d+t) m x where
  typed := shift_typed.mpr hx.typed
  floor := shift_at.mpr (by simpa)
  send φ hφ := by
    have h := (has_shift (a := up t)).mpr (hx.send φ hφ)
    rw [Probe.shift_mask _ _ _ c.le] at h
    rw [up_add]
    exact h.change_focus c.le (shift_at.mpr (by simpa using hf.map fun i => φ i))

theorem shift_hasTapMod {t : ℝ} (ht : 0 ≤ t) :
    (W.shift (-up t)).HasTapMod c d m x ↔
      W.At (up t) x ∧ W.HasTapMod c (d+t) m x := by
  constructor
  · intro h
    refine ⟨by simpa [shift_at] using h.floor, ?_⟩
    have h2 := h.shift (t := t) (h.floor.cool (by simp [ht]))
    rwa [shift_shift, neg_add_cancel, shift_zero] at h2
  · rintro ⟨hf, h⟩
    have h2 := h.shift (t := -t) (by simpa [up_neg])
    rwa [up_neg, add_neg_cancel_right] at h2

/-- Narrowing the testing sector. -/
theorem HasTapMod.subtest (hx : W.HasTapMod c d m x) {J : Sector} (hJ : J ≤ c.J) :
    W.HasTapMod ⟨c.I, J, hJ.trans c.le⟩ d m x where
  typed := hx.typed
  floor := hx.floor
  send φ hφ := by
    change W.Has (Probe.mask (I := c.I) J 0 (up d)) _
    have h := hx.send φ hφ
    refine (has_sup.mpr ⟨h, has_tap.mpr ⟨h.typed, hx.floor.map _⟩⟩).mono ?_
    rw [Probe.mask, Probe.focus_le_iff (hJ.trans c.le) le_sup_right,
      Probe.res_sup _ _ (hJ.trans c.le)]
    refine le_sup_of_le_left ?_
    rw [← Probe.res_res _ c.le hJ, Probe.res_mask _ _ c.le, Probe.res_tap _ hJ]

private theorem hasTapMod_widen_iff {I : Sector}
    (h : c.I ≤ I) (ht : W.Typed c.I x) :
    W.HasTapMod ⟨I, c.J, c.le.trans h⟩ d m x ↔ W.HasTapMod c d m x := by
  constructor
  · intro hx
    refine ⟨ht, hx.floor, fun φ hφ => ?_⟩
    rw [Probe.mask, ← Probe.res_focus_mid _ _ h c.le, has_res h]
    exact ⟨ht.map _, hx.send φ hφ⟩
  · intro hx
    refine ⟨ht.mono h, hx.floor, fun φ hφ => ?_⟩
    refine ((has_res h).mp ?_).2
    change W.Has ((Probe.mask (I := I) c.J 0 (up d)).res c.I) _
    rw [Probe.mask, Probe.res_focus_mid _ _ h c.le]
    exact hx.send φ hφ

/-- Changing either sector, if typing is preserved and testing decreases. -/
theorem HasTapMod.change (hx : W.HasTapMod c d m x)
    {c' : Cut} (ht : W.Typed c'.I x) (hJ : c'.J ≤ c.J) :
    W.HasTapMod c' d m x := by
  rw [← hasTapMod_widen_iff (I := c.I ⊔ c'.I) le_sup_right ht]
  exact (hasTapMod_widen_iff le_sup_left (hx.subtest hJ).typed).mpr (hx.subtest hJ)

section

variable [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {z : W.Val (fun _ => X)} {f : X → 𝓞 K}

theorem sees_tapMod_ne_zero [NeZero m] (hf : A.Typed c.I f) :
    W.Sees (Read.tapMod (A := A) c d m f) z ↔
      W.Assigns (fun _ => A) z ∧ W.HasTapMod c d m (fun i w => f (z i w)) := by
  rw [Read.tapMod_ne_zero, sees_read (by exact .of_forall fun _ => hf.post _)]
  refine and_congr_right fun hz => ?_
  rw [hasTapMod_iff_mod (hz.typed (.of_forall fun _ => hf)) (hz.zero.map _)]

theorem sees_tapMod_of (hf : A.Typed c.I f)
    (hz : W.Assigns (fun _ => A) z) (h : W.HasTapMod c d m (fun i w => f (z i w))) :
    W.Sees (Read.tapMod (A := A) c d m f) z := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Read.tapMod_exact, sees_read (by exact .of_forall fun _ => hf.post _)]
    exact ⟨hz, h.send_exact fun i => (modO (SectorTap.seq u i)).toAddMonoidHom⟩
  · have : NeZero m := ⟨hm⟩
    exact (sees_tapMod_ne_zero hf).mpr ⟨hz, h⟩

end

end OAI.NumberTheory.Beal.ProbeCalculus.World
