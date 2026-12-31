module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog

/-!
# Applying pulse guards

Use inputs F,G,Y,... already expanded for the *whole* pulse
(i.e., the actual guards will be at `α • F`, `β • G`, etc.).
The max criteria are thus read on F,G directly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

namespace Rates

section Coord

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private lemma ap_smul (s : ℝ≥0) (X : Anchor K) :
    s • Pole.anchor X = Pole.anchor (s • X) :=
  (map_smul Pole.anchor (s : ℝ) X).symm

private lemma pp_smul (s : ℝ≥0) (X : Pin) :
    s • Pole.pin K X = Pole.pin K (s • X) :=
  (map_smul (Pole.pin K) (s : ℝ) X).symm

private lemma aw_smul (s : ℝ≥0) (X : Anchor K) :
    Anchor.width (s • X) = s * Anchor.width X :=
  map_smul Anchor.width (s : ℝ) X

private lemma pw_smul (s : ℝ≥0) (X : Pin) :
    Pin.width (s • X) = s * Pin.width X :=
  map_smul Pin.width (s : ℝ) X

private lemma pin_scaled (s : ℝ≥0) (x : ℝ) (v : Place ℚ) :
    s • (x • Pin.base v) = ((s : ℝ) * x) • Pin.base v :=
  smul_smul (s : ℝ) x _

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.flipFee_add (A B : EdgeFee K) :
    flipFee (A + B) = flipFee A + flipFee B := by
  exact Prod.ext (Profile.dual_add ..) rfl

lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.flipFee_smul (s : ℝ≥0) (A : EdgeFee K) :
    flipFee (s • A) = s • flipFee A :=
  Prod.ext (Profile.dual_smul ..) rfl

@[simp] lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.flipFee_seam (F : Profile K) :
    flipFee ((F, 0) : EdgeFee K) = (F.dual, 0) := rfl

@[simp] lemma _root_.OAI.NumberTheory.Langlands.BlochKato.TP.flipFee_single (F : Profile K) (i : Bool) (p : Pole K) :
    flipFee ((F, Pi.single i p) : EdgeFee K) = (F.dual, Pi.single (!i) p) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  cases i <;> cases j <;> rfl

end Coord

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {A B C : EdgeFee K} {r r' : ℝ}

lemma Primitive.increase (h : R.Primitive A B C r) (hr : r ≤ r') : R.Primitive A B C r' := by
  cases h with
  | split a b c d e f g h => exact .split a b c d e f g (h.trans hr)
  | anchor a b c d h => exact .anchor a b c d (h.trans hr)
  | pin a b c d h => exact .pin a b c d (h.trans hr)
  | plateau a b c d h => exact .plateau a b c d (h.trans hr)

lemma Guard.increase (h : R.Guard A B C r) (hr : r ≤ r') : R.Guard A B C r' :=
  h.imp (fun g ↦ g.increase hr) (fun g ↦ g.increase hr)

omit [Group K] [GalCompact K] [Stabilizers K] [BorelSpace K] [SecondCountableTopology K]
  [HasContact K] in
private lemma apart_smul {F G : Profile K} (h : F ⊓ G = 0) (s t : ℝ≥0) :
    (s • F) ⊓ (t • G) = 0 := by
  ext x
  have he : min (F x) (G x) = 0 := congrArg (fun p : Profile K ↦ p x) h
  refine le_antisymm ?_ (Profile.nonneg_apply ..)
  rcases le_total (F x) (G x) with hf | hg
  · refine inf_le_of_left_le ?_
    rw [min_eq_left hf] at he
    simp [he]
  · refine inf_le_of_right_le ?_
    rw [min_eq_right hg] at he
    simp [he]

lemma Primitive.smul (h : R.Primitive A B C r) (s : ℝ≥0) :
    R.Primitive (s • A) (s • B) (s • C) (s * r) := by
  have hs : 0 ≤ s := by simp
  cases h with
  | split hp hf hg hd hy hu hc hr =>
    simp only [Prod.smul_mk, smul_add, smul_zero, ← Pi.single_smul, pp_smul]
    have hc' := hc.smul s
    simp only [smul_add] at hc'
    refine .split (hp.smul s) (hf.smul s) (hg.smul s) (apart_smul hd s s)
      (smul_nonneg hs hy) (hu.smul s) hc' ?_
    rw [pw_smul, ← mul_add]
    exact mul_le_mul_of_nonneg_left hr s.coe_nonneg
  | anchor hy hx hu hc hr =>
    simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, ap_smul]
    refine .anchor (smul_nonneg hs hy) (smul_nonneg hs hx) (hu.smul s) (hc.smul s) ?_
    rw [aw_smul, aw_smul, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hr s.coe_nonneg
  | pin hy hx hu hc hr =>
    simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, pp_smul]
    refine .pin (smul_nonneg hs hy) (smul_nonneg hs hx) (hu.smul s) (hc.smul s) ?_
    rw [pw_smul, pw_smul, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hr s.coe_nonneg
  | plateau hx hy hu hc hr =>
    simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, pp_smul, pin_scaled]
    refine .plateau (mul_nonneg s.coe_nonneg hx) (mul_nonneg s.coe_nonneg hy)
      (hu.smul s) (hc.smul s) ?_
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left hr s.coe_nonneg

lemma Guard.smul (h : R.Guard A B C r) (s : ℝ≥0) :
    R.Guard (s • A) (s • B) (s • C) (s * r) := by
  simp only [Guard, flipFee_smul]
  exact h.imp (fun g ↦ g.smul s) (fun g ↦ g.smul s)

lemma pulse_increase (h : R.catalog.PulseGuard A B C r) (hr : r ≤ r') :
    R.catalog.PulseGuard A B C r' := by
  obtain ⟨_, _, _, _, _, ho, hu, hv, hc, hab, rfl, rfl, h⟩ := h
  exact ⟨_, _, _, _, _, ho, hu, hv, hc, hab, rfl, rfl, fun s t e ↦
    Guard.increase (h s t e) hr⟩

lemma effective_flip (h : R.catalog.Effective A) : R.catalog.Effective (flipFee A) :=
  ⟨Gentle.dual h.1, fun i ↦ h.2 (!i)⟩

lemma pulse_flip (h : R.catalog.PulseGuard A B C r) :
    R.catalog.PulseGuard (flipFee A) (flipFee B) (flipFee C) r := by
  obtain ⟨_, _, _, _, _, ho, hu, hv, hc, hab, rfl, rfl, h⟩ := h
  simp only [flipFee_add, flipFee_smul]
  refine ⟨_, _, _, _, _, effective_flip ho, effective_flip hu, effective_flip hv,
    effective_flip hc, hab, rfl, rfl, fun s t e ↦ ?_⟩
  simpa only [flipFee_add, flipFee_smul] using! Guard.flip (h s t e)

variable {P F G : Profile K} {c : ℝ} {α β : ℝ≥0}

lemma pulse_split {Y : Pin} (hαβ : α + β = 1)
    (hp : Gentle P) (hf : Gentle F) (hg : Gentle G) (hd : F ⊓ G = 0)
    (hy : 0 ≤ Y) (hu : Shield F G Y)
    (hc : ∀ s t : ℝ≥0, s + t = 1 → R.Rated (P + s • F + t • G) c)
    (hr : c + Pin.width Y ≤ r) :
    R.catalog.PulseGuard (P + α • F, 0) (P + β • G, 0)
      (P, Pi.single true (Pole.pin K Y)) r := by
  refine ⟨(P,0), (F,0), (G,0), _, _, ⟨hp, le_rfl⟩, ⟨hf, le_rfl⟩, ⟨hg, le_rfl⟩, ⟨hp, ?_⟩,
    hαβ, ?_, ?_, fun s t h ↦ ?_⟩
  · simpa [Pi.single_nonneg] using hy
  · simp
  · simp
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
    (Primitive.split hp (hf.smul s) (hg.smul t) (apart_smul hd s t)
      hy (hu.seal h) (hc _ _ h) hr).toCatalog

lemma pulse_split_bound {Y : Pin} {q : LieQuotient K} {A H H' L : ℝ}
    (hαβ : α + β = 1)
    (hp : Bound q A H L P) (hf : Bound q A H' L F) (hg : Bound q A H' L G)
    (hd : F ⊓ G = 0) (hy : 0 ≤ Y) (hu : Shield F G Y)
    (hr : R.toll q A (H + H') L + Pin.width Y ≤ r) :
    R.catalog.PulseGuard (P + α • F, 0) (P + β • G, 0)
      (P, Pi.single true (Pole.pin K Y)) r := by
  refine pulse_split hαβ hp.gentle hf.gentle hg.gentle hd hy hu (fun s t h ↦ ?_) hr
  rw [add_assoc]
  have g := (hf.smul s).add (hg.smul t)
  rw [← add_mul, ← NNReal.coe_add, h, NNReal.coe_one, one_mul] at g
  exact (hp.add g).rated R

private lemma pulse_direct (hab : α + β = 1)
    (ha : R.catalog.Effective A) (hb : R.catalog.Effective B) (hc : R.catalog.Effective C)
    (hg : ∀ s t : ℝ≥0, s + t = 1 → s ≤ 1 → t ≤ 1 → R.Primitive (s • A) (t • B) C r) :
    R.catalog.PulseGuard (α • A) (β • B) C r := by
  refine ⟨0, _, _, _, _, ⟨Gentle.zero, le_rfl⟩, ha, hb, hc, hab, (zero_add _).symm,
    (zero_add _).symm, fun s t h ↦ ?_⟩
  rw [zero_add, zero_add]
  exact (hg s t h (by rw [← h]; simp) (by rw [← h]; simp)).toCatalog

lemma pulse_anchor {Y X : Anchor K} (hαβ : α + β = 1)
    (hy : 0 ≤ Y) (hx : 0 ≤ X) (hu : MaxCover F Y X)
    (hc : R.Rated F c) (hr : c + Anchor.width X + Anchor.width Y ≤ r) :
    R.catalog.PulseGuard (α • F, 0)
      (0, Pi.single true (Pole.anchor (β • Y)))
      (0, Pi.single false (Pole.anchor X)) r := by
  let A' : EdgeFee K := (F, 0)
  let B' : EdgeFee K := (0, Pi.single true (Pole.anchor Y))
  rw [← ap_smul, Pi.single_smul]
  have ha : (α • F, 0) = α • A' := by simp [A']
  have hb : (0, β • Pi.single true (Pole.anchor Y)) = β • B' := by simp [B']
  rw [ha, hb]
  refine pulse_direct hαβ ⟨hc.gentle, le_rfl⟩ ⟨Gentle.zero, ?_⟩ ⟨Gentle.zero, ?_⟩
    (fun s t h hs ht ↦ ?_)
  · simpa [B', Pi.single_nonneg] using hy
  · simpa [Pi.single_nonneg] using hx
  simp only [A', B', Prod.smul_mk, smul_zero, ← Pi.single_smul, ap_smul]
  refine .anchor (smul_nonneg (by simp) hy) hx (hu.cover h) (hc.smul_le_one hs) ?_
  rw [aw_smul]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (Anchor.width_nonneg hy) ht)).trans hr

lemma pulse_pin {Y X : Pin} (hαβ : α + β = 1)
    (hy : 0 ≤ Y) (hx : 0 ≤ X) (hu : ConeSpray F Y X)
    (hc : R.Rated F c) (hr : c + Pin.width X + Pin.width Y ≤ r) :
    R.catalog.PulseGuard (α • F, 0)
      (0, Pi.single true (Pole.pin K (β • Y)))
      (0, Pi.single false (Pole.pin K X)) r := by
  let A' : EdgeFee K := (F, 0)
  let B' : EdgeFee K := (0, Pi.single true (Pole.pin K Y))
  rw [← pp_smul, Pi.single_smul]
  have ha : (α • F, 0) = α • A' := by simp [A']
  have hb : (0, β • Pi.single true (Pole.pin K Y)) = β • B' := by simp [B']
  rw [ha, hb]
  refine pulse_direct hαβ ⟨hc.gentle, le_rfl⟩ ⟨Gentle.zero, ?_⟩ ⟨Gentle.zero, ?_⟩
    (fun s t h hs ht ↦ ?_)
  · simpa [B', Pi.single_nonneg] using hy
  · simpa [Pi.single_nonneg] using hx
  simp only [A', B', Prod.smul_mk, smul_zero, ← Pi.single_smul, pp_smul]
  refine .pin (smul_nonneg (by simp) hy) hx (hu h) (hc.smul_le_one hs) ?_
  rw [pw_smul]
  exact (add_le_add le_rfl (mul_le_of_le_one_left (Pin.width_nonneg hy) ht)).trans hr

lemma pulse_plateau {v : Place ℚ} {x y : ℝ} (hαβ : α + β = 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : MaxPlateau F v x y) (hc : R.Rated F c) (hr : c+x+y ≤ r) :
    R.catalog.PulseGuard
      (0, Pi.single false (Pole.pin K ((α * x) • Pin.base v)))
      (0, Pi.single true (Pole.pin K ((β * y) • Pin.base v)))
      (F, 0) r := by
  let fee (i : Bool) (a : ℝ) : EdgeFee K := (0, Pi.single i (Pole.pin K (a • Pin.base v)))
  have eq (i : Bool) (a : ℝ) (s : ℝ≥0) : s • fee i a = fee i (s * a) := by
    simp only [fee, Prod.smul_mk, smul_zero, ← Pi.single_smul, pp_smul, pin_scaled]
  have eff (i) {a} (ha : 0 ≤ a) : R.catalog.Effective (fee i a) :=
    ⟨Gentle.zero, by simpa only [fee, Pi.single_nonneg, Pole.pin_nonneg] using smul_nonneg ha (Pin.base_nonneg v)⟩
  change R.catalog.PulseGuard (fee ..) (fee ..) _ _
  rw [← eq, ← eq]
  refine pulse_direct hαβ (eff _ hx) (eff _ hy) ⟨hc.gentle, le_rfl⟩
    (fun s t h hs ht ↦ ?_)
  rw [eq, eq]
  exact .plateau (by positivity) (by positivity) (hu.plateau h) hc <|
    (add_le_add (add_le_add le_rfl (mul_le_of_le_one_left hx hs))
      (mul_le_of_le_one_left hy ht)).trans hr

end Rates

end OAI.NumberTheory.Langlands.BlochKato.TP
