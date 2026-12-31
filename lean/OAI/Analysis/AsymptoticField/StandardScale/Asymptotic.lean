module

public import OAI.Analysis.AsymptoticField.StandardScale.Calculus
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift

/-!
# Asymptotic realization

On an open-representable domain, a sequence of regular maps can have increments
of order δ^n (δ infinitesimal, measuring ordinary magnitudes in all derivatives).
Then it has a regular asymptotic limit: a single map differing from term n by the
same order δ^n. We may also preserve identities common to the sequence.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace StandardScale
open Set Filter

variable [Scale]
variable {X X₀ : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model X (fun _ => X₀)] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [ModelNorm X (fun _ => X₀)]
variable {Y Y₀ : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  [Model Y (fun _ => Y₀)] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [ModelNorm Y (fun _ => Y₀)]

open scoped ContDiff FastNormed FastCol FastAv

namespace Asymptotic

variable {S : Set X}

/-- Differences measured after differentiating each function (works with arbitrary
domains). -/
def Close (S : Set X) (d : 𝓡) (f g : X → Y) : Prop :=
  ∀ x ∈ S, ∀ ds, (∀ z ∈ ds, Limited z) →
    cmag (cds S ds f x - cds S ds g x) ≼ₐ d

variable {f g h : X → Y} {a b : 𝓡}

section
omit [NormedSpace ℝ X₀] [ModelNorm X (fun _ => X₀)]

theorem Close.refl : Close S a f f := fun _ _ _ _ => by
  rw [sub_self, cmag_zero]
  exact VScale.arch.zero _

theorem Close.trans (h₁ : Close S a f g) (h₂ : Close S a g h) : Close S a f h := by
  intro x hx ds hds
  have h₃ := h₁ x hx ds hds
  have h₄ := h₂ x hx ds hds
  rw [← sub_add_sub_cancel _ (cds S ds g x)]
  exact VScale.le.cadd (v := .arch) h₃ h₄

omit [NormedSpace ℝ Y₀] [ModelNorm Y (fun _ => Y₀)] in
theorem Close.mono (h₁ : Close S a f g) (hab : a ≼ₐ b) : Close S b f g :=
  fun x hx ds hds => VScale.le.trans (v := .arch) (h₁ x hx ds hds) hab

end

/-- A raw difference bound on representative derivatives, tested at all limited
directions. This is NClosed by openness of the tests (both domain and directions).
It's sandwiched between two Close conditions (at a strictly smaller scale,
and at the scale represented by d). -/
private def Raw (S : Set X) (d : ℕ → ℝ) (p q : ℕ → X₀ → Y₀) : Prop :=
  ∀ k x, Reps (S ×ˢ {u : Fin k → X | Limited u}) x → Ev i,
    ‖iteratedFDeriv ℝ k (p i) (x i).1 (x i).2 - iteratedFDeriv ℝ k (q i) (x i).1 (x i).2‖ ≤ d i

variable {d : ℕ → ℝ} {p q : ℕ → X₀ → Y₀}

private theorem raw_of_close (hf : SMRepOn p f S) (hg : SMRepOn q g S)
    (hu : UniqueDiffOn 𝓡 S) (hd : Represents d b) (hb : 0 < b) (hab : a ≺ₐ b)
    (hc : Close S a f g) : Raw S d p q := by
  rintro k x ⟨⟨z, v⟩, ⟨hz, hl⟩, hx⟩
  have hm := hc z hz (List.ofFn v) (by simpa using limited_pi.mp hl)
  exact ((((hf.cds hu hx.snd).repOn hz hx.fst).sub
    ((hg.cds hu hx.snd).repOn hz hx.fst)).cmag.lt hd
    (lt_of_not_ge fun h => hab ((VScale.arch.of_le hb.le h).trans hm))).mono fun _ h => h.le

private theorem close_of_raw (hf : SMRepOn p f S) (hg : SMRepOn q g S)
    (hu : UniqueDiffOn 𝓡 S) (hd : Represents d b) (hc : Raw S d p q) :
    Close S b f g := by
  intro z hz ds hl
  obtain ⟨x, hx⟩ := exists_represents z
  obtain ⟨u, hv⟩ := exists_represents ds.get
  have hd' := limited_pi.mpr (fun j => hl _ (List.get_mem ds j))
  rw [← ds.ofFn_get]
  exact VScale.arch.of_le (cmag_nonneg _) <|
    (((hf.cds hu hv).repOn hz hx).sub ((hg.cds hu hv).repOn hz hx)).cmag.le hd
      (hc _ (fun i => (x i, u i)) ⟨(z, ds.get), ⟨hz, hd'⟩, hx.prod hv⟩)

-- Test on a fixed basis: if q is tame, Raw gives tameness of p too.
private theorem tame_of_raw [FiniteDimensional ℝ X₀] (hg : TameOn q S)
    (hp : Ev i, ContDiff ℝ ∞ (p i)) (hd : PolyGrowth d) (hc : Raw S d p q) :
    TameOn p S := by
  intro x z hz hx
  constructor
  · exact fun k => hp.mono fun _ h => h.contDiffAt.of_le (by exact_mod_cast le_top (a := (k : ℕ∞)))
  intro k
  let P i := iteratedFDeriv ℝ k (p i) (x i)
  let Q i := iteratedFDeriv ℝ k (q i) (x i)
  have h : PolyGrowth (P-Q) := PolyGrowth.cml_of_basis (Module.finBasis ℝ X₀) (fun w => by
    let u := Module.finBasis ℝ X₀ ∘ w
    exact hd.mono ((hc k (fun i => (x i, u))
      ⟨(z, sfixed (Fin k → X) u), ⟨hz, limited_sfixed (X := Fin k → X) u⟩,
        hx.prod (represents_sfixed _ u)⟩).mono
      fun _ h => h.trans (le_abs_self _)))
  change PolyGrowth P
  exact sub_add_cancel P Q ▸ h.add ((hg hz hx).poly k)

private theorem closed_raw [FiniteDimensional ℝ X₀] (hs : OpenRep S) (d : ℕ → ℝ) (q : ℕ → X₀ → Y₀) :
    NClosed (fun p => Raw S d p q) := by
  unfold Raw
  refine NClosed.forall_countable fun k => ?_
  apply NClosed.forall_seq
  exact ((hs.prod (aopen_limited.openRep fun _ => id)).nOpen.comp
    (fun _ (z : (X₀ → Y₀) × X₀ × (Fin k → X₀)) => z.2)).imp
    (NClosed.ev (fun i (z : (X₀ → Y₀) × X₀ × (Fin k → X₀)) =>
      ‖iteratedFDeriv ℝ k z.1 z.2.1 z.2.2 - iteratedFDeriv ℝ k (q i) z.2.1 z.2.2‖ ≤ d i))

/-- A condition expressible as closed constraints on smooth representatives. -/
def Closed (S : Set X) (P : (X → Y) → Prop) : Prop :=
  ∃ R : (ℕ → X₀ → Y₀) → Prop, NClosed R ∧
    ∀ {p f}, SMRepOn p f S → (R p ↔ P f)

/-- Realize an asymptotic limit up to all orders, preserving closed constraints. -/
theorem realize [FiniteDimensional ℝ X₀] [CompleteSpace Y₀]
    (hs : OpenRep S) {δ : 𝓡} (hd : 0 < δ) (hd' : δ ≺ₐ 1)
    {P : (X → Y) → Prop} (hc : Closed S P)
    {f : ℕ → X → Y} (hr : ∀ n, RegularOn (f n) S) (hp : ∀ n, P (f n))
    (hf : ∀ n, Close S (δ^n) (f (n+1)) (f n)) :
    ∃ g, RegularOn g S ∧ P g ∧ ∀ n, Close S (δ^n) g (f n) := by
  have hu := hs.isOpen.uniqueDiffOn (𝕜 := 𝓡)
  obtain ⟨R, hR, hiff⟩ := hc
  choose q hq hq' using fun n => RegOn.exists_sMRepOn (hr n) hs
  choose d hrep using fun n : ℕ => exists_represents (δ^n)
  have step (n : ℕ) : δ^(n+1) ≺ₐ δ^n := by
    intro h
    have hm := (VScale.arch.refl (δ^n)⁻¹).mul h
    rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hm
    exact hd' hm
  have cmp (n m : ℕ) (h : n ≤ m) : Close S (δ^n) (f m) (f n) := by
    induction h using Nat.decreasingInduction with
    | self => exact .refl
    | of_succ _ _ ih =>
      exact (ih.mono ((VScale.arch.total _ _).resolve_right (step _))).trans (hf _)
  -- Saturate Raw with differences to term (n+1) bounded at scale n.
  -- Each later term meets the requirement since successive scales are strictly smaller.
  have sat (n) := hR.and ((NClosed.ev (fun _ p => ContDiff ℝ ∞ p)).and
    (closed_raw hs (d n) (q (n+1))))
  obtain ⟨p, h⟩ := saturation sat (by
    intro m
    refine ⟨q (m+1), fun n hn => ⟨(hiff (hq _)).mpr (hp _), Eventually.of_forall (hq' _), ?_⟩⟩
    exact raw_of_close (hq _) (hq _) hu (hrep n) (pow_pos hd n) (step n)
      (cmp _ _ (Nat.succ_le_succ hn)))
  have ht := tame_of_raw (hq _).tameOn (h 0).2.1 (hrep 0).poly (h 0).2.2
  obtain ⟨g, hg⟩ := ht.exists_sMRepOn Y
  exact ⟨g, hg.regOn, (hiff hg).mp (h 0).1, fun n =>
    (close_of_raw hg (hq _) hu (hrep n) (h n).2.2).trans (hf n)⟩

namespace Closed

omit [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => X₀)]

section
omit [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => Y₀)]
variable {P Q : (X → Y) → Prop}

theorem const (r : Prop) : Closed S (fun _ : X → Y => r) :=
  ⟨_, NClosed.const r, fun _ => Iff.rfl⟩

theorem and (hp : Closed S P) (hq : Closed S Q) : Closed S (fun f => P f ∧ Q f) := by
  obtain ⟨_, hr, h⟩ := hp
  obtain ⟨_, hr', h'⟩ := hq
  exact ⟨_, hr.and hr', fun hf => and_congr (h hf) (h' hf)⟩

end

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable {T : Set Z}

theorem test (ht : OpenRep T) {F : (X → Y) → Z → Y}
    (r : ∀ i, (X₀ → Y₀) → Z₀ i → Y₀)
    (hr : ∀ {p f}, SMRepOn p f S → RepOn (fun i => r i (p i)) (F f) T) :
    Closed S (fun f => ∀ z ∈ T, F f z = 0) := by
  refine ⟨fun p => ∀ x, Reps T x → Rapid (fun i => r i (p i) (x i)), ?_, ?_⟩
  · apply NClosed.forall_seq
    exact (ht.nOpen.comp (fun _ => Prod.snd)).imp
      (LocalSeq.of (fun i (w : (X₀ → Y₀) × Z₀ i) => r i w.1 w.2)).closed_rapid
  intro p f hf
  constructor
  · intro h z hz
    obtain ⟨x, hx⟩ := exists_represents z
    exact (hr hf hz hx).zero_iff.mpr (h x ⟨z, hz, hx⟩)
  · rintro h x ⟨z, hz, hx⟩
    exact (hr hf hz hx).zero_iff.mp (h z hz)

theorem vanishing (ht : OpenRep T) {a : Z → X} (ha : NearlyInternalOn a T) (ma : MapsTo a T S) :
    Closed S (fun f : X → Y => ∀ z ∈ T, f (a z) = 0) := by
  obtain ⟨g, hg⟩ := ha
  exact test ht (fun i p x => p (g i x)) (fun hf _ _ hz hx => hf.repOn (ma hz) (hg hz hx))

theorem equal (ht : OpenRep T) {a b : Z → X}
    (ha : NearlyInternalOn a T) (ma : MapsTo a T S) (hb : NearlyInternalOn b T) (mb : MapsTo b T S) :
    Closed S (fun f : X → Y => ∀ z ∈ T, f (a z) = f (b z)) := by
  obtain ⟨g, hg⟩ := ha
  obtain ⟨j, hj⟩ := hb
  suffices h : Closed S (fun f : X → Y => ∀ z ∈ T, f (a z) - f (b z) = 0) by
    simpa only [sub_eq_zero] using h
  exact test ht (fun i p x => p (g i x) - p (j i x)) (fun hf _ _ hz hx =>
    (hf.repOn (ma hz) (hg hz hx)).sub (hf.repOn (mb hz) (hj hz hx)))

end Closed

theorem close_iff (hs : AOpen S) (hf : RegularOn f S) (hg : RegularOn g S) (ha : a ≠ 0) :
    Close S a f g ↔ ∀ x ∈ S, AvRegAt (fun y => a⁻¹ • (f y - g y)) x := by
  let w y := a⁻¹ • (f y - g y)
  have hr : RegularOn w S := by unfold w; fun_prop
  have hu := hs.isOpen.uniqueDiffOn (𝕜 := 𝓡)
  have e {x} (hx : x ∈ S) (ds) :
      cds univ ds w x = a⁻¹ • (cds S ds f x - cds S ds g x) := by
    rw [← cds_of_mem_nhds (hs.isOpen.mem_nhds hx),
      ← (hf.cdr hu hx).cds_sub (hg.cdr hu hx)]
    exact ((hf.sub hg).cdr hu hx).cds_const_smul _ _
  change _ ↔ ∀ x ∈ S, AvRegAt w x
  constructor
  · refine fun hc x hx => ⟨S, hs hx, hr, fun y hy =>
      ⟨⟨S, hs.isOpen, hy, hr⟩, fun ds hd => ?_⟩⟩
    rw [e hy]
    have h := (VScale.arch.refl a⁻¹).smul (hc y hy ds hd)
    rwa [inv_mul_cancel₀ ha] at h
  · intro hc x hx ds hd
    have h := (VScale.arch.refl a).smul ((hc x hx).vjet.bound ds hd)
    rwa [e hx, smul_inv_smul₀ ha, mul_one] at h

end Asymptotic
end StandardScale

end

end OAI.Analysis.AsymptoticField
