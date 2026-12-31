module

public import OAI.Analysis.AsymptoticField.Entropy.Basic
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.KSet
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Open
import OAI.Analysis.AsymptoticField.DescendJet
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.MetricEntropy.Volumetric
import OAI.Analysis.Harmonic.SolidHarmonic.HarmonicJets
import OAI.Analysis.AsymptoticField.Symbol.Basic
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Entropy for regular data

`JetEntropy.shadows` for Paper IV: on (the shadow of) an internal convex domain
in fixed dimension, functions with a through-all-orders jet rate have
low entropy. We use it as an alternative implementation of
pieces of the information budget in that paper (see GT, Pan). The lemma
also handles thin or degenerate domains.

Idea: recover the function values from small payloads. For each polynomial
precision we can evaluate a Taylor polynomial of fixed degree on each
piece of a mesh. The payload for one term: the list of derivatives at mesh
points (one order). Its dimension has growth exponent controlled solely by
the mesh, regardless of Taylor degree. That exponent is also a suitable
bit exponent: premiums like the precision used to encode that payload don't
affect the final exponent (cf. `LowBits.of_finrank`).
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Symbol
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.MetricEntropy OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace Entropy.JetEntropy

open Module Set
open scoped ContDiff FastNormed

variable [Scale]

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {K : ℕ → Set E} {a d C : ℝ}

theorem seq_net [FiniteDimensional ℝ E] (ha : 0 < a)
    (hd : 2 * a * finrank ℝ E ≤ d)
    (hr : Ev i, ∀ x ∈ K i, ‖x‖ ≤ scalePower (a / 2) i) :
    ∃ (s : ℕ → Finset E) (q : ℕ → E → E), (fun i => ((s i).card : ℝ)) ≼ scalePower d ∧
      (∀ i, (↑(s i) : Set E) ⊆ K i) ∧
      (Ev i, ∀ x ∈ K i, q i x ∈ s i ∧ ‖x - q i x‖ ≤ scalePower (-(1.5 * a)) i) := by
  choose s hcard hs hn using fun i =>
    exists_norm_net (K i) (scalePower_pos (a / 2) i).le (scalePower_pos (-(1.5 * a)) i)
  choose! q hq using hn
  refine ⟨s, q, ?_, hs, ?_⟩
  · have h₁ : (fun _ : ℕ => (1 : ℝ)) ≼ scalePower (2 * a) :=
      Growth.mono_scalePower (scalePower_zero.symm ▸ Growth.const _) (by positivity)
    refine (((h₁.add (Growth.mul_left_const (h := (growth_scalePower le_rfl)) 2)).pow_scalePower
      (finrank ℝ E)).mono_scalePower hd).mono ?_
    internal i
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply le_trans _ (le_abs_self _)
    rw [show 2 * a = a / 2 - -(1.5 * a) by ring, scalePower_sub,
      Pi.pow_apply, Pi.add_apply, Pi.div_apply, ← mul_div_assoc]
    exact hcard i
  · exact hr.mono fun i hi x hx => hq i x hx (hi x hx)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

attribute [local instance] finiteDimensional_tensor

/-- Common intercept on jet rates. -/
def book (K : ℕ → Set E) (a C : ℝ) : Set (ℕ → E → F) :=
  {f | (∀ i, ContDiff ℝ ∞ (f i)) ∧
    ∀ k : ℕ, Ev i, ∀ x ∈ K i, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ scalePower (C + k * a) i}

/-- Value encoding on K, correct to every polynomial precision. -/
abbrev Affordable (d : ℝ) (K : ℕ → Set E) (B : Set (ℕ → E → F))
    (g : ℕ → (E → F) → E → F) :=
  Decodes d (fun f (v : ℕ → E → F) => ∀ x : ℕ → E, (Ev i, x i ∈ K i) →
    Rapid (fun i => g i (f i) (x i) - v i (x i))) B

-- Encode one Taylor term by its derivative tensor on each piece.
theorem piece (hd : 0 ≤ d) {s : ℕ → Finset E} {q : ℕ → E → E}
    (hcard : (fun i => ((s i).card : ℝ)) ≼ scalePower d)
    (hs : ∀ i, (↑(s i) : Set E) ⊆ K i)
    (hq : Ev i, ∀ x ∈ K i, q i x ∈ s i ∧ ‖x - q i x‖ ≤ 1) (k : ℕ) :
    Affordable d K (book (F := F) K a C)
      (fun i f x => (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f (q i x) (fun _ => x - q i x)) := by
  classical
  let V i := (s i) → E [×k]→L[ℝ] F
  have h : LowBits d (univ : Set (DCol V)) := by
    apply LowBits.of_finrank hd
    refine (Growth.mul_left_const (h := hcard) (finrank ℝ (E [×k]→L[ℝ] F))).congr ?_
    unfold V
    internal i
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, Nat.cast_mul, mul_comm]
  apply h.decodes.map (fun i b x => if h : q i x ∈ s i then
    (k.factorial : ℝ)⁻¹ • b ⟨_, h⟩ (fun _ => x - q i x) else 0)
  intro f hf
  let table i : V i := fun j => iteratedFDeriv ℝ k (f i) j
  have hp : PolyGrowth table := by
    refine ⟨C + k * a, Growth.of_le_scalePower ((hf.2 k).mono fun i hi => ?_)⟩
    exact (pi_norm_le_iff_of_nonneg (scalePower_pos _ _).le).mpr (fun j => hi j (hs i j.prop))
  have ht := DCol.represents_of hp
  refine ⟨DCol.of table hp, trivial, fun b hb x hx => ?_⟩
  refine (ht.rapid_sub hb).mono ?_
  internal i
  obtain ⟨hxi, hdist⟩ := hq _ hx
  let j : s i := ⟨_, hxi⟩
  dsimp only
  rw [dite_eq_left hxi, ← smul_sub, norm_smul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) _)
  · let L := (table i - b i) j
    have hu : ‖fun _ : Fin k => x i - q i (x i)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => hdist)
    exact (L.unit_le_opNorm hu).trans (norm_le_pi_norm (table i - b i) j)
  · rw [norm_inv, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast k.factorial_pos)

-- With centers also in K, all we need is the Taylor bound along segments in K.
def precision (C a : ℝ) (k : ℕ) := C - (k + 1) * (a / 2)

omit [FiniteDimensional ℝ E] in
theorem remainder (hc : Ev i, Convex ℝ (K i))
    {f : ℕ → E → F} (hf : f ∈ book K a C)
    {x y : ℕ → E} (hx : Ev i, x i ∈ K i)
    (hy : Ev i, y i ∈ K i ∧ ‖x i - y i‖ ≤ scalePower (-(1.5 * a)) i) (k : ℕ) :
    (fun i => f i (x i) - taylorApprox k (f i) (y i) (x i - y i)) ≼
      scalePower (precision C a k) := by
  let := FiniteDimensional.complete ℝ F
  have h := hf.2 (k + 1)
  apply Growth.of_le_scalePower
  internal i
  obtain ⟨hm, hl⟩ := hy
  have he : y i + (x i - y i) = x i := by abel
  have sub : segment ℝ (y i) (y i + (x i - y i)) ⊆ K i := by
    rw [he]; exact hc.segment_subset hm hx
  have b := norm_sub_taylorApprox
    (fun z _ => (hf.1 i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun z hz => h z (sub hz))
  rw [he] at b
  refine b.trans ((div_le_self (mul_nonneg (scalePower_pos _ _).le (by positivity))
    (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))).trans ?_)
  have hpow := pow_le_pow_left₀ (norm_nonneg _) hl (k + 1)
  apply le_trans (mul_le_mul_of_nonneg_left hpow (scalePower_pos _ _).le)
  rw [show precision C a k = C + ↑(k + 1 : ℕ) * a + -(1.5 * a) * ↑(k + 1 : ℕ) by
        unfold precision; push_cast; ring,
    scalePower_add_apply (_ + _) _, scalePower_mul_natCast]
  rfl

/-- Compress one class with a common intercept. -/
theorem fixed (ha : 0 < a) (hd : 2 * a * finrank ℝ E ≤ d)
    (hc : Ev i, Convex ℝ (K i))
    (hr : Ev i, ∀ x ∈ K i, ‖x‖ ≤ scalePower (a / 2) i) (C : ℝ) :
    Affordable d K (book (F := F) K a C) (fun _ f => f) := by
  obtain ⟨s, q, hcard, hs, hq⟩ := seq_net ha hd hr
  -- The approximants come cheap, by `piece`.
  have hp : ∀ k, Affordable d K (book (F := F) K a C)
      (fun i f x => taylorApprox k f (q i x) (x - q i x)) := by
    have hd' : 0 ≤ d := le_trans (by positivity) hd
    have hq' : Ev i, ∀ x ∈ K i, q i x ∈ s i ∧ ‖x - q i x‖ ≤ 1 := by
      refine hq.mono fun i hi x hx => ⟨(hi x hx).1, (hi x hx).2.trans ?_⟩
      simpa using scalePower_mono (neg_nonpos.mpr (by positivity : 0 ≤ 1.5 * a)) i
    have term := piece (F := F) (a := a) (C := C) hd' hcard hs hq'
    intro k
    induction k with
    | zero => simpa only [taylorApprox, zero_add, Finset.sum_range_one] using term 0
    | succ k ih =>
      apply (ih.prod (term (k + 1))).map (fun _ r => r.1 + r.2)
      intro f hf
      refine ⟨(f, f), ⟨hf, hf⟩, fun b hb x hx => ((hb.1 x hx).add (hb.2 x hx)).congr ?_⟩
      internal i
      dsimp only [Pi.add_apply]
      rw [taylorApprox_succ, sub_add_sub_comm]
  have ha' := half_pos ha
  -- As the Taylor degree grows these capture actual values arbitrarily well,
  -- so we can get a single decoder with rapid error.
  apply Decodes.of_approx (fun k f (g : ℕ → E → F) => ∀ x : ℕ → E, (Ev i, x i ∈ K i) →
    (fun i => f i (x i) - g i (x i)) ≼ scalePower (precision C a k))
  · intro k f; ns_closed
  · intro k m hm f g h x hx
    refine (h x hx).mono_scalePower ?_
    unfold precision
    gcongr
  · intro f _ g h x hx c
    obtain ⟨k, hk⟩ := exists_nat_gt ((C - c) / (a / 2))
    exact (h k x hx).mono_scalePower
      (by unfold precision; linarith only [(div_lt_iff₀ ha').mp hk, ha'])
  intro k
  apply (hp k).map (fun _ => id)
  intro f hf
  refine ⟨f, hf, fun g hg x hx => ?_⟩
  have hy := (hq.and hx).mono fun i h =>
    And.intro (hs i (h.1 _ h.2).1) (h.1 _ h.2).2
  have ht := remainder hc hf hx hy k
  refine (ht.add (hg x hx _)).congr ?_
  internal i
  rw [Pi.add_apply, sub_add_sub_cancel]
  rfl

/-! ## On the sharp side -/

variable
  {X Y : Type} [Model X (fun _ => E)] [Model Y (fun _ => F)]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X (fun _ => E)]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelNorm Y (fun _ => F)]

/-- Functions regular on some `OpenRep` neighborhood of `B` and having
uniformly priced jets on `B` (at scale $\exp(-a)$). -/
@[expose] public def lit (a : ℝ) (B : Set X) : Set (X → Y) :=
  {f | ∃ S C, B ⊆ S ∧ OpenRep S ∧ RegularOn f S ∧
    ∀ x ∈ B, JetBound {v | ‖v‖ ≤ Real.exp (-a)} f x C}

/-- Smooth jet entropy. On the shadow of internal convex domains bounded by
`N^(a / 2)` in fixed dimension `k`, consider functions regular nearby whose jets
on the shadow have a finite price at scale $\exp(-a)$ (a price independent
of location and order). All such functions have representatives on the
shadow in one pool with bit exponent `2 * a * k`. -/
public theorem shadows (ha : 0 < a) (hd : 2 * a * finrank ℝ E ≤ d)
    (hc : Ev i, Convex ℝ (K i))
    (hr : Ev i, ∀ x ∈ K i, ‖x‖ ≤ scalePower (a / 2) i) :
    Decodes d (fun (f : X → Y) g => RepOn g f (shadow K)) (lit a (shadow K)) := by
  -- Extend a decoder working only on the internal domain.
  obtain ⟨π, hπ⟩ := NClosed.selection
    (R := fun x y => (Ev i, y i ∈ K i) ∧ Rapid (y - x)) (by ns_closed)
  -- Countably many classes suffice, varying the intercept.
  apply (Decodes.iUnion (fun n : ℕ => fixed (F := F) ha hd hc hr (n + 1))).map (fun i g => g ∘ π i)
  rintro f ⟨S, C, sub, op, r, j⟩
  let := FiniteDimensional.complete ℝ F
  obtain ⟨g, hg, sm⟩ := RegOn.exists_sMRepOn r op
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨g, mem_iUnion.mpr ⟨n, ?_⟩, ?_⟩
  · refine ⟨sm, fun k => ?_⟩
    nonstandard
    intro z hz
    obtain ⟨x, hx⟩ : ∃ x : X, Represents z x := poly_iff_represents.mp
      (Growth.of_le_scalePower ((hr.and hz).mono fun _ h => h.1 _ h.2)).polyGrowth
    have h : x ∈ shadow K := ⟨z, hz, hx⟩
    have hjet := (SMRepOn.cjet_iff_growth hg op.isOpen (sub h) hx).mp
      ((j x h).mono (show C ≤ Real.exp n by linarith [Real.add_one_le_exp n])) k
    exact growth_iff_le_scalePower.mp hjet _ (by linarith)
  · intro b hb x z hz hx
    obtain ⟨y, hy, hy'⟩ := hz
    obtain ⟨hy₁, hy₂⟩ := hπ x y ⟨hy, hy'.rapid_sub hx⟩
    refine (hg.repOn (sub ⟨y, hy, hy'⟩) (hx.congr_rapid hy₂)).congr_rapid ?_
    rw [← neg_sub]
    exact (hb _ hy₁).neg

end Entropy.JetEntropy

end

end OAI.Analysis.AsymptoticField
