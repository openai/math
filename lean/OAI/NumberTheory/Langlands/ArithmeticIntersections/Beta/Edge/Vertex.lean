module

public import OAI.NumberTheory.Langlands.Jensen.Power.Deck.PowerCurve
public import OAI.NumberTheory.Langlands.Jensen.Curve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge.ChamberBasic
import OAI.NumberTheory.Langlands.BLine.Trap
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.JointJensenOnCurves
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Estimate at a vertex

A critical feature: the samples don't depend on the power n.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge

open Rack Jensen BLine Filter Set Topology

open Power

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [IsAlgClosed K] [CompleteSpace K]

-- Power.barrier, with arbitrary (not necessarily classical) center.
-- Proof from ../../../Jensen/Power/Barrier.lean (local reuse rather than modify that
-- file and force downstream rebuilds).
lemma barrier {b B : Box K} (hb : b.set ⊆ interior B.set) {x : BLine K} (hx : x ∈ b.set)
    {Z : Set K} (hz : ∀ p ∈ b.bd, Z ∈ p.cn)
    {δ H : ℝ} (hδ : 0 < δ) (hH : 0 < H)
    {R : ℝ → K → K → Prop}
    (hsmall : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, R (δ/4) z y)
    (hlarge : ∀ p ∈ B.bd, ∀ z ∈ Z, ∀ᶠ y in p.cn, R H z y) :
    ∃ c : Box K, x ∈ interior c.set ∧ c.set ⊆ B.set ∧
    ∃ f, HarmOn c.set f ∧ extend f x ≤ δ ∧
    ∃ t : Finset K, t.Nonempty ∧ (t : Set K) ⊆ Z ∧
      ∀ p ∈ c.bd, ∀ᶠ y in p.cn, ∃ z ∈ t, ∃ d ≤ f y, R d z y := by
  classical
  have stay (A : Set K) (p : BLine K) (ha : A ∈ p.cn) :
      ∀ᶠ q in 𝓝 p, A ∈ q.cn := by
    obtain ⟨s, hs, h⟩ := ha
    exact (eventually_eventually_nhds.mpr hs).mono fun q hq => ⟨s, hq, h⟩
  let U := {p : BLine K | Z ∈ p.cn}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (stay Z)
  obtain ⟨C, -, hp, hsub, h⟩ :=
    Box.exists_trap hb hx hU (fun _ h => hz _ h)
      (div_pos (half_pos hδ) hH)
  let V := {p : BLine K | ∃ z ∈ Z, ∀ᶠ y in p.cn, R (δ/4) z y}
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨z, hz, h⟩
    exact (stay {y | R (δ/4) z y} p h).mono fun q hq => ⟨z, hz, hq⟩
  have hcv : C ⊆ V := by
    intro p hp'
    obtain ⟨z, rfl⟩ := hp hp'
    have hz' : Z ∈ (pt z).cn := (hsub hp').1
    rw [cn_pt] at hz'
    have hz'' := mem_of_mem_nhds hz'
    exact ⟨z, hz'', cn_pt z ▸ hsmall z hz''⟩
  obtain ⟨c, hcx', hc, hb', hw⟩ := h V hV hcv
  have hcx := interior_subset hcx'
  let φ := fun p => if p ∈ B.bd then δ/2 + H else δ/2
  have hf := c.harmOn_interp φ

  refine ⟨c, hcx', hc, c.interp φ, hf, ?_, ?_⟩
  · rw [c.extend_interp φ hcx]
    exact (Box.avg_le_mass (u := φ) (r := δ/2) hcx hH.le hw
      (fun p _ h => by simp [φ, h]) (fun p _ h => by simp [φ, h])).trans
      (by rw [div_mul_cancel₀ _ hH.ne', add_halves])
  · have aux (p) (hp : p ∈ c.bd) :
        ∃ z ∈ Z, ∀ᶠ y in p.cn, ∃ d ≤ c.interp φ y, R d z y := by
      have hh := (hf p (c.bd_subset hp)).tendsto
      rw [c.extend_interp_of_mem_bd _ hp] at hh
      by_cases he : p ∈ B.bd
      · obtain ⟨z, hz⟩ := Filter.nonempty_of_mem (hz b.outer.g (b.mem_bd.mpr (.inl rfl)))
        refine ⟨z, hz, ?_⟩
        have hle : H < φ p := by simp [φ, he, hδ]
        filter_upwards [hh.eventually (lt_mem_nhds hle), hlarge p he z hz] with y hy h
        exact ⟨H, hy.le, h⟩
      · obtain ⟨z, hz, h⟩ := (hb' hp).resolve_left he
        refine ⟨z, hz, ?_⟩
        have hle : δ/4 < φ p := by simp [φ, he]; linarith
        filter_upwards [hh.eventually (lt_mem_nhds hle), h] with y hy hy'
        exact ⟨δ/4, hy.le, hy'⟩

    choose! z hz hz' using aux
    refine ⟨c.bd.image z, Finset.Nonempty.image ⟨c.outer.g, c.mem_bd.mpr (.inl rfl)⟩ z, ?_, ?_⟩
    · intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact hz p hp
    · intro p hp
      exact (hz' p hp).mono fun _ h => ⟨z p, Finset.mem_image_of_mem z hp, h⟩

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {i : Side}

lemma offset (i : Side) {A} (x : S A) (n : ℕ) {a b : ℝ} (h : a ≤ b) :
    i.LE (shift x (-(i.orient (n*b)))) (shift x (-(i.orient (n*a)))) := by
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  cases i
  · exact shift_mono_right x (neg_le_neg h')
  · simpa using shift_mono_right x h'

/-- Estimate near a vertex. Use a small box B for trapping
(every point there eligible for sampling); control available
on all of U. As in PowerCurve's trial, using a harmonic barrier
for the slack. -/
public lemma vertex {D : Deck S K} {g : Gens S K} {U : Set (BLine K)}
    (hc : D.Control U i) (hg : On S U g) {x : BLine K} (hx : x ∈ interior U)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset K, t.Nonempty ∧ (∀ z ∈ t, pt z ∈ U) ∧
    ∀ ⦃n : ℕ⦄, 0 < n → ∀ ⦃l f⦄, l ≤ k*n → D.Tune l f →
      ∀ ⦃A⦄ ⦃w : K → S A⦄, D.Basic (k*n) w →
      let v z := shift (w z) (f z)
      Expr S (HarmOn U) g v →
      ∀ y : S A, (∀ z ∈ t, i.LE (v z) y) →
        ∀ᶠ z in x.cn, i.gap (shift (v z) (-(i.orient (n*δ)))) y ≤ (2^n)⁻¹ := by
  obtain ⟨H, hH, h⟩ := hc.large k
  obtain ⟨B, hB, hBU⟩ := exists_box (isOpen_interior.mem_nhds hx)
  obtain ⟨b, hb, hbB⟩ := exists_box (isOpen_interior.mem_nhds hB)
  have inU p (hp : p ∈ B.set) : pt ⁻¹' U ∈ p.cn :=
    tendsto_pt_cn p (mem_interior_iff_mem_nhds.mp (hBU hp))
  obtain ⟨c, hx, hcB, F, hF, hFx, t, ht, htU, near⟩ :=
    barrier hbB (interior_subset hb)
      (fun p hp => inU p (interior_subset (hbB (b.bd_subset hp))))
      (half_pos hδ) hH
      (fun z hz => hc.small k (by positivity) z hz)
      (fun p hp z hz => mem_of_superset (inU p (B.bd_subset hp))
        (fun u hu => h z hz u hu))
  refine ⟨t, ht, fun _ h => htU h, ?_⟩
  intro n hn l f hl hf A w hw v hv y hy
  have hs := hcB.trans (hBU.trans interior_subset)
  let r z := -(i.orient (n * F z))
  have hr : HarmOn c.set r := by
    cases i
    · exact (hF.const_mul _).neg
    · exact (hF.const_mul _).neg.neg
  have wps := collar_wpsh (hg.mono hs)
    (.shift hr (hv.of_shift_imp (fun h => h.mono hs))) i y
  have bd : ∀ p ∈ c.bd, ∀ᶠ u in p.cn, i.gap (shift (v u) (r u)) y ≤ (2^n)⁻¹ := by
    intro p hp
    filter_upwards [near p hp] with u hu
    obtain ⟨z, hz, d, hd, he⟩ := hu
    exact le_trans (gap_mono i (offset i _ n hd)) <|
      le_trans (gap_anti i (hy z hz)) (he hn hl hf hw)
  have hd : ∀ᶠ z in x.cn, F z < δ :=
    (hF x (interior_subset hx)).tendsto.eventually
      (gt_mem_nhds (hFx.trans_lt (half_lt_self hδ)))
  filter_upwards [tendsto_pt_cn x (mem_interior_iff_mem_nhds.mp hx), hd] with z hz hd
  exact le_trans (gap_mono i (offset i _ n hd.le))
    (wps.boundPSH.compare c (Subset.refl _) _ (harmOn_const _) bd z hz)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Edge
