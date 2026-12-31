module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Locus

/-!
# Stabilization along refinements
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

private theorem int {f : D → ℝ} (hf : Continuous f) {t : ℝ} {s}
    (h : s ⊆ slice t) : IntegrableOn f s vol :=
  (hf.continuousOn.integrableOn_compact (compact_slice _)).mono_set h

private theorem pointwise {N : Subgroup D} (hN : N ≤ kerTime D)
    {t} (hop : IsOpen (slice (D := D) t))
    {f g : D → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfi : ∀ n ∈ N, ∀ y, f (n*y) = f y)
    (hgi : ∀ n ∈ N, ∀ y, g (n*y) = g y)
    (h : ∀ s, IsOpen s → Saturated N s → s ⊆ slice t →
      ∫ y in s, f y ∂vol ≤ ∫ y in s, g y ∂vol)
    {x} (hx : x ∈ slice t) : f x ≤ g x := by
  by_contra! hlt
  let s := slice t ∩ {y | g y < f y}
  have ho : IsOpen s := hop.inter (isOpen_lt hg hf)
  have hs : s ⊆ slice t := inter_subset_left
  have sat : Saturated N s := by
    rintro n hn y ⟨hy,hlt⟩
    constructor
    · change time _ = _
      rw [time_mul,(mem_kerTime _).mp (hN hn),zero_add]
      exact hy
    · change g _ < f _
      rw [hfi n hn,hgi n hn]
      exact hlt
  apply (h s ho sat hs).not_gt
  have hp : ∀ y ∈ s, 0 < f y - g y := fun _ hy => sub_pos.mpr hy.2
  rw [← sub_pos, ← integral_sub (int hf hs) (int hg hs)]
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => (hp y hy).le)
    (int (hf.sub hg) hs)).mpr ((ho.measure_pos vol ⟨x,hx,hlt⟩).trans_le
      (measure_mono fun y hy => ⟨(hp y hy).ne',hy⟩))

namespace Factor

variable {F G : Factor D} {N M : Subgroup D}
  (hF : F.LawAt N) (hG : G.LawAt M) (hN : N ≤ kerTime D)
  (hM : M ≤ N) (hop : ∀ t, IsOpen (slice (D := D) t))
  {p : ℝ} (hp : 0 < p) (hs : (slice (D := D) p).Nonempty)
  (pk : G.peak p ≤ F.peak p)

include hF hG hN hM hop hp hs pk

-- The coarse peak is at most the peak of any average of the fine density
-- over kernel translations. It suffices to average over two translations.
private theorem pair (n) (hn : n ∈ N) : F.peak p = G.peak p ∧ G.q n = 1 := by
  have cf := F.continuous hp
  have cg := G.continuous hp
  have cn : Continuous (fun y => G.val p (n*y)) :=
    cg.comp (continuous_const.mul continuous_id')
  obtain ⟨y,_,hy⟩ := (compact_slice _).exists_isMaxOn hs (cg.add cn).continuousOn
  let m := G.val p y + G.val p (n*y)
  obtain ⟨x,hx,hq⟩ := F.peak_attained hs
  have b : F.peak p + F.peak p ≤ m := by
    rw [← F.val_eq hq]
    refine pointwise hN (hop p) (cf.add cf) continuous_const ?_ (fun _ _ _ => rfl) ?_ hx
    · intro a ha z
      simp only [Pi.add_apply,F.val_mul (hF.kill a ha)]
    · intro s ho sat sub
      have hm : Saturated M s := fun a ha => sat a (hM ha)
      have he := (measurePreserving_mul_left vol n).setIntegral_preimage_emb
        (Homeomorph.mulLeft n).measurableEmbedding (G.val p) s
      have pre : (fun z => n*z) ⁻¹' s = s := by
        refine Subset.antisymm (fun z hz => ?_) (fun z => sat _ hn z)
        simpa using sat _ (N.inv_mem hn) (n*z) hz
      rw [pre] at he
      calc
        _ = ∫ z in s, G.val p z + G.val p (n*z) ∂vol := by
          simp only [Pi.add_apply]
          rw [integral_add (int cf sub) (int cf sub), integral_add (int cg sub) (int cn sub),
            he, hF.integral hp ho sat sub, hG.integral hp ho hm sub]
        _ ≤ _ := setIntegral_mono_on (int (cg.add cn) sub) (int continuous_const sub)
          ho.measurableSet (fun z hz => hy (sub hz))
  unfold m at b
  have b1 := G.peak_le hp y
  have b2 := G.peak_le hp (n*y)
  have e1 : G.q y = 1 := by
    by_contra h; linarith [G.peak_lt hp h]
  have e2 : G.q (n*y) = 1 := by
    by_contra h; linarith [G.peak_lt hp h]
  exact ⟨by linarith, by simpa [e1] using e2⟩

theorem LawAt.refine : F.LawAt M := by
  have k := pair hF hG hN hM hop hp hs pk
  have pk' := (k _ (N.one_mem)).1
  have pos (t) (ht : 0 < t) (x) (hx : x ∈ slice t) : F.val t x = G.val t x := by
    have cf := F.continuous ht
    have cg := G.continuous ht
    have fi a (ha : a ∈ N) y : F.val t (a*y) = F.val t y := F.val_mul (hF.kill a ha)
    have gi a (ha : a ∈ N) y : G.val t (a*y) = G.val t y := G.val_mul (k a ha).2
    have eq s ho sat sub := (hF.integral ht (s := s) ho sat sub).trans
      (hG.integral ht ho (fun a ha => sat a (hM ha)) sub).symm
    exact le_antisymm
      (pointwise hN (hop t) cf cg fi gi (fun s o a u => (eq s o a u).le) hx)
      (pointwise hN (hop t) cg cf gi fi (fun s o a u => (eq s o a u).ge) hx)
  obtain ⟨x,hx,hq⟩ := F.peak_attained hs
  have gq : G.q x = 1 := by
    by_contra h
    exact (G.peak_lt hp h).ne ((pos p hp x hx).symm.trans ((F.val_eq hq).trans pk'))
  have shift y (hy : y ∈ slice 0) : F.val p y = G.val p y := by
    rw [← F.val_mul hq, ← G.val_mul gq]
    exact pos p hp _ (show time _ = p by rw [time_mul,show time y = 0 from hy, add_zero]; exact hx)
  have de t (ht : 0 ≤ t) s (ho : IsOpen s) (sub : s ⊆ slice t) :
      F.dens t s = G.dens t s := by
    rw [F.density_apply ho.measurableSet,G.density_apply ho.measurableSet]
    refine lintegral_congr_ae ((ae_restrict_mem ho.measurableSet).mono fun y hy => ?_)
    change ENNReal.ofReal _ = ENNReal.ofReal _
    congr 1
    rcases ht.eq_or_lt with e|h
    · subst t
      exact SU2.poissonPush_rigidity F.surj G.surj (param_mem hp) pk' (shift y (sub hy)) _
    · exact pos t h y (sub hy)
  constructor
  · exact fun a ha => hF.kill a (hM ha)
  · intro t ht s ho sat sub off
    rw [de t ht s ho sub]
    exact hG.lower t ht s ho sat sub off
  · intro t ht s ho sat sub off
    rw [de t ht s ho sub]
    apply hG.upper t ht s ho sat sub
    rintro rfl y hy e
    exact (F.peak_lt hp (off rfl y hy)).ne
      ((shift y (sub hy)).trans ((G.val_eq e).trans pk'.symm))

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Factor
