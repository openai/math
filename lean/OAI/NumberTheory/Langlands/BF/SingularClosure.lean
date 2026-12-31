module

public import OAI.NumberTheory.Langlands.SingularAPI
public import OAI.Probability.Langlands.CappedBasic
public import OAI.NumberTheory.Langlands.SingularRaw
import OAI.Analysis.Langlands.ConvexSlope
import OAI.NumberTheory.Langlands.SingularTensor
import OAI.NumberTheory.Langlands.BF.BFComplete
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Local singular numbers: construction and API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set
open scoped Ac Topology
open Filter

namespace BF

open Analysis.Langlands CategoryTheory.Langlands MeasureTheory.Langlands Probability.Langlands

variable {C : Ac} [Abel C] [TauDepth C]
  {A B D : FB C} {ℓ : Length C ℝ} {f : Mor (bd C A) (bd C B)} {μ : Measure ℝ}

lemma IsSingLaw.capped (h : IsSingLaw ℓ f μ) : Capped μ := by
  obtain ⟨b, hb⟩ := exists_bound f
  exact ⟨h.finite, b, h.ceiling hb⟩

lemma IsSingLaw.raw (h : IsSingLaw ℓ f μ) : callPayoff μ = rawCall ℓ f := by
  obtain ⟨b, hb⟩ := exists_bound f
  funext t
  rw [h.call hb, raw_eq ℓ hb]

lemma IsSingLaw.unique {ν : Measure ℝ} (h : IsSingLaw ℓ f μ) (k : IsSingLaw ℓ f ν) :
    μ = ν :=
  h.capped.ext k.capped (congrFun (h.raw.trans k.raw.symm))

private lemma represent {g : ℝ → ℝ} {m b : ℝ}
    (h : ConvexOn ℝ univ g) (hb : ∀ ⦃x⦄, b ≤ x → g x = 0)
    (hm : ∀ ⦃x y⦄, x ≤ y → g x - g y ≤ (y-x)*m) :
    ∃ μ, Capped μ ∧ callPayoff μ = g := by
  let S := rightSlope.stieltjes h
  have hh (x y : ℝ) : S x * (y-x) ≤ g y - g x := rightSlope.support h x y
  have hlow : BddBelow (range S) := by
    refine ⟨-m, ?_⟩
    rintro _ ⟨x,rfl⟩
    linarith [hh x (x-1), hm (sub_le_self x zero_le_one)]
  have high (x) (hx : b+1 ≤ x) : S x = 0 := by
    linarith [hh x (x-1), hh x (x+1), hb (show b ≤ x by linarith),
      hb (show b ≤ x+1 by linarith), hb (show b ≤ x-1 by linarith)]
  have top : Tendsto S atTop (𝓝 0) := tendsto_const_nhds.congr'
    ((eventually_ge_atTop (b+1)).mono fun x hx => (high x hx).symm)
  have := S.isFiniteMeasure (tendsto_atBot_ciInf S.mono hlow) top
  have z : S.measure (Ioi (b+1)) = 0 := by
    rw [S.measure_Ioi top, high _ le_rfl, sub_zero, ENNReal.ofReal_zero]
  have cap : Capped S.measure := ⟨this, _, z⟩
  have tail (x) : -S.measure.real (Ioi x) = S x := by
    have h0 : S x ≤ 0 := (S.mono (le_max_right (b+1) x)).trans (high _ (le_max_left ..)).le
    rw [measureReal_def, S.measure_Ioi top, ENNReal.toReal_ofReal (sub_nonneg.mpr h0)]
    ring
  have sec : CallSecants S.measure g := by
    intro x y _
    rw [tail,tail]
    exact ⟨hh x y, by linarith [hh y x]⟩
  refine ⟨_, cap, funext fun x => ?_⟩
  have eq := (cap.secants.sub_eq_integral x (b+1)).trans (sec.sub_eq_integral ..).symm
  rwa [cap.call_eq_zero.mpr z, hb (show b ≤ b+1 by linarith), sub_zero, sub_zero] at eq

variable (ℓ)

private lemma correct (f : Mor (bd C A) (bd C B)) :
    IsSingLaw ℓ f (singLaw ℓ f) := by
  suffices ∃ μ, IsSingLaw ℓ f μ from isSingLaw_of_exists ℓ _ this
  obtain ⟨b, hb⟩ := exists_bound f
  obtain ⟨μ, cap, eq⟩ := represent (raw_convex ℓ f) (fun _ => raw_ceiling ℓ hb)
    (fun _ _ => raw_slope ℓ f)
  refine ⟨μ, cap.finite, fun {t} ht => cap.call_eq_zero.mp ?_, ?_⟩
  · rw [eq]
    exact raw_ceiling ℓ ht le_rfl
  · intro t ht x
    rw [eq, raw_eq ℓ ht]

lemma singLaw_capped {X Y : BF C} (f : Mor X Y) : Capped (singLaw ℓ f) :=
  (correct (A := rep X) (B := rep Y) ℓ f).capped

lemma singCall_raw {X Y : BF C} (f : Mor X Y) :
    callPayoff (singLaw ℓ f) = rawCall (A := rep X) (B := rep Y) ℓ f :=
  (correct ℓ f).raw

lemma raw_secants (f : Mor (bd C A) (bd C B)) :
    CallSecants (singLaw ℓ f) (rawCall ℓ f) := by
  rw [← (correct ℓ f).raw]
  exact (singLaw_capped ..).secants

private lemma mass (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C D)) :
    (singLaw ℓ (f ≫ₐ g)).real univ ≤ ℓ (win 1 B) := by
  refine le_of_tendsto' (tendsto_real_Ioi_atBot _) fun t => ?_
  have ht : t-1 < t := by linarith
  linarith [(raw_secants ℓ (f ≫ₐ g) ht).2, raw_slope_factor ℓ f g ht.le]

private lemma bound [Measured C] [LocalCore C] (t) :
    Bound f t ↔ ∀ e, singCall (evlen e) f t = 0 := by
  constructor
  · intro h e
    exact (singLaw_capped _ _).call_eq_zero.mpr ((correct _ _).ceiling h)
  intro h
  obtain ⟨b, hb⟩ := exists_bound f
  have hz (e : Eval C) :
      evlen e ((win (b-t)).map hb.lift).range.obj = 0 :=
    ((correct _ _).call hb t).symm.trans (h e)
  have hz' : ((win (b-t)).map hb.lift) = 0 := by
    apply (len_faithful C).rk_eq_zero.mp
    change len C _ = _
    rw [← integral_evlen, funext hz, integral_zero]
  obtain ⟨v,hv⟩ := (bound_win ..).mpr hz'
  rw [hb.bd_lift, Mor.seq_assoc, ← IsoA.trans_hom, ← tauIso_add, neg_sub, add_sub_cancel] at hv
  exact ⟨_,hv⟩

private lemma tensor [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    (e : Eval C) {E : FB C} (f : Mor (bd C A) (bd C B)) (g : Mor (bd C D) (bd C E)) :
    singLaw (evlen e) (f ⊗ₐ g) = singLaw (evlen e) f ∗ singLaw (evlen e) g := by
  refine (singLaw_capped _ _).ext ((singLaw_capped ..).conv (singLaw_capped ..)) fun t => ?_
  rw [singCall_raw]
  exact rawCall_tensor (raw_secants _ f) (raw_secants _ g) (fun _ => (correct _ f).ceiling)
    (fun _ => (correct _ g).ceiling) t

instance bfSingAPI : BFSingAPI C where
  isSingLaw ℓ _ _ f := correct ℓ f
  singCall_bd _ _ _ _ _ := by rw [singCall, singCall_raw]; exact raw_bd ..
  singCall_eq_zero_iff _ _ _ _ _ := (singLaw_capped ..).call_eq_zero
  singCall_add _ _ _ _ _ _ := by simp only [singCall, singCall_raw]; exact raw_add ..
  singCall_seq _ _ _ _ _ _ _ _ := by simp only [singCall, singCall_raw]; exact raw_seq ..
  singCall_shift _ _ _ _ _ _ := by simp only [singCall, singCall_raw]; exact raw_shift ..
  singLaw_zero _ _ _ := by
    refine (singLaw_capped ..).ext Capped.zero fun t => ?_
    rw [singCall_raw, callPayoff, integral_zero_measure]
    exact raw_zero ..
  singLaw_aid ℓ X := by
    refine (singLaw_capped ..).ext ?_ fun t => ?_
    · exact ⟨⟨by simp⟩, 0, by simp⟩
    · rw [singCall_raw, callPayoff_smul_measure, callPayoff_dirac, zero_sub,
        ENNReal.toReal_ofReal (ℓ.nonneg _), mul_comm]
      exact raw_aid ..
  singLaw_mass_le ℓ {X Y Z} f g := mass (A := rep X) (B := rep Y) (D := rep Z) ℓ f g
  singLaw_neg _ _ _ _ := by
    refine (singLaw_capped ..).ext (singLaw_capped ..) fun t => ?_
    rw [singCall_raw, singCall_raw]
    exact raw_neg ..
  bound_iff_singCall _ _ := bound _
  singLaw_tensor _ _ _ _ e {X Y Z W} f g :=
    tensor (A := rep X) (B := rep Y) (D := rep Z) (E := rep W) e f g
lemma singCall_free {s} (hf : Bound f s) : singCall ℓ f s = 0 :=
  (singLaw_capped ..).call_eq_zero.mpr ((correct _ _).ceiling hf)

lemma singCall_iso (f : Mor (bd C A) (bd C B))
    (i : IsoA (bd C B) (bd C D)) {s} (hi : Bound i.hom s) (hj : Bound i.inv (-s)) (t) :
    singCall ℓ (f ≫ₐ i.hom) t = singCall ℓ f (t-s) := by
  apply le_antisymm
  · simpa [singCall_free ℓ hi] using (singCall_seq ℓ f i.hom (t-s) s)
  · simpa [Mor.seq_assoc, sub_eq_add_neg, singCall_free ℓ hj] using
      singCall_seq ℓ (f ≫ₐ i.hom) i.inv t (-s)

lemma singCall_iso_left (f : Mor (bd C B) (bd C D))
    (i : IsoA (bd C A) (bd C B)) {s} (hi : Bound i.hom s) (hj : Bound i.inv (-s)) (t) :
    singCall ℓ (i.hom ≫ₐ f) t = singCall ℓ f (t-s) := by
  apply le_antisymm
  · simpa [singCall_free ℓ hi] using (singCall_seq ℓ i.hom f s (t-s))
  · simpa [← Mor.seq_assoc, sub_eq_neg_add, singCall_free ℓ hj] using
      singCall_seq ℓ i.inv (i.hom ≫ₐ f) (-s) t

lemma singLaw_iso (f : Mor (bd C A) (bd C B)) (i : IsoA B D) :
    singLaw ℓ (f ≫ₐ (bd C).map i.hom) = singLaw ℓ f := by
  refine (singLaw_capped ..).ext (singLaw_capped ..) fun t => ?_
  have h := singCall_iso ℓ f ((bd C).iso i) (bound_bd i.hom)
    (by rw [neg_zero]; exact bound_bd i.inv) t
  rwa [sub_zero] at h

lemma singLaw_iso_left (f : Mor (bd C B) (bd C D)) (i : IsoA A B) :
    singLaw ℓ ((bd C).map i.hom ≫ₐ f) = singLaw ℓ f := by
  refine (singLaw_capped ..).ext (singLaw_capped ..) fun t => ?_
  have h := singCall_iso_left ℓ f ((bd C).iso i) (bound_bd i.hom)
    (by rw [neg_zero]; exact bound_bd i.inv) t
  rwa [sub_zero] at h

end BF
end OAI.NumberTheory.Langlands
