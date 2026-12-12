module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Match

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


namespace PL
variable {f g h k l : PL}

lemma FiniteConv.symm (h : f.FiniteConv g) : g.FiniteConv f := by
  obtain ⟨M, h⟩ := h
  exact ⟨M, fun P => by simpa [add_comm] using h (-P)⟩

lemma FiniteConv.mono (hc : f.FiniteConv g) (hf : f ≤ h) (hg : g ≤ k) :
    h.FiniteConv k := by
  obtain ⟨M, h⟩ := hc
  exact ⟨M, fun P => (h P).trans (add_le_add (hf _) (hg _))⟩

lemma finiteConv_of_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : f.FiniteConv g :=
  ⟨0, fun _ => add_nonneg (hf _) (hg _)⟩

/-- Witness that `h` is the attained infimal convolution of `f` and `g`. -/
def IsConv (f g h : PL) : Prop :=
  (∀ P Q, h (P + Q) ≤ f P + g Q) ∧
  (∀ X, ∃ P Q, P + Q = X ∧ h X = f P + g Q)

lemma isConv_of_le (lower : ∀ P Q, h (P + Q) ≤ f P + g Q)
    (upper : ∀ X, ∃ P Q, P + Q = X ∧ f P + g Q ≤ h X) : IsConv f g h := by
  refine ⟨lower, fun X => ?_⟩
  obtain ⟨P, Q, rfl, e⟩ := upper X
  exact ⟨P, Q, rfl, (lower _ _).antisymm e⟩

lemma IsConv.finiteConv (hc : IsConv f g h) : f.FiniteConv g :=
  ⟨h 0, fun P => by simpa using hc.1 P (-P)⟩

lemma IsConv.le_iff (hc : IsConv f g h) :
    k ≤ h ↔ ∀ P Q, k (P + Q) ≤ f P + g Q := by
  refine ⟨fun e P Q => (e _).trans (hc.1 P Q), fun e X => ?_⟩
  obtain ⟨P, Q, rfl, he⟩ := hc.2 X
  rw [he]
  exact e _ _

lemma IsConv.unique (hc : IsConv f g h) (hc' : IsConv f g k) : h = k :=
  le_antisymm (hc'.le_iff.mpr hc.1) (hc.le_iff.mpr hc'.1)

lemma IsConv.symm (hc : IsConv f g h) : IsConv g f h := by
  constructor
  · intro P Q
    simpa [add_comm] using hc.1 Q P
  · intro X
    obtain ⟨P, Q, rfl, e⟩ := hc.2 X
    exact ⟨Q, P, add_comm .., e.trans (add_comm ..)⟩

lemma IsConv.inf_left (hf : IsConv f h k) (hg : IsConv g h l) :
    IsConv (f ⊓ g) h (k ⊓ l) := by
  apply isConv_of_le
  · intro P Q
    rw [inf_apply, inf_apply, min_add]
    exact min_le_min (hf.1 _ _) (hg.1 _ _)
  · intro X
    simp only [inf_apply]
    rcases le_total (k X) (l X) with h | h
    · rw [min_eq_left h]
      obtain ⟨P, Q, rfl, e⟩ := hf.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_left ..) le_rfl⟩
    · rw [min_eq_right h]
      obtain ⟨P, Q, rfl, e⟩ := hg.2 X
      rw [e]
      exact ⟨P, Q, rfl, add_le_add (min_le_right ..) le_rfl⟩

lemma IsConv.inf_right (hf : IsConv h f k) (hg : IsConv h g l) :
    IsConv h (f ⊓ g) (k ⊓ l) :=
  (hf.symm.inf_left hg.symm).symm


lemma exists_cvx_isConv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    ∃ h, h.Cvx ∧ IsConv f g h := by
  obtain ⟨s, hs, ef⟩ := hf
  obtain ⟨t, ht, eg⟩ := hg
  obtain ⟨u, hu, elim⟩ := Pair.matching s t
  let F (x : Pair × Pair) := x.1.pl + const x.2.b
  have upper (X r) (h : ∀ x ∈ u, F x X ≤ r) :
      ∃ P Q, P + Q = X ∧ f P + g Q ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim X r h
    refine ⟨P, Q, e, ?_⟩
    rw [ef, eg, sup'_apply, sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra hempty
    obtain ⟨M, hM⟩ := hc
    obtain ⟨P, Q, e, h⟩ := upper 0 (M - 1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    have : Q = -P := by linear_combination (norm := abel) e
    subst Q
    linarith [hM P]
  refine ⟨u.sup' hn F, cvx_sup' hn (fun x _ => x.1.cvx.add (cvx_const _)), ?_⟩
  apply isConv_of_le
  · intro P Q
    rw [sup'_apply]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨hsx, htx, e⟩ := hu _ hx
    calc
      _ = x.1.pl P + x.2.pl Q := by
        simp only [F, add_apply, const_apply, Pair.pl_apply, Pair.apply_def, e, inner_add_right]
        ring
      _ ≤ _ := by
        rw [ef, eg]
        exact add_le_add (Pair.pl_le_of_mem_convexHull hs hsx P)
          (Pair.pl_le_of_mem_convexHull ht htx Q)
  · exact fun X => upper _ _ (fun x hx => Finset.le_sup' F hx X)

lemma exists_isConv (hc : f.FiniteConv g) : ∃ h, IsConv f g h := by
  induction f using PL.inf_induction with
  | base f hf =>
    induction g using PL.inf_induction with
    | base g hg =>
      obtain ⟨_, _, h⟩ := exists_cvx_isConv hf hg hc
      exact ⟨_, h⟩
    | inf _ _ h k =>
      obtain ⟨_, h⟩ := h (hc.mono le_rfl inf_le_left)
      obtain ⟨_, k⟩ := k (hc.mono le_rfl inf_le_right)
      exact ⟨_, h.inf_right k⟩
  | inf _ _ h k =>
    obtain ⟨_, h⟩ := h (hc.mono inf_le_left le_rfl)
    obtain ⟨_, k⟩ := k (hc.mono inf_le_right le_rfl)
    exact ⟨_, h.inf_left k⟩

lemma FiniteConv.isConv (hc : f.FiniteConv g) : IsConv f g (f.conv g) :=
  Classical.epsilon_spec (exists_isConv hc)

lemma IsConv.conv_eq (hc : IsConv f g h) : f.conv g = h :=
  hc.finiteConv.isConv.unique hc

lemma Cvx.conv (hf : f.Cvx) (hg : g.Cvx) (hc : f.FiniteConv g) :
    (f.conv g).Cvx := by
  obtain ⟨_, h, h'⟩ := exists_cvx_isConv hf hg hc
  rwa [h'.conv_eq]

namespace FiniteConv
variable (hc : f.FiniteConv g)
include hc

lemma le_add (P Q) : f.conv g (P + Q) ≤ f P + g Q := hc.isConv.1 _ _

lemma attain (X) : ∃ P Q, P + Q = X ∧ f.conv g X = f P + g Q := hc.isConv.2 _

lemma le_iff : h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := hc.isConv.le_iff

lemma le_apply_iff (X : Plane) (r : ℝ) :
    r ≤ f.conv g X ↔ ∀ P Q, P + Q = X → r ≤ f P + g Q := by
  constructor
  · rintro h P Q rfl
    exact h.trans (hc.le_add P Q)
  · intro h
    obtain ⟨P, Q, e, e'⟩ := hc.attain X
    exact (h _ _ e).trans e'.ge

lemma conv_comm : f.conv g = g.conv f := hc.isConv.symm.conv_eq.symm

lemma conv_mono (hf : f ≤ h) (hg : g ≤ k) : f.conv g ≤ h.conv k :=
  (hc.mono hf hg).le_iff.mpr (fun P Q => (hc.le_add P Q).trans (add_le_add (hf _) (hg _)))

end FiniteConv

lemma le_conv_iff :
    f.FiniteConv g ∧ h ≤ f.conv g ↔ ∀ P Q, h (P + Q) ≤ f P + g Q := by
  refine ⟨fun ⟨hc, h⟩ => hc.le_iff.mp h, fun H => ?_⟩
  have hc : f.FiniteConv g := ⟨h 0, fun P => by simpa using H P (-P)⟩
  exact ⟨hc, hc.le_iff.mpr H⟩

lemma conv_nonneg (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ f.conv g :=
  (finiteConv_of_nonneg hf hg).le_iff.mpr (fun _ _ => add_nonneg (hf _) (hg _))

lemma finiteConv_of_bound (X : Plane) (b : ℝ)
    (H : ∀ P Q, P + Q = X → b ≤ f P + g Q) : f.FiniteConv g := by
  obtain ⟨K, hK⟩ := g.exists_lipschitz
  refine ⟨b - K * ‖X‖, fun P => ?_⟩
  have h : g (X + -P) - g (-P) ≤ K * ‖X‖ := by
    apply (le_abs_self _).trans
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul (X + -P) (-P)
  linarith [H P (X + -P) (by abel)]

lemma finiteConv_inf_left :
    (f ⊓ g).FiniteConv h ↔ f.FiniteConv h ∧ g.FiniteConv h :=
  ⟨fun hc => ⟨hc.mono inf_le_left le_rfl, hc.mono inf_le_right le_rfl⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_left hg.isConv).finiteConv⟩

lemma finiteConv_inf_right :
    h.FiniteConv (f ⊓ g) ↔ h.FiniteConv f ∧ h.FiniteConv g :=
  ⟨fun hc => ⟨hc.mono le_rfl inf_le_left, hc.mono le_rfl inf_le_right⟩,
    fun ⟨hf, hg⟩ => (hf.isConv.inf_right hg.isConv).finiteConv⟩

lemma conv_inf_left (hf : f.FiniteConv h) (hg : g.FiniteConv h) :
    (f ⊓ g).conv h = f.conv h ⊓ g.conv h :=
  (hf.isConv.inf_left hg.isConv).conv_eq

lemma conv_inf_right (hf : h.FiniteConv f) (hg : h.FiniteConv g) :
    h.conv (f ⊓ g) = h.conv f ⊓ h.conv g :=
  (hf.isConv.inf_right hg.isConv).conv_eq

section
variable {ι : Type*} {s : Finset ι}

lemma isConv_inf' (hs : s.Nonempty) {f g : ι → PL}
    (hc : ∀ i ∈ s, IsConv (f i) h (g i)) :
    IsConv (s.inf' hs f) h (s.inf' hs g) := by
  apply isConv_of_le
  · intro P Q
    rw [inf'_apply, inf'_apply]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => f i P)
    rw [e]
    exact (Finset.inf'_le _ hi).trans ((hc _ hi).1 P Q)
  · intro X
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_inf' hs (fun i => g i X)
    obtain ⟨P, Q, hx, e'⟩ := (hc i hi).2 X
    refine ⟨P, Q, hx, ?_⟩
    rw [inf'_apply, inf'_apply, e, e']
    exact add_le_add (Finset.inf'_le (fun i => f i P) hi) le_rfl

lemma conv_inf'_left (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, (f i).FiniteConv h) :
    (s.inf' hs f).conv h = s.inf' hs (fun i => (f i).conv h) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv)).conv_eq

lemma conv_inf'_right (hs : s.Nonempty) {f : ι → PL}
    (hc : ∀ i ∈ s, h.FiniteConv (f i)) :
    h.conv (s.inf' hs f) = s.inf' hs (fun i => h.conv (f i)) :=
  (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.conv_eq

lemma finiteConv_inf'_left (hs : s.Nonempty) (f : ι → PL) :
    (s.inf' hs f).FiniteConv h ↔ ∀ i ∈ s, (f i).FiniteConv h :=
  ⟨fun hc _ hi => hc.mono (Finset.inf'_le _ hi) le_rfl,
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv)).finiteConv⟩

lemma finiteConv_inf'_right (hs : s.Nonempty) (f : ι → PL) :
    h.FiniteConv (s.inf' hs f) ↔ ∀ i ∈ s, h.FiniteConv (f i) :=
  ⟨fun hc _ hi => hc.mono le_rfl (Finset.inf'_le _ hi),
    fun hc => (isConv_inf' hs (fun i hi => (hc i hi).isConv.symm)).symm.finiteConv⟩

end

/-- Split any pair below the convolution as two pairs at the same site,
each below its corresponding input. This is also a converse criterion. -/
lemma FiniteConv.split_iff (hc : f.FiniteConv g) (p : Pair) :
    p.pl ≤ f.conv g ↔ ∃ a b : ℝ, a + b = p.b ∧
      (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g := by
  rw [hc.le_iff]
  constructor
  · intro H
    let F (P : Plane) := f P - ⟪p.site, P⟫
    let G (Q : Plane) := g Q - ⟪p.site, Q⟫
    have h (Q P) : p.b - G Q ≤ F P := by
      specialize H P Q
      rw [Pair.pl_apply, Pair.apply_def, inner_add_right] at H
      dsimp [F, G]
      linarith
    let a := ⨅ P, F P
    refine ⟨a, p.b - a, by ring, fun P => ?_, fun Q => ?_⟩
    · have ha : a ≤ F P := by
        apply ciInf_le
        exact ⟨_, Set.forall_mem_range.mpr (h 0)⟩
      exact add_le_of_le_sub_left ha
    · have ha : p.b - G Q ≤ a := le_ciInf (h Q)
      rw [Pair.pl_apply, Pair.mk_apply]
      dsimp [G] at ha
      linarith
  · rintro ⟨a, b, e, h, k⟩ P Q
    refine le_trans ?_ (add_le_add (h P) (k Q))
    simp only [Pair.pl_apply, Pair.apply_def, inner_add_right]
    linarith

lemma FiniteConv.split (hc : f.FiniteConv g) {p : Pair} (hp : p.pl ≤ f.conv g) :
    ∃ a b : ℝ, a + b = p.b ∧ (Pair.mk p.site a).pl ≤ f ∧ (Pair.mk p.site b).pl ≤ g :=
  (hc.split_iff p).mp hp

lemma IsConv.smul (hc : IsConv f g h) {a : ℝ} (ha : 0 ≤ a) :
    IsConv (a • f) (a • g) (a • h) := by
  constructor
  · intro P Q
    rw [smul_apply, smul_apply, smul_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.1 P Q) ha
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 X
    exact ⟨P, Q, e, by simp only [smul_apply, e', mul_add]⟩

lemma IsConv.preScale (hc : IsConv f g h) {a : ℝ} (ha : a ≠ 0) :
    IsConv (f.preScale a) (g.preScale a) (h.preScale a) := by
  constructor
  · intro P Q
    rw [preScale_apply, smul_add]
    exact hc.1 _ _
  · intro X
    obtain ⟨P, Q, e, e'⟩ := hc.2 (a • X)
    refine ⟨a⁻¹ • P, a⁻¹ • Q, ?_, ?_⟩
    · rw [← smul_add, e, inv_smul_smul₀ ha]
    · simp only [preScale_apply, smul_inv_smul₀ ha, e']

lemma IsConv.rescale (hc : IsConv f g h) {a : ℝ} (ha : 0 < a) :
    IsConv (f.rescale a) (g.rescale a) (h.rescale a) :=
  (hc.preScale ha.ne').smul (inv_nonneg.mpr ha.le)

lemma FiniteConv.rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).FiniteConv (g.rescale a) :=
  (hc.isConv.rescale ha).finiteConv

lemma FiniteConv.conv_rescale (hc : f.FiniteConv g) {a : ℝ} (ha : 0 < a) :
    (f.rescale a).conv (g.rescale a) = (f.conv g).rescale a :=
  (hc.isConv.rescale ha).conv_eq

lemma Homog.conv (hf : f.Homog) (hg : g.Homog) (hc : f.FiniteConv g) :
    (f.conv g).Homog := by
  have H (a : ℝ) (ha : 0 < a) (P) : f.conv g (a • P) = a * f.conv g P := by
    have h := hc.conv_rescale ha
    rw [hf.rescale_eq ha, hg.rescale_eq ha] at h
    have hp := DFunLike.congr_fun h P
    rw [rescale_apply, eq_div_iff_mul_eq ha.ne'] at hp
    rw [← hp, mul_comm]
  intro a ha P
  rcases ha.eq_or_lt with rfl | ha
  · have h := H 2 (by norm_num) 0
    simp only [smul_zero] at h
    rw [zero_smul, zero_mul]
    linarith
  · exact H a ha P

end PL
end OAI.NumberTheory.ExtendedRiemannHypothesis
