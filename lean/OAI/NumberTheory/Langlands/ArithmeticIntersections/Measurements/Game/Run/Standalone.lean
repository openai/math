module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Game.Run.Joint

/-!
# Activated and box prices: assembly
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory Tensor
open scoped ENNReal RealInnerProductSpace

namespace Game

variable {p : ℕ} [Fact p.Prime] {X D N : Type} [Finite X] [Finite D]
variable {G : Game p X D} {c : LocalScene p N} {ap : Apt N}
variable {s : State c.D.data X} {g j d : Plane → ℝ}

namespace Run

variable [VerticalSystem] [Nontrivial N] [Nonempty X]
variable {s' : State c.D.data X} {g' j' d' : Plane → ℝ}

variable [SaveAPI] [Activation] [RectangleSave]

lemma pays (h : G.Run c ap s g j d) (h' : G.Run c ap s' g' j' d')
    (hv : G.Valid) :
    Pays s s' (G.bill (g ⊔ g') (j ⊔ j') (d ⊔ d') - G.bill g j d) := by
  induction h' generalizing s g j d with
  | center t =>
    simpa only [site_axis, reach, inner_axis] using h.pay_record hv (axis t)
  | record h' v ih =>
    simp only [← sup_assoc]
    exact (ih h).more_sub ((h.sup h').pay_record hv v)
  | spectator h' v ih =>
    rw [← sup_assoc]
    exact (ih h).more_sub ((h.sup h').pay_side hv v)
  | test h' t hc ht hf he hi hoff ih =>
    rw [← sup_assoc]
    exact (ih h).more_sub ((h.sup h').pay_test hv
      (hc.trans le_sup_right) (fun q => (ht q).trans le_sup_right) hf he hi
      (hoff.mono fun _ h hq => (h hq).trans le_sup_right))
  | sup h' _ ih ih' =>
    simp only [← sup_assoc]
    exact (ih h).more_sub (ih' (h.sup h'))

lemma upper (h : G.Run c ap s g j d) (hv : G.Valid) :
    s.val.price ≤ G.bill g j d := by
  obtain ⟨t,_,ht⟩ := h.origin
  have hh : (fun q : Plane => t*q.im) ≤ g := ht
  have hp := Probe.price_mono ((Run.center t).pays h hv).le_shift
  have hi : (∫ q, t*q.im ∂G.μ) = 0 := by
    simpa only [inner_axis] using hv.integral_inner (axis t)
  rwa [Probe.price_shift, Scene.price_record_id, zero_add,
    sup_eq_right.mpr hh, sup_eq_right.mpr (hh.trans h.g_le_j), sup_eq_right.mpr (hh.trans h.g_le_d),
    bill_diag, hi, mul_zero, sub_zero] at hp

omit [SaveAPI] [Activation] [RectangleSave] in
lemma record_lower (h : G.Run c ap s g j d) (hv : G.Valid) :
    (G.bill g g g : EReal) ≤ s.val.price := by
  classical
  obtain ⟨S,_,ht,rfl,hs⟩ := h.sites
  have hc : c.D.records (S.image ap.site) id ≤ s := by
    refine Finset.sup_le fun z hz => ?_
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    exact hs v hv
  have hp := Probe.price_mono (State.val_mono hc)
  rw [Scene.price_records_id _ _ (Finset.Nonempty.image ⟨_,ht⟩ _),
    c.bookLaw.width_apt] at hp
  rwa [bill_diag, hv.rate_supp]

open Filter
open scoped Topology

private lemma lower (h : G.Run c ap s g j d) (hv : G.Valid) :
    (G.bill g j d : EReal) ≤ s.val.price := by
  -- Add an auxiliary pattern with growing support m.
  let m (n : ℕ) (q : Plane) := (n:ℝ)*|⟪G.u,q⟫|
  have ex (n : ℕ) : ∃ z, G.Run c ap z (m n) (m n) (m n) := by
    let v := (n:ℝ) • G.u
    have he : reach (reach (fun q => 0*q.im) v) (-v) = m n := by
      ext q
      simp only [reach, m, v, Pi.sup_apply, zero_mul, inner_neg_left, real_inner_smul_left]
      rw [sup_assoc, ← abs_eq_max_neg, sup_eq_right.mpr (abs_nonneg _), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg n)]
    rw [← he]
    exact ⟨_, ((Run.center _).record v).record (-v)⟩

  -- Additional overlaps cost o(1).
  have lim {f} (hf : Integrable f G.μ) :
      Tendsto (fun n => G.diff (m n) (f ⊔ m n)) atTop (𝓝 0) := by
    have im (n) := (ex n).choose_spec.ig hv
    unfold diff
    simp_rw [← integral_sub (hf.sup (im _)) (im _)]
    rw [← integral_zero (μ := G.μ) Plane ℝ]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ((hf.sup (im n)).sub (im n)).1) hf.norm
      (fun n => ae_of_all _ fun q => ?_) ?_
    · rw [Pi.sup_apply, Real.norm_of_nonneg (sub_nonneg.mpr le_sup_right)]
      exact sub_le_iff_le_add.mpr (sup_le
        ((le_abs_self _).trans (le_add_of_nonneg_right (by unfold m; positivity)))
        (le_add_of_nonneg_left (norm_nonneg _)))
    · filter_upwards [G.ae_shell] with q hq
      have hl : Tendsto (fun n => m n q) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const (hv.ha.trans hq.1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hl.eventually (eventually_ge_atTop (f q))] with n hn
      rw [Pi.sup_apply, sup_eq_right.mpr hn, sub_self]
  have hb : Tendsto (fun n =>
      G.bill (g ⊔ m n) (j ⊔ m n) (d ⊔ m n) - G.bill (m n) (m n) (m n)) atTop (𝓝 0) := by
    simp_rw [(ex _).choose_spec.bill_sub (h.sup (ex _).choose_spec) hv]
    simpa only [mul_zero, add_zero] using
      ((((lim (h.ig hv)).const_mul G.wt).add ((lim (h.ij hv)).const_mul G.r.weight)).add
        ((lim (h.iD hv)).const_mul G.dwt))

  -- Compare the auxiliary pattern's records with increment from h.
  rw [← sub_zero (G.bill g j d)]
  refine le_of_tendsto (EReal.tendsto_coe.mpr (tendsto_const_nhds.sub hb)) ?_
  refine Eventually.of_forall fun n => ?_
  obtain ⟨_,h'⟩ := ex n
  have hp := (h'.record_lower hv).trans (Probe.price_mono (h.pays h' hv).le_shift)
  rw [Probe.price_shift] at hp
  rw [sub_sub_eq_add_sub, add_comm, ← sub_sub_eq_add_sub, EReal.coe_sub]
  exact (EReal.sub_le_iff_le_add (by simp [-EReal.coe_sub]) (by simp [-EReal.coe_sub])).mpr hp

omit [SaveAPI] [Activation] [RectangleSave] [VerticalSystem] [Nonempty X]
  [Finite X] [Finite D] in
private lemma diff_between {x y z}
    (hx : Integrable x G.μ) (hy : Integrable y G.μ) (hz : Integrable z G.μ)
    (h : ∀ᵐ q ∂G.μ, x q ∈ Set.uIcc (y q) (z q)) :
    G.diff x (x ⊔ y) = G.diff (x ⊔ z) (y ⊔ z) := by
  rw [diff, diff, ← integral_sub (hx.sup hy) hx, ← integral_sub (hy.sup hz) (hx.sup hz)]
  refine integral_congr_ae ?_
  filter_upwards [h] with q hq
  simp only [Pi.sup_apply]
  rcases Set.mem_uIcc.mp hq with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [sup_eq_left.mpr ha, sup_eq_right.mpr hb, sup_eq_right.mpr (ha.trans hb)]
    simp
  · rw [sup_eq_right.mpr hb, sup_eq_left.mpr ha, sup_eq_left.mpr (ha.trans hb)]

omit [Nonempty X] in
lemma runLaws (G : Game p X D) (c : LocalScene p N) (ap : Apt N) :
    Laws (G := G) (c := c) (ap := ap) where
  integrable h hv := ⟨h.ig hv, h.ij hv, h.iD hv⟩
  price h hv := (h.upper hv).antisymm (lower h hv)
  increment h _ _ _ _ h' hv := (h.pays h' hv).le_shift
  between h _ _ _ _ h' hv _ _ _ hi hg hj hd := by
    have hp := (h.pays h' hv).le_shift
    rw [h.bill_sub (h.sup h') hv,
      diff_between (h.ig hv) (h'.ig hv) hi.1 hg,
      diff_between (h.ij hv) (h'.ij hv) hi.2.1 hj,
      diff_between (h.iD hv) (h'.iD hv) hi.2.2 hd] at hp
    convert hp using 4
    rw [G.bill_eq ((h'.ig hv).sup hi.1) ((h'.ij hv).sup hi.2.1) ((h'.iD hv).sup hi.2.2),
      G.bill_eq ((h.ig hv).sup hi.1) ((h.ij hv).sup hi.2.1) ((h.iD hv).sup hi.2.2)]
    unfold diff
    ring

end Run
end Game
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
