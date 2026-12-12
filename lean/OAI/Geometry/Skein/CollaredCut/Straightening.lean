import OAI.Geometry.Skein.CollaredCut.Restriction

/-!
A smooth change of the collar parameter straightens a field near any chosen level in a single
motion.
-/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Skein TangleCategory EnhancedSewing PhasedTangle FramedFamily
open Set Filter Function _root_.Topology

variable {h : PhaseMode} {k m n : ℕ}

structure Reparametrization (S : Set Band) where
  f : ℝ → Band → Band
  start : f 0 = id
  smooth (z) : SmoothAt (R.prod openBand) openBand (uncurry f) z
  good (t x) : LocalDiffeoAt openBand openBand (f t) x ∨ f t x ∈ S
  fix (t) : EqOn (f t) id S
  bound : ∃ u v : Band, ∀ t x, f t x ≠ x → x ∈ Icc u v ∧ f t x ∈ Icc u v

namespace Reparametrization

variable {S : Set Band}

def Flat (w : Reparametrization S) (x y : Band) :=
  w.f 1 =ᶠ[𝓝 x] fun _ => y

lemma smooth_one (w : Reparametrization S) (t : ℝ) (x : Band) :
    SmoothAt openBand openBand (w.f t) x :=
  (w.smooth (t, x)).slice

def one (S : Set Band) : Reparametrization S where
  f _ := id
  start := rfl
  smooth _ := smoothAt_snd
  good _ _ := .inl localDiffeoAt_id
  fix _ := eqOn_refl ..
  bound := ⟨0, 0, fun _ _ h => (h rfl).elim⟩

def seq (a b : Reparametrization S) : Reparametrization S where
  f t := b.f t ∘ a.f t
  start := by rw [a.start,b.start]; rfl
  smooth z := (b.smooth _).comp (smoothAt_fst.pair (a.smooth z))
  good t x := by
    rcases b.good t (a.f t x) with h|h
    · rcases a.good t x with g|g
      · exact .inl (h.comp g)
      right
      rw [comp_apply, b.fix t g]
      exact g
    · exact .inr h
  fix t x hx := by rw [comp_apply,a.fix _ hx,id_eq,b.fix _ hx,id_eq]
  bound := by
    obtain ⟨u, v, h⟩ := a.bound
    obtain ⟨r, s, k⟩ := b.bound
    have l : Icc u v ⊆ Icc (min u r) (max v s) :=
      Icc_subset_Icc (min_le_left ..) (le_max_left ..)
    have m : Icc r s ⊆ Icc (min u r) (max v s) :=
      Icc_subset_Icc (min_le_right ..) (le_max_right ..)
    refine ⟨min u r, max v s, ?_⟩
    intro t x
    rw [comp_apply]
    by_cases A : a.f t x = x
    · rw [A]
      exact fun e => ⟨m (k t _ e).1, m (k t _ e).2⟩
    refine fun _ => ⟨l (h t _ A).1, ?_⟩

    by_cases B : b.f t (a.f t x) = a.f t x
    · rw [B]
      exact l (h t _ A).2
    · exact m (k t _ B).2

lemma seq_flat {a b : Reparametrization S} {x : Band} (hx : x ∈ S)
    (h : a.Flat x x ∨ b.Flat x x) : (a.seq b).Flat x x := by
  rcases h with h|h
  · exact h.mono fun _ e => (congrArg (b.f 1) e).trans (b.fix 1 hx)
  · apply Filter.EventuallyEq.comp_tendsto h
    simpa only [ContinuousAt, a.fix 1 hx, id_eq] using (a.smooth_one 1 x).continuous

namespace Bump

open Real
open scoped ContDiff

private def cutoff (q d x : ℝ) :=
  smoothTransition ((x-q)^2 * (d^2)⁻¹ - 1)

private def profile (q d t x : ℝ) :=
  1 - smoothTransition t * (1 - cutoff q d x)

private def raw (q d t x : ℝ) :=
  q + (x - q) * profile q d t x

variable (q d t x : ℝ)

private lemma smooth : ContDiff ℝ ∞ (uncurry (raw q d)) := by
  unfold raw profile cutoff uncurry
  fun_prop

private lemma start : raw q d 0 x = x := by simp [raw, profile]

private lemma center : raw q d t q = q := by simp [raw]

private lemma profile_both : profile q d t x ∈ Icc 0 1 := by
  have a : 0 ≤ cutoff q d x := smoothTransition.nonneg _
  have b : cutoff q d x ≤ 1 := smoothTransition.le_one _
  unfold profile
  have ht := smoothTransition.nonneg t
  constructor
  · exact sub_nonneg.mpr ((mul_le_of_le_one_right ht (by linarith)).trans
      (smoothTransition.le_one t))
  · exact sub_le_self _ (mul_nonneg ht (sub_nonneg.mpr b))

private lemma stays {A : Set ℝ} (hA : Convex ℝ A) (hq : q ∈ A) (hx : x ∈ A) :
    raw q d t x ∈ A := by
  have ⟨a, b⟩ := profile_both q d t x
  rw [raw, mul_comm, mul_sub]
  exact (show q + (profile q d t x * x - profile q d t x * q) =
      (1 - profile q d t x) • q + profile q d t x • x by rw [smul_eq_mul, smul_eq_mul]; ring) ▸
    hA hq hx (sub_nonneg.mpr b) a (sub_add_cancel _ _)

private lemma flat (hd : 0 < d) (h : |x-q| ≤ d) : raw q d 1 x = q := by
  have : cutoff q d x = 0 := smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (by
      rw [← div_eq_mul_inv, div_le_one (sq_pos_of_pos hd)]
      exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2))
  simp [raw, profile, this]

private lemma outside (hd : 0 < d) (h : 2*d ≤ |x-q|) : raw q d t x = x := by
  have b : (2*d)^2 ≤ (x-q)^2 :=
    sq_le_sq.mpr ((abs_of_pos (by positivity : 0 < 2*d)).trans_le h)
  have : cutoff q d x = 1 := smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hd)]
    nlinarith)
  simp [raw, profile, this]

private lemma slope (ne : raw q d t x ≠ q) :
    ∃ r, 0 < r ∧ HasDerivAt (raw q d t) r x := by
  let z := (x-q)^2 * (d^2)⁻¹ - 1
  let b := deriv smoothTransition z
  let k := smoothTransition t * b * 2 * (d^2)⁻¹
  have hb : 0 ≤ b := smoothTransition.monotone.deriv_nonneg
  have hk : 0 ≤ k := by
    have := smoothTransition.nonneg t
    unfold k
    positivity
  have dr : HasDerivAt (profile q d t) (k * (x-q)) x := by
    have hb' : HasDerivAt smoothTransition b z :=
      (smoothTransition.contDiff (n := 1) |>.differentiable (by simp) z).hasDerivAt
    have hinc := ((((hasDerivAt_id' x).sub_const q).fun_pow 2).mul_const
      ((d^2)⁻¹)).sub_const 1
    convert! ((((hb'.comp x hinc).const_sub 1).const_mul
      (smoothTransition t)).const_sub 1) using 1
    unfold k
    push_cast
    ring
  have pos : 0 < profile q d t x := (profile_both q d t x).1.lt_of_ne
    (fun e => ne (by rw [raw, ← e, mul_zero, add_zero]))
  refine ⟨_, ?_, (((hasDerivAt_id' x).sub_const q).mul dr).const_add q⟩
  nlinarith [mul_nonneg hk (sq_nonneg (x-q))]

private lemma regular (ne : raw q d t x ≠ q) :
    LocalDiffeoAt R R (raw q d t) x := by
  have c : ContDiff ℝ ∞ (raw q d t) :=
    (smooth q d).comp (contDiff_const.prodMk contDiff_id)
  apply SmoothAt.localDiffeoAt_inj _ _ rfl
  · exact (smoothAt_self_iff ..).mpr (.of_forall fun _ => c.contDiffAt)
  obtain ⟨r, h, dr⟩ := slope q d t x ne
  erw [d_self, dr.hasFDerivAt.fderiv]
  exact mul_left_injective₀ h.ne'

private def deform (q : Band) (d t : ℝ) (x : Band) : Band :=
  ⟨raw q d t x, stays _ _ _ _ (convex_Ioo _ _) q.prop x.prop⟩

private lemma soft (q : Band) (d) (z) :
    SmoothAt (R.prod openBand) openBand (uncurry (deform q d)) z := by
  let f := uncurry (deform q d)
  let g := Subtype.val ∘ f
  have hz : SmoothAt (R.prod openBand) R g z :=
    (smoothAt_fst.prodVec ((CutCollar.here_band _).smoothAt.comp smoothAt_snd)).post _ (smooth q d) _
  let p := CutCollar.here_band (f z)
  exact (p.localDiffeoAt_inv.smoothAt.comp hz).congr
    ((hz.continuous.eventually p.right).mono fun _ e => Subtype.ext e)

private lemma good (q : Band) (d t : ℝ) (x) (ne : deform q d t x ≠ q) :
    LocalDiffeoAt openBand openBand (deform q d t) x :=
  (ImmersionAt.of_comp
    (show ImmersionAt openBand R (Subtype.val ∘ deform q d t) x from
      ((regular q d t _ (fun e => ne (Subtype.ext e))).comp (CutCollar.here_band x)).immersionAt)
    (soft q d (t, x)).slice (CutCollar.here_band _).smoothAt).localDiffeoAt rfl

end Bump

open Bump

def Still (w : Reparametrization S) (U : Set Band) :=
  ∀ t x, x ∉ U → w.f t x = x

lemma single (z : Band) (U : Set Band) (hu : U ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 z, ∃ w : Reparametrization {q}, w.Flat z q ∧ w.Still U := by
  obtain ⟨⟨u, v⟩, ⟨l, r⟩, e⟩ := (nhds_basis_Ioo z).mem_iff.mp hu
  obtain ⟨a, ap, b⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds l r)
  let d := a/3
  have dp : 0 < d := by unfold d; linarith
  filter_upwards [Metric.ball_mem_nhds z dp]
  intro q h
  replace h := Metric.mem_ball.mp h
  have qq : q ∈ Icc u v :=
    Ioo_subset_Icc_self (b (Metric.mem_ball.mpr (h.trans (by unfold d; linarith))))
  have loc (t x) (ne : deform q d t x ≠ x) : x ∈ Ioo u v := by
    have h' : dist x q < 2*d :=
      lt_of_not_ge fun k => ne (Subtype.ext (outside _ _ _ _ dp
        ((Real.dist_eq ..) ▸ (show 2*d ≤ dist x.val q.val from k))))
    exact b (Metric.mem_ball.mpr ((dist_triangle x q z).trans_lt (by unfold d at *; linarith)))

  refine ⟨⟨deform q d, ?_, soft q d, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact funext fun _ => Subtype.ext (Bump.start ..)
  · intro t x
    exact or_iff_not_imp_right.mpr (Bump.good _ _ _ _)
  · rintro t _ rfl
    exact Subtype.ext (center ..)
  · refine ⟨u, v, fun t x ne => ?_⟩
    have hx := Ioo_subset_Icc_self (loc t x ne)
    exact ⟨hx, stays (A := Icc u.val v.val) _ _ _ _ (convex_Icc _ _) qq hx⟩
  · refine eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr h))
      (fun x hx => Subtype.ext (flat _ _ _ dp ?_))
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp hx).le
  · exact fun t x hx => by_contradiction fun ne => hx (e (loc t x ne))

/-- `Reparametrization` at every level in a finite list simultaneously. -/
lemma many (S : Set Band) (hs : S.Finite) (U : Set Band) (hu : ∀ x ∈ S, U ∈ 𝓝 x) :
    ∃ w : Reparametrization S, (∀ x ∈ S, w.Flat x x) ∧ w.Still U := by
  suffices ∀ T ⊆ S, T.Finite → ∃ w : Reparametrization S, (∀ x ∈ T, w.Flat x x) ∧ w.Still U from
    this S Subset.rfl hs
  intro T sub fin
  induction T, fin using Finite.induction_on with
  | empty => exact ⟨one S, fun _ hx => hx.elim, fun _ _ _ => rfl⟩
  | @insert x T _ _ ih =>
    obtain ⟨hx, sub⟩ := insert_subset_iff.mp sub

    obtain ⟨w, k, s⟩ := (single x (U ∩ (S \ {x})ᶜ)
      (inter_mem (hu x hx) (hs.sdiff.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)))).self_of_nhds
    let a : Reparametrization S := {
      f := w.f
      start := w.start
      smooth := w.smooth
      bound := w.bound
      good := fun t y => (w.good t y).imp_right (fun e => singleton_subset_iff.mpr hx e)
      fix := by
        intro t y hy
        by_cases e : y = x
        · exact w.fix t e
        · exact s t y (fun h => h.2 ⟨hy, e⟩)
    }
    obtain ⟨b, hb, sb⟩ := ih sub
    refine ⟨a.seq b, ?_, ?_⟩
    · rintro y (e|hy)
      · cases e; exact seq_flat hx (.inl k)
      · exact seq_flat (sub hy) (.inr (hb _ hy))
    · exact fun t z hz => (congrArg (b.f t) (s t z (fun h => hz h.1))).trans (sb t z hz)

variable (w : Reparametrization S) (G : CutCollar h)

def lift (t : ℝ) (x : G.z.piece.inside.X) : G.z.piece.inside.X := by
  classical
  exact if h : ∃ z, G.band z = x
    then G.band (h.choose.1, w.f t h.choose.2)
    else x

lemma at_band (t y r) :
    w.lift G t (G.band (y, r)) = G.band (y, w.f t r) := by
  have h : ∃ z, G.band z = G.band (y, r) := ⟨_, rfl⟩
  rw [lift, dite_eq_left h, G.inj h.choose_spec]

lemma end_lift : w.lift G 0 = id := by
  funext x
  rw [lift, w.start]
  split
  · rename_i e
    exact e.choose_spec
  rfl

lemma where_change {t x} (ne : w.lift G t x ≠ x) :
    ∃ y r, G.band (y, r) = x ∧ w.f t r ≠ r := by
  by_cases h : x ∈ range G.band
  · obtain ⟨⟨y, r⟩, rfl⟩ := h
    rw [at_band] at ne
    exact ⟨y, r, rfl, fun e => ne (by rw [e])⟩
  · exact (ne (dite_eq_right h)).elim

lemma near_out {x : G.z.piece.inside.X} (h : x ∉ range G.band) :
    ∀ᶠ z in 𝓝 x, ∀ t, w.lift G t z = z := by
  obtain ⟨u, v, b⟩ := w.bound
  filter_upwards [(G.proper u v).isOpen_compl.mem_nhds
    (fun hx => h (image_subset_range _ _ hx))] with z hz t
  by_contra ne
  obtain ⟨y, r, rfl, k⟩ := w.where_change G ne
  exact hz ⟨(y, r), (b t r k).1, rfl⟩

lemma lift_smooth (z) :
    SmoothAt (R.prod G.inner) G.inner (uncurry (w.lift G)) z := by
  obtain ⟨t, x⟩ := z
  by_cases h : x ∈ range G.band
  · obtain ⟨p, rfl⟩ := h
    let H := G.localDiffeoAt p
    let k (z : ℝ × G.inner.X) := H.inv z.2
    have hk : SmoothAt (R.prod G.inner) G.collarDomain k (t, G.band p) :=
      H.localDiffeoAt_inv.smoothAt.comp smoothAt_snd
    refine ((G.localDiffeoAt _).smoothAt.comp
      (hk.fst.pair ((w.smooth _).comp (smoothAt_fst.pair hk.snd)))).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually H.right] with z e
    exact (w.at_band G z.1 _ _).symm.trans (congrArg _ e)
  · exact smoothAt_snd.congr
      ((continuous_snd.continuousAt.eventually (w.near_out G h)).mono fun z e => (e z.1).symm)

abbrev line (t : ℝ) : G.Y.X × Band → G.Y.X × Band :=
  Prod.map id (w.f t)

lemma line_smooth (t p) :
    SmoothAt G.collarDomain G.collarDomain (w.line G t) p :=
  smoothAt_fst.pair ((w.smooth_one _ _).comp smoothAt_snd)

def field (t : ℝ) (a : Field G.inner) : Field G.inner :=
  gaugePull G.inner (w.lift G t) 1 a

lemma field_zero (a : Field G.inner) :
    w.field G 0 a = a := by rw [field, end_lift, gaugePull_id]

lemma band_pullField (t a) :
    gaugePull G.collarDomain G.band 1 (w.field G t a) =
      gaugePull (B := G.collarDomain) G.collarDomain (w.line G t) 1
        (gaugePull G.collarDomain G.band 1 a) := by
  funext p
  rw [field, CutCollar.pullField_comp (g := w.lift G t) (G.localDiffeoAt p).smoothAt
      (w.lift_smooth G (t, _)).slice,
    CutCollar.pullField_comp (w.line_smooth G t p) (G.localDiffeoAt _).smoothAt]
  rw [show w.lift G t ∘ G.band = G.band ∘ w.line G t from
    funext fun _ => w.at_band ..]

lemma slice (t a r) :
    G.slice r (w.field G t a) = G.slice (w.f t r) a := by
  funext y
  rw [field, CutCollar.slice, CutCollar.pullField_comp (f := G.sliceMap r) (g := w.lift G t)
      (G.sliceMap_smooth _ _) (w.lift_smooth G (t, _)).slice,
    show w.lift G t ∘ G.sliceMap r = G.sliceMap (w.f t r) from
      funext fun _ => w.at_band ..]
  rfl

variable {w G}

lemma crosses {t r a} (h : G.TransverseToSlice a (w.f t r)) :
    G.TransverseToSlice (w.field G t a) r := by
  intro y hy
  rw [slice]
  apply h y
  intro he
  refine hy (pullFrame_mono (A := G.inner) (f := w.lift G t) (b := a.frame) (b' := 0) ?_)
  rw [CutCollar.sliceMap, at_band]
  exact he

variable (w G)

lemma surj (t) (x : DecoratedTangle G.Signature) (tr : ∀ r ∈ S, G.TransverseToSlice x.field r)
    (z) (hz : w.lift G t z ∈ TangleCategory.support x.field.frame) :
    Surjective ((w.field G t x.field z).frame) := by
  have hs := (x.compatible _).regularFrame.surjective hz
  by_cases h : z ∈ range G.band
  · obtain ⟨⟨y, r⟩, rfl⟩ := h
    rw [at_band] at hz hs
    rcases w.good t r with g|g
    · -- Pullback on page is also surjective.
      have a :
          Surjective ((gaugePull G.collarDomain G.band 1 (w.field G t x.field) (y, r)).frame) := by
        rw [band_pullField]
        exact (hs.comp (G.localDiffeoAt _).bij.2).comp (localDiffeoAt_id.prod g).bij.2
      exact Surjective.of_comp a
    · have a : Surjective ((G.slice r (w.field G t x.field) y).frame) := by
        rw [slice]
        exact tr _ g y hz
      exact Surjective.of_comp a

  · exact hs.comp (localDiffeoAt_id.congr
      ((w.near_out G h).mono fun _ e => (e t).symm)).bij.2

lemma hasPhase (t) (x : DecoratedTangle G.Signature) (tr : ∀ r ∈ S, G.TransverseToSlice x.field r) :
    CompatibleField h G.inner 1 (w.field G t x.field) :=
  fun z => (x.compatible _).pull (w.lift_smooth G (t, z)).slice
    (.of_forall fun _ => trivial) GaugeAt.refl (w.surj G _ _ tr z)

lemma tail {J : Type} {a : J → Field G.inner}
    (ha : UniformEnds (fun _ => G.Signature) a) :
    ∀ᶠ z in cocompact G.z.piece.inside.X, ∀ j t, w.field G t (a j) z = a j z := by
  obtain ⟨u, v, b⟩ := w.bound
  obtain ⟨K, hk, e⟩ := mem_cocompact.mp (G.tail ha u v)
  filter_upwards [((hk.prod (CutCollar.bandIcc u v)).image G.continuous_band).compl_mem_cocompact]
    with z hz j t
  by_cases h : z ∈ G.band '' (Prod.snd ⁻¹' Icc u v)
  · obtain ⟨⟨y, r⟩, hr, rfl⟩ := h
    have fr : w.f t r ∈ Icc u v := by
      by_cases hh : w.f t r = r
      · rw [hh]; exact hr
      · exact (b t r hh).2
    have ny : y ∉ K := fun hy => hz ⟨(y, r), ⟨hy, hr⟩, rfl⟩
    rw [e ny _ hr, field]
    exact (gaugePull_mono (c := 0) (by rw [at_band]; exact e ny _ fr j)).trans (congrFun (gaugePull_zero _) _)
  · have l : w.lift G t =ᶠ[𝓝 z] id := by
      filter_upwards [(G.proper u v).isOpen_compl.mem_nhds h] with z hz
      by_contra ne
      obtain ⟨y, r, rfl, k⟩ := w.where_change G ne
      exact hz ⟨(y, r), (b t r k).1, rfl⟩
    exact (gaugePull_germ _ l rfl).trans (congrFun (gaugePull_id _) _)

/-- Pull an actual if all the selected levels transverse. -/
def act (t : ℝ) (x : DecoratedTangle G.Signature) (tr : ∀ r ∈ S, G.TransverseToSlice x.field r) :
    DecoratedTangle G.Signature :=
  realizeNear (w.hasPhase G _ _ tr) x
    ((w.tail G (UniformEnds.act x)).mono fun _ e => e () t)

lemma family {P : OpenManifold k} {s : Set P.X} {x x' : P.X → DecoratedTangle G.Signature}
    (hx : DecoratedTangleFamilyOn P s x) (tr : ∀ j ∈ s, ∀ r ∈ S, G.TransverseToSlice (x j).field r)
    (t : P.X → ℝ) (ht : ∀ j ∈ s, SmoothGermWithin P R t s j)
    (e : ∀ j ∈ s, (x' j).field = w.field G (t j) (x j).field) :
    DecoratedTangleFamilyOn P s x' := by
  refine DecoratedTangleFamilyOn.of_near hx
    ((w.tail G (UniformEnds.family hx)).mono fun _ a j hj => by
      rw [e _ hj]; exact a ⟨j, hj⟩ (t j)) ?_
  intro z hz
  let F : P.X × G.inner.X → G.inner.X :=
    fun z => w.lift G (t z.1) z.2
  have hs : SmoothGermWithin (P.prod G.inner) G.inner F (Prod.fst ⁻¹' s) z :=
    (w.lift_smooth G _).compOn
      (((ht _ hz).comp smoothAt_fst.smoothGermWithin hz self_mem_nhdsWithin).pair smoothAt_snd.smoothGermWithin) hz
  refine ((hx.compatible («over» F z) hz).pull (L := 1) (area hz) hs
    self_mem_nhdsWithin GaugeAt.refl
    (w.surj G _ _ (tr _ hz) _)).congr (area hz) (.refl ..) ?_
  exact eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => congrFun (e _ hz).symm _)

variable {w G}

lemma Flat.through {J : Type} {x : J → DecoratedTangle G.Signature}
    {r q : Band} (wf : w.Flat r q)
    (p : J → PhasedPoints h G.Y)
    (e : ∀ j, (boundaryOfBeads (p j)).field = G.slice q (x j).field) :
    G.ConstantNear (fun j => w.field G 1 (x j).field) r p := by
  unfold Flat at wf
  filter_upwards [wf.eventuallyEq_nhds] with u hu j y
  rw [field, e, CutCollar.slice]
  let f := w.lift G 1 ∘ G.band
  have h : f =ᶠ[𝓝 (y, u)] G.sliceMap q ∘ Prod.fst := by
    filter_upwards [continuous_snd.continuousAt.eventually hu]
    intro ⟨a, b⟩ (k : w.f 1 b = q)
    change w.lift G 1 (G.band (a, b)) = G.band (a, q)
    rw [at_band, k]
  exact (CutCollar.pullField_comp (G.localDiffeoAt _).smoothAt (w.lift_smooth G ((1 : ℝ), _)).slice
      _).trans
    ((gaugePull_germ _ h rfl).trans
      (CutCollar.pullField_comp smoothAt_fst (G.sliceMap_smooth _ _) _).symm)

/-- Throughout a compact time interval, preserve uniform through data. -/
lemma keep (w : Reparametrization S)
    {J : Type} {a : J → Field G.inner} {p : J → PhasedPoints h G.Y} {r}
    (hr : r ∈ S) (th : G.ConstantNear a r p)
    (t : J → ℝ) {I} (hI : IsCompact I) (ht : ∀ j, t j ∈ I) :
    G.ConstantNear (fun j => w.field G (t j) (a j)) r p := by
  let H (u : Band) := ∀ j y, gaugePull G.collarDomain G.band 1 (a j) (y, u) =
    gaugePull G.collarDomain Prod.fst 1 (boundaryOfBeads (p j)).field (y, u)
  have hh : ∀ᶠ u in 𝓝 r, ∀ v ∈ I, H (w.f v u) := by
    apply hI.eventually_forall_of_forall_eventually
    intro v _
    have tend := (w.smooth (v, r)).continuous.tendsto.comp
      (continuous_swap.tendsto (r, v))
    have hfix : uncurry w.f (v, r) = r := w.fix v hr
    rw [hfix] at tend
    exact tend.eventually th
  filter_upwards [hh] with u hu j y
  rw [band_pullField]
  refine Eq.trans ?_ (CutCollar.pullField_comp (w.line_smooth G (t j) (y, u)) smoothAt_fst
    (boundaryOfBeads (p j)).field)
  exact gaugePull_mono (hu _ (ht j) j y)

end Reparametrization

namespace CutCollar

lemma straighten (G : CutCollar h) (x : DecoratedTangle G.Signature) (r : Band) :
    ∃ f : ℝ → DecoratedTangle G.Signature, f 0 = x ∧ DecoratedTangleFamilyOn R univ f ∧
      ∃ p, G.Spans (f 1) r p := by
  obtain ⟨q, hq, w, wf, -⟩ := ((G.transverseToSlice_often x r).and_eventually
    (Reparametrization.single r univ univ_mem)).exists
  obtain ⟨p, e⟩ := G.exists_pointLabel x q hq
  have tr : ∀ r ∈ ({q} : Set Band), G.TransverseToSlice x.field r := by simpa
  refine ⟨fun t => w.act G t x tr, DecoratedTangle.ext (w.field_zero G _), ?_, p, ?_⟩
  · exact w.family G (.const x) (fun _ _ => tr) id (fun _ _ => smoothAt_id.smoothGermWithin)
      (fun _ _ => rfl)
  · exact wf.through (x := fun _ => x) _ (fun _ => e)

end CutCollar

end

end OAI.Geometry.Skein.CollaredCut
