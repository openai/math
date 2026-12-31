module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Low
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport.Pitch

/-!
# Vertical stress at high frequencies

First a jet estimate at any pitch. Globally support takes care of growth
of the projection into meridian coordinates. On bounded meridian data,
the estimate just uses bounded coefficients after rescaling.

Then specialize to the runaway regime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport

set_option autoImplicit false

public section
noncomputable section

open scoped Extensions.Matrix
open Ax Cal EE.Spot Ultra Meridian Filter
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology unitInterval
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {b : Budget} {k : ℕ} {p : Pitch} {A : Hy ℝ}
  {g : Hy FieldM} {f : Hy FieldV} {x : Hy (V 4)}

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma jet_smooth [ProperSpace E] {x : Hy E} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hx : ‖x‖ ≲[.base] 1) : JetAt b k 1 f x :=
  let ⟨_, hn⟩ := near_of_nb hx
  .of_near (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) hn

lemma jet_post [ProperSpace F] {x : Hy E} {f : Hy (E → F)} {g : F → G}
    (h : JetAt .base k 1 f x) (hg : ContDiff ℝ ∞ g) :
    JetAt .base k 1 (fun y => g (f y)) x :=
  h.comp_left (jet_smooth hg h.val) (.const _)
end

@[expose] def nowL : V 4 →L[ℝ] V 4 :=
  (txCLE 3).toContinuousLinearMap ∘L (ContinuousLinearMap.inr ℝ ℝ (V 3) ∘L spCLM 3)

lemma jet_now (hx : Ev (x ∈ belt)) : JetAt .base k 1 now x :=
  JetAt.of_clm (L := nowL) (.const _) (now_bound hx)

lemma jet_proj (hx : Ev (x ∈ belt)) : JetAt .base k 1 Meridian.proj x := by
  simpa only [now_shift, proj_shift] using jet_post (jet_now (k := k) hx) proj_cd

lemma jet_patch (hx : Ev (x ∈ belt)) : JetAt .base k 1 patch x := by
  simpa only [now_shift, patch_shift] using jet_post (jet_now (k := k) hx) patch_cd

variable {z : Hy Coord}

lemma unit_bounded {t : Hy ℝ} (ht : Ev (t ∈ I)) : ‖t‖ ≲[b] 1 :=
  nb_le (ht.mono fun h => by simpa [abs_of_nonneg h.1] using h.2)

lemma jet_ride (hz : ‖z‖ ≲[.base] 1) {t : Hy ℝ} (ht : Ev (t ∈ I)) :
    JetAt .base k 1 (fun p => ride p t) z :=
  jet_post ((JetAt.id hz).prodMk (.const (unit_bounded ht))) ride_cd

namespace Fleet

variable (hg : Fleet g)
include hg

lemma key_lower (hx : Ev (x ∈ belt)) (hj : Key b k p 1 (stamp g) x) :
    Key b k p 1 (lower g) x := by
  obtain ⟨_, hz, hn⟩ := hg.near_stamp hx
  exact (hj.post (.of_near ((connect_cd hz).of_le (WithTop.coe_le_coe.mpr le_top)) hn)).congr
    ((hg.metric hx).mono fun h => lower_connect_ev h.nice)

lemma key_feed (hz : ‖z‖ ≲[.base] 1) (hj : Key b k p 1 (stamp g) (base z)) :
    Key b k p 1 (feedback g) z := by
  obtain ⟨_, hc, hn⟩ := hg.near_feed hz
  have hl := hg.key_lower (.of_forall (ann_belt (ann _))) hj
  have hb : JetAt b k 1 base z := jet_smooth base_cd hz
  exact ((Key.of_jet hb).prod (hl.comp hb)).post
    (.of_near (hc.of_le (WithTop.coe_le_coe.mpr le_top)) hn)

private lemma exp_bdd (hz : ‖z‖ ≲[.base] 1) {r : Hy ℝ} (hr : ‖r‖ ≲[.base] 1) :
    Real.exp ‖r • coeff (feedback g z)‖ ≲[b] 1 := by
  obtain ⟨_, hc, hn⟩ := hg.near_feed hz
  obtain ⟨_, hn'⟩ := near_of_nb hr
  have h := (hn.map hc.continuousAt).map coeff.continuous.continuousAt
  simpa [feedback] using near_nb (b := b) (hn'.tendsto.smul h.tendsto).norm.rexp

variable (hj : ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) → Key b k p 1 (stamp g) x)
  (hc : Ev (ContDiff ℝ ∞ f))
  (hf : ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) → Key b k p A f x)
include hj hf

private lemma key_output {v : Hy (Coord → V 3)} (hz : ‖z‖ ≲[.base] 1)
    (hv : Key b k p A v z) :
    Key b k p A (fun y => feedback g y (v y, f (base y))) z :=
  (hg.key_feed hz (hj _ (.of_forall (ann _)))).apply
    (hv.prod ((hf _ (.of_forall (ann _))).comp (jet_smooth base_cd hz)))

include hc

lemma key_state (hz : ‖z‖ ≲[.base] 1) : Key b k p A (state g f) z := by
  have d : ContDiff ℝ ∞ (fun y : Coord => y.2 - 1) := contDiff_snd.sub contDiff_const
  have j := jet_smooth (b := .base) (k := k) d hz
  have j' := Key.of_jet (p := p) (j.mono_budget b.base_le)
  refine (j'.smul (Key.solve
    (a := fun q : Coord × ℝ => (q.1.2 - 1) • coeff (feedback g (ride q.1 q.2)))
    (g := fun q => drive g f (ride q.1 q.2)) ?_ ?_ ?_ ?_ ?_)).congr
    ((hg.ready.and hc).mono fun h => .of_forall (h.1.state_eq h.2))
  · exact hg.ready.mono fun h =>
      ((d.comp contDiff_fst).smul (h.matrix_cd.comp ride_cd)).of_le (WithTop.coe_le_coe.mpr le_top)
  · exact (hg.ready.and hc).mono fun h =>
      ((h.1.drive_cd h.2).comp ride_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  · intro t ht
    have r := jet_ride (k := k) hz ht
    exact j'.smul (((hg.key_feed r.val (hj _ (.of_forall (ann _)))).map coeff).comp
      (f := fun y => ride y t) (r.mono_budget b.base_le))
  · intro t ht
    have r := jet_ride (k := k) hz ht
    exact (hg.key_output hj hf r.val .zero).snd.comp (f := fun y => ride y t) (r.mono_budget b.base_le)
  · exact fun t ht => hg.exp_bdd (jet_ride (k := k) hz ht).val j.val

lemma key_data (hz : ‖z‖ ≲[.base] 1) : Key b k p A (data g f) z :=
  let j := hg.key_state hj hc hf hz
  (hg.key_output hj hf hz j).fst.prod j

lemma key_stress (hx : Ev (x ∈ belt)) : Key b k p A (stress g f) x :=
  let j := jet_proj (k := k) hx
  (Key.of_jet ((jet_patch hx).mono_budget b.base_le)).apply
    ((hg.key_data hj hc hf j.val).comp (j.mono_budget b.base_le))

omit hc in
lemma key_global [EE.Theory]
    (h : Ev (SourceV f ∧ Function.support f ⊆ box)) (x : Hy (V 4)) :
    Key b k p A (stress g f) x := by
  by_cases hx : Ev (x ∈ box)
  · exact hg.key_stress hj (h.mono fun h => h.1.cd) hf (hx.mono fun hx => ann_belt (box_ann hx))
  · rw [← ev_not] at hx
    refine Key.zero.congr ?_
    filter_upwards [hg.ready, h, hx] with i hg h hx
    exact (closed_box.isOpen_compl.eventually_mem hx).mono fun _ y =>
      Function.notMem_support.mp (mt (fun hn => hg.stress_box h.1 h.2 hn) y)

end Fleet

namespace Fleet
variable (hg : Fleet g)
include hg

lemma key_stamp (hx : Ev (x ∈ belt))
    (hj : ∀ j ∈ Set.Icc 1 k,
      ‖iteratedFDeriv ℝ (j+1) g x‖ ≲[b] p.rate ^ j) :
    Key b k p 1 (stamp g) x := by
  obtain ⟨_, -, hn⟩ := hg.near_stamp hx
  have hc := (hg.metric hx).mono fun h => (stamp_cd h.nice).fst
  have d : Key b k p 1 (fderiv ℝ g) x := by
    refine Key.mk (hc.mono fun h => h.fderiv_right (WithTop.coe_le_coe.mpr le_top)) fun j h => ?_
    by_cases he : j = 0
    · subst j
      simpa only [norm_iteratedFDeriv_zero, one_mul, pow_zero, stamp] using
        near_nb (b := b) (hn.map continuousAt_snd)
    · simpa only [norm_iteratedFDeriv_fderiv, one_mul] using hj j ⟨Nat.pos_of_ne_zero he, h⟩
  refine Key.prod (Key.mk (hc.mono fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)) ?_) d
  rintro (_|j) hj
  · simpa only [norm_iteratedFDeriv_zero, one_mul, pow_zero, stamp] using
      near_nb (b := b) (hn.map continuousAt_fst)
  · simp only [← norm_iteratedFDeriv_fderiv]
    refine (d.iter (Nat.le_of_succ_le hj)).trans ?_
    exact .mul .rfl (.of_le (p.ge.mono fun h => by positivity)
      (p.ge.mono fun h => pow_le_pow_right₀ h (Nat.le_succ _)))

open ZoomCalc
variable [Zoom] {w : ℝ}

lemma unlocked (hs : SlowMetric k w g) :
    ∀ᶠ v in 𝓝 w, ∀ hv : 0 ≤ v,
      ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) → Key thin k (note hv) 1 (stamp g) x := by
  have e : ∀ᶠ v in 𝓝 w, ∀ j ∈ Set.Icc 1 k,
      ∀ x : Hy (V 4), Ev (x ∈ sourceAnn) →
        ‖iteratedFDeriv ℝ (j+1) g x‖ ≲[thin] stepR (-j*v) :=
    (eventually_all_finite (Set.finite_Icc ..)).mpr fun j hj =>
      eventually_thin (P := (· ∈ sourceAnn)) (u := fun v => -j*v)
        (f := fun x => ‖iteratedFDeriv ℝ (j+1) g x‖)
        (by fun_prop) fun x hx => hs x hx j hj.1 hj.2
  refine e.mono fun v h hv x hx => hg.key_stamp (hx.mono fun h => ann_belt h) fun j hj => ?_
  simpa only [note_pow] using h j hj x hx

lemma runaway [EE.Theory]
    (h : Ev (SourceV f ∧ Function.support f ⊆ box))
    (hw : 0 < w) (hs : SlowMetric k w g) (hf : Wins k w f) :
    Wins k w (stress g f) := by
  have e := (((hg.unlocked hs).and hf.eventually_fits).and (lt_mem_nhds hw))
  obtain ⟨v, ⟨⟨hj, hvf⟩, hv⟩, hvw⟩ :=
    (((e.filter_mono (nhdsWithin_le_nhds (s := Set.Iio w))).and self_mem_nhdsWithin)).exists
  have hf' := (fits_iff hv.le (h.mono fun h => h.1.cd.of_le (WithTop.coe_le_coe.mpr le_top))).mp hvf
  refine Fits.wins (fun x j hj' => ?_) hvw
  have key := hg.key_global (hj hv.le) (fun x _ => hf' x) h x
  simpa only [one_mul, note_pow] using key.iter hj'

end Fleet

/-! ## Linear extension

It simplifies the API to have real transfer operators everywhere linear,
not just linear on test functions. Likewise later for K.
-/

lemma extend_relation {R E F : Type} [Field R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] (G : E → F → Prop)
    (lin : ∀ x y, G x y → ∀ x' y', G x' y' →
      ∀ a b : R, G (a • x + b • x') (a • y + b • y'))
    (zero : ∀ y, G 0 y → y = 0) :
    ∃ L : E →ₗ[R] F, ∀ x y, G x y → L x = y := by
  by_cases hz : G 0 0
  case neg =>
    exact ⟨0, fun _ _ h => (hz (by simpa using lin _ _ h _ _ h 0 0)).elim⟩
  have hadd x y (h : G x y) x' y' (h' : G x' y') : G (x+x') (y+y') := by
    simpa using lin _ _ h _ _ h' 1 1
  have hsmul x y (h : G x y) (a : R) : G (a • x) (a • y) := by
    simpa using lin _ _ h _ _ hz a 1
  have uniq x y y' (h : G x y) (h' : G x y') : y = y' :=
    sub_eq_zero.mp (zero _ (by simpa [sub_eq_add_neg] using lin _ _ h _ _ h' 1 (-1)))
  let S : Submodule R E :=
    { carrier := {x | ∃ y, G x y}
      zero_mem' := ⟨0, hz⟩
      add_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, hadd _ _ h _ _ h'⟩
      smul_mem' := fun a _ ⟨_, h⟩ => ⟨_, hsmul _ _ h a⟩ }
  choose v hv using show ∀ x : S, ∃ y, G x y from fun x => x.property
  let m : S →ₗ[R] F :=
    { toFun := v
      map_add' := fun x y => uniq _ _ _ (hv _) (hadd _ _ (hv x) _ _ (hv y))
      map_smul' := fun a x => uniq _ _ _ (hv _) (hsmul _ _ (hv x) a) }
  obtain ⟨L, hL⟩ := m.exists_extend
  refine ⟨L, fun x y h => ?_⟩
  let z : S := ⟨x, _, h⟩
  exact (LinearMap.congr_fun hL z).trans (uniq _ _ _ (hv z) h)

lemma extend_smooth (F : FieldV → FieldM)
    (lin : ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ a b : ℝ,
      F (a • f + b • g) = a • F f + b • F g) :
    ∃ L : Op, ∀ f, ContDiff ℝ ∞ f → L f = F f := by
  let G f y := ContDiff ℝ ∞ f ∧ F f = y
  obtain ⟨L, hL⟩ := extend_relation (R := ℝ) G
    (fun _ _ ⟨hf, rfl⟩ _ _ ⟨hg, rfl⟩ a b =>
      ⟨(hf.const_smul a).add (hg.const_smul b), lin _ _ hf hg a b⟩)
    (fun _ ⟨h, rfl⟩ => by simpa using lin _ _ h h 0 0)
  exact ⟨L, fun _ h => hL _ _ ⟨h, rfl⟩⟩

private lemma exists_vertical (g : FieldM) :
    ∃ J : Op, Ready g → ∀ f, ContDiff ℝ ∞ f → J f = stress g f := by
  by_cases h : Ready g
  · obtain ⟨J, hJ⟩ := extend_smooth (stress g) fun _ _ hf hf' a b =>
      h.stress_linear hf hf' a b (fun _ => rfl)
    exact ⟨J, fun _ => hJ⟩
  · exact ⟨0, fun hg => (h hg).elim⟩

/-- Linear extension of the vertical stress. -/
def vertical (g : FieldM) : Op := (exists_vertical g).choose

lemma vertical_eq {g : FieldM} (hg : Ready g) {f : FieldV} (hf : ContDiff ℝ ∞ f) :
    vertical g f = stress g f :=
  (exists_vertical g).choose_spec hg f hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Transport
