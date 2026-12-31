module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNRoundProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens

/-!
# Finite through-ray tests

Persistence on the future side of the cones: transverse exiting, so
the transfer involves only finite times. Compactness using recentering,
and weak lens comparison (including for very short segments).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector

set_option autoImplicit false
public section
noncomputable section

open Ultra.Extensions

open Bichar Cyl Real Set Filter Ultra
open scoped Topology Matrix.Norms.Elementwise

/-! ## Exit -/

namespace Proof

lemma near_tx {n : ℕ} {t : Hy ℝ} {t₀ : ℝ} {x : Hy (V n)} {x₀ : V n}
    (ht : Near (𝓝 t₀) t) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (tx t₀ x₀)) (tx t x) :=
  (ht.prodMk hx).map_nhds (txCLE n).continuous.continuousAt

lemma near_Icc {a b x : Hy ℝ} {a₀ b₀ : ℝ} (ha : Near (𝓝 a₀) a) (hb : Near (𝓝 b₀) b)
    (hx : Ev (x ∈ Icc a b)) :
    ∃ y ∈ Icc a₀ b₀, Near (𝓝 y) x := by
  obtain ⟨c, hc⟩ := exists_lt a₀
  obtain ⟨d, hd⟩ := exists_gt b₀
  have h : Ev (x ∈ Icc c d) := by
    filter_upwards [ha.mem (Ici_mem_nhds hc), hb.mem (Iic_mem_nhds hd), hx] with _ ha' hb' hx'
    exact Icc_subset_Icc ha' hb' hx'
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_near h
  exact ⟨y, ⟨ha.le hy (ev_and.mp hx).1, hy.le hb (ev_and.mp hx).2⟩, hy⟩

lemma near_uIcc {a b x : Hy ℝ} {a₀ b₀ : ℝ} (ha : Near (𝓝 a₀) a) (hb : Near (𝓝 b₀) b)
    (hx : Ev (x ∈ uIcc a b)) :
    ∃ y ∈ uIcc a₀ b₀, Near (𝓝 y) x :=
  near_Icc (ha.min hb) (ha.max hb) hx

section Ray

variable {U D : Set (V 4)}
  {f : Hy Met} {f₀ : Met} {q t : Hy ℝ} {q₀ t₀ : ℝ} {e : Hy Phase} {e₀ : Phase}
  (hf : Lite uf @f f₀ U)
  (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e) (ht : Near (𝓝 t₀) t)

include hf hq he ht

lemma ray_near (h : Through f₀ U q₀ e₀ t₀) :
    Near (𝓝 (ray f₀ q₀ e₀ t₀)) (ray f q e t) := by
  have hp := (hf.flow (q₀, e₀, t₀) h).near (hq.prodMk (he.prodMk ht))
  exact hp

lemma ev_through (hD : IsOpen D) (hu : D ⊆ U) (h : Through f₀ D q₀ e₀ t₀) :
    Ev (Through f D q e t) := by
  have hl : Ev (Lives f q e t) :=
    (hq.prodMk (he.prodMk ht)).index_pair.ev (hf.lives (q₀, e₀, t₀) (h.mono hu))
  have hm : Ev (∀ y ∈ uIcc q t, tx y (ray f q e y).1 ∈ D) := by
    simp only [ev_forall, ev_imp]
    intro y hy
    obtain ⟨y₀, hy₀, hy⟩ := near_uIcc hq ht hy
    exact (near_tx hy (ray_near hf hq he hy ((h.mono hu).sub hy₀)).fst).open hD (h.mem y₀ hy₀)
  filter_upwards [hl, hm] with _ hl' hm' using ⟨hl', hm'⟩

end Ray

private lemma post {cap q : ℝ} {g : Fabric} {U : Set (V 4)} {e : Phase}
    (hg : Gate cap g) (ho : IsOpen U) (hu : stage cap ⊆ U) (hx : Exit g cap q e) :
    ∃ t, q < t ∧ Through (met g) (U ∩ X) q e t ∧
      cut cap < lat (tx t (ray (met g) q e t).1) := by
  obtain ⟨s, hs, h, hlat⟩ := hx
  have hh := h.mono (subset_inter hu stage_subset)
  have he := hh.extend (by rw [(ho.inter isOpen_X).interior_eq]; exact hh.finish)
  obtain ⟨t, ht, hst⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi s))).and
    (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  refine ⟨t, hs.trans hst, ht, ?_⟩
  have ha := hg.after ((hh.changeStart ht).mono inter_subset_right) hst hlat.ge
  rwa [hh.lives.comp ht.lives] at ha

lemma transfer_exit {cap : ℝ} {g : Hy Fabric} {g₀ : Fabric} {U : Set (V 4)}
    {q : Hy ℝ} {e : Hy Phase} {q₀ : ℝ} {e₀ : Phase}
    (ht : Ev (Gate cap g)) (hg : Gate cap g₀) (hu : stage cap ⊆ U)
    (hf : Lite uf (fun _ => met g) (met g₀) U)
    (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e) (hx : Exit g₀ cap q₀ e₀) :
    Ev (Exit g cap q e) ∧
    Near (𝓝 (landing g₀ cap q₀ e₀)) (landing g cap q e) ∧
    ∀ t : Hy ℝ, Ev (q ≤ t ∧ Through (met g) (stage cap) q e t) →
      ∃ t₀, q₀ ≤ t₀ ∧ Through (met g₀) (stage cap) q₀ e₀ t₀ ∧
        Near (𝓝 t₀) t ∧ Near (𝓝 (ray (met g₀) q₀ e₀ t₀)) (ray (met g) q e t) := by
  -- Continue just past landing into the open comparison domain.
  obtain ⟨s, hs, h, hlat⟩ := post hg hf.op hu hx
  have h₁ := ev_through hf hq he (.const s) (hf.op.inter isOpen_X) inter_subset_left h
  have h₂ := near_tx (.const s) (ray_near hf hq he (.const s) (h.mono inter_subset_left)).fst
  have h₃ := (h₂.map (contDiffAt_lat (k := 1) h.finish.2).continuousAt).mem (Ici_mem_nhds hlat)
  have hex : Ev (Exit g cap q e) := by
    filter_upwards [ht, h₁, h₃, hq.mem (Iic_mem_nhds hs),
      (near_tx hq he.fst).open isOpen_before (hx.before hg)] with _ G h' hlat' hs' hq'
    exact G.exit (h'.mono inter_subset_right) hs' hq' hlat'
  refine ⟨hex, ?_⟩
  -- The last claim will give landing convergence by specializing.
  refine (and_iff_right_of_imp ?_).mpr ?_
  · intro hl
    obtain ⟨t₀, -, ht₀, hn, hr⟩ := hl (landing g cap q e) (by
      filter_upwards [hex] with _ hex' using ⟨hex'.spec.1.le, hex'.spec.2.1⟩)
    have hnear := (near_tx hn hr.fst).map
      (contDiffAt_lat (k := 1) ht₀.finish.1).continuousAt
    rw [← hx.eq_landing hg ht₀ (hnear.eq_of_const _)]
    · exact hn
    · filter_upwards [hex] with _ hex' using hex'.spec.2.2
  intro t ht'
  have hm : Ev (t ∈ Icc q s) := by
    filter_upwards [ht, h₁, h₃, ht'] with _ G h' hlat' ht''
    exact ⟨ht''.1, G.last (h'.mono inter_subset_right) hlat' ht''.2⟩
  obtain ⟨t₀, hm₀, hn⟩ := near_Icc hq (.const s) hm
  have h₀ := h.sub (Icc_subset_uIcc hm₀)
  have hr := ray_near hf hq he hn (h₀.mono inter_subset_left)
  refine ⟨t₀, hm₀.1, hg.future (h₀.mono inter_subset_right) hm₀.1 ?_, hn, hr⟩
  apply limit_stage h₀.finish.2 (near_tx hn hr.fst)
  filter_upwards [ht'] with _ ht'' using ht''.2.finish

end Proof

/-! ## Testing on normalized pairs -/

/-- Test at a vertex and pair of normalized directions. -/
@[expose] def PairTest (locus : Set (V 3)) (cap : ℝ) (g : Fabric) (q : ℝ) (e e' : Phase) : Prop :=
  Exit g cap q e ∧ ∀ t, q ≤ t → Through (met g) (stage cap) q e t →
    tx t (ray (met g) q e t).1 ∉ zone locus ∧
    (q < t → Lens (met g) q e t ∧
      (Through (met g) (stage cap) q e' t →
        (ray (met g) q e t).1 = (ray (met g) q e' t).1 → e.2 = e'.2))

/-- Normalized, with nonnegative score. -/
@[expose] def Active (ok : Rule) (x p : V 3) : Prop := rad p = 1 ∧ 0 ≤ ok x (-p)

/-- Test at a vertex. -/
@[expose] def Check (ok : Rule) (locus : Set (V 3)) (cap : ℝ) (g : Fabric)
    (z : V 4) : Prop :=
  ∀ p p', Active ok (sp (toI z)) p → Active ok (sp (toI z)) p' →
    PairTest locus cap g (z 0) (sp z, p) (sp z, p')

variable {rho cap : ℝ} {ok : Rule} {locus : Set (V 3)}
section Test
variable {g : Fabric} {z : V 4} {x p : V 3} {q t : ℝ} {e e' : Phase}

lemma Allowed.active (h : Allowed rho ok q e) :
    Active ok (sp (toI (tx q e.1))) (dir e.2) :=
  ⟨rad_dir h.ne, h.score⟩

lemma Active.ne (h : Active ok x p) : p ≠ 0 :=
  rad_eq_zero.not.mp (h.1 ▸ one_ne_zero)

lemma Active.allowed (h : Active ok (sp (toI z)) p) (hz : z ∈ tube rho) :
    Allowed rho ok (z 0) (sp z, p) :=
  ⟨by simpa, h.ne, by simpa [dir_eq h.1] using h.2⟩

lemma ray_fst_normed (f : Met) (q : ℝ) (e : Phase) (t : ℝ) :
    (ray f q (normed e) t).1 = (ray f q e t).1 :=
  by have h := congrArg Prod.fst (pRay_normed f q e t); exact h

lemma exit_normed : Exit g cap q (normed e) ↔ Exit g cap q e := by
  simp [Exit, ray_fst_normed]

lemma lens_normed [LensAPI] {f : Met} (h : Lives f q e t) :
    Lens f q (normed e) t ↔ Lens f q e t := by
  obtain ⟨r, hr, he⟩ := exists_rescale e
  rw [he, h.lens_rescale hr]

lemma Cone.of_check [LensAPI] (hc : ∀ z ∈ tube rho, Check ok locus cap g z) :
    Cone rho ok locus cap g := by
  have h {q : ℝ} {e e' : Phase} (ha : Allowed rho ok q e) (ha' : Allowed rho ok q e')
      (he : e.1 = e'.1) : PairTest locus cap g q (normed e) (normed e') := by
    obtain ⟨x, p⟩ := e
    obtain ⟨x', p'⟩ := e'
    cases he
    simpa using! hc _ ha.mem _ _ ha.active ha'.active
  constructor
  · intro q e ha
    exact exit_normed.mp (h ha ha rfl).1
  · intro q e ha t hlt ht
    have hs := (h ha ha rfl).2 t hlt.le (through_normed.mpr ht)
    exact (lens_normed ht.lives).mp (hs.2 hlt).1
  · intro q e ha t hle ht
    simpa [ray_fst_normed] using ((h ha ha rfl).2 t hle (through_normed.mpr ht)).1
  · intro q e e' ha ha' he t hlt ht ht' heq
    have hs := (h ha ha' he).2 t hlt.le (through_normed.mpr ht)
    exact (hs.2 hlt).2 (through_normed.mpr ht') (by simpa [ray_fst_normed])

variable {a : ℝ}

lemma PairTest.of_dilate (ha : 0 < a) (h : PairTest locus cap (dilate a g) q e e') :
    PairTest locus cap g (a * q) (blow a e) (blow a e') := by
  refine ⟨(exit_dilate ha).mp h.1, fun t => ?_⟩
  obtain ⟨t, rfl⟩ := as_mul ha.ne' t
  simp only [mul_le_mul_iff_right₀ ha, ← through_stage_dilate ha, ray_dilate ha, tx_smul,
    mem_zone_smul ha, mul_lt_mul_iff_right₀ ha, ← lens_dilate ha, blow_fst,
    smul_right_inj ha.ne', blow_snd]
  exact h.2 t

lemma Check.of_dilate (ha : 0 < a) (hz : z ∈ domI)
    (h : Check ok locus cap (dilate a g) z) :
    Check ok locus cap g (a • z) := by
  intro p p'
  rw [sp_toI_smul ha hz, sp_smul]
  exact fun hp hp' => (h p p' hp hp').of_dilate ha

end Test

/-! ## Transfer of the cone tests -/

namespace Proof

lemma near_active {x p : Hy (V 3)} {x₀ : V 3} (hc : Continuous (Function.uncurry ok))
    (hx : Near (𝓝 x₀) x) (hp : Ev (Active ok x p)) :
    ∃ p₀, Active ok x₀ p₀ ∧ Near (𝓝 p₀) p := by
  obtain ⟨hp, hs⟩ := ev_and.mp hp
  obtain ⟨p₀, hp₀, hn⟩ := (isCompact_rad_eq 1).exists_near hp
  exact ⟨p₀, ⟨hp₀, (Near.const 0).le ((hx.prodMk hn.neg).map hc.continuousAt) hs⟩, hn⟩

variable [LensAPI]
  {g : Hy Fabric} {g₀ : Fabric}

private lemma transfer_check {z : Hy (V 4)} {z₀ : V 4} {d : Hy Corr}
    (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
    (ht : Ev (Gate cap g)) (hm : Match cap g d g₀) (hs : Cone rho ok locus cap g₀)
    (hz₀ : z₀ ∈ tube rho) (hz : Near (𝓝 z₀) z) :
    Ev (Check ok locus cap g z) := by
  obtain ⟨U, hu, hf⟩ := hm.weak
  have hx := (hz.map (contDiffAt_toI hz₀.1).continuousAt).map continuous_sp.continuousAt
  simp only [Check, ev_forall, ev_imp]
  intro p p' ha ha'
  obtain ⟨p₀, ha₀, hp⟩ := near_active hc hx ha
  obtain ⟨p₀', ha₀', hp'⟩ := near_active hc hx ha'
  have h₀ := ha₀.allowed hz₀
  have h₀' := ha₀'.allowed hz₀
  have hq := hz.apply 0
  have hy := hz.map continuous_sp.continuousAt
  have he := hy.prodMk hp
  have he' := hy.prodMk hp'
  have hu₁ := transfer_exit ht hm.gate hu hf.toLite hq he (hs.exit h₀)
  have hu₂ := transfer_exit ht hm.gate hu hf.toLite hq he' (hs.exit h₀')
  simp only [PairTest, ev_forall, ev_and, ev_imp]
  refine ⟨hu₁.1, fun t hle h => ?_⟩
  obtain ⟨t₀, hle₀, ht₀, hn, hr⟩ := hu₁.2.2 t (ev_and.mpr ⟨hle, h⟩)
  constructor
  · intro hzone
    exact (hs.avoids h₀ hle₀ ht₀ (limit_zone hk ht₀.finish.1 (near_tx hn hr.fst) hzone)).elim
  intro hlt
  constructor
  · have hl := hf.lens (ht₀.mono hu) hq.tendsto hn.tendsto he.tendsto
      (hle₀.lt_or_eq.imp_left (fun hlt₀ => hs.lens h₀ hlt₀ ht₀))
    filter_upwards [hl, hlt] with _ hl' hlt' using hl' hlt'.ne
  -- Injectivity. Split off the short case, which uses all-sky uniqueness.
  intro h' heq
  suffices Ev (normed (sp z, p) = normed (sp z, p')) by
    filter_upwards [this, ha, ha'] with _ heq' hp1 hp2
    rw [normed_eq hp1.1, normed_eq hp2.1] at heq'
    exact congrArg Prod.snd heq'
  rcases hle₀.eq_or_lt with rfl | hlt₀
  · have hl := (hq.prodMk (hy.prodMk hn)).index_pair.ev (hf.allLens (hu ht₀.start))
    filter_upwards [hl, hlt, ha, ha', heq] with _ hl' hlt' hp1 hp2 heq'
    exact (hl' hlt'.ne).uniq hp1.ne hp2.ne heq'
  obtain ⟨t₀', -, ht₀', hn', hr'⟩ := hu₂.2.2 t (ev_and.mpr ⟨hle, h'⟩)
  obtain rfl := hn.unique hn'
  have heq₀ := hs.inj h₀ h₀' rfl hlt₀ ht₀ ht₀' (hr.fst.eq_of_eq hr'.fst heq)
  obtain rfl : p₀ = p₀' := by simpa [dir_eq ha₀.1, dir_eq ha₀'.1] using heq₀
  have hl := hf.lens_unique (ht₀.mono hu) (hs.lens h₀ hlt₀ ht₀)
    hq.tendsto hn.tendsto he.tendsto he'.tendsto
  filter_upwards [hl, heq] with _ hl' heq' using hl' rfl heq'

private lemma transfer_cone_centers {W : Hy ℝ → Prop} (hw : Centers W)
    (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
    (ht : Ev (Gate cap g))
    (hf : ∀ τ : Hy ℝ, W τ → ∃ b : Hy Fabric, ∃ g₀, ∃ d : Hy Corr,
      Ev (dilate (exp τ) g = b) ∧ Match cap b d g₀ ∧ Cone rho ok locus cap g₀) :
    Ev (Cone rho ok locus cap g) := by
  suffices h : Ev (∀ z ∈ tube rho, Check ok locus cap g z) by
    filter_upwards [h] with _ h' using Cone.of_check h'
  apply hw.in_tube
  intro τ hwτ y hy z hn hz
  obtain ⟨b, g₀, d, h, hm, hs⟩ := hf τ hwτ
  have hb : Ev (Gate cap b) := by
    filter_upwards [ht, h] with _ ht' h'
    rw [← h']
    exact ht'.dilate (exp_pos _)
  have hcheck := transfer_check hc hk hb hm hs hy hn
  filter_upwards [hcheck, h, hz] with _ hc' h' hz'
  rw [← h'] at hc'
  exact hc'.of_dilate (exp_pos _) hz'.1

lemma transfer_cone
    (_hr : rho < 0.001) (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
    (ht : Ev (Gate cap g))
    (hf : ∀ τ : Hy ℝ, ∃ g₀, ∃ d : Hy Corr, Match cap (dilate (exp τ) g) d g₀ ∧
      Cone rho ok locus cap g₀) :
    Ev (Cone rho ok locus cap g) :=
  transfer_cone_centers (Centers.of_all (W := fun _ => True) (fun _ => trivial))
    hc hk ht fun τ _ => by
      obtain ⟨g₀, d, hm, hs⟩ := hf τ
      exact ⟨_, g₀, d, .of_forall rfl, hm, hs⟩

omit [LensAPI] in
lemma centers_equal {p : ℕ} (hp : 0 < p) (he : Ev (Echo p g)) :
    Centers (fun τ => Ev (dilate (exp τ) g = g)) :=
  Centers.echo hp fun k => by
    filter_upwards [he] with _ he' using he'.dilate_shift _

lemma transfer_cone_fixed {p : ℕ} {d : Hy Corr}
    (_hr : rho < 0.001) (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
    (hp : 0 < p) (ht : Ev (Gate cap g ∧ Echo p g))
    (hm : Match cap g d g₀)
    (hs : Cone rho ok locus cap g₀) :
    Ev (Cone rho ok locus cap g) :=
  transfer_cone_centers (centers_equal hp (ev_and.mp ht).2)
    hc hk (ev_and.mp ht).1 fun _ he => ⟨_, _, _, he, hm, hs⟩

end Proof

/-! ## Higher convergence of landing times -/

lemma Gate.hit {g : Fabric} {q t : ℝ} {e : Phase} (hg : Gate cap g) (ht : q < t)
    (h : Through (met g) X q e t)
    (hl : lat (tx t (ray (met g) q e t).1) = cut cap) :
    Exit g cap q e ∧ t = landing g cap q e := by
  have h' := hg.future h ht.le ⟨h.finish, hl.le⟩
  have hx : Exit g cap q e := ⟨t, ht, h', hl⟩
  exact ⟨hx, hx.eq_landing hg h' hl⟩

private lemma inv_of_deriv {f : ℝ → ℝ} {x : ℝ} (h : deriv f x ≠ 0) :
    (fderiv ℝ f x).IsInvertible := by
  refine ⟨Units.mk0 _ h • ContinuousLinearEquiv.refl ℝ ℝ,
    ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one (deriv f x)

lemma tends_landing {g : Hy Fabric} {g₀ : Fabric} {q : ℝ} {e : Phase}
    (ht : Ev (Gate cap g)) (hg : Gate cap g₀)
    (hf : Plus uf (fun _ => met g) (fun _ => Corr.unit) (met g₀) X)
    (hx : Exit g₀ cap q e) :
    TendsCAt 1 uf (fun _ p => landing g cap p.1 p.2) (fun p => landing g₀ cap p.1 p.2) (q, e) := by
  let s := landing g₀ cap q e
  obtain ⟨hs, h, hl⟩ := hx.spec
  have h' := h.mono stage_subset
  let F (b : Fabric) (p : (ℝ × Phase) × ℝ) :=
    lat (tx p.2 (ray (met b) p.1.1 p.1.2 p.2).1) - cut cap
  have hF : TendsCAt 1 uf (fun _ => F g) (F g₀) ((q, e), s) := by
    have hi : TendsCAt 1 uf (fun _ => id) id ((q, e), s) := tendsCAt_id
    have hr := (hi.fst.fst.prodMk (hi.fst.snd.prodMk hi.snd)).andThen
      (hf.full (q, e, s) h')
    have hb := (hi.snd.prodMk hr.fst).post (txCLE 3).contDiff.contDiffAt
    have hc := hb.post (contDiffAt_lat h'.finish)
    have hd := hc.sub (tendsCAt_fixed (c := cut cap))
    exact hd
  have hd : deriv (fun t => F g₀ ((q, e), t)) s ≠ 0 := by
    dsimp [F]
    rw [deriv_sub_const]
    exact (hg.deriv_pos h' hl).ne'
  obtain ⟨f, f₀, hc, he, hu, hu₀, -⟩ :=
    hF.exists_implicit le_rfl (sub_eq_zero.mpr hl) (inv_of_deriv hd)
  refine hc.congr ?_ ?_
  · refine (eventually_prod_near (fun p => f inferInstance p = landing g cap p.1 p.2)).mpr ?_
    intro p hp
    have hn := hc.near hp
    rw [he] at hn
    have hr := Proof.ev_through hf.toLite hp.fst hp.snd hn isOpen_X subset_rfl h'
    filter_upwards [ht, hp.index_pair.ev hu, hp.fst.ev_lt hn hs, hr] with _ G hu' hs' hr'
    exact (G.hit hs' hr' (sub_eq_zero.mp hu')).2
  · apply eventually_iff_near.mpr
    intro p hp
    have hn := hp.map hc.contDiffAt.continuousAt
    rw [he] at hn
    have hr := (hp.fst.prodMk (hp.snd.prodMk hn)).ev (h'.eventually isOpen_X)
    filter_upwards [hp.ev hu₀, hp.fst.ev_lt hn hs, hr] with _ hu' hs' hr'
    exact (hg.hit hs' hr' (sub_eq_zero.mp hu')).2

/-! ## Local tube tests -/

namespace Proof
open SmoothBranching.Extensions

lemma transfer_round_centers {g : Hy Fabric} {W : Hy ℝ → Prop} (hw : Centers W)
    (hf : ∀ τ : Hy ℝ, W τ → ∃ b : Hy Fabric, ∃ g₀, Ev (dilate (exp τ) g = b) ∧
      Round rho g₀ ∧ TendsCOn 0 uf (fun _ => met b) (met g₀) X) :
    Ev (Round rho g) := by
  apply hw.in_tube
  intro τ hwτ y hy z hn _
  obtain ⟨b, g₀, hb, hs, hc⟩ := hf τ hwτ
  have h := (hc y (domI_subset_X hy.1)).near hn
  have hr := (h.prodMk (.const _)).ev (hs y hy).eventually
  filter_upwards [hb, hr] with _ hb' hr'
  rw [← hb'] at hr'
  exact hr' (met_symm _ _)

lemma transfer_round {g : Hy Fabric} (_hr : rho < 0.001) (_ht : Ev (Cyl.Base g))
    (hf : ∀ τ : Hy ℝ, ∃ g₀, Cyl.Base g₀ ∧ Round rho g₀ ∧
      TendsCOn 0 uf (fun _ => met (dilate (exp τ) g)) (met g₀) X) :
    Ev (Round rho g) :=
  transfer_round_centers (Centers.of_all (W := fun _ => True) (fun _ => trivial))
    fun τ _ => by
      obtain ⟨g₀, -, hs, hc⟩ := hf τ
      exact ⟨_, g₀, .of_forall rfl, hs, hc⟩

lemma transfer_round_fixed {g : Hy Fabric} {p : ℕ} {g₀ : Fabric}
    (_hr : rho < 0.001) (hp : 0 < p)
    (ht : Ev (Cyl.Base g ∧ Echo p g))
    (_hb : Cyl.Base g₀) (hs : Round rho g₀)
    (hf : TendsCOn 0 uf (fun _ => met g) (met g₀) X) :
    Ev (Round rho g) :=
  transfer_round_centers (centers_equal hp (ev_and.mp ht).2) fun _ he => ⟨_, _, he, hs, hf⟩

lemma transfer_wide {speed : ℝ} {f : Hy Met}
    (hf : ∀ z : Hy (V 4), ∀ x : V 3, rad x ≤ rho → Near (𝓝 x) (sp z) →
      ∃ f₀ t, WideAt speed rho f₀ ∧ Near (𝓝 (f₀ (tx t x))) (f z)) :
    Ev (WideAt speed rho f) := by
  simp only [WideAt, ev_forall, ev_imp]
  intro z hz v hv
  obtain ⟨x, hx, hn⟩ := (isCompact_rad_le rho).exists_near hz
  obtain ⟨v₀, hv₀, hn'⟩ := (isCompact_rad_le speed).exists_near hv
  obtain ⟨f₀, t, hw, hf⟩ := hf z x hx hn
  have hu := (near_tx (.const 1) hn').tendsto
  have h₀ := hw (tx t x) (by simpa using hx) v₀ hv₀
  have h := (hf.tendsto.bil hu hu).eventually (gt_mem_nhds h₀.1)
  filter_upwards [h] with _ h' using ⟨h', by simp⟩

lemma transfer_wide_fixed {speed : ℝ} {g : Hy Fabric} {p : ℕ} {g₀ : Fabric}
    (_hr : rho < 0.001) (hp : 0 < p)
    (ht : Ev (Cyl.Base g ∧ Echo p g))
    (_hb : Cyl.Base g₀) (hs : WideAt speed rho (gi g₀))
    (hf : TendsCOn 0 uf (fun _ => g) g₀ X) :
    Ev (WideAt speed rho (gi g)) := by
  apply transfer_wide
  intro z x _ hx
  let P := Cyl.shift p
  have hP : 0 < P := shift_pos (by exact_mod_cast hp)
  have h : Ev (∃ t ∈ Icc 0 (0 + P), gi g (tx t (sp z)) = gi g z) := by
    filter_upwards [ht] with _ ht'
    have hper : Function.Periodic (fun t => gi g (tx t (sp z))) P := by
      intro t
      have hh := ht'.2.back .i (tx t (sp z))
      rw [← tx_add, add_zero] at hh
      exact hh
    obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hP (z 0) 0).exists
    refine ⟨_, Ico_subset_Icc_self hk, ?_⟩
    simpa using hper.zsmul k (z 0)
  obtain ⟨t, ht⟩ := ev_exists.mp h
  obtain ⟨s, -, hn⟩ := isCompact_Icc.exists_near (ev_and.mp ht).1
  have hg := (tendsCOn_back (by simp) hf .i _ trivial).near (near_tx hn hx)
  exact ⟨_, s, hs, hg.congr (ev_and.mp ht).2⟩

end Proof

/-! ## Vertical variations in corrected entrance coordinates -/

namespace Proof

private lemma vert_limit {d : Hy Corr} {U : Set (V 4)} {z : Hy (V 4)} {z₀ : V 4}
    {p : V 3} (hd : TendsCorr uf @d Corr.unit U)
    (hz₀ : z₀ ∈ U) (hz : Near (𝓝 z₀) z) (hp : p ≠ 0) :
    TendsCAt 1 uf (fun _ => d.fwd z) id p := by
  have hr := hz.index_pair.ev (hd.eventually_regular z₀ hz₀)
  have hc : ∀ᶠ y in uf ×ˢ 𝓝 p, ContDiffAt ℝ 1 ((@d y.1).fwd (@z y.1)) y.2 := by
    filter_upwards [tendsto_fst.eventually hr, tendsto_snd.eventually (eventually_ne_nhds hp)]
      with y hr' hy
    have hh := (hr'.self_of_nhds.2 _ hy).1
    exact hh.comp (f := fun v => (@z y.1, v)) y.2 (contDiffAt_const.prodMk contDiffAt_id)
  have ht : Tendsto (fun y => (y.1, @z y.1, y.2)) (uf ×ˢ 𝓝 p) (uf ×ˢ 𝓝 (z₀, p)) :=
    tendsto_fst.prodMk ((hz.tendsto.comp tendsto_fst).prodMk_nhds tendsto_snd)
  refine TendsCAt.succ (N := 0) ((hd.value z₀ hz₀ p hp).comp ht)
    (hc.mono fun _ h => h.differentiableAt one_ne_zero) (.of_forall fun _ => differentiableAt_id)
    (TendsCAt.zero ((hd.vert z₀ hz₀ p hp).comp ht)
      (hc.mono fun _ h => h.continuousAt_fderiv one_ne_zero) ?_)
  exact .of_forall fun _ => (contDiffAt_id (n := 1)).continuousAt_fderiv one_ne_zero

private lemma normed_inPhase (s : ℝ) (e : Phase) :
    normed (inPhase s e) = blow (exp s) (normed e) :=
  Prod.ext rfl (dir_smul (exp_pos _) _)

private lemma link_identity {s q : ℝ} {e : Phase} {g : Fabric} {c d : Corr}
    (hl : Linked c d) (hx : tx s (enter g s q e).1 ∈ inside)
    (h : d.Fiber (tx q e.1))
    (h' : d.Fiber (tx (slice s) (ray (met g) q e (slice s)).1)) :
    normed (c.dress s (enter g s q e)) =
      blow (exp s) (pcRay (met g) d q (d.dress q e) (slice s)) := by
  let f := ray (met g) q e (slice s)
  have hx' : ofI (tx s (exp s • f.1)) = tx (slice s) f.1 := by
    rw [inside_place (show tx s (exp s • f.1) ∈ inside from hx), tx_zero, sp_tx,
      smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    rfl
  have hh := hl (tx s (exp s • f.1)) hx (by rwa [hx'])
  rw [hx'] at hh
  have he : c.dress s (enter g s q e) = inPhase s (d.dress (slice s) f) := by
    refine Prod.ext rfl ?_
    change c.fwd (tx s (exp s • f.1)) (exp (-s) • f.2) = _
    rw [hh]
    exact h'.smul (exp_pos _).le _
  have he' : d.undress q (d.dress q e) = e := Prod.ext rfl (h.left _)
  rw [he, normed_inPhase, pcRay, cRay, he']

lemma slice_cont : Continuous slice := by unfold slice; fun_prop

lemma inPhase_cont : Continuous (Function.uncurry inPhase) := by
  unfold Function.uncurry inPhase
  fun_prop

/-- Vary initial momentum and read the corrected projective ray at
entrance. There is C¹ convergence in these variables, since by
compatibility this also reads out of the corrected flow. -/
lemma dressed_limit {g : Hy Fabric} {c d : Hy Corr} {g₀ : Fabric} {U : Set (V 4)}
    {q s : Hy ℝ} {q₀ s₀ : ℝ} {x : Hy (V 3)} {e : Phase}
    (hf : Weak uf (fun _ => met g) @d (met g₀) U)
    (hl : Ev (Linked c d))
    (h : Through (met g₀) U q₀ e (slice s₀)) (hin : tx s₀ (enter g₀ s₀ q₀ e).1 ∈ inside)
    (hq : Near (𝓝 q₀) q) (hs : Near (𝓝 s₀) s) (hx : Near (𝓝 e.1) x) :
    TendsCAt 1 uf (fun _ p => normed (c.dress s (enter g s q (x, p))))
      (fun p => normed (enter g₀ s₀ q₀ (e.1, p))) e.2 := by
  have ht := hs.map slice_cont.continuousAt
  have hz := near_tx hq hx
  have hd : TendsCAt 1 uf (fun _ p => d.dress q (x, p)) (fun p => (e.1, p)) e.2 :=
    (tendsCAt_const hx.tendsto).prodMk (vert_limit hf.corr h.start hz h.lives.start.2)
  have hc := ((tendsCAt_const hq.tendsto).prodMk
    (hd.prodMk (tendsCAt_const ht.tendsto))).andThen (hf.proj (q₀, e, slice s₀) h)
  have hb : ContDiff ℝ 1 (fun p : ℝ × Phase => blow (exp p.1) p.2) := by
    unfold blow; fun_prop
  refine (((tendsCAt_const hs.tendsto).prodMk hc).post hb.contDiffAt).congr ?_ ?_
  · refine (eventually_prod_near (fun p =>
      blow (exp s) (pcRay (met g) d q (d.dress q (x, p)) (slice s)) =
        normed (c.dress s (enter g s q (x, p))))).mpr ?_
    intro p hp
    have hr := ray_near hf.toLite hq (hx.prodMk hp) ht h
    have hentry := near_tx hs ((hs.prodMk hr).map inPhase_cont.continuousAt).fst
    have h₁ := hz.index_pair.ev (hf.corr.eventually_regular _ h.start)
    have h₂ := (near_tx ht hr.fst).index_pair.ev (hf.corr.eventually_regular _ h.finish)
    filter_upwards [hl, hentry.open inside_open hin, h₁, h₂] with _ hl' hi hd₁ hd₂
    exact (link_identity hl' hi hd₁.self_of_nhds.1 hd₂.self_of_nhds.1).symm
  · exact Eventually.of_forall fun _ => (normed_inPhase _ _).symm

end Proof

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector
