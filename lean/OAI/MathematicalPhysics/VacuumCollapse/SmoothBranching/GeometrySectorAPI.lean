module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sector.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereRide

/-!
# Sector transfer

The through-ray aspects of Xc and their persistence (Xc3 etc.), including
under slow cycling. We use a stage with spacelike future edge ("gate").
The aperture transfer principle uses tracking in I of the past labels;
probe transfer uses also comparison in physical coordinates, and the
compatibility of corrections in an inner region of I.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace Geometry.Sector

open Bichar Cyl Real Set Filter Ultra
open scoped Topology Matrix.Norms.Elementwise

/-! ## Through a cap -/

/-- Before reaching cap level. -/
def before (cap : ℝ) : Set (V 4) := X ∩ {z | lat z < cut cap}

/-- Latitude temporal at the cap level. -/
structure Gate (cap : ℝ) (g : Fabric) : Prop where
  large : 0.14 ≤ cap
  live : Live g
  rising : ∀ z ∈ X, lat z = cut cap → Rising (SmoothBranching.Cone.ofSlice (met g z)) z lat

section Stage
variable {b cap rho : ℝ} {locus : Set (V 3)} {ok : Rule} {g : Fabric}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Base.gate (hg : Cyl.Base g) (hl : Live g)
    (hb : cap ∈ Icc 0.182 0.203) : Gate cap g := by
  refine ⟨le_trans (by norm_num) hb.1, hl, fun z _ hz => hg.rising_lat ?_⟩
  rw [hz]
  obtain ⟨h, h'⟩ := hb
  exact ⟨cut_strictMonoOn.monotoneOn (by norm_num) (by simp; linarith) h,
    cut_strictMonoOn.monotoneOn (by simp; linarith) (by norm_num) h'⟩

lemma isOpen_before : IsOpen (before cap) :=
  isOpen_iff_mem_nhds.2 fun _ hz =>
    inter_mem (isOpen_X.mem_nhds hz.1)
      ((contDiffAt_lat (k := 1) hz.1).continuousAt (Iio_mem_nhds hz.2))

lemma before_subset : before cap ⊆ stage cap :=
  fun z h => ⟨h.1, show lat z ≤ cut cap from le_of_lt h.2⟩

lemma stage_subset : stage cap ⊆ X := inter_subset_left

lemma stage_mono (hb : 0 < b) (h : b ≤ cap) : stage b ⊆ stage cap :=
  fun _ hx => ⟨hx.1, hx.2.trans (cut_strictMonoOn.monotoneOn hb (hb.trans_le h) h)⟩

lemma stage_domI (h : 0 < cap) : stage cap ⊆ domI :=
  fun _ hx => mem_domI_of_lat hx.1 (lt_of_le_of_lt hx.2 (cut_lt_one h))

lemma zone_before (h : 0.14 ≤ cap) (hb : ∀ x ∈ locus, rad x < cap) :
    zone locus ⊆ before cap := by
  intro z hz
  refine ⟨domI_subset_X hz.1, show lat z < cut cap from not_le.mp fun hle => ?_⟩
  rw [← ofI_toI hz.1] at hle
  exact not_le.mpr (hb _ hz.2)
    ((le_lat_ofI (radiusAt_half.le.trans (by linarith))).mp hle)

lemma tube_before (h : 0.14 ≤ cap) (hr : rho < cap) :
    tube rho ⊆ before cap :=
  zone_before (locus := {x | rad x ≤ rho}) h fun _ hx => lt_of_le_of_lt hx hr

lemma Base.zone_before (h : Base rho ok locus) (hb : 0.182 ≤ cap) :
    zone locus ⊆ before cap :=
  Sector.zone_before (by linarith) fun x hx => lt_of_le_of_lt (h.band x hx).2 (by linarith)

lemma after_crossing {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (hf : ∀ t ∈ Icc a b, ContinuousAt f t)
    (hd : ∀ t ∈ Icc a b, f t = c → 0 < deriv f t)
    (ha : c ≤ f a) : c < f b := by
  have slope_pos (t : ℝ) (ht : t ∈ Icc a b) (he : f t = c) :
      ∀ᶠ x in 𝓝[≠] t, (c < f x ∧ t < x) ∨ (f x < c ∧ x < t) := by
    have hp := hd t ht he
    have h := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt.tendsto_slope
    filter_upwards [h.eventually (lt_mem_nhds hp)]
    simp [slope_def_field, div_pos_iff, he]
  have hs : Icc a b ⊆ f ⁻¹' Ici c := by
    have hc : ContinuousOn f (Icc a b) := fun t ht => (hf t ht).continuousWithinAt
    apply IsClosed.Icc_subset_of_forall_mem_nhdsWithin _ (show a ∈ f ⁻¹' Ici c from ha)
    · rintro t ⟨htf, ht⟩
      rcases (show c ≤ f t from htf).lt_or_eq with h | h
      · exact (hf t (Ico_subset_Icc_self ht)).continuousWithinAt (Ici_mem_nhds h)
      filter_upwards [(slope_pos t (Ico_subset_Icc_self ht) h.symm).filter_mono
        (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with x hx htx
      exact (hx.resolve_right fun hh => hh.2.not_ge (le_of_lt htx)).1.le
    · rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hb := right_mem_Icc.mpr hab.le
  refine lt_of_le_of_ne (hs hb) fun he => ?_
  obtain ⟨x, hx, hx'⟩ := (((slope_pos b hb he.symm).filter_mono
    (nhdsLT_le_nhdsNE _)).and (eventually_mem_set.mpr (Ico_mem_nhdsLT hab))).exists
  exact (hx.resolve_left fun hh => hx'.2.not_ge hh.2.le).1.not_ge
    (hs (Ico_subset_Icc_self hx'))

variable {q t u s : ℝ} {e : Phase}

private lemma lat_cont (ht : Through (met g) X q e t) :
    ContinuousAt (fun y => lat (tx y (ray (met g) q e y).1)) t :=
  (contDiffAt_lat (k := 1) ht.finish).continuousAt.comp
    (f := fun r => tx r (ray (met g) q e r).1) ht.lives.base_deriv.continuousAt

namespace Gate
variable (G : Gate cap g)
include G

lemma deriv_pos (ht : Through (met g) X q e t)
    (hc : lat (tx t (ray (met g) q e t).1) = cut cap) :
    0 < deriv (fun y => lat (tx y (ray (met g) q e y).1)) t := by
  change 0 < deriv (lat ∘ _) t
  have h := (contDiffAt_lat (k := 1) ht.finish).differentiableAt one_ne_zero
  rw [(h.hasFDerivAt.comp_hasDerivAt _ ht.lives.base_deriv).deriv]
  refine G.rising _ ht.finish hc _
    (tang_causal ht.lives.finish.1.sliced ht.lives.finish.2) ?_
  exact fun he => by simpa [tang] using congrFun he 0

lemma after (ht : Through (met g) X q e t) (h : q < t)
    (hq : cut cap ≤ lat (tx q e.1)) :
    cut cap < lat (tx t (ray (met g) q e t).1) :=
  after_crossing (f := fun y => lat (tx y (ray (met g) q e y).1)) h
    (fun _ hy => lat_cont (ht.sub (Icc_subset_uIcc hy)))
    (fun _ hy => G.deriv_pos (ht.sub (Icc_subset_uIcc hy)))
    (by simpa [ray_self])

lemma before_of_finish (ht : Through (met g) X q e t) (h : q < t)
    (hend : tx t (ray (met g) q e t).1 ∈ stage cap) :
    tx q e.1 ∈ before cap :=
  ⟨ht.start, show lat _ < cut cap from lt_of_not_ge fun h' =>
    (G.after ht h h').not_ge hend.2⟩

lemma before_of_earlier (ht : Through (met g) X q e t)
    (hu : Through (met g) X q e u) (h : t < u)
    (hend : tx u (ray (met g) q e u).1 ∈ stage cap) :
    tx t (ray (met g) q e t).1 ∈ before cap :=
  G.before_of_finish (ht.changeStart hu) h (by rwa [ht.lives.comp hu.lives])

lemma past_before (ht : Through (met g) X q e t) (h : t < q)
    (hq : tx q e.1 ∈ stage cap) :
    tx t (ray (met g) q e t).1 ∈ before cap :=
  G.before_of_earlier ht (ht.sub left_mem_uIcc) h (by rwa [ray_self])

lemma past (ht : Through (met g) X q e t) (h : t ≤ q)
    (hq : tx q e.1 ∈ stage cap) :
    Through (met g) (stage cap) q e t := by
  refine ⟨ht.lives, fun y hy => ?_⟩
  have hy' : y ∈ Icc t q := by rwa [← uIcc_of_ge h]
  rcases hy'.2.lt_or_eq with hyq | rfl
  · exact before_subset (G.past_before (ht.sub hy) hyq hq)
  · rwa [ray_self]

lemma future (ht : Through (met g) X q e t) (h : q ≤ t)
    (hend : tx t (ray (met g) q e t).1 ∈ stage cap) :
    Through (met g) (stage cap) q e t := by
  refine ⟨ht.lives, fun y hy => ?_⟩
  have hy' : y ∈ Icc q t := by rwa [← uIcc_of_le h]
  rcases hy'.2.lt_or_eq with hyt | rfl
  · exact before_subset (G.before_of_earlier (ht.sub hy) ht hyt hend)
  · exact hend

lemma exit (ht : Through (met g) X q e t) (h : q ≤ t) (hq : tx q e.1 ∈ before cap)
    (hend : cut cap ≤ lat (tx t (ray (met g) q e t).1)) :
    Exit g cap q e := by
  let f u := lat (tx u (ray (met g) q e u).1)
  have hc : ContinuousOn f (Icc q t) :=
    fun _ hu => (lat_cont (ht.sub (Icc_subset_uIcc hu))).continuousWithinAt
  have hlt : f q < cut cap := by simpa [f, ray_self] using hq.2
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc h hc ⟨hlt.le, hend⟩
  have hqu : q < u := lt_of_le_of_ne hu.1 (fun h' => hlt.ne (h'.symm ▸ he))
  have hu' := ht.sub (Icc_subset_uIcc hu)
  exact ⟨u, hqu, G.future hu' hqu.le ⟨hu'.finish, he.le⟩, he⟩

lemma last (ht : Through (met g) X q e t)
    (hend : cut cap ≤ lat (tx t (ray (met g) q e t).1))
    (hu : Through (met g) (stage cap) q e u) : u ≤ t :=
  le_of_not_gt fun h =>
    not_lt_of_ge hend (G.before_of_earlier ht (hu.mono stage_subset) h hu.finish).2

lemma pos : 0 < cap := lt_of_lt_of_le (by norm_num) G.large

end Gate

/-- Future exit time. -/
def landing (g : Fabric) (cap q : ℝ) (e : Phase) : ℝ :=
  Classical.epsilon fun t => q < t ∧ Through (met g) (stage cap) q e t ∧
    lat (tx t (ray (met g) q e t).1) = cut cap

namespace Exit
variable (he : Exit g cap q e)
include he

lemma spec :
    q < landing g cap q e ∧ Through (met g) (stage cap) q e (landing g cap q e) ∧
    lat (tx (landing g cap q e) (ray (met g) q e (landing g cap q e)).1) = cut cap :=
  Classical.epsilon_spec he

lemma before (G : Gate cap g) : tx q e.1 ∈ before cap :=
  G.before_of_finish (he.spec.2.1.mono stage_subset) he.spec.1 he.spec.2.1.finish

lemma le_landing (G : Gate cap g) (ht : Through (met g) (stage cap) q e t) :
    t ≤ landing g cap q e :=
  G.last (he.spec.2.1.mono stage_subset) he.spec.2.2.ge ht

lemma eq_landing (G : Gate cap g) (ht : Through (met g) (stage cap) q e t)
    (hend : lat (tx t (ray (met g) q e t).1) = cut cap) : t = landing g cap q e :=
  le_antisymm (he.le_landing G ht) (G.last (ht.mono stage_subset) hend.ge he.spec.2.1)

lemma shrink (G : Gate b g) (hb : b ≤ cap) (hq : tx q e.1 ∈ Sector.before b) : Exit g b q e :=
  G.exit (he.spec.2.1.mono stage_subset) he.spec.1.le hq
    (he.spec.2.2.ge.trans' (cut_strictMonoOn.monotoneOn G.pos (G.pos.trans_le hb) hb))

end Exit

lemma Cone.shrink (h : Cone rho ok locus cap g) (G : Gate b g) (hb : b ≤ cap)
    (hr : rho < b) : Cone rho ok locus b g where
  exit ha := (h.exit ha).shrink G hb (tube_before G.large hr ha.mem)
  lens ha _ hqt ht := h.lens ha hqt (ht.mono (stage_mono G.pos hb))
  avoids ha _ hqt ht := h.avoids ha hqt (ht.mono (stage_mono G.pos hb))
  inj ha ha' he _ hqt ht ht' :=
    h.inj ha ha' he hqt (ht.mono (stage_mono G.pos hb)) (ht'.mono (stage_mono G.pos hb))

variable {h : Sheet} {f : Met}

lemma Probe.shrink (hp : Probe rho cap g h f s q e) (G : Gate b g) (hb : b ≤ cap)
    (hq : tx q e.1 ∈ before b) : Probe rho b g h f s q e :=
  { hp with
    exit := hp.exit.shrink G hb hq
    lens := fun hqt ht => hp.lens hqt (ht.mono (stage_mono G.pos hb))
    avoids := fun ht => hp.avoids (ht.mono (stage_mono G.pos hb))
    through := G.past (hp.through.mono stage_subset) hp.past.le (before_subset hq) }

lemma Pin.shrink (hp : Pin rho locus cap g h f) (G : Gate b g) (hb : b ≤ cap)
    (hq : zone locus ⊆ before b) : Pin rho locus b g h f := by
  intro z hz
  obtain ⟨s, p, he⟩ := hp z hz
  exact ⟨s, p, he.shrink G hb (by simpa using hq hz)⟩

end Stage

/-! ## Transfer hypotheses -/

/-- Weak comparison through the stage, with a seed gate. -/
structure Match (cap : ℝ) (g : Hy Fabric) (d : Hy Corr) (g₀ : Fabric) : Prop where
  gate : Gate cap g₀
  weak : ∃ U, stage cap ⊆ U ∧ Weak uf (fun _ => met g) (fun _ => d) (met g₀) U

/-- Matching corrections on inner affine slices. -/
def Linked (c d : Corr) : Prop :=
  ∀ x ∈ inside, d.Fiber (ofI x) → c.fwd x = d.fwd (ofI x)

lemma linked_unit : Linked Corr.unit Corr.unit := fun _ _ _ => rfl

lemma linked_backCorr [ChangeAPI] {b g : Fabric} (hb : Live b) (hg : Live g) (d : Corr) :
    Linked (backCorr .i b g d) d :=
  fun _ hx hd => (inside_corr hb hg hx hd).1

/-- Mild separation from the tube. -/
def AboveTube (h : Sheet) : Prop := ∀ t x, 0.01 ≤ h.r t x

lemma Base.width {rho : ℝ} {ok : Rule} {locus : Set (V 3)} (hb : Base rho ok locus) :
    rho ≤ 0.01 := hb.small.le.trans (by norm_num)

lemma Spread.mono {rho : ℝ} {ok : Rule} {h : Sheet} {f : Met} {δ δ' : ℝ}
    (hs : Spread rho ok h f δ) (hl : δ' ≤ δ) : Spread rho ok h f δ' where
  finite d hd y hy hgap := by
    obtain ⟨x, hx⟩ := hs.finite d hd y hy hgap
    refine ⟨x, fun x' hx' => ?_⟩
    obtain ⟨hb, h⟩ := hx x' (hx'.trans hl)
    exact ⟨Ioo_subset_Ioo hl (sub_le_sub_left hl rho) hb,
      fun s p hi => ⟨hl.trans_lt (h s p hi).1, hl.trans_lt (h s p hi).2⟩⟩
  infinite t θ hθ := by
    obtain ⟨x, hx⟩ := hs.infinite t θ hθ
    refine ⟨x, fun x' hx' => ?_⟩
    obtain ⟨hb, h⟩ := hx x' (hx'.trans hl)
    exact ⟨Ioo_subset_Ioo hl (sub_le_sub_left hl rho) hb,
      fun s hs p hp he => hl.trans_lt (h s hs p hp he)⟩

/-! ## Transfer API

The general transfer hypotheses use all centers (as for slow cycles).
Specializations with fixed period require only one window.

* In the I chamber we work on the full closed shell at radius `R`, using
  arena transfer. In particular, spread is automatic with some positive
  margin; moreover any given margin transfers.
* In physical coordinates it is enough to have comparison on a neighborhood
  of the stage through the cap.
* For probe transfer we also need the chamber comparison, matching
  corrections in the inner region.
-/

class API : Prop where
  transfer_round {rho : ℝ} {g : Hy Fabric} (hr : rho < 0.001)
      (ht : Ev (Cyl.Base g))
      (hf : ∀ τ : Hy ℝ, ∃ g₀, Cyl.Base g₀ ∧ Round rho g₀ ∧
        TendsCOn 0 uf (fun _ => met (dilate (exp τ) g)) (met g₀) X) :
    Ev (Round rho g)

  transfer_round_fixed {rho : ℝ} {g : Hy Fabric} {p : ℕ} {g₀ : Fabric}
      (hr : rho < 0.001) (hp : 0 < p)
      (ht : Ev (Cyl.Base g ∧ Echo p g))
      (hb : Cyl.Base g₀) (hs : Round rho g₀)
      (hf : TendsCOn 0 uf (fun _ => met g) (met g₀) X) :
    Ev (Round rho g)

  /-- Stand-alone (without arenas), fixed echo. -/
  transfer_wide_fixed {speed rho : ℝ} {g : Hy Fabric} {p : ℕ} {g₀ : Fabric}
      (hr : rho < 0.001) (hp : 0 < p)
      (ht : Ev (Cyl.Base g ∧ Echo p g))
      (hb : Cyl.Base g₀) (hs : WideAt speed rho (gi g₀))
      (hf : TendsCOn 0 uf (fun _ => g) g₀ X) :
    Ev (WideAt speed rho (gi g))

  transfer_spread {speed rho : ℝ} {ok : Rule} {locus : Set (V 3)} {δ : ℝ}
      {h : Hy Sheet} {f : Hy Met} (c : Hy Corr)
      (hvel : rho ≤ speed) (hb : Base rho ok locus) (hδ : 0 ≤ δ)
      (ht : Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c))
      (hf : ∀ τ : Hy ℝ, ∃ h₀ f₀, Sheet.ArenaWindow R h f c τ h₀ f₀ ∧
        WideAt speed rho f₀ ∧ I rho ok h₀ f₀ ∧ Spread rho ok h₀ f₀ δ) :
    Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f δ)

  transfer_spread_fixed {speed rho : ℝ} {ok : Rule} {locus : Set (V 3)} {δ P : ℝ}
      {h : Hy Sheet} {f : Hy Met} {c : Hy Corr} {h₀ : Sheet} {f₀ : Met}
      (hvel : rho ≤ speed) (hb : Base rho ok locus) (hδ : 0 ≤ δ)
      (ht : Ev (∃ ξ, h.Arena f P R ξ ∧ c.shift P = c))
      (hw : Sheet.ArenaWindow R h f c 0 h₀ f₀)
      (hw₀ : WideAt speed rho f₀) (hi : I rho ok h₀ f₀) (hs : Spread rho ok h₀ f₀ δ) :
    Ev (WideAt speed rho f ∧ I rho ok h f ∧ Spread rho ok h f δ)

  exists_spread {speed rho : ℝ} {ok : Rule} {locus : Set (V 3)}
      {h : Sheet} {f : Met} {P ξ : ℝ} (hi : I rho ok h f)
      (hvel : rho ≤ speed) (hb : Base rho ok locus) (ha : h.Arena f P R ξ) (hw : WideAt speed rho f) :
    ∃ δ > 0, Spread rho ok h f δ

  /-- Exit transfers with convergence of landing times; forward
  through-segments subconverge to through-segments of the seed. -/
  transfer_exit {cap : ℝ} {g : Hy Fabric} {g₀ : Fabric} {U : Set (V 4)}
      {q : Hy ℝ} {e : Hy Phase} {q₀ : ℝ} {e₀ : Phase}
      (ht : Ev (Gate cap g)) (hg : Gate cap g₀) (hu : stage cap ⊆ U)
      (hf : Lite uf (fun _ => met g) (met g₀) U)
      (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e) (hx : Exit g₀ cap q₀ e₀) :
    Ev (Exit g cap q e) ∧
    Near (𝓝 (landing g₀ cap q₀ e₀)) (landing g cap q e) ∧
    ∀ t : Hy ℝ, Ev (q ≤ t ∧ Through (met g) (stage cap) q e t) →
      ∃ t₀, q₀ ≤ t₀ ∧ Through (met g₀) (stage cap) q₀ e₀ t₀ ∧
        Near (𝓝 t₀) t ∧ Near (𝓝 (ray (met g₀) q₀ e₀ t₀)) (ray (met g) q e t)

  transfer_cone {rho : ℝ} {ok : Rule} {locus : Set (V 3)}
      {cap : ℝ} {g : Hy Fabric}
      (hr : rho < 0.001) (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
      (ht : Ev (Gate cap g))
      (hf : ∀ τ : Hy ℝ, ∃ g₀, ∃ d : Hy Corr, Match cap (dilate (exp τ) g) d g₀ ∧
        Cone rho ok locus cap g₀) :
    Ev (Cone rho ok locus cap g)

  transfer_cone_fixed {rho : ℝ} {ok : Rule} {locus : Set (V 3)} {cap : ℝ}
      {g : Hy Fabric} {p : ℕ} {g₀ : Fabric} {d : Hy Corr}
      (hr : rho < 0.001) (hc : Continuous (Function.uncurry ok)) (hk : IsCompact locus)
      (hp : 0 < p) (ht : Ev (Gate cap g ∧ Echo p g))
      (hm : Match cap g d g₀)
      (hs : Cone rho ok locus cap g₀) :
    Ev (Cone rho ok locus cap g)

  /-- The past beyond the entry section. -/
  earlier {cap : ℝ} {g : Fabric} {h : Sheet} {P ξ s q : ℝ} {e : Phase}
      (hg : Gate cap g) (hb : Cyl.Base g)
      (ha : h.Arena (gi g) P R ξ)
      (ht : Through (met g) (stage cap) q e (slice s))
      (hx : rad (enter g s q e).1 < 0.114)
      {u : ℝ} (hu : u ≤ s) :
    Through (met g) (stage cap) q e (slice u) ∧
    Through (gi g) (shell 0 0.114) s (enter g s q e) u ∧
    ray (met g) q e (slice u) = resize u (ray (gi g) s (enter g s q e) u)

  through_past {rho cap : ℝ} {g : Fabric} {h : Sheet} {P ξ s q : ℝ} {e : Phase}
      (hp : Probe rho cap g h (gi g) s q e)
      (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ)
      {t : ℝ} (ht : t ≤ q) :
    Through (met g) (stage cap) q e t

  /-- In particular for passage from fake to actual. -/
  probe_congr {rho cap : ℝ} {g g' : Fabric} {h : Sheet} {P ξ s q : ℝ} {e : Phase}
      (hp : Probe rho cap g h (gi g) s q e)
      (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ)
      (hg' : Gate cap g')
      (he : ∀ z ∈ stage cap \ tube rho, g' =ᶠ[𝓝 z] g) :
    Probe rho cap g' h (gi g) s q e ∧
    ∀ t, Through (met g) (stage cap) q e t →
      Through (met g') (stage cap) q e t ∧ ray (met g') q e t = ray (met g) q e t

  probe_open {rho cap : ℝ} {g : Fabric} {h : Sheet} {P ξ : ℝ}
      (hr : rho < 0.001)
      (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ) (hh : AboveTube h) :
    IsOpen {a : ℝ × ℝ × Phase | Probe rho cap g h (gi g) a.1 a.2.1 a.2.2}

  transfer_probe {rho cap : ℝ} {g : Hy Fabric} {h : Hy Sheet}
      {g₀ : Fabric} {h₀ : Sheet} {c d : Hy Corr}
      {s q : Hy ℝ} {e : Hy Phase} {s₀ q₀ : ℝ} {e₀ : Phase}
      (hr : rho < 0.001)
      (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
      (hw : Sheet.Rolls R h (gi g) c)
      (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
      (hf : Sheet.ArenaWindow R h (gi g) c 0 h₀ (gi g₀))
      (hs : Near (𝓝 s₀) s) (hq : Near (𝓝 q₀) q) (he : Near (𝓝 e₀) e)
      (hp : Probe rho cap g₀ h₀ (gi g₀) s₀ q₀ e₀) :
    Ev (Probe rho cap g h (gi g) s q e)

  transfer_pin {rho cap : ℝ} {locus : Set (V 3)}
      {g : Hy Fabric} {h : Hy Sheet} (c d : Hy Corr)
      (hr : rho < 0.001) (hk : IsCompact locus)
      (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d))
      (ha : Ev (∃ P ξ, h.Arena (gi g) P R ξ ∧ c.shift P = c))
      (hf : ∀ τ : Hy ℝ, ∃ g₀ h₀, Match cap (dilate (exp τ) g) (d.dilate (exp τ)) g₀ ∧
        Cyl.Base g₀ ∧ Sheet.ArenaWindow R h (gi g) c (-τ) h₀ (gi g₀) ∧
        Pin rho locus cap g₀ h₀ (gi g₀)) :
    Ev (Pin rho locus cap g h (gi g))

  transfer_pin_fixed {rho cap : ℝ} {locus : Set (V 3)}
      {g : Hy Fabric} {h : Hy Sheet} {p : ℕ} {c d : Hy Corr} {g₀ : Fabric} {h₀ : Sheet}
      (hr : rho < 0.001) (hk : IsCompact locus) (hp : 0 < p)
      (ht : Ev (Gate cap g ∧ Cyl.Base g ∧ AboveTube h ∧ Linked c d ∧ Echo p g))
      (ha : Ev (∃ ξ, h.Arena (gi g) (Cyl.shift p) R ξ ∧ c.shift (Cyl.shift p) = c))
      (hm : Match cap g d g₀) (hb : Cyl.Base g₀)
      (hf : Sheet.ArenaWindow R h (gi g) c 0 h₀ (gi g₀))
      (hs : Pin rho locus cap g₀ h₀ (gi g₀)) :
    Ev (Pin rho locus cap g h (gi g))

export API (transfer_round transfer_round_fixed transfer_wide_fixed transfer_spread
  transfer_spread_fixed transfer_exit transfer_cone transfer_cone_fixed earlier probe_open
  transfer_probe transfer_pin transfer_pin_fixed)

namespace I
export API (exists_spread)
end I

namespace Probe
export API (through_past probe_congr)
end Probe

variable [API]

lemma Pin.congr {rho cap : ℝ} {locus : Set (V 3)}
    {g g' : Fabric} {h : Sheet} {P ξ : ℝ} (hp : Pin rho locus cap g h (gi g))
    (hg : Gate cap g) (hb : Cyl.Base g) (ha : h.Arena (gi g) P R ξ)
    (hg' : Gate cap g') (he : ∀ z ∈ stage cap \ tube rho, g' =ᶠ[𝓝 z] g) :
    Pin rho locus cap g' h (gi g) := by
  intro z hz
  obtain ⟨s, p, h⟩ := hp z hz
  exact ⟨s, p, (h.probe_congr hg hb ha hg' he).1⟩

variable {speed rho : ℝ} {ok : Rule} {locus : Set (V 3)} {h : Hy Sheet} {f : Hy Met}

lemma transfer_I (c : Hy Corr) (hvel : rho ≤ speed) (hb : Base rho ok locus)
    (ht : Ev (∃ P ξ, h.Arena f P R ξ ∧ c.shift P = c))
    (hf : ∀ τ : Hy ℝ, ∃ h₀ f₀, Sheet.ArenaWindow R h f c τ h₀ f₀ ∧
      WideAt speed rho f₀ ∧ I rho ok h₀ f₀) :
    Ev (WideAt speed rho f ∧ I rho ok h f) := by
  have h := transfer_spread c hvel hb (δ := 0) le_rfl ht fun τ => by
    obtain ⟨h₀, f₀, hw, hw₀, hi⟩ := hf τ
    exact ⟨h₀, f₀, hw, hw₀, hi, hi.spread⟩
  filter_upwards [h] with _ hx
  exact ⟨hx.1, hx.2.1⟩

lemma transfer_I_fixed {P : ℝ} {c : Hy Corr} {h₀ : Sheet} {f₀ : Met}
    (hvel : rho ≤ speed) (hb : Base rho ok locus)
    (ht : Ev (∃ ξ, h.Arena f P R ξ ∧ c.shift P = c))
    (hw : Sheet.ArenaWindow R h f c 0 h₀ f₀)
    (hw₀ : WideAt speed rho f₀) (hi : I rho ok h₀ f₀) :
    Ev (WideAt speed rho f ∧ I rho ok h f) := by
  filter_upwards [transfer_spread_fixed hvel hb le_rfl ht hw hw₀ hi hi.spread] with _ hx
  exact ⟨hx.1, hx.2.1⟩

end Geometry.Sector

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
