module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.InteriorSeam.Spool
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Components
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ferries
import OAI.Analysis.AsymptoticField.MVT
import OAI.Analysis.AsymptoticField.Material
import OAI.Analysis.AsymptoticField.Flow.Linear

/-!
# Unrolling a film

* Pin coordinates, and gluing via the cell construction. The verification
  equations are local: we can read them before unrolling.
* `Unrolled`: the resulting layer chart.
* Stability through unrolling. A trajectory stays in a single pin. In its
  ribbon the velocity and its linearization transfer by affine conjugation,
  even right at an edge, since we have agreement of germs.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.InteriorSeam
open Analysis.AsymptoticField Set Filter Topology StripGridPoint

variable [Scale]

lemma regular_localize (p : StripGridPoint) : Regular (localize p) :=
  RegularOn.id.fst.prod (RegularOn.vec3 (RegularOn.id.snd.apply 0) (RegularOn.id.snd.apply 1)
    (p.regular_localQ.after (RegularOn.id.snd.apply 2)))

lemma dirDerivWithin_localize (p : StripGridPoint) (d s) :
    dirDerivWithin univ d (localize p) s = (d.1, stretch (pitch p.strip)⁻¹ d.2) := by
  have hi := (HasRegularDerivAlongAt.id (x := s) (v := d)).snd
  have h2 := (p.localQ_cd _ _).comp (hi.apply 2)
  exact (HasRegularDerivAlongAt.id.fst.prod
    ((hi.apply 0).vecCons ((hi.apply 1).vecCons (h2.vecCons .vecEmpty)))).eqn

private lemma bound (p : StripGridPoint) (x : AsymptoticVector3) :
    ‖stretch (pitch p.strip)⁻¹ x‖ ≤ ‖eta‖⁻¹ * ‖x‖ :=
  norm_stretch_le _ ((one_le_inv₀ (norm_pos_iff.mpr (cpowN_pos _).ne')).mpr norm_eta_le_one)
    (by rw [norm_inv, norm_pitch]) x

namespace Spool

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {r : Spool E} {W : Window}

lemma Regular.atPin (hr : r.Regular W) (p : StripGridPoint) :
    RegularOn (r.atPin p) (W.strip (ribbon p)) :=
  (hr _ _).comp ((RegularOn.const _).prod ((regular_localize p).mono (subset_univ _)))
    (fun _ h => ⟨p.y_mem, localize_mem h⟩)

lemma caps_of_local [ModelVectorSpace E E₀] {C b : ℝ} (hw : Real.exp 1 * W.rad ≤ Real.exp (-C))
    (hb : ‖eta‖⁻¹ * Real.exp (-C) ≤ b)
    (h : ∀ i j, ∀ x ∈ yBand.dom ×ˢ W.strip qBand.dom,
      JetBound {d | ‖d‖ ≤ b} (r i j) x (Real.exp C)) :
    r.Caps W C := by
  have h0 : 0 ≤ b := le_trans (by positivity) hb
  intro p s hs
  refine (h _ _ _ ⟨p.y_mem, localize_mem hs⟩).comp (f := fun t => (p.y, localize p t)) ?_
  refine PositiveOrderJetBound.of_dirDerivWithin_const
    ((RegularAt.const _).prod ((regular_localize p).regAt univ_mem))
    (.inr (norm_zero.trans_le h0)) ?_
  have le : Real.exp (-C) ≤ b := (le_mul_of_one_le_left (by positivity)
    ((one_le_inv₀ (norm_pos_iff.mpr (cpowN_pos _).ne')).mpr norm_eta_le_one)).trans hb
  intro d hd
  refine ⟨(0, d.1, stretch (pitch p.strip)⁻¹ d.2), max_le (norm_zero.trans_le h0)
    (max_le ((max_le hd.1 (hd.2.1.trans (max_le hw le_rfl))).trans le)
      ((bound p d.2).trans ((mul_le_mul_of_nonneg_left hd.2.2 (by positivity)).trans hb))),
    funext fun _ => ?_⟩
  exact ((HasRegularDerivAlongAt.const _).prod
    ⟨(regular_localize p).regAt univ_mem, dirDerivWithin_localize p _ _⟩).eqn

end Spool

def upper (p : StripGridPoint) := p.offset + eta * qBand.len

/-- The two endpoints of a strip. -/
def edges (p : StripGridPoint) : Set 𝓡 := {p.offset, upper p}

lemma wide_hi_pos : 0 < wide.hi :=
  (add_pos_of_nonneg_of_pos first.offset_nonneg width_pos).trans_le first.offset_end

lemma exists_cover (x : 𝓡) : ∃ p : StripGridPoint, p.Covers x := ⟨_, readPin_covers _⟩

lemma cover_mem {p : StripGridPoint} {x} (h : p.Covers x) (hx : x ∈ wide.dom) :
    x ∈ ribbon p := h.mem hx

lemma ribbon_sub (p : StripGridPoint) : ribbon p ⊆ wide.dom := fun _ => wide_mem

lemma adjacent_upper {p p' : StripGridPoint} (h : p.Adj p') : p'.offset = upper p := h.offset.symm

lemma edge_rim {p : StripGridPoint} {c} (hc : c ∈ edges p) {x}
    (hx : ‖x - c‖ ≤ wide.margin) :
    x ∈ ribbon p ∧ p.localQ x ∈ qBand.rims := by
  rcases hc with rfl | hc
  · have he := localQ_start_near hx
    refine ⟨qBand.move_mem p.strip.start_mem he, ?_⟩
    unfold Strip.start at he
    split at he
    · exact .inr he
    · exact .inl he
  · obtain rfl : c = _ := hc
    have he := localQ_stop_near hx
    refine ⟨qBand.move_mem p.strip.stop_mem he, ?_⟩
    unfold Strip.stop at he
    split at he
    · exact .inl he
    · exact .inr he

lemma outer_rim {x} (hx : x ∈ wide.rims) :
    ∃ p : StripGridPoint, p.Covers x ∧ p.localQ x ∈ qBand.rims := by
  rcases hx with hx | hx
  · rw [show wide.lo = 0 from rfl, sub_zero] at hx
    exact ⟨_, (first_near hx).1, .inl (first_near hx).2⟩
  · exact ⟨_, (last_near hx).1, .inl (last_near hx).2⟩

lemma barrier_rim {p : StripGridPoint} {c} (hc : c ∈ edges p) {x}
    (hx : ‖x - c‖ ≤ wide.margin) :
    ∃ p' : StripGridPoint, p'.Covers x ∧ p'.localQ x ∈ qBand.rims := by
  have hp : p.Covers c := by
    have h : p.offset ≤ upper p := le_add_of_nonneg_right width_pos.le
    rcases hc with rfl | hc
    · exact ⟨.inr le_rfl, .inr h⟩
    · obtain rfl : c = _ := hc
      exact ⟨.inr h, .inr le_rfl⟩
  obtain ⟨q, hq⟩ := exists_cover x
  refine ⟨q, hq, ?_⟩
  rcases eq_or_ne p q with rfl | h
  · exact (edge_rim hc hx).2
  rcases offset_sep h with h | h
  · exact (edge_rim (.inl rfl) (crosses hp hq h hx margin_lt_width).2.1).2
  · rw [norm_sub_rev] at hx
    obtain ⟨a, -, hn⟩ := crosses hq hp h hx margin_lt_width
    exact (edge_rim (.inr (adjacent_upper a)) hn).2

variable {W : Window}

lemma ribbon_mem {p : StripGridPoint} {s : Spot} (hs : s ∈ W.strip wide.dom) (hc : p.Covers (s.2 2)) :
    s ∈ W.strip (ribbon p) := ⟨hs.1, cover_mem hc hs.2⟩

lemma Spool.Regular.melted {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {r : Spool E} (hr : r.Regular W) (ho : r.Overlap W) :
    r.Melted W := by
  obtain ⟨δ, hd, he⟩ := ho
  let w := fun s : Spot => s.2 2
  have hw : Analysis.AsymptoticField.Regular w := RegularOn.id.snd.apply _
  have agree {p : StripGridPoint} {s : Spot} (hs : s ∈ W.strip wide.dom) (hp : p.Covers (w s)) :
      r.melt =ᶠ[𝓝 s] r.atPin p := by
    refine readPin_germ hp ((continuousOn_univ.mp hw.continuousOn).continuousAt) hd ?_
    filter_upwards [(W.open_strip wide.isOpen_dom).mem_nhds hs] with t ht
    exact fun _ _ ha => he ha ht.1
  refine ⟨?_, agree⟩
  let L (b : Block) (i : Strip) (z : 𝓡 × Spot) :=
    (z.1, setQ z.2 (localAt b i z.1 (w z.2)))
  have hl (b i) : Analysis.AsymptoticField.Regular (L b i) := by
    refine RegularOn.id.fst.prod (RegularOn.id.snd.fst.prod (RegularOn.pi ?_))
    intro j; fin_cases j
    · exact RegularOn.id.snd.snd.apply 0
    · exact RegularOn.id.snd.snd.apply 1
    · exact (regular_localAt b i).after (RegularOn.id.fst.prod (hw.after RegularOn.id.snd))
  refine regularOn_of_pin (hw.ni.mono (subset_univ _))
    (fun b i => (yBand.isOpen_dom.prod (W.open_strip qBand.isOpen_dom)).preimage
      (continuousOn_univ.mp (hl b i).continuousOn))
    (fun b i => (hr b i).comp ((hl b i).mono (subset_univ _)) (mapsTo_preimage _ _)) ?_
  exact fun s hs p hp => ⟨⟨p.y_mem, localize_mem (ribbon_mem hs hp)⟩, agree hs hp⟩

section

namespace Film

variable {s : Spot} {f f' : Film}

lemma v_eq (h : f =ᶠ[𝓝 s] f') : f.v =ᶠ[𝓝 s] f'.v :=
  h.fun_comp (fun z => z.1)

lemma m_eq (h : f =ᶠ[𝓝 s] f') : f.m =ᶠ[𝓝 s] f'.m :=
  h.fun_comp (fun z => z.2.1.1)

lemma height_eq (h : f =ᶠ[𝓝 s] f') : f.height =ᶠ[𝓝 s] f'.height :=
  h.fun_comp (fun z => z.2.1.2)

lemma pressure_eq (h : f =ᶠ[𝓝 s] f') : f.pressure =ᶠ[𝓝 s] f'.pressure :=
  h.fun_comp (fun z => z.2.2.1)

lemma init_eq (h : f =ᶠ[𝓝 s] f') : f.init =ᶠ[𝓝 s] f'.init :=
  h.fun_comp (fun z => z.2.2.2)


lemma place_eq (h : f =ᶠ[𝓝 s] f') (g : Graph) :
    f.place g =ᶠ[𝓝 s] f'.place g :=
  (height_eq h).mono fun _ hh => by rw [place, place, hh]

lemma D_eq {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (h : f =ᶠ[𝓝 s] f') {x y : Spot → E} (he : x =ᶠ[𝓝 s] y) :
    f.D x =ᶠ[𝓝 s] f'.D y := by
  filter_upwards [v_eq h, he.eventuallyEq_nhds] with t hv ht
  rw [D, D, hv, dirDerivWithin_congr_near ht]

end Film

open Film

variable {s : Spot} {f f' : Film} {g : Graph}

lemma ContinuityAt.congr (h : ContinuityAt f s) (he : f' =ᶠ[𝓝 s] f) :
    ContinuityAt f' s := by
  simp only [ContinuityAt, (D_eq he (m_eq he)).eq_of_nhds,
    dirDerivWithin_congr_near (v_eq he), (m_eq he).eq_of_nhds]
  exact h

lemma SurfaceAt.congr (h : SurfaceAt f g s) (he : f' =ᶠ[𝓝 s] f) :
    SurfaceAt f' g s where
  mem := by rw [(height_eq he).eq_of_nhds]; exact h.mem
  height := by
    rw [dirDerivWithin_congr_near (height_eq he), (height_eq he).eq_of_nhds, (m_eq he).eq_of_nhds]
    exact h.height
  det := by
    have hq : (fun x => f'.place g (s.1, x)) =ᶠ[𝓝 s.2] fun x => f.place g (s.1, x) :=
      (place_eq he g).comp_tendsto (continuousAt_const.prodMk_nhds continuousAt_id)
    rw [jacobianWithin_congr hq, h.det, (m_eq he).eq_of_nhds]

lemma MotionAt.congr {force} (h : MotionAt f g s force) (he : f' =ᶠ[𝓝 s] f) :
    MotionAt f' g s force := by
  intro i
  rw [(D_eq he (D_eq he (place_eq he g))).eq_of_nhds, dirDerivWithin_congr_near
    (place_eq he g), dirDerivWithin_congr_near (pressure_eq he)]
  exact h i

end

/-- Output for the full film. -/
structure Unrolled (W : Window) (g : Graph) (f : Spool Values) : Prop
    extends f.Melted W where
  sound : Sound W g f

variable {g : Graph} {f : Spool Values}

lemma Sound.unrolled (h : Sound W g f) (ho : f.Overlap W) : Unrolled W g f :=
  ⟨h.regular.melted ho, h⟩

lemma SurfaceAt.height_pos {s} {f : Film} (h : SurfaceAt f g s)
    (hg : g.Regular) (hp : 0 < f.m s) :
    0 < dirDerivWithin univ (axis 2) f.height s :=
  h.height.symm ▸ mul_pos (hg.positive _ h.mem) hp

@[simp] lemma setQ_self (s) : setQ s (s.2 2) = s :=
  Prod.ext rfl (atLevel_self s.2)

lemma regular_uncurry_setQ : Regular (Function.uncurry setQ) :=
  RegularOn.id.fst.fst.prod (RegularOn.vec3 (RegularOn.id.fst.snd.apply 0)
    (RegularOn.id.fst.snd.apply 1) RegularOn.id.snd)

lemma reg_setQ (s) : RegularOn (setQ s) univ :=
  regular_uncurry_setQ.comp ((RegularOn.const s).prod RegularOn.id) (mapsTo_univ _ _)

lemma dirDerivWithin_setQ (s q) : dirDerivWithin univ 1 (setQ s) q = axis 2 := by
  unfold setQ
  have := (HasRegularDerivAlongAt.const s.1).prod
    ((HasRegularDerivAlongAt.const (s.2 0)).vecCons ((HasRegularDerivAlongAt.const (s.2 1)).vecCons
    ((HasRegularDerivAlongAt.id (x := q) (v := 1)).vecCons .vecEmpty)))
  refine this.eqn.trans (Prod.ext rfl ?_)
  ext i; fin_cases i <;> simp [axis, asymptoticUnitVec]

/-- Linear stability of trajectories checked on strips. -/
def Spool.Ferries (f : Spool Values) (W : Window) (K : ℝ) : Prop :=
  ∀ p, ∀ l : 𝓡, ‖l‖ < W.rad →
    qBand.Ferries W.I (fun t x => f.laneVelocity p ((t, l), x)) K

namespace Unrolled

variable (h : Unrolled W g f)
include h

lemma positive : ∀ s ∈ W.strip wide.dom, 0 < f.whole.m s :=
  fun s hs => h.sound.positive _ s (ribbon_mem hs (readPin_covers _))

lemma surface : ∀ s ∈ W.strip wide.dom, SurfaceAt f.whole g s :=
  fun _ hs => (h.sound.surface _ _ (ribbon_mem hs (readPin_covers _))).congr
    (h.agree hs (readPin_covers _))

lemma continuity : ∀ s ∈ W.strip wide.dom, ContinuityAt f.whole s :=
  fun _ hs => (h.sound.continuity _ _ (ribbon_mem hs (readPin_covers _))).congr
    (h.agree hs (readPin_covers _))

lemma place : RegularOn (f.whole.place g) (W.strip wide.dom) :=
  h.sound.graph.point.comp (RegularOn.id.prod h.reg.snd.fst.snd) fun _ hs => (h.surface _ hs).mem

private lemma collar_at {s} (hs : s ∈ W.strip wide.dom)
    (hr : ∃ p : StripGridPoint, p.Covers (s.2 2) ∧ p.localQ (s.2 2) ∈ qBand.rims) :
    f.whole.v s 2 = 0 := by
  obtain ⟨p, hp, e⟩ := hr
  rw [(Film.v_eq (show f.whole =ᶠ[𝓝 s] f.strip p from h.agree hs hp)).eq_of_nhds]
  exact h.sound.collar p s (ribbon_mem hs hp) e

lemma collar : ∀ s ∈ W.strip wide.dom, s.2 2 ∈ wide.rims → f.whole.v s 2 = 0 :=
  fun _ hs hr => h.collar_at hs (outer_rim hr)

lemma increasing (s : Spot) (hs : s.1 ∈ W.base) :
    StrictMonoOn (fun q => f.whole.height (setQ s q)) wide.dom := by
  intro a ha b hb hab
  refine (h.reg.ni.snd.fst.snd.comp ((reg_setQ s).ni.mono (subset_univ _))
    (fun _ hr => ⟨hs, wide.ordConnected.out ha hb hr⟩)).lt_of_deriv_pos hab ?_
  intro r hr
  have hm : setQ s r ∈ W.strip wide.dom :=
    ⟨hs, wide.ordConnected.out ha hb (Ioo_subset_Icc_self hr)⟩
  have d : RegularAt f.whole.height (setQ s r) :=
    h.reg.snd.fst.snd.regAt ((W.open_strip wide.isOpen_dom).mem_nhds hm)
  exact ⟨_, ((d.cdat _).comp ⟨(reg_setQ s).regAt univ_mem, dirDerivWithin_setQ s r⟩).hasDerivAt,
    (h.surface _ hm).height_pos h.sound.graph (h.positive _ hm)⟩

lemma traffic {C : ℝ}
    (caps : f.Caps W C)
    (lower : ∀ p, ∀ s ∈ W.strip (ribbon p), Real.exp (-C) ≤ ‖(f.strip p).m s‖) :
    Traffic W wide.dom f.whole C where
  reg := h.reg
  jet s hs := by
    obtain ⟨p, hp⟩ := exists_cover (s.2 2)
    refine ((caps p s (ribbon_mem hs hp)).congr (h.agree hs hp)).mono_set ?_
    intro d hd
    change ‖d‖ ≤ _ at hd
    rw [Prod.norm_def, Prod.norm_def (x := d.1), max_le_iff, max_le_iff] at hd
    exact ⟨hd.1.1, hd.1.2.trans (le_max_right _ _), hd.2⟩
  positive := h.positive
  lower s hs := lower _ s (ribbon_mem hs (readPin_covers _))
  continuity := h.continuity

private theorem stays {I : Set 𝓡} {l : 𝓡} {p : StripGridPoint}
    (ho : I.OrdConnected) (hi : I ⊆ W.I) (hl : ‖l‖ < W.rad)
    {y : 𝓡 → AsymptoticVector3} (hy : CTraj (fun t x => f.whole.v ((t, l), x)) y I)
    (hm : MapsTo y I wide.space)
    {a b} (ha : a ∈ I) (hb : b ∈ I) (hp : p.Covers (y a 2)) :
    p.Covers (y b 2) := by
  have wall {c} (hc : c ∈ edges p) :=
    Asymptotic.CTraj.same_side hy ho ha hb Metric.isOpen_ball
      (Metric.mem_ball_self (x := c) wide.margin_pos)
      (fun t ht he => h.collar_at (s := ((t, l), y t)) ⟨⟨hi ht, hl⟩, hm ht⟩
        (barrier_rim hc (by simpa [dist_eq_norm] using (Metric.mem_ball.mp he).le)))
  exact ⟨hp.1.imp_right (wall (.inl rfl)).2, hp.2.imp_right (wall (.inr rfl)).1⟩

theorem duct {B : ℝ} (hb : ∀ s ∈ W.strip wide.dom, ‖f.whole.v s‖ ≤ B)
    (l : 𝓡) (hl : ‖l‖ < W.rad) :
    wide.Duct W.I (fun x => f.whole.v ((x.1, l), x.2)) :=
  Film.duct h.reg h.collar hb hl

theorem ferries {K} (hf : f.Ferries W K) (l : 𝓡) (hl : ‖l‖ < W.rad) :
    wide.Ferries W.I (fun t x => f.whole.v ((t, l), x)) (K * ‖eta‖⁻¹) := by
  apply Band.Ferries.mk W.ord W.open_I (Film.reg_velocity h.reg hl)
  intro a ha b hb y hy hm d hd
  obtain ⟨p, hp⟩ := exists_cover (y a 2)
  have hi := W.ord.uIcc_subset ha hb
  have stay {t} (ht : t ∈ uIcc a b) :=
    h.stays ordConnected_uIcc hi hl hy hm left_mem_uIcc ht hp
  have hx {t} (ht : t ∈ uIcc a b) : ((t, l), y t) ∈ W.strip wide.dom :=
    ⟨⟨hi ht, hl⟩, hm ht⟩
  let F x := atLevel x (p.localQ (x 2))
  let L := stretchL (pitch p.strip)⁻¹
  let R := stretchL (pitch p.strip)
  have aff x z : F (x + z) = F x + L z := by
    ext i; fin_cases i
    · rfl
    · rfl
    obtain ⟨_, _, e⟩ := (p.regular_localQ.ni.mono (subset_univ _)).mvt
      (a := x 2) (b := x 2 + z 2) (fun t _ => (p.localQ_cd t 1).hasDerivAt)
    rw [add_sub_cancel_left, mul_one] at e
    exact sub_eq_iff_eq_add'.mp e
  let w t x := f.laneVelocity p ((t, l), x)
  obtain ⟨py, pd⟩ := Ferry.project hy hd F L aff R
    (by simp [L, R, stretchL_apply, ← stretch_mul, pitch_ne_zero])
    (map_zero _) R.differentiableAt
    (fun t ht => Material.slice
      ((Film.reg_velocity h.reg hl).regAt ((W.open_I.prod wide.open_space).mem_nhds
        ⟨hi ht, hm ht⟩)) |>.diff)
    (w := w) (by
      intro t ht
      filter_upwards [(continuousAt_const.prodMk_nhds continuousAt_id).eventually
        (h.agree (hx ht) (stay ht))] with x e
      exact congrArg (fun a : Values => L a.1) e.symm)
  have stable := hf p l hl a ha b hb _ py (fun t ht =>
    (localize_mem (ribbon_mem (hx ht) (stay ht))).2)
  have back x : R (L x) = x := by
    simp [L, R, stretchL_apply, ← stretch_mul, pitch_ne_zero]
  rw [← back (d b), mul_assoc]
  refine (norm_stretch_le _ le_rfl ((norm_pitch _).le.trans norm_eta_le_one) _).trans ?_
  rw [one_mul]
  exact (stable.end_bound pd).trans (mul_le_mul_of_nonneg_left (bound p _) stable.nonneg)

end Unrolled
end HarmonicTransfer.InteriorSeam

end

end OAI.MathematicalPhysics.NavierStokes
