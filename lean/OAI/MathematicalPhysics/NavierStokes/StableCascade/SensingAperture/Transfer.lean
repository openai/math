module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Layout
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Placement
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry
import OAI.Analysis.AsymptoticField.Piola


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.SensingAperture

open Analysis.AsymptoticField HarmonicTransfer Filter
open Real (exp)
open scoped FastCol

variable [Scale] [par : Params]

/-! ## Cue alignment -/

namespace Layout

open TwoRegionControl PacketTravel
open scoped Topology Matrix Matrix.Norms.Elementwise

lemma bearing_eq (s : AsymptoticVector3) : bearing s = dBearing *ᵥ s := by
  rw [bearing, dBearing, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [aim]

omit [Params] in
lemma jacobianWithin_frame {A B : AsymptoticMatrix3}
    {s : AsymptoticVector3} {p f : AsymptoticVector3 → AsymptoticVector3}
    (hf : RegularAt f (B *ᵥ s))
    (hp : p =ᶠ[𝓝 s] (A *ᵥ ·) ∘ (f ∘ (B *ᵥ ·))) :
    jacobianWithin Set.univ p s = A * (jacobianWithin Set.univ f (B *ᵥ s) * B) := by
  rw [jacobianWithin_congr hp, jacobianWithin_comp₂
    ((RegularAt.const A).mulVec .id) hf ((RegularAt.const B).mulVec .id),
    jacobianWithin_mulVec_id, jacobianWithin_mulVec_id, mul_assoc]

variable {C : SimultaneousObservation.Params} {c : Cues C}

lemma aligned [FarApart]
    (hH : c.H = pitch / rSide) (ha : c.axes = anisotropy)
    {i : Fin 3} {s : AsymptoticVector3} (hs : s ∈ abroad (some i)) (hz : bearing s ∈ a.domain) :
    Aligned c (bearing s) i s := by
  refine ⟨hs, rfl, ?_⟩
  intro l T F hl hF hT g hg t ht ht'
  have hp u (hu : u ∈ abroad (some i)) :
      (T.side g i).pos t u = rSide • (axesᵀ *ᵥ l.X t.col (bearing u)) := by
    rw [hT g hg i u hu t ht ht', ofSide_loc, hF, move, bearing, axesT_axes]

  refine ⟨hp s hs, ?_⟩
  -- Differentiate the booking position on the site neighborhood.
  have hp' : jacobianWithin Set.univ ((T.side g i).pos t) s =
      (rSide • axesᵀ) * (l.jac (bearing s) t.col * dBearing) := by
    rw [bearing_eq] at hz ⊢
    apply jacobianWithin_frame ((hl.rate_X.reg t.col ht').regAt (a.isOpen_domain.mem_nhds hz))
    filter_upwards [(isOpen_abroad _).mem_nhds hs] with u hu
    rw [hp u hu, Function.comp_apply, Function.comp_apply,
      Matrix.smul_mulVec, bearing_eq]
  have hlin : c.lin = pitch • (dBearing * (slope (some i))⁻¹) := by
    rw [Cues.lin, ha, anisotropy, hH, smul_smul,
      div_mul_cancel₀ _ (show rSide ≠ 0 from (cpowN_pos _).ne')]
    rfl
  rw [Entry.arm, cradleBar, Cues.frame, hp', hlin]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [smul_comm]

lemma anisotropy_det : anisotropy.det = 1 := by
  have hd : dBearing.det = ratio⁻¹ := by
    rw [dBearing, Matrix.det_mul, det_axes, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  rw [anisotropy, Matrix.det_smul, Matrix.det_mul, hd, Matrix.det_nonsing_inv,
    slope_det, Fintype.card_fin, ← mul_assoc, ← div_eq_mul_inv, Ring.inverse_eq_inv]
  exact mul_inv_cancel₀ (charge_pos (some 0)).ne'

variable [FarApart]

lemma anisotropy_bound : ‖anisotropy‖ ≤ Q 2 := by
  have h : ‖(slope (some 0)).det‖ = ‖rSide‖ ^ 3 / ‖ratio‖ := by
    rw [slope_det, charge, norm_div, norm_pow]
  unfold anisotropy
  have d : ‖dBearing‖ ≤ 1 := by
    apply (norm_matMul_le _ _).trans
    rw [Matrix.norm_diagonal]
    refine ProductBound.le_one norm_axes.le (norm_nonneg _) ?_
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i <;> simp
    trop
  trop [norm_inv_matrix_le (slope (some 0)),
    d, slope_bound (some 0), h]

end Layout

open MemoryGeometry

namespace Inlay

/-! ## Scales -/

-- Col names for Root.H and the finite depth, gap, pitch.
local notation "X" => Root.system

abbrev B : 𝓡 := cpowN (par.S 185)
abbrev D : 𝓡 := PacketTravel.ratio⁻¹ * B⁻¹
abbrev G : 𝓡 := PacketTravel.ratio⁻¹ * (B ^ 85)⁻¹
abbrev P : 𝓡 := PacketTravel.ratio⁻¹ * (B ^ 105)⁻¹

theorem represents_Q : Represents (fun i => (X i).Q⁻¹) PacketTravel.ratio⁻¹ :=
  (represents_cpowN qp).inv (cpowN_pos _).ne'

theorem represents_D : Represents (fun i => depth (X i)) D :=
  represents_Q.mul ((represents_cpowN _).inv (cpowN_pos _).ne')

theorem represents_B_inv (k : ℕ) : Represents (fun i => ((X i).H ^ k)⁻¹) ((B ^ k)⁻¹) :=
  ((represents_cpowN _).pow k).inv (pow_ne_zero _ (cpowN_pos _).ne')

theorem represents_G : Represents (fun i => gap (X i)) G :=
  represents_Q.mul (represents_B_inv 85)

theorem represents_P : Represents (fun i => pitch (X i)) P :=
  represents_Q.mul (represents_B_inv 105)

theorem G_pos : 0 < G :=
  mul_pos (inv_pos.mpr (cpowN_pos _))
    (inv_pos.mpr (pow_pos (cpowN_pos _) _))

theorem width (i) : (X i).w = scalePower (-wp) i := by
  unfold wp
  rw [← mul_neg]

theorem represents_V (r : ℝ) : Represents (fun i => (X i).V ^ r) (cpowN (r * vp)) := by
  rw [mul_comm]
  refine (represents_cpowN _).congr (holds_of_all fun i => ?_)
  exact Real.rpow_mul (Scale.pos i).le _ _

theorem represents_node {x : RepresentativeSequence Trine}
    {y : AsymptoticVector3} (h : Represents x y) (q : Node) :
    Represents (fun i => node (X i) (x i) q) (Cues.node y q) := by
  have spacing : Represents (fun i => span (X i)) Cues.spacing := represents_V _
  have step_ok : Represents (fun i => step (X i)) Cues.step := by
    intro k
    fin_cases k
    · exact spacing
    · exact spacing
    · exact spacing.neg
  exact h.add (fun k => (step_ok k).mul (Represents.natCast (q k).val))

omit par in
theorem represents_two : Represents (fun _ => 2) (2 : 𝓡) :=
  Represents.natCast 2

theorem represents_w : Represents (fun i => 2 * (X i).w) (2 * cpowN (-wp)) := by
  simp only [width]
  exact represents_two.mul (represents_cpowN _)

omit par in
theorem norm_bound {x : RepresentativeSequence Trine}
    {y : AsymptoticVector3} {z : RepresentativeSequence ℝ} {b : 𝓡}
    (hx : Represents x y) (hz : Represents z b) (h : Ev i, ‖x i‖ ≤ z i) : ‖y‖ ≤ ‖b‖ :=
  hx.norm_le_norm_of_ev hz (h.mono fun _ hi => hi.trans (le_abs_self _))

variable {σ : ℝ} {s : 𝓡}

/-- Depth properties on transfer (here `s` is a sign). -/
structure Within [FarApart] (s : 𝓡) (y : AsymptoticVector3) : Prop where
  domain : y ∈ a.domain
  pos : 0 < s * y 1
  deep : exp (-a.q - 90 * a.β) ≤ ‖y 1‖

theorem within [FarApart] (hs : Represents (fun _ => σ) s) (hs' : ‖s‖ = 1)
    {x : RepresentativeSequence Trine} {y : AsymptoticVector3}
      (hx : Represents x y) (h : Ev i, Box (X i) σ (x i)) :
    Within s y := by
  have h1 := norm_bound hx represents_w (h.mono fun _ hi => hi.1)
  have r := hs.mul (hx 1)
  have hl := represents_G.le r (h.mono fun _ hi => hi.2.1)
  have hu := r.le (represents_two.mul represents_D) (h.mono fun _ hi => hi.2.2)
  have pos := G_pos.trans_le hl
  refine ⟨⟨?_, ?_⟩, pos, ?_⟩
  · trop [h1]
  · trop [hs', norm_mono pos.le hu]
  · trop [hs', norm_mono G_pos.le hl]

theorem inside_core [FarApart] (hs : Represents (fun _ => σ) s) (hs' : ‖s‖ = 1)
    {x : RepresentativeSequence Trine} {y : AsymptoticVector3} (hx : Represents x y)
    (hn : ‖y‖ < exp (-a.w)) (hp : 0 < s * y 1)
    (hl : exp (-a.q - 80 * a.β) ≤ ‖y 1‖)
    (hu : ‖y 1‖ ≤ exp (-a.q - 2 * a.β)) : Ev i, Core (X i) σ (x i) := by
  have dpos : 0 < D := mul_pos (inv_pos.mpr (cpowN_pos _)) (inv_pos.mpr (cpowN_pos _))
  have lo : 2 * G < s * y 1 := by
    by_contra! h
    trop [hs', hl, norm_mono hp.le h]
  have hi : s * y 1 < D := by
    by_contra! h
    trop [hs', hu, norm_mono dpos.le h]
  have r := hs.mul (hx 1)
  filter_upwards [hx.eventually_lt hn,
    (represents_two.mul represents_G).lt r lo, r.lt represents_D hi]
    with i ni li ui
  exact ⟨ni.trans_eq (width i).symm, li, ui⟩

/-! ## From raw plan to aperture grid -/

abbrev Index (p : RepresentativeSequence Plan) := Ultra (fun i => Fin (p i).size)

theorem liftPlan (p : RepresentativeSequence Plan) (hp : Ev i, Valid (X i) σ (p i)) :
    ∃ loc : Index p → AsymptoticVector3, ∀ j, Represents
      (fun i => (p i).loc (reprSeq j i)) (loc j) := by
  apply Classical.skolem.mp
  intro j
  rw [← poly_iff_represents]
  exact represents_w.poly.mono (hp.mono fun _ hi => (hi.box _).1.trans (le_abs_self _))

theorem inj {p : RepresentativeSequence Plan} (hp : Ev i, Valid (X i) σ (p i))
    {loc : Index p → AsymptoticVector3}
    (rep : ∀ j, Represents (fun i => (p i).loc (reprSeq j i)) (loc j)) :
    Function.Injective loc := by
  intro j k e
  by_contra hne
  have ne : Ev i, reprSeq j i ≠ reprSeq k i := by
    rw [holds_not, ← Ultra.mk_eq_mk, Ultra.mk_reprSeq, Ultra.mk_reprSeq]
    exact hne
  have h : ‖P‖ ≤ ‖loc j - loc k‖ := by
    apply represents_P.norm_le_norm_of_ev ((rep j).sub (rep k))
    filter_upwards [ne, hp] with i neq hi
    have pos : 0 < pitch (X i) :=
      mul_pos (inv_pos.mpr (scalePower_pos _ _))
        (inv_pos.mpr (pow_pos (scalePower_pos _ _) _))
    rw [Real.norm_eq_abs, abs_of_pos pos]
    exact hi.sep neq
  rw [e, sub_self, norm_zero] at h
  trop [h]

variable {I : ℕ → Type}

omit par in
theorem ni_of_represents (raw : ∀ i, I i → Trine) {site : Ultra I → AsymptoticVector3}
    (rep : ∀ j, Represents (fun i => raw i (reprSeq j i)) (site j)) : NearlyInternal site :=
  ⟨raw, fun _ j _ hj =>
    (rep j).congr ((Ultra.ev_eq (represents_reprSeq j) hj).mono fun i => congrArg (raw i))⟩

variable [FarApart]

/-- The desired aperture grid and clusters on one side. -/
structure Traced (site : Ultra I → AsymptoticVector3)
    (triple : (Fin 3 → Ultra I) → Prop) (s : 𝓡) : Prop where
  ni : NearlyInternal site
  bounds (j) : Within s (site j)
  array : Nonempty (Cues.Arrayed site triple s)

theorem transfer [∀ i, Nonempty (I i)] (hs : Represents (fun _ => σ) s) (hs' : ‖s‖ = 1)
    {raw : ∀ i, I i → R3} {tag : ∀ i, I i → Fin 3} {site : Ultra I → AsymptoticVector3}
    (good : Ev i, ∃ p, Ok (X i) σ (raw i) (tag i) p)
    (rep : ∀ j, Represents (fun i => mark (X i) (raw i (reprSeq j i))) (site j)) :
    Traced site (fun r => Ev i, ∀ t, tag i (reprSeq (r t) i) = t) s := by
  obtain ⟨p, ok⟩ := holds_exists.mp good
  have vp := ok.mono fun _ hi => hi.toValid
  obtain ⟨loc, hl⟩ := liftPlan p vp
  let grid : MaterialKernel.Grid := ⟨fun i => (p i).size, fun i => (p i).ne, loc,
    ni_of_represents (fun i => (p i).loc) hl, inj vp hl⟩
  have valid : grid.Valid a s := by
    have box : ∀ y ∈ grid.sites, Within s y := by
      rintro _ ⟨j, rfl⟩
      exact within hs hs' (hl j) (vp.mono fun _ hi => hi.box _)
    refine ⟨fun _ h => (box _ h).domain, fun _ h => (box _ h).pos, fun _ h => (box _ h).deep, ?_⟩
    intro y hn pos lo hi
    have near := inside_core hs hs' (represents_reprSeq y) hn pos lo hi
    obtain ⟨j, hj⟩ := holds_exists_dep.mp ((vp.and near).mono fun _ h => h.1.cover _ h.2)
    refine ⟨loc (Ultra.mk j), ⟨Ultra.mk j, rfl⟩, le_trans ?_ (show ‖P‖ ≤ _ by trop)⟩
    apply norm_bound ((hl (Ultra.mk j)).sub (represents_reprSeq y)) represents_P
    filter_upwards [hj, Ultra.ev_eq (represents_reprSeq _) (Ultra.represents_mk j)] with i hi e
    rw [e]
    exact hi
  -- Picks at raw grid addresses lift to functions on ultraproduct
  -- addresses. These can be factored through the location by injectivity.
  have picks (q t) : Ev i, ∃ f : Fin (p i).size → I i, ∀ j, tag i (f j) = t ∧
      ‖mark (X i) (raw i (f j)) - node (X i) ((p i).loc j) q‖ ≤ tolerance (X i) :=
    ok.mono fun _ hi => Classical.skolem.mp (hi.pick q t)
  choose f hf using fun q t => holds_exists_dep.mp (picks q t)
  let pick q t := Ultra.map (f q t) ∘ Function.invFun loc
  have pick_loc q t j : pick q t (loc j) = Ultra.map (f q t) j :=
    congrArg _ (Function.leftInverse_invFun (inj vp hl) _)
  have at_pick q t j : Ev i,
      tag i (reprSeq (pick q t (loc j)) i) = t ∧
      ‖mark (X i) (raw i (reprSeq (pick q t (loc j)) i)) -
        node (X i) ((p i).loc (reprSeq j i)) q‖ ≤ tolerance (X i) := by
    rw [pick_loc]
    have rp := Ultra.represents_map (f q t) (represents_reprSeq j)
    filter_upwards [hf q t, Ultra.ev_eq (represents_reprSeq _) rp] with i hi e
    rw [e]
    exact hi _
  refine ⟨ni_of_represents (fun i j => mark (X i) (raw i j)) rep,
    fun j => within hs hs' (rep j) (ok.mono fun _ hi => hi.all _),
    ⟨grid, pick, ?_, valid, ?_, ?_⟩⟩
  · intro q t
    rw [show pick q t ∘ grid.loc = _ from funext (pick_loc q t)]
    exact Ultra.ni_map _
  · rintro q _ ⟨j, rfl⟩
    exact holds_all_fin.mpr fun t => (at_pick q t j).mono fun _ hi => hi.1
  · rintro q t _ ⟨j, rfl⟩
    have h := norm_bound ((rep _).sub (represents_node (hl j) q)) (represents_V (-0.666))
      ((at_pick q t j).mono fun _ hi => hi.2)
    rw [norm_cpowN] at h
    exact h

theorem apart {y z} (hy : Within 1 y) (hz : Within (-1) z) :
    Q (-2) ≤ ‖y - z‖ := by
  have yp : 0 ≤ y 1 := by simpa using hy.pos.le
  have zn : z 1 ≤ 0 := by simpa using hz.pos.le
  have h : ‖y 1‖ ≤ ‖y 1 - z 1‖ := norm_mono yp (le_sub_iff_add_le.mpr (add_le_of_nonpos_right zn))
  exact (le_trans (by trop []) hy.deep).trans (h.trans (norm_le_pi_norm (y - z) 1))

omit [Scale] par [FarApart] in
theorem Ok.pull {x : Root} {J K : Type} {r : J → R3} {u : J → Fin 3}
    {p} (h : Ok x σ r u p) (f : K ≃ J)
    {r' : K → R3} {u' : K → Fin 3}
    (hr : ∀ i, r' i = r (f i)) (hu : ∀ i, u' i = u (f i)) :
    Ok x σ r' u' p := by
  refine ⟨h.toValid, fun i => hr i ▸ h.all _, ?_⟩
  intro q t a
  obtain ⟨j, hj⟩ := h.pick q t a
  obtain ⟨k, rfl⟩ := f.surjective j
  exact ⟨k, by rw [hu, hr]; exact hj⟩

end Inlay

/-! ## Booking and final layout -/

namespace Layout

open PacketTravel RegularStages Inlay
open scoped Matrix Matrix.Norms.Elementwise

theorem bearing_formula (s : AsymptoticVector3) :
    bearing s = ![s 0, ratio⁻¹ * s 2, -s 1] := by
  ext k
  fin_cases k <;> simp [bearing, axes, TwoRegionControl.aim]

theorem target_eq {r : RepresentativeSequence R3}
    {s : AsymptoticVector3} (h : VRep r s) : target r = bearing s := by
  apply congrArg bearing
  funext k
  exact (DCol.represents_lift (h k).poly).eq (h k)

theorem label_represents {r : RepresentativeSequence R3} {s : AsymptoticVector3} (h : VRep r s) :
    Represents (fun i => mark (Root.system i) (r i)) (target r) := by
  rw [target_eq h, bearing_formula]
  intro k
  fin_cases k
  · exact h 0
  · exact represents_Q.mul (h 2)
  · exact (h 1).neg

variable [Width] [Width.Poly] [Width.Sized] [FarApart] [Roster]

/-- Apply the transfer for one side of the completed roster, including alignment. -/
theorem install {I : ℕ → Type} [∀ i, Nonempty (I i)] (side : Fin 3) {σ : ℝ} {s : 𝓡}
    (hs : Represents (fun _ => σ) s) (hs' : ‖s‖ = 1)
    (raw : ∀ i, I i → R3) (tag : ∀ i, I i → Fin 3)
    (book : ∀ j : Ultra I, ∃ y ∈ abroad (some side), VRep (fun i => raw i (reprSeq j i)) y)
    (fit : Ev i, ∃ p, Ok (Root.system i) σ (raw i) (tag i) p) :
    let lab (j : Ultra I) := target fun i => raw i (reprSeq j i)
    Traced lab (fun r => Ev i, ∀ t, tag i (reprSeq (r t) i) = t) s ∧
    ∀ j y, VRep (fun i => raw i (reprSeq j i)) y → Aligned cues (lab j) side y := by
  intro lab
  have tr := transfer hs hs' (site := lab) fit fun j =>
    let ⟨_, _, h⟩ := book j
    label_represents h
  refine ⟨tr, ?_⟩
  intro j y h
  obtain ⟨_, hy, h'⟩ := book j
  have dom := (tr.bounds j).domain
  rw [show lab j = bearing y from target_eq h] at dom ⊢
  exact aligned rfl rfl (h'.eq h ▸ hy) dom

variable [Plank] [Covered] [Roster.Sound] [Roster.Marked] [Census]

theorem realization : Sound := by
  -- Pull back the layouts along the address equivalences from the roster.
  obtain ⟨r, align_rx⟩ := install 0 Represents.one norm_one rx scan
    (fun _ => Census.site _ _ (Roster.Sound.booked.mono fun i hi =>
      hi.site .late ((Width.table i).mic _)))
    (by
      filter_upwards [Covered.fit, Roster.Marked.drawn] with i fit drawn
      obtain ⟨p, hp⟩ := fit.rx
      exact ⟨p, hp.pull (.refl _) drawn.mic drawn.scan⟩)
  obtain ⟨t, align_tx⟩ := install 1 (σ := -1) Represents.one.neg (by simp) tx lane
    (fun _ => Census.site _ _ (Roster.Sound.booked.mono fun i hi =>
      hi.site .late ((Width.table i).sign _ _)))
    (by
      filter_upwards [Covered.fit, Roster.Marked.drawn] with i fit drawn
      obtain ⟨p, hp⟩ := fit.tx
      exact ⟨p, hp.pull (toColumn i).symm (fun _ => drawn.sign _ _) (fun _ => rfl)⟩)
  refine ⟨⟨?_, r.array, t.array⟩, align_rx, align_tx⟩
  refine ⟨?_, ?_, anisotropy_det, anisotropy_bound, r.ni, t.ni,
    fun i => (r.bounds i).domain, fun j => (t.bounds j).domain,
    fun i j => apart (r.bounds i) (t.bounds j)⟩
  · change _ ≤ ‖Deletion.H‖
    trop []
  · change ‖Deletion.H‖ ≤ _
    trop []

end Layout
end StableCascade.SensingAperture

namespace StableCascade.SensingAperture.Layout
open Analysis.AsymptoticField HarmonicTransfer PacketTravel MemoryGeometry Inlay

public theorem sound :
    WStep (FarApart Width.Sized Width.Poly Covered Roster.Sound Roster.Marked Census)
      (: Layout.Sound) := by
  filter_upwards
  intros
  exact realization

end StableCascade.SensingAperture.Layout

end

end OAI.MathematicalPhysics.NavierStokes
