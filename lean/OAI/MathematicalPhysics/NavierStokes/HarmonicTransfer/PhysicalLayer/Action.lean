module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalLayer.CalculusInLayerCoordinates
import OAI.Analysis.AsymptoticField.Param
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Dynamic verification

We consider dynamic verification: we have a particle flow in
the label chart. We obtain the angular chart from it by propagating
the Jacobian and the tangent fields. We also propagate the patches
of irrotational motion near faces, without any quantitative
bounds needed along particle trajectories.

To sew velocity values, compare the pullbacks by a material chart of velocity in the
film and of its vacuum continuation, as tangential one-forms.
The dynamic condition at the face shows their difference equals
the differential of a scalar: an action, integrating just
**squared velocity defect**. By the kinematic condition the
defect is tangent, hence this action solves a transport equation.
On the compact face, one can use a maximum principle irrespective
of costs of the material parametrization. In particular, one need
not solve a new flow problem for this transport.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalLayer

open Set Filter
open Analysis.AsymptoticField
open scoped Topology Matrix

variable [Scale]

open Verify
open scoped FastCol Matrix.Norms.Elementwise

variable {T : Trial} {s : Spot}
variable {t₀ : 𝓡} {F : Spot → AsymptoticVector3}

/-! ## Flights -/

@[expose] public section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
variable {f : Spot → E}

/-- Assumptions of Dynamic with a specific choice of forward map. -/
structure Flight (T : Trial) (t₀ : 𝓡) (F : Spot → AsymptoticVector3) : Prop extends Dynamic T t₀ where
  path : T.HasForward t₀ F

def table (T : Trial) (σ : 𝓡) := {t | (t, σ) ∈ T.base}

theorem table_open (h : Atlas T.toSlab) (σ : 𝓡) : IsOpen (table T σ) :=
  h.base_open.preimage (continuous_id.prodMk continuous_const)

theorem Dynamic.connected (h : Dynamic T t₀) (σ) : (table T σ).OrdConnected := by
  constructor
  intro a ha b hb t ht
  rcases (uIcc_subset_uIcc_union_uIcc (b := t₀)) (Icc_subset_uIcc ht) with hl | hr
  · exact h.interval (a, σ) ha _ (uIcc_comm a t₀ ▸ hl)
  · exact h.interval (b, σ) hb _ hr

/-! ### Propagation from initial time -/

namespace Flight

variable (h : Flight T t₀ F)
include h

theorem FAt (hs : s ∈ T.full) : RegularAt F s :=
  h.path.regular.regAt (h.fullOpen.mem_nhds hs)

theorem alongReg : RegularOn (along F) T.full :=
  RegularOn.id.fst.prod h.path.regular

theorem strip {D : Set 𝓡} (hs : s ∈ T.strip D) :
    MapsTo (look s) (uIcc t₀ s.1.1) (T.strip D) :=
  fun _ ht => ⟨h.interval _ hs.1 _ ht, hs.2⟩

theorem level [ModelVectorSpace E E₀] {D : Set 𝓡} (hs : s ∈ T.strip D)
    (hr : RegularOn f (T.strip D))
    (hd : ∀ t ∈ uIcc t₀ s.1.1, HasRegularDerivAlongAt (look s t) dt f 0) :
    f s = f (look s t₀) := by
  refine (hr.comp ((RegularOn.id.prod (.const _)).prod (.const _)) (h.strip hs)).ni.eq_of_deriv_zero
    fun t ht => ?_
  exact ((hd t ht).comp (lookAt s t)).hasDerivAt.hasDerivWithinAt

theorem freeze [ModelVectorSpace E E₀] (hr : RegularOn f T.film)
    (hd : ∀ z ∈ T.film, HasRegularDerivAlongAt z dt f 0)
    (hs : s ∈ T.film) : f s = f (look s t₀) :=
  h.level hs hr (fun _ ht => hd _ (h.strip hs ht))

theorem launch (hs : s ∈ T.film) : look s t₀ ∈ T.film :=
  h.strip hs left_mem_uIcc

theorem initial (hs : s ∈ T.full) (ht : s.1.1 = t₀) : along F s = s :=
  Prod.ext rfl (h.path.start _ hs ht)

theorem jac_initial (hs : s ∈ T.full) (ht : s.1.1 = t₀) :
    jac F s = 1 := by
  refine Eq.trans ?_ (jacobianWithin_id s.2)
  apply jacobianWithin_congr
  have hp : Tendsto (fun x => (s.1, x)) (𝓝 s.2) (𝓝 s) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [hp.eventually (h.fullOpen.mem_nhds hs)] with x hx
  exact h.path.start _ hx ht

theorem maps (hs : s ∈ T.film) : along F s ∈ T.film := h.path.maps s hs
theorem lands (hs : s ∈ T.film) : along F s ∈ T.full := h.filmFull (h.maps hs)

theorem after (hf : RegularOn f T.full) : RegularOn (f ∘ along F) T.film :=
  hf.comp (h.alongReg.mono h.filmFull) (fun _ => h.lands)

theorem ride (hs : s ∈ T.full) (hf : RegularAt f (along F s)) :
    HasRegularDerivAlongAt s dt (f ∘ along F) (T.D f (along F s)) := by
  refine ⟨hf.comp (alongAt (h.FAt hs)), ?_⟩
  rw [dir_comp (h.FAt hs) hf, h.path.speed s hs]
  rfl

theorem speed_near (hs : s ∈ T.full) :
    dirDerivWithin univ dt F =ᶠ[𝓝 s] T.v ∘ along F := by
  filter_upwards [h.fullOpen.mem_nhds hs] with z hz
  exact h.path.speed _ hz

theorem jacReg : RegularOn (jac F) T.full := PhysicalLayer.jacReg h.path.regular h.fullOpen

theorem jac_speed (hs : s ∈ T.film) :
    HasRegularDerivAlongAt s dt (jac F) (jac T.v (along F s) * jac F s) := by
  have hi := h.filmFull hs
  refine ⟨regJac (h.FAt hi), ?_⟩
  have := jac_transport (d := (1, 0)) (h.FAt hi) (RegularAt.const 0) (h.vAt (h.lands hs))
    (h.speed_near hi)
  rwa [zero_jac, mul_zero, sub_zero] at this

theorem J_invariant (hs : s ∈ T.film) :
    T.J (along F s) * (jac F s).det = T.J (look s t₀) := by
  have hr := (h.after h.JReg).mul (h.jacReg.det.mono h.filmFull)
  refine (h.freeze hr ?_ hs).trans ?_
  · intro z hz
    have hi := h.filmFull hz
    have hd := det_transport (d := (1, 0)) (h.FAt hi) (RegularAt.const 0)
      (h.vAt (h.lands hz)) (h.speed_near hi)
    rw [divX_zero, sub_zero] at hd
    refine ((h.ride hi (h.JAt (h.lands hz))).mul ⟨(h.jac_speed hz).reg.det, hd⟩).of_eq ?_
    rw [eq_neg_of_add_eq_zero_left (h.equations _ (h.maps hz)).continuity]
    simp only [Function.comp_apply]
    ring
  · have hi := h.filmFull (h.launch hs)
    rw [Function.comp_apply, h.initial hi rfl, h.jac_initial hi rfl, Matrix.det_one, mul_one]

theorem relabel : Relabel T.toSlab F where
  toAtlas := h.toAtlas
  regF := h.path.regular
  maps := fun _ => h.maps
  faces := fun _ => h.path.boundary _
  periods := h.path.periods
  covers := by
    intro s hs
    obtain ⟨x, hx, he⟩ := h.path.covers _ hs
    exact ⟨_, hx, Prod.ext rfl he⟩
  det := by
    intro s hs
    have hn := h.nonsingular _ (h.filmFull (h.launch hs))
    rw [← h.J_invariant hs, mul_ne_zero_iff] at hn
    exact hn.2

/-- Symmetric volume in the comoving label chart. -/
theorem symmetry (hs : s ∈ T.inside) :
    dirDerivWithin univ (ax 1) (fun z => (jac (T.Y ∘ along F) z).det) s = 0 := by
  have he : (fun z => (jac (T.Y ∘ along F) z).det) =ᶠ[𝓝 s] fun z => T.J (look z t₀) := by
    filter_upwards [h.insideOpen.mem_nhds hs] with z hz
    exact (h.relabel.J_comp (Slab.interiorFilm hz)).trans (h.J_invariant (Slab.interiorFilm hz))
  have hd : HasRegularDerivAlongAt s (ax 1) (fun z => look z t₀) (ax 1) :=
    ((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id.fst.snd).prod
      HasRegularDerivAlongAt.id.snd
  have hi := h.launch (Slab.interiorFilm hs)
  rw [dirDerivWithin_congr_near he, (hd.after _ (h.JAt (h.filmFull hi))).eqn]
  exact h.symmetric _ hi rfl

theorem invariant [ModelVectorSpace E E₀] (hr : RegularOn f T.full)
    (hd : ∀ z ∈ T.film, T.D f z = 0) (hs : s ∈ T.film) :
    f (along F s) = f (look s t₀) := by
  refine (h.freeze (h.after hr) ?_ hs).trans (congrArg f (h.initial (h.filmFull (h.launch hs)) rfl))
  intro z hz
  rw [← hd _ (h.maps hz)]
  exact h.ride (h.filmFull hz) (hr.regAt (h.fullOpen.mem_nhds (h.lands hz)))

theorem w_rate (hs : s ∈ T.film) :
    HasRegularDerivAlongAt s dt (T.w ∘ along F) (jac T.v (along F s) *ᵥ T.w (along F s)) := by
  refine (h.ride (h.filmFull hs) (h.wAt (h.lands hs))).of_eq ?_
  rw [(h.equations _ (h.maps hs)).transported, jac_mul (h.vAt (h.lands hs))]

omit h in
/-- Pulling a transported vector back with the inverse spatial Jacobian. -/
theorem invariant_linear {A : Spot → AsymptoticMatrix3}
    {P : AsymptoticMatrix3} {v : Spot → AsymptoticVector3}
    (hA : HasRegularDerivAlongAt s dt A (P * A s))
      (hv : HasRegularDerivAlongAt s dt v (P *ᵥ v s)) (hn : (A s).det ≠ 0) :
    HasRegularDerivAlongAt s dt (fun z => (A z)⁻¹ *ᵥ v z) 0 := by
  refine ((hA.matInv hn).mulVec hv).of_eq ?_
  rw [Matrix.neg_mulVec, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),
    mul_one, Matrix.mulVec_mulVec, neg_add_cancel]

theorem tangent (hs : s ∈ T.film) :
    T.w (along F s) = dirDerivWithin univ (ax 1) F s := by
  have hn : ∀ z ∈ T.film, (jac F z).det ≠ 0 := fun _ hz => h.relabel.det hz
  have he := h.freeze (((h.jacReg.mono h.filmFull).matInv hn).mulVec (h.after h.wReg))
    (fun _ hz => invariant_linear (h.jac_speed hz) (h.w_rate hz) (hn _ hz)) hs
  have hi := h.filmFull (h.launch hs)
  rw [h.jac_initial hi rfl, inv_one, Matrix.one_mulVec, Function.comp_apply, Function.comp_apply,
    h.initial hi rfl, h.angular _ (h.launch hs) rfl] at he
  rw [ax, ← he, ← jac_mul (h.relabel.FAt hs), mulVec_inv _ (isUnit_iff_ne_zero.mpr (hn _ hs))]

theorem chart : Angular T F where
  toRelabel := h.relabel
  tangent := fun _ => h.tangent
  invariant_a := fun _ => h.invariant h.aFull (fun _ => h.D_a)
  invariant_cut := fun _ => h.invariant h.cutFull (fun _ => h.D_cut)
  symmetric := fun _ => h.symmetry

end Flight

/-! ### Propagation of closedness -/

namespace Trial

variable (T F)

def U := T.V ∘ along F
def P := T.p ∘ along F

end Trial

namespace Flight

variable (h : Flight T t₀ F)
include h

theorem ZReg : RegularOn (T.Z F) T.film := h.after h.regular
theorem UReg : RegularOn (T.U F) T.film := h.after h.VReg

theorem ZAt (hs : s ∈ T.film) : RegularAt (T.Z F) s :=
  h.relabel.coordAt hs

theorem UAt (hs : s ∈ T.film) : RegularAt (T.U F) s :=
  (h.VAt (h.lands hs)).comp (alongAt (h.relabel.FAt hs))

theorem PAt (hs : s ∈ T.film) : RegularAt (T.P F) s :=
  (h.pAt (h.lands hs)).comp (alongAt (h.relabel.FAt hs))

theorem Z_rate (hs : s ∈ T.film) : HasRegularDerivAlongAt s dt (T.Z F) (T.U F s) :=
  h.ride (h.filmFull hs) (h.reg (h.lands hs))

theorem Z_speed (hs : s ∈ T.film) : dirDerivWithin univ dt (T.Z F) =ᶠ[𝓝 s] T.U F := by
  filter_upwards [h.fullOpen.mem_nhds (h.filmFull hs),
    (alongAt (h.relabel.FAt hs)).diff.continuousAt.eventually
      (h.fullOpen.mem_nhds (h.lands hs))] with z hz hi
  exact (h.ride hz (h.reg hi)).eqn

theorem Z_past : RegPast (T.Z F) T.film := by
  refine ⟨T.full ∩ along F ⁻¹' T.full,
    h.alongReg.continuousOn.isOpen_inter_preimage h.fullOpen h.fullOpen,
    (fun _ hs => ⟨h.filmFull hs, h.lands hs⟩),
    h.regular.comp (h.alongReg.mono inter_subset_left) (fun _ hz => hz.2)⟩

theorem Z_dir (hs : s ∈ T.film) (v) :
    dirDerivWithin univ (0, v) (T.Z F) s =
      dirDerivWithin univ (0, dirDerivWithin univ (0, v) F s) T.Y (along F s) :=
  dir_comp (h.relabel.FAt hs) (h.reg (h.lands hs)) _

theorem U_dir (hs : s ∈ T.film) (v) :
    dirDerivWithin univ (0, v) (T.U F) s =
      dirDerivWithin univ (0, dirDerivWithin univ (0, v) F s) T.V (along F s) :=
  dir_comp (h.relabel.FAt hs) (h.VAt (h.lands hs)) _

theorem P_dir (hs : s ∈ T.film) (v) :
    dirDerivWithin univ (0, v) (T.P F) s =
      dirDerivWithin univ (0, dirDerivWithin univ (0, v) F s) T.p (along F s) :=
  dir_comp (h.relabel.FAt hs) (h.pAt (h.lands hs)) _

theorem acceleration (hs : s ∈ T.film) (hc : height T.cut s ≠ 1) (v) :
    dirDerivWithin univ dt (T.U F) s ⬝ᵥ dirDerivWithin univ (0, v)
      (T.Z F) s + dirDerivWithin univ (0, v) (T.P F) s = 0 := by
  have ha : dirDerivWithin univ dt (T.U F) s = T.D T.V (along F s) :=
    (h.ride (h.filmFull hs) (h.VAt (h.lands hs))).eqn
  rw [ha, h.Z_dir hs, h.P_dir hs]
  have := (h.equations _ (h.maps hs)).dot (dirDerivWithin univ (0, v) F s)
  rw [← h.chart.invariant_cut hs] at hc
  rwa [(h.cave (h.lands hs) hc).2, smul_zero, sub_zero] at this

theorem wedge_iff (hs : s ∈ T.film) :
    T.ClosedAt (along F s) ↔ ∀ v w, wedge (T.U F) (T.Z F) v w s = 0 := by
  simp only [wedge, h.U_dir hs, h.Z_dir hs, sub_eq_zero]
  rw [closed_iff, (jac_onto (h.relabel.FAt hs) (h.relabel.det hs)).forall₂]

/-- Where there is no forcing (here ensured by
`height T.cut s ≠ 1`), the momentum equation gives conservation of the
pullback of the vorticity 2-form. -/
theorem propagate (hs : s ∈ T.inside) (hc : height T.cut s ≠ 1)
    (h₀ : T.ClosedAt (look s t₀)) : T.ClosedAt (along F s) := by
  have ha := h.launch (Slab.interiorFilm hs)
  have hz : T.ClosedAt (along F (look s t₀)) := by
    rwa [h.initial (h.filmFull ha) rfl]
  apply (h.wedge_iff (Slab.interiorFilm hs)).mpr
  intro v w
  refine (h.level hs (wedgeReg (h.UReg.mono Slab.interiorFilm)
      (h.ZReg.mono Slab.interiorFilm) h.insideOpen v w) ?_).trans ((h.wedge_iff ha).mp hz v w)
  intro t ht
  have hr := h.strip hs ht
  have hf := Slab.interiorFilm hr
  refine (wedge_rate (h.UAt hf) (h.ZAt hf) (h.Z_speed hf) v w).of_eq ?_
  apply wedge_zero ((h.UAt hf).cd dt) (h.ZAt hf) (h.PAt hf)
  filter_upwards [h.insideOpen.mem_nhds hr,
    (h.cutAt (h.filmFull hf)).diff.continuousAt.eventually_ne hc] with z hz hnc v
  exact h.acceleration (Slab.interiorFilm hz) hnc v

/-- There is enough incoming irrotational region to test jets
at the faces, even without bounds on label distortion. -/
theorem clear (hs : s ∈ T.faces) :
    ∃ᶠ z in 𝓝 s, z ∈ T.inside ∧ ∀ᶠ y in 𝓝 z, T.ClosedAt y := by
  obtain ⟨x, hx, rfl⟩ := h.relabel.cover_faces hs
  have he : ∀ᶠ z in 𝓝 x, z ∈ T.inside → T.ClosedAt (along F z) := by
    have hp : ContinuousAt (fun z => look z t₀) x :=
      (continuousAt_const.prodMk continuousAt_id.fst.snd).prodMk continuousAt_id.snd
    filter_upwards [hp.eventually (h.closed _ (h.strip hx left_mem_uIcc) rfl),
      h.edge_zero hx] with z hz he hi
    have hc : height T.cut z = 0 := he.1
    exact h.propagate hi (hc ▸ zero_ne_one) (hz (h.strip hi left_mem_uIcc) rfl)
  have ha : ∀ z ∈ T.film, map (along F) (𝓝 z) = 𝓝 (along F z) :=
    fun _ hz => along_nhds (h.relabel.FAt hz) (h.relabel.det hz)
  rw [← ha x (h.facesFilm hx), frequently_map]
  refine ((h.inside_frequently (h.facesFilm hx)).and_eventually he.eventually_nhds).mono
    fun z hz => ⟨h.relabel.inside hz.1, ?_⟩
  rw [← ha z (Slab.interiorFilm hz.1), eventually_map]
  exact Eventually.mp (h.insideOpen.mem_nhds hz.1) hz.2

end Flight

end

/-! ## Sewing velocity -/

theorem Relabel.deck {M : Slab} (h : Relabel M F) {p : 𝓡 × 𝓡} {x y}
    (hs : (p, y) ∈ M.full) (hd : M.Deck (x - y)) :
    M.Deck (F (p, x) - F (p, y)) := by
  have he : F (p, x) - x = F (p, y) - y :=
    h.deck_eq (h.regF.sub RegularOn.id.snd).ni h.periods hs hd
  rwa [sub_eq_sub_iff_sub_eq_sub.mp he]

theorem Flight.deck (h : Flight T t₀ F) {p : 𝓡 × 𝓡} {x y}
    (hs : (p, y) ∈ T.film) (hd : T.Deck (x - y)) :
    T.Z F (p, x) = T.Z F (p, y) ∧ T.U F (p, x) = T.U F (p, y) :=
  let he := h.relabel.deck (h.filmFull hs) hd
  ⟨h.deck_eq h.regular.ni h.periodic (h.lands hs) he,
    h.deck_eq h.VReg.ni h.periodic_V (h.lands hs) he⟩

/-! ### Maximum principle -/

/-- Maximum principle on a cylinder with periodically reducing cross-section.
Test a square with a decreasing (in either orientation) temporal weight,
to get strict decay in a direction at a positive maximum. -/
theorem cylinder {f : 𝓡 × AsymptoticVector3 → 𝓡} {a b : 𝓡} {K : Set AsymptoticVector3}
    (hf : RegularOn f (uIcc a b ×ˢ univ))
    (hk : KSet K)
    (reduce : ∀ t ∈ uIcc a b, ∀ x, ∃ y ∈ K, f (t, x) = f (t, y))
    (ha : ∀ x, f (a, x) = 0)
    (hd : ∀ t ∈ uIcc a b, ∀ x, ∃ v, HasRegularDerivAlongAt (t, x) (1, v) f 0)
    (x) : f (b, x) = 0 := by
  by_contra he
  let c := (b - a) ^ 2 + 1
  let g z := f z ^ 2 * (c - (z.1 - a) ^ 2)
  have hp : 0 < g (b, x) :=
    mul_pos (sq_pos_of_ne_zero he) (sub_pos.mpr (lt_add_one _))
  have hr : RegularOn g (uIcc a b ×ˢ univ) :=
    (hf.pow 2).mul ((RegularOn.const _).sub ((RegularOn.id.fst.sub (.const _)).pow 2))
  have hn : (uIcc a b ×ˢ K).Nonempty :=
    let ⟨y, hy, _⟩ := reduce b right_mem_uIcc x
    ⟨(b, y), right_mem_uIcc, hy⟩
  obtain ⟨⟨t, y⟩, ⟨ht, _⟩, hm⟩ := (kSet_uIcc.prod hk).exists_isMaxOn hn
    (hr.ni.mono (fun _ hz => ⟨hz.1, trivial⟩))
  have high (s) (hs : s ∈ uIcc a b) (z) : g (s, z) ≤ g (t, y) := by
    obtain ⟨w, hw, he⟩ := reduce s hs z
    have : g (s, z) = g (s, w) := by simp [g, he]
    exact this.trans_le (hm ⟨hs, hw⟩)
  have hy : f (t, y) ≠ 0 := by
    have := hp.trans_le (high b right_mem_uIcc x)
    intro he
    simp [g, he] at this
  have ht' : t - a ≠ 0 := sub_ne_zero.mpr (fun h => hy (h ▸ ha y))
  obtain ⟨v, hv⟩ := hd t ht y
  have dg : HasRegularDerivAlongAt (t, y) (1, v) g (-(f (t, y) ^ 2 * 2 * (t - a))) := by
    refine ((hv.pow 2).mul ((HasRegularDerivAlongAt.const _).sub
      ((HasRegularDerivAlongAt.id.fst.sub (.const _)).pow 2))).of_eq ?_
    norm_num
    ring
  let d := (t - a) • ((1 : 𝓡), v)
  have hn : 0 ≤ dirDerivWithin univ d g (t, y) := by
    apply col_deriv_nonneg (hasDerivAt_dirDerivWithin_line dg.reg.diff d)
    filter_upwards [Icc_mem_nhdsLT (neg_lt_zero.mpr zero_lt_one)] with s hs
    simp only [zero_smul, add_zero]
    apply high
    have hs : -s ∈ Icc 0 1 := ⟨neg_nonneg.mpr hs.2, neg_le.mp hs.1⟩
    simpa [d, ← neg_sub t a, -neg_sub] using (convex_uIcc a b).add_smul_sub_mem ht left_mem_uIcc hs
  refine hn.not_gt ?_
  unfold d
  rw [dirDerivWithin_smul_dir, dg.eqn, smul_eq_mul, mul_neg, mul_left_comm, ← sq, neg_lt_zero]
  positivity

/-! ### Tangent lift at a face -/

namespace Relabel
variable {M : Slab} (h : Relabel M F)
include h

theorem horizontal (hs : s ∈ M.faces) {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ (0, v) F s 2 = 0 := by
  let f (t : 𝓡) := F (s + t • (0, v)) 2
  have mem t : f t ∈ ({0, M.top} : Set 𝓡) := by
    apply (h.faces _).2
    exact ⟨by simpa using hs.1, by simpa [hv] using hs.2⟩
  have hd : HasDerivAt f (dirDerivWithin univ (0, v) F s 2) 0 := by
    have h := ((h.FAt (h.facesFilm hs)).cdat (0, v)).apply 2
    rw [← h.eqn]
    exact hasDerivAt_dirDerivWithin_line h.reg.diff _
  have hp : Tendsto f (𝓝 0) (𝓝[{0, M.top}] (f 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt, .of_forall mem⟩
  rw [((finite_singleton _).insert _).isDiscrete.nhdsWithin _ (mem 0),
    tendsto_pure] at hp
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hp)

theorem lift_horizontal (hs : s ∈ M.faces) {v : AsymptoticVector3} (hv : v 2 = 0) :
    ∃ w : AsymptoticVector3, w 2 = 0 ∧ dirDerivWithin univ (0, w) F s = v := by
  have hi := h.facesFilm hs
  have onto : ∀ x, ∃ y, dirDerivWithin univ (0, y) F s = x := jac_onto (h.FAt hi) (h.det hi)
  have row (w : AsymptoticVector3) : dirDerivWithin univ
    (0, w) F s 2 = w 2 * dirDerivWithin univ (ax 2) F s 2 := by
    rw [dir_spatial, Finset.sum_apply, Finset.sum_eq_single (2 : Fin 3)]
    · rfl
    · intro i _ hi
      rw [Pi.smul_apply, ax, h.horizontal hs (by simp [asymptoticUnitVec, Ne.symm hi]), smul_zero]
    · simp
  obtain ⟨w, hw⟩ := onto v
  refine ⟨w, ?_, hw⟩
  rw [← hw, row, mul_eq_zero] at hv
  apply hv.resolve_right
  intro hn
  obtain ⟨z, hz⟩ := onto (asymptoticUnitVec 2)
  have := row z
  rw [hn, mul_zero, hz] at this
  simp [asymptoticUnitVec] at this

end Relabel

/-! ### Differential identity at the face -/

namespace Trial

variable (T F)

def jump (s) := T.U F s - T.Vvac (along (T.Z F) s)
def rate (s) := (1 / 2 : 𝓡) * (T.jump F s ⬝ᵥ T.jump F s)

end Trial

namespace Flight

variable (h : Flight T t₀ F)
include h

theorem Z_vacuum (hs : s ∈ T.faces) : along (T.Z F) s ∈ T.vacuum :=
  h.vac_face (h.relabel.faces hs)

theorem vacAt (hs : s ∈ T.faces) : RegularAt T.Vvac (along (T.Z F) s) :=
  h.VvacAt (h.Z_vacuum hs)

theorem jumpAt (hs : s ∈ T.faces) : RegularAt (T.jump F) s :=
  (h.UAt (h.facesFilm hs)).sub ((h.vacAt hs).comp (alongAt (h.ZAt (h.facesFilm hs))))

theorem rate_deck {s s' : Spot} (hs : s' ∈ T.film) (hp : s.1 = s'.1)
    (hd : T.Deck (s.2 - s'.2)) :
    T.rate F s = T.rate F s' := by
  obtain ⟨p, x⟩ := s
  obtain ⟨q, y⟩ := s'
  change p = q at hp
  subst q
  obtain ⟨hz, hv⟩ := h.deck hs (show T.Deck (x - y) from hd)
  unfold Trial.rate Trial.jump along
  rw [hz, hv]

theorem jumpReg : RegularOn (T.jump F) T.faces := by
  obtain ⟨_, _, hi, hr⟩ := h.vacuumReg
  have hv : RegularOn T.Vvac T.vacuum :=
    (hr.mono hi).add (h.incidentReg.mono fun _ hz => hz.1)
  exact (h.UReg.mono h.facesFilm).sub (hv.comp
    (RegularOn.id.fst.prod (h.ZReg.mono h.facesFilm)) (fun _ => h.Z_vacuum))

theorem dir_jump (hs : s ∈ T.faces) (d) :
    dirDerivWithin univ d (T.jump F) s = dirDerivWithin univ d (T.U F) s -
      dirDerivWithin univ (d.1, dirDerivWithin univ d (T.Z F) s) T.Vvac (along (T.Z F) s) := by
  have hi := h.facesFilm hs
  rw [← dir_comp (h.ZAt hi) (h.vacAt hs)]
  exact (h.UAt hi).cdr.dirDerivWithin_sub ((h.vacAt hs).comp (alongAt (h.ZAt hi))).cdr _

theorem rateReg : RegularOn (T.rate F) T.faces :=
  (RegularOn.const _).mul (h.jumpReg.dot h.jumpReg)

theorem dir_rate (hs : s ∈ T.faces) (d) :
    HasRegularDerivAlongAt s d (T.rate F) (T.jump F s ⬝ᵥ dirDerivWithin univ d (T.jump F) s) := by
  have hj := (h.jumpAt hs).cdat d
  refine ((HasRegularDerivAlongAt.const _).mul (hj.dot hj)).of_eq ?_
  rw [dotProduct_comm (dirDerivWithin ..)]
  ring

theorem jump_initial (hs : s ∈ T.faces) (ht : s.1.1 = t₀) : T.jump F s = 0 :=
  sub_eq_zero.mpr (h.agrees _ (h.relabel.faces hs) ht)

theorem jump_tangent (hs : s ∈ T.faces) :
    ∃ w : AsymptoticVector3, w 2 = 0 ∧ T.jump F s = dirDerivWithin univ (0, w) (T.Z F) s := by
  obtain ⟨v, hv, he⟩ := h.kinematic _ (h.relabel.faces hs)
  obtain ⟨w, hw, hv⟩ := h.relabel.lift_horizontal hs hv
  exact ⟨w, hw, by rw [h.Z_dir (h.facesFilm hs), hv]; exact he⟩

theorem vac_accel (hs : s ∈ T.faces) {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ ((1, 0), T.Vvac (along (T.Z F) s)) T.Vvac (along (T.Z F) s)
      ⬝ᵥ dirDerivWithin univ (0, v) (T.Z F) s + dirDerivWithin univ (0, v) (T.P F) s = 0 := by
  have hi := h.facesFilm hs
  rw [h.Z_dir hi, h.P_dir hi]
  apply axis_dot
  intro i hn
  exact h.dynamic _ (h.relabel.faces hs) i (fun he => hn (he ▸ h.relabel.horizontal hs hv))

/-- The tangential velocity defect one-form evolves by the tangential
differential of the kinetic energy of the defect. -/
theorem jump_rate (hs : s ∈ T.faces) {v : AsymptoticVector3} (hv : v 2 = 0) :
    HasRegularDerivAlongAt s dt (fun z => T.jump F z ⬝ᵥ dirDerivWithin univ (0, v) (T.Z F) z)
      (dirDerivWithin univ (0, v) (T.rate F) s) := by
  have hi := h.facesFilm hs
  have hc : height T.cut s ≠ 1 := by
    rw [height, (h.edge_zero hs).self_of_nhds.1]
    exact zero_ne_one
  have he := (h.acceleration hi hc v).trans (h.vac_accel hs hv).symm
  rw [add_left_inj] at he
  have hsymmetric := (curl_zero_iff (h.vacAt hs)).mp (h.Vvac_curl (h.relabel.faces hs))
  refine (((h.jumpAt hs).cdat dt).dot (((h.ZAt hi).cd _).cdat dt)).of_eq ?_
  rw [(h.ZAt hi).dirDerivWithin_comm, dirDerivWithin_congr_near (h.Z_speed hi), (h.dir_rate hs _).eqn,
    h.dir_jump hs, h.dir_jump hs, (h.Z_rate hi).eqn]
  have hd : (dt.1, T.U F s) = ((1, 0), T.Vvac (along (T.Z F) s)) + (0, T.jump F s) := by
    simp [dt, Trial.jump]
  rw [hd, dirDerivWithin_add_dir, sub_dotProduct, add_dotProduct, he, hsymmetric,
    dotProduct_comm _ (T.jump F s), dotProduct_sub]
  dsimp
  abel

end Flight

/-! ### Action -/

/-- A face, restricted to one parameter value. -/
structure Panel (T : Trial) (t₀ : 𝓡) (F : Spot → AsymptoticVector3) where
  flight : Flight T t₀ F
  σ : 𝓡
  start : t₀ ∈ table T σ
  z : 𝓡
  edge : z ∈ ({0, T.top} : Set 𝓡)

namespace Panel
variable (B : Panel T t₀ F) {p : 𝓡 × AsymptoticVector3}

def row := table T B.σ
def times : Set (𝓡 × AsymptoticVector3) := B.row ×ˢ univ

/-- Parametrize the face by flattening. -/
def flat (p : 𝓡 × AsymptoticVector3) : Spot :=
  ((p.1, B.σ), p.2 + (B.z - p.2 2) • asymptoticUnitVec 2)

def action (p : 𝓡 × AsymptoticVector3) :=
    intervalIntegral t₀ p.1 (fun t => T.rate F (B.flat (t, p.2)))

theorem open_row : IsOpen B.row := table_open B.flight.toAtlas _
theorem open_times : IsOpen B.times := B.open_row.prod isOpen_univ
theorem connected : B.row.OrdConnected := B.flight.connected _

theorem flat_level : (B.flat p).2 2 = B.z := by simp [flat, asymptoticUnitVec]
theorem eq (hp : p.2 2 = B.z) : B.flat p = ((p.1, B.σ), p.2) := by simp [flat, hp]

theorem maps : MapsTo B.flat B.times T.faces := by
  intro q hq
  exact ⟨hq.1, show (B.flat q).2 2 ∈ _ from B.flat_level ▸ B.edge⟩

theorem flatReg : RegularOn B.flat B.times :=
  (RegularOn.id.fst.prod (.const _)).prod
    (RegularOn.id.snd.add (((RegularOn.const _).sub (RegularOn.id.snd.apply 2)).smul (.const _)))

theorem flat_dir {v : AsymptoticVector3} (hv : v 2 = 0) (d) :
    HasRegularDerivAlongAt p (d, v) B.flat ((d, 0), v) := by
  refine ((HasRegularDerivAlongAt.id.fst.prod (.const _)).prod
    (HasRegularDerivAlongAt.id.snd.add (((HasRegularDerivAlongAt.const _).sub
      (HasRegularDerivAlongAt.id.snd.apply 2)).smul (.const _)))).of_eq ?_
  simp [hv]

theorem regRate : RegularOn (T.rate F ∘ B.flat) B.times :=
  B.flight.rateReg.comp B.flatReg B.maps

theorem reg : RegularOn B.action B.times :=
  B.regRate.intervalIntegral_first B.open_row isOpen_univ B.connected B.start

theorem speed (hp : p ∈ B.times) :
    HasRegularDerivAlongAt p (1, 0) B.action (T.rate F (B.flat p)) := by
  have hr := B.reg.regAt (B.open_times.mem_nhds hp)
  refine ⟨hr, (hr.dirDerivWithin_left 1).symm.trans ?_⟩
  rw [dirDerivWithin_univ]
  exact ((hasDerivWithinAt_intervalIntegral B.connected (B.regRate.ni.holdRight hp.2)
    B.start hp.1).hasDerivAt (B.open_row.mem_nhds hp.1)).deriv

/-- Differentiate the action under the integral in a tangential
direction. By `jump_rate`, we're integrating an exact time derivative;
there's no contribution from initial time because the defect starts at zero. -/
theorem space (hp : p ∈ B.times) {v : AsymptoticVector3} (hv : v 2 = 0) :
    dirDerivWithin univ (0, v) B.action p =
      T.jump F (B.flat p) ⬝ᵥ dirDerivWithin univ (0, v) (T.Z F) (B.flat p) := by
  let G z := T.jump F z ⬝ᵥ dirDerivWithin univ (0, v) (T.Z F) z
  have hg : RegularOn G T.faces := by
    obtain ⟨_, ho, hi, hr⟩ := B.flight.Z_past
    exact B.flight.jumpReg.dot
      ((hr.dir (.const _) ho).mono (B.flight.facesFilm.trans hi))
  let A t x := T.rate F (B.flat (t, x))
  have hi := B.connected.uIcc_subset B.start hp.1
  have ha : RegularOn (fun p => A p.2 p.1) (univ ×ˢ uIcc t₀ p.1) :=
    B.regRate.comp (RegularOn.id.snd.prod RegularOn.id.fst) (fun _ hz => ⟨hi hz.2, hz.1⟩)
  rw [← (B.speed hp).reg.dirDerivWithin_right]
  refine (RegularOn.cds_intervalIntegral_const_open
    (f := fun x t => A t x) ha isOpen_univ hp.2 [v]).trans ?_
  let path t := B.flat (t, p.2)
  have hm : MapsTo path (uIcc t₀ p.1) T.faces := fun _ ht => B.maps ⟨hi ht, trivial⟩
  have hn : NearlyInternalOn (fun t => G (path t)) (uIcc t₀ p.1) :=
    ((hg.comp B.flatReg B.maps).comp (RegularOn.id.prod (.const _)) (fun _ ht => ⟨hi ht, trivial⟩)).ni
  have ho : G (path t₀) = 0 := by
    unfold G; rw [B.flight.jump_initial (hm left_mem_uIcc) rfl, zero_dotProduct]
  refine (intervalIntegral_eq_sub hn ?_).trans (by rw [ho, sub_zero])
  intro t ht
  apply HasDerivAt.hasDerivWithinAt
  have dx := (B.flat_dir (p := (t, p.2)) hv 0).comp
    ((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id)
  have dt : HasRegularDerivAlongAt t 1 path _ :=
    (B.flat_dir (v := 0) rfl 1).comp (HasRegularDerivAlongAt.id.prod (.const _))
  have da : HasRegularDerivAlongAt p.2 v (A t) _ := dx.after _ (B.flight.dir_rate (hm ht) 0).reg
  rw [cds_singleton, da.eqn]
  exact ((B.flight.jump_rate (hm ht) hv).comp dt).hasDerivAt

theorem stationary (hp : p ∈ B.times) : ∃ v, HasRegularDerivAlongAt p (1, v) B.action 0 := by
  obtain ⟨w, hw, he⟩ := B.flight.jump_tangent (B.maps hp)
  refine ⟨(-1 / 2 : 𝓡) • w, (B.speed hp).reg, ?_⟩
  rw [show (1, (-1 / 2 : 𝓡) • w) = ((1 : 𝓡), 0) + (-1 / 2 : 𝓡) • (0, w) by simp,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir, (B.speed hp).eqn, B.space hp hw,
    Trial.rate, ← he, smul_eq_mul]
  ring

theorem reduce (t) (ht : t ∈ B.row) (x) :
    ∃ y ∈ T.box {B.z}, B.action (t, x) = B.action (t, y) := by
  have hx : (B.flat (t, x)).2 2 ∈ ({B.z} : Set 𝓡) := B.flat_level
  obtain ⟨y, hy, hd⟩ := B.flight.reduce hx
  refine ⟨y, hy, intervalIntegral_congr (fun u hu => ?_)⟩
  have hm : B.flat (u, y) ∈ T.film := B.flight.facesFilm (B.maps
    ⟨B.connected.uIcc_subset B.start ht hu, trivial⟩)
  have he : T.Deck ((B.flat (u, x)).2 - (B.flat (u, y)).2) := by
    rw [B.eq (p := (u, y)) hy.2.2]
    exact hd
  exact B.flight.rate_deck hm rfl he

theorem action_zero (hp : p ∈ B.times) : B.action p = 0 := by
  have hi := B.connected.uIcc_subset B.start hp.1
  exact cylinder (B.reg.mono (prod_mono hi Subset.rfl))
    (T.box_kSet kSet_singleton) (fun _ ht => B.reduce _ (hi ht))
    (fun x => by simp [action])
    (fun _ ht _ => B.stationary ⟨hi ht, trivial⟩) p.2

theorem healed (hp : p ∈ B.times) : T.jump F (B.flat p) = 0 := by
  have e : B.action =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [B.open_times.mem_nhds hp] with q hq
    exact B.action_zero hq
  have he := dirDerivWithin_congr_near e (1, 0)
  rw [dirDerivWithin_const, (B.speed hp).eqn, Trial.rate, mul_eq_zero] at he
  exact dotProduct_self_eq_zero.mp (he.resolve_left (by norm_num))

end Panel

theorem Flight.healed (h : Flight T t₀ F) (hs : s ∈ T.faces) :
    T.jump F s = 0 := by
  let B : Panel T t₀ F :=
    ⟨h, s.1.2, h.interval _ hs.1 _ left_mem_uIcc, s.2 2, hs.2⟩
  have he : B.flat (s.1.1, s.2) = s := B.eq rfl
  exact he ▸ B.healed ⟨hs.1, trivial⟩

theorem Flight.ready (h : Flight T t₀ F) : Ready T where
  toScene := h.toScene
  clear := fun _ hs => h.clear hs
  coordinate := ⟨F, h.chart⟩
  agrees s hs := by
    obtain ⟨_, hz, rfl⟩ := h.relabel.cover_faces hs
    exact sub_eq_zero.mp (h.healed hz)

public theorem Dynamic.ready (h : Dynamic T t₀) : Ready T :=
  let ⟨F, hF⟩ := h.forward
  Flight.ready (F := F) ⟨h, hF⟩

end HarmonicTransfer.PhysicalLayer

end

end OAI.MathematicalPhysics.NavierStokes
