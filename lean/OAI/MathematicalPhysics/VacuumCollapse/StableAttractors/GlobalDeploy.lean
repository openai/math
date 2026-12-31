module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Results.GlobalStatements
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.ROutcome
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ClosedPrep.GlobalPClosedPrepDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CData.GeoHomothetyBasic

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTPullData
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalPAFPrepAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.AFData.GlobalPAFReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Result
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RAssembly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRTrackAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntLocal

-- end internal

/-!
# Deploying a stable model

Independent of emitters: how to get the AF basin, and launch for
small cosmological constant for closed deployment, taking care of
scaling. See `Deployment`; main result `deploy`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

section
namespace Results

open Set Filter Cyl Global ClosedPrep

variable {M J : ℕ} {Λ : ℝ}

/-- Auxiliary lower bounds on the levels used in the global results. -/
public structure Levels (M J : ℕ) : Prop where
  hm : 201000 ≤ M
  hj : 10 * M ≤ J

public theorem Levels.high (h : Levels M J) : 1200 ≤ J := by
  cases h
  omega

/-- Comes from a tracking launch. -/
@[expose] public def Tracked (M J : ℕ) (m : Model) (Λ : ℝ) (E : EarlySlab) : Prop :=
  ∃ l, ∃ s > 0,
    E = EarlySlab.ofLaunch l s ∧ ∃ ε, Tracks m l M J (s ^ 2 * Λ) ε

/-- Output from a stable model.

First, an AF reference datum. This gives a ball stability conclusion
in terms of proximity to that datum; this will also be used with small
cosmological constant. This part suffices for Theorem C.

Second, the AF deployment. For the open set, in MG we get tracking
collapse geometry and an AF slab (for the conditional conclusions
after generating the emitters). We state this in terms of goal `goal`
that we want to assert in MG: just prove `goal` in this situation.
-/
public structure Deployment (M J : ℕ) (m : Model) where
  v : AFData
  ref : v.IsRef J
  a : ℝ
  apos : 0 < a
  localize {Λ : ℝ} {d : CData (X 3)} :
    |Λ| < a → MatchBall J Λ a v.data d →
    ∃ E, Tracked M J m Λ E ∧ EqOn E.data.eval d.eval (ball 1)
  af (goal : (S : ST) → Set S → Prop)
    (finish : ∀ D : Dev space, D.Stage D.base 0 J →
      ∀ {C P}, AFSlab D C P J → Tracked M J m 0 P.early → goal D.toST D.base) :
      ∃ U, AFData.Basin J U ∧ ∀ d ∈ U, InMG J space 0 d.data d.Smooth goal

end Results
end

/-!
## Scaling the construction pieces

For mass saturation in the AF theorem. Rather than transport all
the spacetime conclusions by homothety, we scale a smaller amount
of information (the pieces before joining). This just multiplies
the physical metrics by `c^2`. All piece interfaces transform
covariantly.

Here we're scaling physical lengths at *fixed* piece coordinates,
thus scaling data measured in these coordinates; the coordinate
dilation to put things back on the AF end is separate.
-/

section

namespace EarlySlab

variable {c : ℝ} (E : EarlySlab)

public theorem scale_data (hc : 0 < c) :
    (E.scale c).data = E.data.scale c := /-impl-/
  induced_scale hc _ (E.pair .inner) _

-- begin internal

theorem scale_scale (c s : ℝ) :
    (E.scale s).scale c = E.scale (c * s) := by
  simp only [scale, smul_smul, mul_pow]

theorem ofLaunch_scale (l : Cyl.Launch) (s c : ℝ) :
    (ofLaunch l s).scale c = ofLaunch l (c * s) :=
  scale_scale _ _ _

theorem scale_g (c : ℝ) :
    (E.scale c).g = c ^ 2 • E.g := by
  funext y
  simp only [g, scale, Pi.smul_apply, pullMetric_smul]
  split <;> rfl

theorem scale_foldData (hc : 0 < c) :
    (E.scale c).foldData = E.foldData.scale c := by
  rw [foldData, scale_g, induced_scale hc]
  rfl

-- end internal

end EarlySlab

-- begin internal

namespace Global

namespace Middle

/-- Change physical lengths by a constant factor. -/
def scale (c : ℝ) (M : Middle) : Middle :=
  { M with g := c ^ 2 • M.g }

variable {c : ℝ} {M : Middle}

theorem scale_g (c : ℝ) (M : Middle) :
    (M.scale c).g = c ^ 2 • M.g := rfl

theorem scale_foldData (M : Middle) (hc : 0 < c) :
    (M.scale c).foldData = M.foldData.scale c :=
  induced_scale hc M.start M.g _

theorem GoodAt.scale {y} (h : M.GoodAt y) (hc : 0 < c) : (M.scale c).GoodAt y := by
  have hc' := pow_pos hc 2
  refine ⟨h.reg.smul hc'.ne', h.temporal.smul hc', ?_, ?_⟩
  · rw [scale_g, ric_smul hc'.ne']
    exact h.vac
  · intro hy
    rw [scale_g, Pi.smul_apply, lightlike_smul hc', Mat.inv_smul, Mat.smul_mv]
    exact (h.null hy).smul (inv_pos.mpr hc')

theorem OK.scale {d} (h : M.OK d) (hc : 0 < c) : (M.scale c).OK d := by
  have hc' := pow_pos hc 2
  refine ⟨fun y hy => (h.good y hy).scale hc,
    fun x hx => (h.collar x hx).mono fun _ hy => hy.scale hc,
    ?_, ?_, h.label_reg, h.loc_reg, h.loc_label⟩
  · obtain ⟨C, hC, hs⟩ := h.speed
    refine ⟨C, hC, fun y hy v hv => hs y hy v ?_⟩
    exact (future_smul hc').mp hv
  · exact fun y hy hr => (isTime_smul hc').mpr (h.out y hy hr)

end Middle

namespace Far

def rescale (c : ℝ) (F : Far) : Far :=
  { F with scale := c * F.scale }

theorem rescale_g (c : ℝ) (F : Far) :
    (F.rescale c).g = c ^ 2 • F.g := by
  funext x
  simp only [g, rescale, Pi.smul_apply, smul_smul, mul_pow]

theorem OK.rescale {c d} {F : Far} (h : F.OK d) (hc : 0 < c) : (F.rescale c).OK d :=
  { h with scale_pos := mul_pos hc h.scale_pos }

end Far

namespace Pieces

def scale (c : ℝ) (P : Pieces) : Pieces :=
  ⟨P.d, P.early.scale c, P.mid.scale c, P.far.rescale c⟩

variable {P : Pieces} {c : ℝ}

/-- For soundness of the early slab we can simply use the scaled
tracking hypothesis as at the original scale. -/
theorem Sound.scale {J} (h : P.Sound J) (hc : 0 < c)
    (he : (P.early.scale c).Sound 0 J) :
    (P.scale c).Sound J := by
  refine ⟨he, h.mid.scale hc, h.far.rescale hc, h.face, h.edge, ?_, ?_, ?_⟩
  · intro z hz hsz
    simp only [Pieces.scale, EarlySlab.scale_foldData _ hc, Middle.scale_foldData _ hc]
    exact CData.eval_scale_congr (h.fold z hz hsz) c
  · intro x hx
    simp only [Pieces.scale, Middle.scale_g, Far.rescale_g, induced_scale hc]
    exact CData.eval_scale_congr (h.gate x hx) c
  · intro z hz
    obtain ⟨h₁, h₂⟩ := h.level z hz
    simp only [Pieces.scale, Middle.scale_foldData _ hc]
    exact ⟨h₁.smul (c ^ 2), h₂.smul c⟩

theorem FitsInitial.scale {d} (h : P.FitsInitial d) (hc : 0 < c) :
    (P.scale c).FitsInitial (d.scale c) := by
  constructor
  · intro x hx
    simp only [Pieces.scale, EarlySlab.scale_data _ hc]
    exact CData.eval_scale_congr (h.early x hx) c
  · intro z hz
    simp only [Pieces.scale, CData.pull_scale, Middle.scale_foldData _ hc]
    exact CData.eval_scale_congr (h.late z hz) c

end Pieces
end Global

-- end internal

end

namespace Results

open Set Filter Cyl Global ClosedPrep

variable {M J : ℕ} {Λ : ℝ}
variable {m : Model} {E : EarlySlab}

public theorem Tracked.scale {c : ℝ} (h : Tracked M J m (c ^ 2 * Λ) E) (hc : 0 < c) :
    Tracked M J m Λ (E.scale c) := /-impl-/ by
  obtain ⟨l, s, hs, rfl, ε, hl⟩ := h
  refine ⟨l, c * s, mul_pos hc hs, EarlySlab.ofLaunch_scale .., ε, ?_⟩
  rwa [mul_comm c, mul_pow, mul_assoc]

public theorem Tracked.sound (h : Tracked M J m Λ E) (lvl : Levels M J) :
    E.Sound Λ J := /-impl-/ by
  obtain ⟨l, s, hs, rfl, ε, hl⟩ := h
  obtain ⟨_, _⟩ := lvl
  simpa only [mul_div_cancel_left₀ _ (pow_pos hs _).ne'] using
    hl.sound_early (by omega) (by omega) hs

/-! ## General MG conclusions -/

variable {N : Atlas 3}

/-- Existence and level and smoothness assertions. We can therefore put our
goal in MG if we have achieved the rest of the conclusion for each MG. -/
public theorem inMG
    (hJ : 1200 ≤ J)
    (good : N.Good ⊤) (ho : N.Open) (conn : IsConnected N.pts)
    (sc : SecondCountableTopology N.pts)
    {d : CData N} (hd : d.Valid N Λ J)
    {sm : Prop} (smooth : sm → d.Valid N Λ ⊤)
    {goal : (S : ST) → Set S → Prop}
    (proof : ∀ D : Dev N, D.MG Λ d → D.Stage D.base Λ J → goal D.toST D.base) :
    InMG J N Λ d sm goal := /-impl-/ by
  have high : (100 : ℕ∞) ≤ J := by exact_mod_cast (show 100 ≤ J by omega)
  refine ⟨Dev.exists_MG good ho conn.nonempty sc high hd, fun D h => ?_⟩
  have level := h.atLevel good ho high hd
  refine ⟨level, fun hs => h.atLevel good ho le_top (smooth hs), proof D h ?_⟩
  exact ⟨h.reg, h.open_manifold, h.sc, h.connected good ho conn,
    level.toLevel, h.vac, h.cauchy, h.slice good ho⟩

-- begin internal

/-! ## Launch in changed units

The reference AF datum agrees with the model datum times an
overall scale on the unit ball. We can therefore replace the model
by this reference as the center of the stability neighborhood.
-/

section

variable {v : AFData} {s ε : ℝ} {d : CData (X 3)}

theorem eligible (hd : MatchBall J Λ ε v.data d) (hs : 0 < s) :
    Eligible (d.scale s⁻¹) J (s ^ 2 * Λ) := by
  have hr := inv_pos.mpr hs
  refine
    { h x hx := (hd.hlocal x hx).smul _
      k x hx := (hd.klocal x hx).smul _
      form x hx := ((hd.pos x hx).and (hd.symm x hx)).mono fun _ h =>
        ⟨h.1.smul (pow_pos hr _), h.2.smul _⟩
      constraints x hx := ?_ }
  rw [mul_comm, ← div_inv_eq_mul, ← inv_pow]
  exact (hd.constraints x hx).self_of_nhds.scale hr.ne'

open MeasureTheory in
theorem changed_norm {f g h : X 3 → Mat 3} {n : ℕ} {a : ℝ}
    (hf : HOn n f (ball 1)) (hg : HOn n g (ball 1))
    (he : ∀ x ∈ ball 1, a • g x = h x) :
    hNorm n (a • f - h) (ball 1) = |a| * hNorm n (f - g) (ball 1) := by
  have hh := hf.sub hg
  rw [← hh.mem.norm_smul]
  refine ((hh.smul a).mem.norm_congr ?_).symm
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  change a • (f x - g x) = a • f x - h x
  rw [smul_sub, he x (interior_subset hx)]

theorem changed_small (hd : MatchBall J Λ ε v.data d)
    (hv : v.IsRef J) (hs : 0 < s)
    (hm : EqOn v.data.eval (m.data.scale s).eval (ball 1)) :
    dataSize J (d.scale s⁻¹ - m.data) < (s⁻¹ ^ 2 + s⁻¹) * ε := by
  have he {x} (hx : x ∈ ball 1) :=
    CData.eval_scale_congr (hm hx) s⁻¹
  simp only [CData.scale_inv _ hs.ne'] at he
  change hNorm J (s⁻¹ ^ 2 • d.1 - m.data.1) _ +
    hNorm (J - 1) (s⁻¹ • d.2 - m.data.2) _ < _
  rw [changed_norm (h := m.data.1) hd.hreg hv.hOn.1 (fun _ hx => congrArg Prod.fst (he hx)),
    changed_norm (h := m.data.2) hd.kreg hv.hOn.2 (fun _ hx => congrArg Prod.snd (he hx))]
  have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y < ε) :
      |s⁻¹ ^ 2| * x + |s⁻¹| * y < (s⁻¹ ^ 2 + s⁻¹) * ε := by
    have p := inv_pos.mpr hs
    rw [abs_of_pos p, abs_of_pos (pow_pos p 2), add_mul]
    exact add_lt_add
      (mul_lt_mul_of_pos_left ((le_add_of_nonneg_right hy).trans_lt h) (pow_pos p 2))
      (mul_lt_mul_of_pos_left ((le_add_of_nonneg_left hx).trans_lt h) p)
  exact aux _ _ (hNorm_nonneg ..) (hNorm_nonneg ..) hd.close

theorem launch (hv : v.IsRef J) (hs : 0 < s)
    (hm : EqOn v.data.eval (m.data.scale s).eval (ball 1))
    (st : Stable m M J) (hε : 0 < ε) :
    ∃ a > 0, ∀ Λ d, |Λ| < a → MatchBall J Λ a v.data d →
      ∃ l, Tracks m l M J (s ^ 2 * Λ) ε ∧
        EqOn (EarlySlab.ofLaunch l s).data.eval d.eval (ball 1) := by
  obtain ⟨b, hb, h⟩ := st ε hε
  refine ⟨min (b / s ^ 2) (b / (s⁻¹ ^ 2 + s⁻¹)), by positivity, ?_⟩
  intro Λ d hΛ hd
  have small : |s ^ 2 * Λ| < b := by
    have p := pow_pos hs 2
    rw [abs_mul, abs_of_pos p]
    exact (lt_div_iff₀' p).mp (lt_min_iff.mp hΛ).1
  obtain ⟨l, hl, eq⟩ := h _ small _ (eligible hd hs)
    ((changed_small hd hv hs hm).trans_le
      ((le_div_iff₀' (by positivity)).mp (min_le_right ..)))
  refine ⟨l, hl, ?_⟩
  rw [EarlySlab.data_ofLaunch l hs]
  intro x hx
  have e := CData.eval_scale_congr (eq hx) s
  rw [CData.scale_scale, mul_inv_cancel₀ hs.ne', CData.scale_one] at e
  exact e

end

/-! ## Asymptotically flat construction -/

section

theorem spaceThick : Thick (univ : Set (X 3)) := thick_of_isOpen isOpen_univ

theorem spaceGood : space.Good ⊤ := Atlas.good_euclid spaceThick

theorem spaceOpen : space.Open := Atlas.open_euclid isOpen_univ

theorem spaceConn : IsConnected space.pts :=
  (isConnected_univ : IsConnected (univ : Set (X 3)))

variable {d : AFData}

theorem valid_aux (hd : d.Valid J) {K : ℕ∞}
    (h : ∀ x, HLAt K d.data.1 x) (k : ∀ x, HLAt (K - 1) d.data.2 x) :
    CData.Valid space 0 K d.data := by
  refine ⟨fun x _ => hd.pos x, fun x _ => hd.symm x, ?_, ?_, ?_⟩
  all_goals
    intro e he x _
    have e_eq : e = Chart.euclid (univ : Set (X 3)) := he
    subst e
    simp only [Chart.euclid_metric]
  · exact h x
  · exact k x
  · exact hd.constraints x

theorem valid (hd : d.Valid J) : CData.Valid space 0 J d.data := by
  refine valid_aux hd (fun x => hlAt_coe.mpr (hd.hAt x).1) ?_
  exact fun x => hlAt_coe.mpr (hd.hAt x).2

theorem valid_smooth (hd : d.Smooth) : CData.Valid space 0 ⊤ d.data := by
  refine valid_aux (hd 0) ?_ ?_
  · exact fun _ => hlAt_top.mpr (.of_forall fun _ => hd.contDiff.1.contDiffAt)
  · exact fun _ => hlAt_top.mpr (.of_forall fun _ => hd.contDiff.2.contDiffAt)

/-- Place a rescaled AF datum into the dilated data space. -/
theorem dilation {c : ℝ} (hc : 0 < c) (d : AFData) :
    ∃ f, space.Embedding space ⊤ f ∧ SurjOn f univ univ ∧
      EqOn (d.data.scale c).eval (space.pullData space f (d.scale c).data).eval univ := by
  have map (r : ℝ) (k : ℕ∞) : space.Map space k (fun x : X 3 => r • x) :=
    Atlas.map_euclid.mpr ⟨mapsTo_univ .., cNear_const.smul cNear_id⟩
  refine ⟨_, (map c ⊤).embedding_of_leftInv (map c⁻¹ 1) spaceGood spaceGood le_top
    (fun x _ => inv_smul_smul₀ hc.ne' x), fun y _ =>
      ⟨_, trivial, smul_inv_smul₀ hc.ne' y⟩, fun x hx => ?_⟩
  rw [Atlas.pullData_euclid (F := fun x => c • x) spaceThick hx (mem_univ _)
    (contDiffAt_id.const_smul c)]
  have hj : jac (fun x : X 3 => c • x) x = c • Mat.one 3 := by
    have e : (c • Mat.one 3).mv = fun x => c • x := by
      funext x
      rw [Mat.smul_mv, Mat.one_mv]
    rw [← e, jac_mat]
  have alg (g : Mat 3) : g.pull (c • Mat.one 3) = c • c • g := by
    rw [Mat.pull, Mat.tp_smul, Mat.mm_smul, Mat.smul_mm, Mat.mm_smul]
    exact congrArg (fun k => c • c • k) (Mat.pull_one g)
  simp only [CData.eval, CData.pull, pullMetric, hj, alg, CData.fst_scale_apply,
    CData.snd_scale_apply, AFData.scale, inv_smul_smul₀ hc.ne', smul_inv_smul₀ hc.ne', pow_two,
    mul_smul]

theorem af_match {d v : AFData} {a : ℝ} (hd : d.Valid J)
    (ha : AFData.ballGap J d v < a) :
    MatchBall J 0 a v.data d.data where
  pos _ _ := .of_forall hd.pos
  symm _ _ := .of_forall hd.symm
  constraints _ _ := .of_forall hd.constraints
  hlocal x _ := (hd.hAt x).1
  klocal x _ := (hd.hAt x).2
  hreg := (hd.hOn (ball_compact _)).1
  kreg := (hd.hOn (ball_compact _)).2
  close := ha

end

/-- In MG, given AF pieces at normalized scale. -/
theorem af_place (lvl : Levels M J)
    {d : AFData} {c : ℝ} (hc : 0 < c)
    {D : Dev space} (mg : D.MG 0 (d.scale c).data)
    {C : Pieces} (sound : C.Sound J) (fits : C.FitsInitial d.data)
    (track : Tracked M J m 0 C.early) :
    ∃ P, AFSlab D (C.scale c) P J ∧ Tracked M J m 0 P.early := by
  have track' : Tracked M J m 0 (C.scale c).early := by
    apply Tracked.scale _ hc
    simpa only [mul_zero] using track
  obtain ⟨f, emb, onto, eq⟩ := dilation hc d
  have hJ : 100 ≤ J := le_trans (by decide) lvl.high
  obtain ⟨_, slab⟩ := af_slab spaceGood spaceOpen spaceConn.nonempty mg hJ
    (sound.scale hc (track'.sound lvl)) (fits.scale hc) emb onto eq
  exact ⟨_, slab, slab.early.symm ▸ track'⟩

-- end internal

/-- From a stable model to the deployment. -/
public theorem deploy (lvl : Levels M J)
    {p : Orbit} {κ δ : ℝ} (hm : LocalModel m p M J κ δ)
    (hκ : κ ∈ Ioo (0 : ℝ) 0.001) (st : Stable m M J) :
    Nonempty (Deployment M J m) := /-impl-/ by
  -- Reference data and launch radius
  obtain ⟨s, hs, v, hv, eq, ε, hε, construct⟩ := Q.construction hm lvl.hm lvl.hj hκ
  obtain ⟨a, ha, run⟩ := launch hv hs eq st hε
  refine ⟨⟨v, hv, a, ha, ?_, ?_⟩⟩
  · intro Λ d hΛ hd
    obtain ⟨l, hl, he⟩ := run Λ d hΛ hd
    exact ⟨_, ⟨l, s, hs, rfl, ε, hl⟩, he⟩

  intro goal finish
  -- Prepare the basin by scaling close data at the reference mass.
  obtain ⟨U, basin, prep⟩ := AFData.basin_of_ref lvl.high hv (lt_min ha hε)
  refine ⟨_, basin, ?_⟩
  intro d hd
  have sc : SecondCountableTopology space.pts :=
    inferInstanceAs (SecondCountableTopology (univ : Set (X 3)))
  apply inMG lvl.high spaceGood spaceOpen spaceConn sc (valid (basin.valid d hd)) valid_smooth
  obtain ⟨d', ok, mass, near, ball, c, hc, rfl⟩ := prep d hd
  intro D mg stage
  -- Launch at normalized scale; Q constructs the pieces.
  obtain ⟨l, hl, he⟩ := run 0 _ (by simpa only [abs_zero] using ha) (af_match ok (lt_min_iff.mp ball).1)
  obtain ⟨C, early, sound, fits⟩ := construct d' ok mass (lt_min_iff.mp near).2 l
    (by simpa only [mul_zero] using hl) he.symm
  -- Scale pieces to actual mass and place in MG.
  have track : Tracked M J m 0 C.early := ⟨l, s, hs, early, ε, hl⟩
  obtain ⟨_, slab, track'⟩ := af_place lvl hc mg sound fits track
  exact finish D stage slab track'

end Results

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
