module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootRunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsDomBra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.PastActionAPIConePane

/-!
# Pair variables — verification

Providers for `SplitAPI`, `SplitDeepAPI`, `AlignedAPI`, and
`RunAPI`. This realizes the exact block algebra advertised at
the top of `Root.Change` (cf. ADS, §§Y setup). In particular,
no finite-dimensional truncation or principal-order convention
is used for the lifting identities.

1. Block maps. Constant fiber matrices are smooth operators and
   deeply local. They commute with the scalar cutoffs in time.
2. Lifting algebra, conditional just on the matrix identities
   and a table of domain compatibilities. See
   `Table.inject_extract` (reinsertion) and
   `Table.weak_extract` (congruence test). In particular we use
   that the lift `R` of the doubled elliptic component satisfies
   `R J R† = E`, even though `E` needn't be positive; the symmetric
   elliptic block `J` is a flip.
3. Linear symmetries. Shutters narrow in temporal frequency preserve
   the constraints on pair fields up to a minute expansion of the cone.
   We just use the exact Fourier action and the time independence of
   reflection and TT constraint.
4. Estimates and completion of the table. The kit grants
   full → temporal rough bounds on the wave injections.
   Rather than insert a slightly wider cone cutoff on their
   source (which safely converts temporal to full regularity),
   we use the lane upgrade `Rough.source` of the rough calculus,
   exploiting all the shifts and time derivative commutators.
   This gives estimates even with both lanes temporal, so we
   can state all the primary estimates on the pair operations in
   the *same* pair of regularity scales, independent of component.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.RunProof

set_option autoImplicit false

noncomputable section

open scoped FilterAll
open Micro Ultra RM Action

variable {I J : Type}

/-! ### Constant component operations -/

private def reorder (f : I → J) : COp J I :=
  MatOp.reindex fun p => (p.1, f p.2)

private theorem reorder_ap (f : I → J) (x : CField J) (p) :
    reorder f x p = x (p.1, f p.2) :=
  MatOp.reindex_ap ..

private theorem reorder_fiber (f : I → J) :
    reorder f = fiberOp fun _ => MatOp.reindex fun p => (p.1, f p.2) := by
  classical
  apply MatOp.ext
  rintro ⟨⟨k, n⟩, i⟩ ⟨⟨l, m⟩, j⟩
  rw [reorder, MatOp.reindex_get, unit_apply, fiberOp_get, MatOp.reindex_get, unit_apply]
  by_cases h : k = l
  · simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]
  · simp only [h, ↓reduceIte, Prod.mk.injEq, false_and]

private theorem ellFlip_reorder :
    ellFlip = reorder Sum.swap := by
  apply MatOp.run_inj
  apply LinearMap.ext
  intro x
  rw [ellFlip_ap]
  apply sum_ext
  · rw [sumLeft_sumPair]
    funext p
    rw [sumRight_ap, sumLeft_ap, reorder_ap]
    rfl
  · rw [sumRight_sumPair]
    funext p
    rw [sumLeft_ap, sumRight_ap, reorder_ap]
    rfl

section
variable [Fintype I] [Fintype J]

private theorem smooth [BaseAPI] [StationAPI] [HPeriod] (f : I → J) :
    Smooth .base 1 0 (reorder f) := by
  classical
  let M : Matrix I J ℂ := Matrix.of fun i j => unit j (f i)
  suffices Station 0 (reorder f) from this.smooth
  apply (station_matrixOp (f := fun _ => M) (fun _ _ => cm_const)).congr
  intro
  rw [matrixOp_const]
  apply MatOp.ext
  rintro ⟨k, i⟩ ⟨l, j⟩
  rw [MatOp.mmul_get, reorder, MatOp.reindex_get]
  simp only [M, Matrix.of_apply, unit_apply, Prod.mk.injEq]
  by_cases h : k = l
  · simp only [h, ↓reduceIte, mul_one, true_and]
  · simp only [h, ↓reduceIte, mul_zero, false_and]

private theorem deep [GalaxyAPI] [Request] [Design] [Scene] (f : I → J) :
    Deep (reorder f) := by
  rw [reorder_fiber]
  exact deep_spatial _

variable [Period] [GalaxyAPI] {w : ℝ → ℝ} {X : ∀ I, COp I I}

private theorem spatial (h : NarrowShutter w X) {T : SOp J I}
    (ht : (fiberOp (fun _ => T)).RowFin) (x : CField J) :
    fiberOp (fun _ => T) (X J x) = X I (fiberOp (fun _ => T) x) := by
  rw [← ht.mul_ap, h.spatial, h.rowFin.mul_ap]

private theorem through (h : NarrowShutter w X) (f : I → J) (x : CField J) :
    reorder f (X J x) = X I (reorder f x) := by
  rw [reorder_fiber]
  apply spatial h
  rw [← reorder_fiber]
  exact .reindex _

end

private theorem shutter_bar [BaseAPI] [GalaxyAPI] [Period] [Swap I] [Fintype I]
    {w : ℝ → ℝ} {X : ∀ I, COp I I} (h : NarrowShutter w X) (x : CField I) :
    cbar (X I x) = X I (cbar x) := by
  have he (z : CField I) : cbar z = reorder Swap.rev (barOp z) := by
    funext p; rw [cbar_apply, reorder_ap]
  rw [he, ← barMat_ap_barOp (.of_rowFin h.rowFin), h.barMat_eq, through h, ← he]

private theorem pairing [Swap I] [Swap J] {x y : CField (I ⊕ J)} (hx : Fits 1 x)
    (hy : Fits 1 y) :
    letI : Swap (I ⊕ J) := .sum
    cbra x y = cbra (sumLeft x) (sumLeft y) + cbra (sumRight x) (sumRight y) := by
  let : Swap (I ⊕ J) := .sum
  have h : Fits 1 (cbar x) := by
    obtain ⟨_, hx⟩ := hx
    rw [cbar]
    exact ⟨_, Signed.bar_ball _ (fun _ => rfl) hx⟩
  have hl : MMaps 1 1 (@sumLeft I J) := (mbd_sumLeft 1).maps
  have hr : MMaps 1 1 (@sumRight I J) := (mbd_sumRight 1).maps
  simp only [cbra]
  rw [← sumLeft_cbar, ← sumRight_cbar, hl.law h, hr.law h, ← pair_add_right,
      ← sumPair, sumPair_parts]
  · rw [inv_one]; exact hr.ap hy
  · rw [inv_one]; exact hl.ap hy

public theorem splitAPI [BaseAPI] [GalaxyAPI] [StationAPI] : SplitAPI where
  smooth_sumLeft := smooth Sum.inl
  smooth_sumRight := smooth Sum.inr
  cbra_parts hx hy := pairing hx hy
  smooth_ellFlip := by
    intro
    rw [ellFlip_reorder]
    exact smooth _
  sumLeft_Wide i x := through (Wide_narrow i) Sum.inl x
  sumRight_Wide i x := through (Wide_narrow i) Sum.inr x
  sumLeft_pane i x := through (pane_narrow i) Sum.inl x
  sumRight_pane i x := through (pane_narrow i) Sum.inr x
  sumLeft_film i x := through (film_narrow i) Sum.inl x
  sumRight_film i x := through (film_narrow i) Sum.inr x

public theorem splitDeepAPI [GalaxyAPI] [Request] [Design] [Scene] :
    SplitDeepAPI where
  deep_sumLeft := deep Sum.inl
  deep_sumRight := deep Sum.inr
  deep_ellFlip := by rw [ellFlip_reorder]; exact deep _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Years.RunProof.splitAPI SmoothBranching.ADS.Years.RunProof.splitDeepAPI

/-! ### The exact algebra on test domains

We do these calculations on a slightly bigger domain than
conormal fields, namely fields with all temporal derivatives in
L². Thus we can include spatial projections for free.
-/

private abbrev Temp [HPeriod] : Hy (CField I) → Prop := Lane.T.loose

private theorem temporal [Swap I] [HPeriod] : BraDom (Temp (I := I)) := braDom_loose _

section
variable [Request] [Design] [Scene] [Kit]

private structure Table : Prop where
  k : Ready Temp Temp opK
  e : Ready Temp Temp regularE
  u : Ready Temp Temp injectU
  v : Ready Temp Temp injectV
  v' : Ready Full Temp injectV
  p : Ready Full Full opPi
  r : Ready Temp Temp ellLift
  j : Ready Temp Temp ellFlip
  out : Ready Temp Temp extractPair
  wave : Ready Temp Temp wavePart
  ell : Ready Temp Temp ellPart
  right : Ready Temp Temp (sumRight (I := RawIx) (J := RawIx))
  cone : Ready Temp Temp (coneCut 0.01)
  tt : Ready Temp Temp projectTT
  mirror (r : Reflection) : Ready Temp Temp (reflectState r)
  mirrorWave (r : Reflection) : Ready Temp Temp (reflectWave r)
  mirrorRun (r : Reflection) : Ready Temp Temp (reflectRun r)
  cone_dag : Ev ((coneCut 0.01)† = coneCut 0.01)
  tt_dag : Ev (projectTT† = projectTT)
  state_dag (r : Reflection) : Ev ((reflectState r)† = reflectState r)
  wave_dag (r : Reflection) : Ev ((reflectWave r)† = reflectWave r)

namespace Table

variable (g : Table)
variable {x : Hy EllField} {u : Hy RawField} {t : Hy RunField}
include g

private theorem inject (ht : Temp t) :
    Ev (injectPair t = injectU (wavePart t) + ellLift (ellPart t)) := by
  filter_upwards [g.u.mul_ap g.wave ht, g.r.mul_ap g.ell ht] with _ hw he
  rw [injectPair, sumRow, MatOp.add_ap, ← hw, ← he]

private theorem extract (hu : Temp u) :
    Ev (ellPart (extractPair u) = ellFlip (ellLift† (opK u))) := by
  filter_upwards [g.r.dag.mul_ap g.k hu] with _ h
  rw [ellPart, extractPair, sumCol_ap, sumRight_sumPair, rowFin_ellFlip.mul_ap, h]

private theorem lift (hx : Temp x) :
    Ev (ellLift x = sumLeft x + (1/2 : ℂ) • regularE (sumRight x)) := by
  filter_upwards [g.e.mul_ap g.right hx] with _ h
  rw [ellLift, sumRow, MatOp.one_mul, MatOp.add_ap, MatOp.smul_mul, MatOp.smul_ap, h]

variable [KitBasic]

omit g in
private theorem lift_dag (z : Hy RawField) :
    Ev (ellLift† z = sumPair z ((1/2 : ℂ) • regularE z)) := by
  filter_upwards [KitBasic.e_dag] with _ hd
  rw [ellLift, dag_sumRow, MatOp.dag_one, MatOp.dag_smul,
    map_div₀, map_one, map_ofNat, hd, sumCol_ap, MatOp.one_ap, MatOp.smul_ap]

/-- The doubled component gives an exact factorization of the remainder `E`. -/
private theorem factor (hu : Temp u) :
    Ev (ellLift (ellFlip (ellLift† u)) = regularE u) := by
  filter_upwards [g.lift (g.j.ap (g.r.dag.ap hu)), lift_dag u] with _ hl hd
  rw [hl, hd, ellFlip_ap, sumLeft_sumPair, sumLeft_sumPair, sumRight_sumPair, sumRight_sumPair,
    ← add_smul, add_halves, one_smul]

private theorem inject_extract (hu : Temp u) :
    Ev (injectPair (extractPair u) = u) := by
  filter_upwards [g.inject (g.out.ap hu), g.extract hu, g.factor (g.k.ap hu),
      g.u.mul_ap g.v.dag hu, g.e.mul_ap g.k hu, KitBasic.reconstruction]
    with _ hi he hf hw hr ha
  rw [hi, wavePart_extract, he, hf, ← hw, ← hr, ← MatOp.add_ap, ha, MatOp.one_ap]

private theorem wave_equation (hu : Temp u) :
    Ev (opPi (wavePart (extractPair u)) = injectU† (opK u)) := by
  filter_upwards [g.p.mul_ap g.v'.dag hu, g.u.dag.mul_ap g.k hu, KitBasic.reduction,
      KitBasic.pi_dag, KitBasic.k_dag] with _ hp hk hr hpd hkd
  have h := congrArg MatOp.dag hr
  rw [MatOp.dag_mul, MatOp.dag_mul, hpd, hkd] at h
  rw [wavePart_extract, ← hp, ← h, hk]

section Real
variable [BaseAPI]

private theorem lift_bar (hx : Temp x) :
    Ev (ellLift (cbar x) = cbar (ellLift x)) := by
  filter_upwards [g.lift hx, g.lift (temporal.bar hx),
      g.e.bar_real temporal KitBasic.e_bar (g.right.ap hx)]
    with _ h h' he
  rw [h, h', sumLeft_cbar, sumRight_cbar, he, map_add, map_smulₛₗ, map_div₀, map_one, map_ofNat]

private theorem lift_real : Ev (cbarMat ellLift = ellLift) :=
  g.r.left.real_of_commute fun _ => g.lift_bar

private theorem inject_bar (ht : Temp t) :
    Ev (injectPair (cbar t) = cbar (injectPair t)) := by
  filter_upwards [g.inject ht, g.inject (temporal.bar ht),
      g.lift_bar (g.ell.ap ht), g.u.bar_real temporal KitBasic.u_bar (g.wave.ap ht)]
    with _ h h' hr hw
  rw [h, h', wavePart, ellPart, sumLeft_cbar, sumRight_cbar, map_add, ← hr, ← hw]

/-- Weak lifting identity on arbitrary tests, by exact transposition. -/
private theorem weak_extract (hu : Temp u) (ht : Temp t) :
    Ev (cbra (wavePart t) (opPi (wavePart (extractPair u))) +
        cbra (ellPart t) (ellFlip (ellPart (extractPair u))) =
      cbra (injectPair t) (opK u)) := by
  have hu' := g.k.ap hu
  filter_upwards [g.wave_equation hu, g.extract hu, g.inject ht,
      g.u.cbraLaw_real temporal temporal KitBasic.u_bar (g.wave.ap ht) hu',
      g.r.cbraLaw_real temporal temporal g.lift_real (g.ell.ap ht) hu']
    with _ hw he hi hwu her
  rw [hw, he, ellFlip_ellFlip, hi, cbra_add_left, hwu, her]

private theorem extract_real (hu : Temp u) (hx : Ev (cbar u = u)) :
    Ev (cbar (extractPair u) = extractPair u) := by
  have hv : Ev (cbarMat injectV† = injectV†) :=
    filter_all _ => transpose_real ¡KitBasic.v_bar
  have hr : Ev (cbarMat ellLift† = ellLift†) :=
    filter_all _ => transpose_real ¡(g.lift_real)
  filter_upwards [hx, g.extract hu, g.v.dag.bar_real temporal hv hu,
      g.k.bar_real temporal KitBasic.k_bar hu, g.r.dag.bar_real temporal hr (g.k.ap hu)]
    with _ hx he hw hk hl
  apply sum_ext
  · change wavePart _ = wavePart _
    rw [show wavePart (cbar _) = cbar (wavePart (extractPair u)) from sumLeft_cbar _,
        wavePart_extract, ← hw, hx]
  · rw [sumRight_cbar]
    change cbar (ellPart _) = ellPart _
    rw [he, ← ellFlip_cbar, ← hl, ← hk, hx]

end Real

/-! #### Spectral support and projection -/

private theorem extract_support (hu : Temp u) :
    Ev (InCone 0.01 (wavePart (extractPair u)) ∧ IsTT (wavePart (extractPair u))) := by
  filter_upwards [g.cone.mul_ap g.v.dag hu, g.tt.mul_ap g.v.dag hu, g.cone_dag, g.tt_dag,
      KitBasic.v_cone, KitBasic.v_tt]
    with _ hc ht hcd htd hvc hvt
  have hc' := congrArg MatOp.dag hvc
  have ht' := congrArg MatOp.dag hvt
  rw [MatOp.dag_mul, hcd] at hc'
  rw [MatOp.dag_mul, htd] at ht'
  rw [InCone, IsTT, wavePart_extract, ← hc, ← ht, hc', ht']
  exact ⟨rfl, rfl⟩

private theorem u_proj {z : Hy WaveField} (hz : Temp z) :
    Ev (injectU (projectTT (coneCut 0.01 z)) = injectU z) := by
  filter_upwards [g.u.mul_ap g.tt (g.cone.ap hz), g.u.mul_ap g.cone hz,
      KitBasic.u_tt, KitBasic.u_cone] with _ ht hc hut huc
  rw [← ht, hut, ← hc, huc]

private theorem inject_of_proj {s : Hy RunField} (ht : Temp t) (hs : Temp s)
    (he : Ev (ellPart t = ellPart s))
    (hw : Ev (projectTT (coneCut 0.01 (wavePart t)) =
      projectTT (coneCut 0.01 (wavePart s)))) :
    Ev (injectPair t = injectPair s) := by
  filter_upwards [he, hw, g.inject ht, g.inject hs, g.u_proj (g.wave.ap ht),
      g.u_proj (g.wave.ap hs)] with _ he hw hit his hut hus
  rw [hit, his, he, ← hut, hw, hus]

/-! #### Reflections -/

variable [AlignedAPI]

private theorem inject_reflect (ht : Temp t) (r : Reflection) :
    Ev (injectPair (reflectRun r t) = reflectState r (injectPair t)) := by
  have ht' := (g.mirrorRun r).ap ht
  have hw := g.wave.ap ht
  have he := g.ell.ap ht
  have hr := g.right.ap he
  filter_upwards [g.inject ht, g.inject ht', g.lift he, g.lift (g.ell.ap ht'),
      KitBasic.u_reflect r, g.u.mul_ap (g.mirrorWave r) hw, (g.mirror r).mul_ap g.u hw,
      KitBasic.e_reflect r, g.e.mul_ap (g.mirror r) hr, (g.mirror r).mul_ap g.e hr]
    with _ hi hi' hl hl' huw huw' hwu' her her' hre'
  rw [hi, hi', hl, hl', reflectRun_ap, reflectEll_ap, wavePart, ellPart, sumLeft_sumPair,
      sumRight_sumPair, sumLeft_sumPair, sumRight_sumPair,
      MatOp.ap_add, MatOp.ap_add, MatOp.ap_smul, ← huw', huw, hwu', ← her', her, hre']

private theorem extract_mirror (hu : Temp u) (r : Reflection)
    (hm : Ev (reflectState r u = u)) :
    Ev (reflectRun r (extractPair u) = extractPair u) := by
  have hk := g.k.ap hu
  filter_upwards [hm, g.extract hu, lift_dag (opK u),
      KitBasic.v_reflect r, g.state_dag r, g.wave_dag r,
      (g.mirrorWave r).mul_ap g.v.dag hu, g.v.dag.mul_ap (g.mirror r) hu,
      KitBasic.k_reflect r, (g.mirror r).mul_ap g.k hu, g.k.mul_ap (g.mirror r) hu,
      KitBasic.e_reflect r, (g.mirror r).mul_ap g.e hk, g.e.mul_ap (g.mirror r) hk]
    with _ hm ext lift hv hsd hwd hwv' hvs' hk hsk' hks' he hse' hes'
  rw [reflectRun_ap]
  apply sum_ext
  · have hv' := congrArg MatOp.dag hv
    rw [MatOp.dag_mul, MatOp.dag_mul, hsd, hwd] at hv'
    rw [sumLeft_sumPair, ← wavePart, wavePart_extract, ← hwv', hv', hvs', hm]
  · have hk' : reflectState r (opK u) = opK u := by rw [← hsk', ← hk, hks', hm]
    rw [sumRight_sumPair, ← ellPart, ext, lift, ellFlip_ap, reflectEll_ap,
        sumLeft_sumPair, sumRight_sumPair, sumLeft_sumPair, sumRight_sumPair,
        MatOp.ap_smul, hk', ← hse', ← he, hes', hk']

private theorem aligned_extract [BaseAPI] (hu : Temp u)
    (hm : Ev (reflectState .wall u = u)) (hr : Ev (cbar u = u)) :
    Ev (Aligned 0.01 (extractPair u)) := by
  filter_upwards [g.extract_support hu, g.extract_mirror hu .wall hm,
      g.extract_real hu hr] with _ hs hm hr
  exact ⟨hs.1, hs.2, hm, hr⟩

end Table

end

/-! ### Aligned fields and localization -/

section

variable [GalaxyAPI] [Period] {w : ℝ → ℝ} {X : ∀ I, COp I I}

/-- Join two components of a commuting diagram with the time shutter. -/
private theorem shutter_diag [Fintype I] [Fintype J] (h : NarrowShutter w X)
    {a : COp I I} {b : COp J J} (ha : a.RowFin) (hb : b.RowFin)
    (hl : ∀ x, a (X I x) = X I (a x))
    (hr : ∀ x, b (X J x) = X J (b x)) (x) :
    sumDiag a b (X _ x) = X _ (sumDiag a b x) := by
  have l (x : CField (I ⊕ J)) : sumLeft (X _ x) = X _ (sumLeft x) :=
    through h Sum.inl _
  have r (x : CField (I ⊕ J)) : sumRight (X _ x) = X _ (sumRight x) :=
    through h Sum.inr _
  rw [sumDiag_ap ha hb, sumDiag_ap ha hb, l, r, hl, hr]
  exact sum_ext (by rw [l, sumLeft_sumPair, sumLeft_sumPair])
    (by rw [r, sumRight_sumPair, sumRight_sumPair])

variable [JointAPI]

private theorem shutter_reflect (h : NarrowShutter w X)
    (r : Reflection) (hr : (reflectState r).RowFin) (x) :
    reflectRun r (X _ x) = X _ (reflectRun r x) := by
  rw [reflectRun, reflectEll]
  have gw (z) : reflectWave r (X _ z) = X _ (reflectWave r z) :=
    spatial h (rowFin_reflectWave r) z
  have gs (z) : reflectState r (X _ z) = X _ (reflectState r z) :=
    spatial h hr z
  exact shutter_diag h (rowFin_reflectWave r) (rowFin_sumDiag hr hr) gw
    (shutter_diag h hr hr gs gs) _

private theorem shutter_aligned [BaseAPI] [MirrorOK] (h : NarrowShutter w X)
    {a : ℝ} {x : RunField} (hx : Aligned a x) :
    Aligned (a + 0.000001) (X _ x) := by
  have e : wavePart (X _ x) = X _ (wavePart x) := through h Sum.inl _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    exact (hx.cone.map_narrow h).mono (add_le_add le_rfl (by norm_num))
  · rw [e]; exact hx.tt.map_narrow h
  · rw [shutter_reflect h _ (MirrorOK.state.rowFin _), hx.mirror]
  · rw [shutter_bar h, hx.real]

end

public theorem alignedAPI [BaseAPI] [GalaxyAPI] [JointAPI] [MirrorOK] : AlignedAPI where
  reflectEll_ap r x := by
    rw [reflectEll]
    exact sumDiag_ap (MirrorOK.state.rowFin r) (MirrorOK.state.rowFin r) x
  reflectRun_ap r x := by
    rw [reflectRun, reflectEll, wavePart, ellPart]
    exact sumDiag_ap (rowFin_reflectWave r) (rowFin_sumDiag (MirrorOK.state.rowFin r) (MirrorOK.state.rowFin r)) x
  mono h he := ⟨h.cone.mono he, h.tt, h.mirror, h.real⟩
  aligned_film h i := shutter_aligned (film_narrow i) h
  aligned_pane h i := shutter_aligned (pane_narrow i) h
  aligned_Wide h i := shutter_aligned (Wide_narrow i) h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.RunProof.alignedAPI

/-! ### Estimates -/

private theorem small {b : Budget} : ‖(1/2 : ℂ)‖ ≲[b] 1 := .const _

section
variable [Request] [Design] [Scene] [Kit] [KitCost]

private theorem high :
    OMB .base (full 1) (full 1) ((1/2 : ℂ) • regularE) 1 := by
  simpa only [one_mul] using KitCost.e_one.smul small

private theorem lift_high :
    OMB .base (full 1) (full 1) ellLift 1 := by
  simp only [ellLift, sumRow, MatOp.one_mul]
  have hr : OMB .base (full 1) (full 1) (sumRight (I := RawIx) (J := RawIx)) 1 :=
    .of_mbd (.of_forall (mbd_sumRight (fullFreq 1)))
  apply RMB.add
  · exact .of_mbd (.of_forall (mbd_sumLeft (fullFreq 1)))
  · simpa only [one_mul] using high.mul hr

private theorem lift_adj_high [KitBasic] :
    OMB .base (full 1) (full 1) (ellLift†) 1 := by
  simp only [ellLift, dag_sumRow, sumCol, MatOp.dag_one, MatOp.mul_one, MatOp.dag_smul,
    map_div₀, map_one, map_ofNat]
  have he : OMB .base (full 1) (full 1) ((1/2 : ℂ) • regularE†) 1 :=
    high.congr (filter_all _ => congrArg ((1/2 : ℂ) • ·) (¡KitBasic.e_dag).symm)
  have hr : OMB .base (full 1) (full 1) (sumRight (I := RawIx) (J := RawIx))† 1 :=
    .of_mbd (.of_forall (mbd_sumRight_dag (fullFreq 1)))
  apply RMB.add
  · exact .of_mbd (.of_forall (mbd_sumLeft_dag (fullFreq 1)))
  · simpa only [one_mul] using hr.mul he

end

section
variable [HPeriod]

private theorem wmirror [JointAPI] (r : Reflection) :
    Ready Temp Temp (reflectWave r) := by
  apply Ready.loose
  intro s
  apply Filter.Eventually.of_forall
  intro
  apply MBd.maps (mbd_reflectWave r zero_le_one ?_)
  intro q p he _ _
  rw [Lane.wt_T, temp_apply, temp_apply, he, one_mul]

private theorem rd_left : Ready Temp Temp (sumLeft (I := I) (J := J)) :=
  Ready.loose fun s => filter_all _ => (mbd_sumLeft (tempFreq s)).maps

private theorem rd_right : Ready Temp Temp (sumRight (I := I) (J := J)) :=
  Ready.loose fun s => filter_all _ => (mbd_sumRight (tempFreq s)).maps

private theorem rd_diag {a : Hy (COp I I)} {b : Hy (COp J J)}
    (ha : Ready Temp Temp a) (hb : Ready Temp Temp b) :
    Ready Temp Temp (sumDiag a b) :=
  (rd_left.dag.mul (ha.mul rd_left)).add (rd_right.dag.mul (hb.mul rd_right))

private theorem rmirror [JointAPI] {r : Reflection}
    (hs : Ready Temp Temp (reflectState r)) :
    Ready Temp Temp (reflectRun r) := by
  simp only [reflectRun, reflectEll]
  exact rd_diag (wmirror r) (rd_diag hs hs)

end

variable [Request] [Design] [Scene]

/-- A pair of estimates stable under composition. -/
private structure Cost (s : ℝ) (X : Hy (COp I J)) : Prop where
  rough : Rough .base 1 s .T .T X
  deep : Deep X

variable [RoughAPI]

namespace Cost

variable {K : Type} [Fintype I] [Fintype J] [Fintype K]
  {s t : ℝ} {X Y : Hy (COp I J)} {Z : Hy (COp J K)}

private theorem ready (h : Cost s X) : Ready Temp Temp X :=
  h.rough.shift.readyLoose

private theorem order (h : Cost s X) (e : s ≤ t) : Cost t X :=
  ⟨h.rough.order e, h.deep⟩

variable [GalaxyAPI]

private theorem add (h : Cost s X) (g : Cost s Y) : Cost s (X + Y) :=
  ⟨h.rough.add g.rough, h.deep.add g.deep⟩

private theorem dag (h : Cost s X) : Cost s X† :=
  ⟨h.rough.dag, h.deep.dag (h.rough.shift.bound 0).maps⟩

private theorem mul (h : Cost t Z) (g : Cost s X) : Cost (t + s) (Z ⊚ X) where
  rough := by simpa only [one_mul] using h.rough.mul g.rough
  deep := h.deep.mul g.deep (h.rough.mono_budget (Budget.base_le _))
    (g.rough.mono_budget (Budget.base_le _))

private theorem right (h : Cost t Z) (g : Cost 0 X) : Cost t (Z ⊚ X) := by
  simpa only [add_zero] using h.mul g

end Cost

section
variable [SplitAPI] [SplitDeepAPI]

private theorem cost_left [Fintype I] [Fintype J] : Cost 0 (sumLeft (I := I) (J := J)) :=
  ⟨smooth_sumLeft.tt le_rfl, deep_sumLeft⟩

private theorem cost_right [Fintype I] [Fintype J] : Cost 0 (sumRight (I := I) (J := J)) :=
  ⟨smooth_sumRight.tt le_rfl, deep_sumRight⟩

private theorem cost_flip : Cost 0 ellFlip :=
  ⟨smooth_ellFlip.tt le_rfl, deep_ellFlip⟩

end

variable [Kit] [KitCost]

private theorem cost_u : Cost 0.5 injectU :=
  ⟨KitCost.u.source, KitCost.u_deep⟩

private theorem cost_v : Cost 0 injectV :=
  ⟨KitCost.v.source.order (by norm_num), KitCost.v_deep⟩

variable [SplitAPI] [SplitDeepAPI] [GalaxyAPI]

private theorem cost_lift : Cost 0 ellLift := by
  have h : Cost 0 ((1/2 : ℂ) • regularE) :=
    ⟨(KitCost.e.smul _).mono (by simpa only [mul_one] using small),
     KitCost.e_deep.smul small⟩
  simp only [ellLift, sumRow, MatOp.one_mul]
  exact cost_left.add (h.right cost_right)

private theorem cost_inject : Cost 0.5 injectPair := by
  simp only [injectPair, sumRow]
  exact (cost_u.right cost_left).add ((cost_lift.right cost_right).order (by norm_num))

private theorem cost_extract : Cost 0 extractPair := by
  have k : Cost 0 opK := ⟨KitCost.k, KitCost.k_deep⟩
  simp only [extractPair, sumCol]
  exact (cost_left.dag.right cost_v.dag).add
    (cost_right.dag.right (cost_flip.right (cost_lift.dag.right k)))

variable [JointAPI] [MirrorOK]

private theorem table : Table := by
  have sm (r : Reflection) : Ready Temp Temp (reflectState r) :=
    Ready.loose fun s => .of_forall (MirrorOK.state.mbd_temp r s).maps
  exact
    { k := KitCost.k.shift.readyLoose
      e := KitCost.e.shift.readyLoose
      u := cost_u.ready
      v := cost_v.ready
      v' := KitCost.v.shift.readyLoose
      p := KitCost.pi.shift.readyLoose
      r := cost_lift.ready
      j := cost_flip.ready
      out := cost_extract.ready
      wave := by simp only [wavePart]; exact rd_left
      ell := by simp only [ellPart]; exact rd_right
      right := rd_right
      cone := Ready.loose fun s => .of_forall (mbd_coneCut_temp _ s).maps
      tt := Ready.loose fun s => .of_forall (mbd_projectTT_temp s).maps
      mirror := sm
      mirrorWave := wmirror
      mirrorRun := fun r => rmirror (sm r)
      cone_dag := .of_forall (dag_coneCut _)
      tt_dag := .of_forall dag_projectTT
      state_dag := fun r => .of_forall (MirrorOK.state.dag r)
      wave_dag := fun r => .of_forall (dag_reflectWave r) }

public theorem runAPI [BaseAPI] [KitBasic] [AlignedAPI] : RunAPI where
  rough_ellLift := cost_lift.rough
  rough_injectPair := cost_inject.rough
  rough_extractPair := cost_extract.rough
  deep_ellLift := cost_lift.deep
  deep_injectPair := cost_inject.deep
  deep_extractPair := cost_extract.deep
  ellLift_one := lift_high
  ellLift_dag_one := lift_adj_high
  inject_extract hu := table.inject_extract hu.loose
  weak_extract hu ht := table.weak_extract hu.loose ht.loose
  aligned_extract hu := table.aligned_extract hu.loose
  inject_formula ht := table.inject ht.loose
  inject_bar ht := table.inject_bar ht.loose
  inject_reflect ht := table.inject_reflect ht.loose
  inject_of_proj ht hs := table.inject_of_proj ht.loose hs.loose

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Years.RunProof.runAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.RunProof
