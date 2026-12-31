module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolTor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsPairAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SymbolQuantize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar

/-!
# Symmetries of principal symbols

The end of the smooth cylinder symbolic calculus proof (ADS XLocal):
covariance properties and assembly of `SymbolAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra
open scoped Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology

-- Keep a uniform set of low-level assumptions for internal lemmas.

set_option linter.unusedSectionVars false

section
open scoped Ultra.Auction

variable {I J K : Type} {b c : Budget} {A B : Hy ℝ} {m n : ℝ}

abbrev EndP := V 4 →L[ℝ] V 4

theorem SymbolAt.linearP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Hy (PS 4 → E)} {x p : Hy (V 4)}
    (L W : EndP) (hw : ‖W p‖ ≐ ‖p‖)
    (h : SymbolAt b A m a (L x) (W p)) :
    SymbolAt b A m (fun z => a (L z.1, W z.2)) x p := by
  refine .of_box ((h.pull (u := fun z : PS 4 => (L (x + z.1), W (p + brk p • z.2)))
    (.of_forall (by simp)) ?_ ?_).mono (by aprice [brk_factsP p, brk_factsP (W p), hw]))
  · simpa using (AllJetAt.id (b := b) (E := PS 4) (x := 0) (by aprice [])).fst.map L
  · exact ((SymbolAt.covector (b := b) (x := x) (p := p)).box.map W).mono
      (by aprice [brk_factsP p, brk_factsP (W p), hw])

namespace Axis

variable [LocalGeoAPI]

/-- Mirror or antipodal map. The latter composed of two reflections. -/
inductive Motion where | mirror | antipode
open Motion

def space : Motion → S3 → S3
  | .mirror => S3.mirror
  | .antipode => (-·)

def move (r : Motion) (q : ESU) : ESU := (q.1, space r q.2)

def turn : Motion → S3 → V 4 → V 4
  | .mirror => fun q p => Reflection.rot4 q *ᵥ p
  | .antipode => fun _ => id

def patch : Motion → Patch → Patch
  | .mirror => fun s => s.flip .wall
  | .antipode => fun s => (s.flip .inversion).flip .wall

def flipM (r : Reflection) : EndP := mulVecP (Patch.flipMat r)

def mat : Motion → EndP
  | .mirror => flipM .wall
  | .antipode => (flipM .wall).comp (flipM .inversion)

@[simp] theorem flipM_apply (r x) : flipM r x = Patch.flipMat r *ᵥ x := rfl

theorem mat_norm (r : Motion) (x) : ‖mat r x‖ = ‖x‖ := by
  cases r <;> simp [mat, Patch.norm_flipMat, -Matrix.mulVec_mulVec]

theorem pt (r : Motion) (s : Patch) (x) :
    (patch r s).pt (mat r x) = move r (s.pt x) := by
  cases r
  · exact s.flip_pt .wall x
  · simp [patch, mat, Patch.flip_pt, -Matrix.mulVec_mulVec, move, space, Reflection.map,
      Reflection.space, S3.mirror]

theorem flip_inv (r : Reflection) (x) :
    Patch.flipMat r *ᵥ Patch.flipMat r *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, Patch.flipMat_sq, Matrix.one_mulVec]

theorem flip_freq' (r : Reflection) (s : Patch) (x p) :
    (s.flip r).freq (Patch.flipMat r *ᵥ x) *ᵥ Patch.flipMat r *ᵥ p =
      Reflection.rot4 (s.pt x).2 *ᵥ s.freq x *ᵥ p := by
  rw [Matrix.mulVec_mulVec, Patch.flip_freq, Matrix.mulVec_mulVec]

theorem freq (r : Motion) (s : Patch) (x p) :
    (patch r s).freq (mat r x) *ᵥ mat r p = turn r (s.pt x).2 (s.freq x *ᵥ p) := by
  cases r
  · exact flip_freq' .wall s x p
  · simp only [patch, mat, ContinuousLinearMap.comp_apply, flipM_apply, turn, id_eq]
    rw [flip_freq', ← flip_freq' .inversion, s.flip_flip, flip_inv, flip_inv]

theorem involutive (r : Motion) (q : ESU) : move r (move r q) = q := by
  cases r
  · obtain ⟨s, x, _, rfl⟩ := Patch.cover q
    rw [← pt, ← pt]
    simp [patch, mat, flip_inv, -Matrix.mulVec_mulVec, Patch.flip_flip]
  · exact Prod.ext rfl (Subtype.ext (neg_neg _))

theorem half (r : Motion) (s : Patch) (x) :
    (patch r s).half (mat r x) = s.half x := by
  cases r <;> simp [patch, mat, Patch.flip_half, -Matrix.mulVec_mulVec]

theorem flip_exp (r : Reflection) (x p) :
    plusExp (Patch.flipMat r *ᵥ p) (Patch.flipMat r *ᵥ x) = plusExp p x := by
  rw [plusExp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Patch.transpose_flipMat, flip_inv, plusExp]

theorem exp (r : Motion) (x p) : plusExp (mat r p) (mat r x) = plusExp p x := by
  cases r <;> simp [mat, flip_exp, -Matrix.mulVec_mulVec]

def wave [Period] (s : Patch) (p : V 4) (v : I → ℂ) : ESU → I → ℂ :=
  s.pushFn meshCap (fun y => plusExp p y • v)

theorem wave_flip [Period] (s : Patch) (r : Reflection) (p) (v : I → ℂ) (q : ESU) :
    wave (s.flip r) (Patch.flipMat r *ᵥ p) v (r.map q) = wave s p v q := by
  simp only [wave, Patch.pushFn]
  by_cases h : s.valid q
  · rw [ite_eq_left ((s.flip_valid r q).mpr h), ite_eq_left h,
      s.flip_focus r h, Patch.flip_meshCap, flip_exp, s.flip_half]
  · rw [ite_eq_right (mt (s.flip_valid r q).mp h), ite_eq_right h]

theorem wave_move [Period] (s : Patch) (r : Motion) (p) (v : I → ℂ) (q : ESU) :
    wave (patch r s) (mat r p) v q = wave s p v (move r q) := by
  suffices ∀ y, wave (patch r s) (mat r p) v (move r y) = wave s p v y by
    simpa [involutive] using this (move r q)
  intro y
  cases r with
  | mirror => exact wave_flip _ .wall ..
  | antipode =>
    have e : move .antipode y = Reflection.wall.map (Reflection.inversion.map y) := by
      simp [move, space, Reflection.map, Reflection.space, S3.mirror]
    simp only [patch, mat, ContinuousLinearMap.comp_apply, flipM_apply, e, wave_flip]

def op [Period] : Motion → COp I I
  | .mirror => mirrorOp
  | .antipode => oppositeOp

end Axis

variable [PaneAPI] [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
  [TorAPI] [BealsAPI] [SymbolAlg] [GlobalAlg] [SymbolDivision] [SeamAPI]
variable [HPeriod] [Fintype I] [Fintype J]

variable {s : Hy Patch} {x p : Hy (V 4)}
  {T : Hy (COp I J)} {a : Hy (FSym I J)}

namespace Axis

theorem ready (r : Motion) : Ready Full Full (op (I := I) r) := by
  cases r
  · exact ready_mirrorOp .F
  · exact ready_oppositeOp .F

theorem fn {u : Hy (CField I)} (hu : Full u) (r : Motion) :
    Ev (∀ q, toFn (op r u) q = toFn u (move r q)) := by
  filter_upwards [hu.rep] with _ h q
  cases r
  · exact toFn_mirrorOp h.fits _
  · exact toFn_oppositeOp h.fits _

theorem plane (s : Hy Patch) (p : Hy (V 4)) (v : Hy (I → ℂ)) (r : Motion) :
    Ev (op r (s.plane meshCap p v) = (patch r s).plane meshCap (mat r p) v) := by
  have b := bump_meshCap (n := 4) .base
  have h := b.full_plane s p v
  filter_upwards [((ready r).ap h).rep, (b.full_plane (patch r s) (mat r p) v).rep,
    b.fn_plane s p v, b.fn_plane (patch r s) (mat r p) v, fn h r]
    with _ hr gr h1 h2 he
  refine hr.coeff_eq.symm.trans (Eq.trans (congrArg coeff (funext fun q => ?_)) gr.coeff_eq)
  rw [he, h1, h2]
  exact (wave_move s r p v q).symm

theorem probe (h : Smooth b A m T) (s : Hy Patch) (r : Motion) :
    Ev (∀ z, s.probe meshCap (op r ⊚ T ⊚ op r) z =
      (patch r s).probe meshCap T (mat r z.1, mat r z.2)) := by
  refine ev_forall.mpr fun z => ev_matrixP fun v => ?_
  have hp := (bump_meshCap .base).full_plane s z.2 v
  have g := h.ready
  filter_upwards [(ready r).mul_ap (g.mul (ready r)) hp,
    g.mul_ap (ready r) hp, fn (g.ap ((ready r).ap hp)) r, plane s z.2 v r]
    with _ h1 h2 he pl
  rw [Patch.probe_mulVecP, Patch.probe_mulVecP, h1, h2, he, pl]
  simp [pt, exp, half]

end Axis

theorem principal_of_testP (h : Smooth b A m T)
    (hp : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p)))
    (k : ∀ (s : Hy Patch) (x p : Hy (V 4)), Ev (‖x‖ ≤ 1 / 8) →
      Ev (1 < ‖s.freq x *ᵥ p‖) →
      SymbolAt b A (m - 1) (s.probe meshCap T - s.inChart a) x p) :
    Principal b A m T a :=
  ⟨h, Principal.small_test hp (fun s x p hx hp =>
    ((h.testP s hx p).sub ((k s x p hx hp).of_le (by linarith))).rewriteP
      (.of_forall (by simp))), k⟩

theorem Principal.test_globalP (h : Principal b A m T a) (g : GlobalSymbol b A m a)
    (s : Hy Patch) (x p : Hy (V 4)) (hx : Ev (‖x‖ ≤ 1 / 8)) :
    SymbolAt b A (m - 1) (s.probe meshCap T - s.inChart a) x p := by
  by_cases hp : Ev (1 < ‖s.freq x *ᵥ p‖)
  · exact h.test s x p hx hp
  have hx' : Ev (‖x‖ ≤ 25 / 64) := hx.mono fun h => h.trans (by norm_num)
  have u := (SymbolAt.inChart_iff s x p hx').mpr (g.jet_big s x _ hx')
  exact ((h.smooth.testP s hx p).sub u).lowP _ (by
    aprice [ev_not.mpr hp, freq_cmpP s hx' p])

open Axis

theorem Principal.axisP (h : Principal b A m T a)
    (r : Motion) (hm : r = .mirror → GlobalSymbol b A m a) :
    Principal b A m (op r ⊚ T ⊚ op r)
      (fun q p => a (move r q) (turn r q.2 p)) := by
  refine principal_of_testP ?_ ?_ ?_
  · cases r
    · exact h.smooth.mirror
    · exact h.smooth.opposite
  · cases r
    · filter_upwards [(hm rfl).per] with _ hp p _ q
      exact hp (turn .mirror q.2 p) (move .mirror q)
    · filter_upwards [h.symbol.per] with _ hp p ph q
      exact hp _ ph (move .antipode q)
  · intro s x p hx hp
    have hx' : Ev (‖mat r x‖ ≤ 1 / 8) := by simpa [mat_norm] using hx
    have k : SymbolAt b A (m - 1)
        ((patch r s).probe meshCap T - (patch r s).inChart a) (mat r x) (mat r p) := by
      cases r
      · exact h.test_globalP (hm rfl) _ _ _ hx'
      · exact h.test _ _ _ hx' (by simp only [Axis.freq]; exact hp)
    have hw : ‖mat r p‖ ≐ ‖p‖ := by simp only [mat_norm]; exact .rfl
    refine (k.linearP (mat r) (mat r) hw).rewriteP ?_
    filter_upwards [probe h.smooth s r] with _ he z
    simp [he, Patch.inChart, Axis.freq, pt]

theorem turn_cmpP (r : Motion) (q : Hy ESU) (p : Hy (V 4)) :
    ‖turn r q.2 p‖ ≐ ‖p‖ := by
  obtain ⟨s, hs⟩ := ev_exists.mp (.of_forall (Patch.cover q))
  obtain ⟨x, hx⟩ := ev_exists.mp hs
  have hx₀ : Ev (‖x‖ ≤ 25 / 64) := hx.mono fun h => h.1.trans (by norm_num)
  have hx' : Ev (‖mat r x‖ ≤ 25 / 64) := by simpa [mat_norm] using hx₀
  let u : Hy (V 4) := s.cot x *ᵥ p
  have cp : ‖p‖ ≐ ‖u‖ := by
    simpa [u, Patch.freq_cot] using freq_cmpP s hx₀ u
  have f := freq_cmpP (patch r s) hx' (mat r u)
  simp only [Axis.freq, u, Matrix.mulVec_mulVec, Patch.freq_cot, Matrix.one_mulVec, mat_norm] at f
  have e : Ev (‖turn r (s.pt x).2 p‖ = ‖turn r q.2 p‖) := hx.mono fun h => by rw [h.2]
  aprice [cp, f, e]

theorem turn_lowerP (r : Motion) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ESU) (p), ‖p‖ ≤ C * ‖turn r q.2 p‖ := by
  obtain ⟨C, _, hc, h⟩ := Budget.base.uniform (fun _ : ESU × V 4 => True)
    (fun y => ‖y.2‖) (fun y => ‖turn r y.1.2 y.2‖)
    (fun y _ => by aprice [turn_cmpP r y.1 y.2])
  obtain ⟨w, hw, he⟩ := (hc.and h).exists
  let : UIdx := w
  exact ⟨C, hw, fun q p => by simpa using he (q,p) trivial⟩

theorem Principal.mirror_homogP (h : Principal b A m T a)
    (ha : Ev (FrameHomog m a)) :
    Principal b A m (op .mirror ⊚ T ⊚ op .mirror)
      (fun q p => a (move .mirror q) (turn .mirror q.2 p)) := by
  -- Extend to a global symbol by cutting low enough.
  obtain ⟨C, hc, low⟩ := turn_lowerP .mirror
  let D := 4 * (1 + C)
  have hd : 0 < D := by unfold D; positivity
  let g : Hy (FSym I J) :=
    fun q p => (D ^ m)⁻¹ • cutLow a q (D • p)
  have G := h.symbol.cutLow
  have hg : GlobalSymbol b A m g := by
    refine ⟨?_, fun s x p hx => ?_⟩
    · filter_upwards [G.per] with _ hp p q
      exact congrArg ((D ^ m)⁻¹ • ·) (hp (D • p) q)
    · let W : EndP := D • .id ℝ _
      have hw : ‖W p‖ ≐ ‖p‖ := by
        simp [W, norm_smul]
        aprice [hd]
      simpa only [one_mul, zero_add] using!
        (SymbolAt.const (show ‖(D ^ m)⁻¹‖ ≲[b] 1 by aprice [])).smul
          ((G.jet s x (W p) hx).linearP (.id ℝ _) W hw)
  have eq : Ev (∀ q p, 4 < D * ‖p‖ → g q p = a q p) := by
    filter_upwards [ha] with _ h q p hp
    dsimp only [g]
    have w : p ≠ 0 := by intro t; norm_num [t] at hp
    rw [cutLow_highP _ _ _ (by simpa [norm_smul, abs_of_pos hd]), h _ _ w _ hd,
      inv_smul_smul₀ (by positivity)]
  have p : Principal b A m T g :=
    h.congrP (.of_forall rfl) (eq.mono fun h q p hp =>
      (h q p (by dsimp [D]; nlinarith only [hc, hp])).symm)
  refine (p.axisP .mirror (fun _ => hg)).congrP (.of_forall rfl) ?_
  filter_upwards [eq] with _ h q p hp
  exact h _ _ (by
    dsimp [D]; linarith only [hp, low q p, norm_nonneg (turn .mirror q.2 p)])

theorem Patch.bar_planeP [Period] (s : Patch) (p : V 4) (i : I) :
    barOp (s.plane meshCap (-p) (unit i)) = s.plane meshCap p (unit i) := by
  classical
  rw [plane, barOp_coeff, plane]
  congr 1
  ext q j
  by_cases h : s.valid q <;> simp [pushFn, h, plusExp, unit_apply]
  split <;> simp [← Complex.exp_conj]

def conjOut : Matrix J I ℂ →L[ℝ] Matrix J I ℂ :=
  LinearMap.mk (AddHom.mk (fun M => Matrix.of fun j i => conj (M j i)) (by
    intros; ext; simp)) (by
    intros; ext; simp) |>.toContinuousLinearMap

theorem bar_probeP (h : Smooth b A m T) (s : Hy Patch) :
    Ev (∀ z, s.probe meshCap (barMat T) z =
      conjOut (s.probe meshCap T (z.1, -z.2))) := by
  suffices g : Ev (∀ z i j, s.probe meshCap (barMat T) z j i =
      conj (s.probe meshCap T (z.1, -z.2) j i)) from
    g.mono fun t z => Matrix.ext fun j i => t z i j
  refine ev_forall.mpr fun z => ev_forall.mpr fun i => ev_forall.mpr fun j => ?_
  have u := (bump_meshCap .base).full_plane s (-z.2) (unit i)
  filter_upwards [(h.shift.omb (t := 0) le_rfl).maps, u (0 + m),
    (h.ready.ap u).rep] with _ g hu v
  rw [Patch.probe_apply, Patch.probe_apply, ← Patch.bar_planeP,
    barMat_ap_barOp (.of_mmaps g hu), toFn_barOp v.fits]
  simp [plusExp, ← Complex.exp_conj]

theorem Principal.barP (h : Principal b A m T a) :
    Principal b A m (barMat T) (fun q p => conjOut (a q (-p))) := by
  refine principal_of_testP h.smooth.bar ?_ (fun s x p hx hp => ?_)
  · filter_upwards [h.symbol.per] with _ per p hp q
    exact congrArg conjOut (per (-p) (by simpa) q)
  · let L : EndP := .id ℝ _
    let W := -L
    have hw : ‖W p‖ ≐ ‖p‖ := by simp only [W, L, neg_apply,
      ContinuousLinearMap.id_apply, norm_neg]; exact .rfl
    have t := h.test s x (-p) hx (by simpa [Matrix.mulVec_neg])
    refine ((t.linearP L W hw).map conjOut).rewriteP ?_
    filter_upwards [bar_probeP h.smooth s] with _ he z
    simp [Patch.inChart, he, W, L, Matrix.mulVec_neg]

theorem principal_swapP [Swap I] (b : Budget) :
    Principal b 1 0 (swapOp (I := I)) (fun _ _ => Swap.matrix) :=
  (Principal.principal_matrixOpP (Coeff.const (by aprice []))).rewriteP
    (.of_forall swapOp_eq) (.of_forall rfl)

theorem Principal.cbarP [Swap I] [Swap J] (h : Principal b A m T a) :
    Principal b A m (cbarMat T)
      (fun q p => Matrix.of fun j i => conj (a q (-p) (Swap.rev j) (Swap.rev i))) := by
  have t := (principal_swapP b).mulP (h.barP.mulP (principal_swapP b))
  simp only [mul_one, one_mul, add_zero, zero_add] at t
  refine t.rewriteP (.of_forall (cbarMat_eq T)) (.of_forall ?_)
  intro
  funext q p; ext j i
  symm
  exact (Swap.matrix_dot j _).trans (Swap.dot_matrix i _)

end

open Principal in
public theorem makeSymbolAPI [PaneAPI] [BaseAPI] [RoughAPI] [LocalGeoAPI] [LocalSobAPI]
    [TorAPI] [BealsAPI] [SymbolAlg] [GlobalAlg] [SymbolDivision] [SeamAPI] : SymbolAPI where
  congr := congrP
  adjust := adjustP
  mono_budget := mono_budgetP
  zero := zeroP
  add := addP
  neg := negP
  sub := subP
  smul := smulP
  rsmul := rsmulP
  sum := sumP
  dag := dagP
  one := oneP
  mul := mulP
  principal_matrixOp := principal_matrixOpP
  principal_scalarOp := principal_scalarOpP
  principal_frameOp := principal_frameOpP
  principal_momOp := principal_momOpP
  principal_diffOp := principal_diffOpP
  replace := replaceP
  congr_high := congr_highP
  unique := uniqueP
  principal_zero := principal_zeroP
  lower := lowerP
  homog_unique := homog_uniqueP
  principal_leftOp := principal_leftOpP
  principal_leftRaw := principal_leftRawP
  smooth_sub_leftOp := smooth_sub_leftOpP
  principal_extract := principal_extractP
  globalSymbol_extract := globalSymbol_extractP
  leftOp_mul := leftOp_mulP
  extract_mul := extract_mulP
  leftOp_range := leftOp_rangeP
  mirror_homog := mirror_homogP
  bar := barP
  cbar := cbarP
  scalar_comm := scalar_commP
  comm := commP
  pull h := pullP h
  principal_leftAsym := principal_leftAsymP
  mirror_global h ha := h.axisP .mirror (fun _ => ha)
  mirror h := h.cutP.axisP .mirror (fun _ => h.symbol.cutLow)
  opposite h := h.axisP .antipode (by simp)
  scalar_comm_smooth h k ha :=
    comm_smooth_aux h (principal_extractP k) (ha.mono fun u q p hp => u q p hp _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.makeSymbolAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
