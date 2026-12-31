module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraGlobal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice

/-!
# Symbol calculus in the cylinder atlas

Proofs for the geometry API of the symbolic algebra, both classical
(Poisson bracket) and in the ultrapower. We use geometry of the
stereographic patches; no operator estimates required here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SymbolProof

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Auction Ultra.JPrice

open _root_.Filter Topology Micro Ultra Matrix
open scoped _root_.ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {E F G : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Bracket algebra

Work in one patch. Write `F` for the frame-component matrix, `y`
for chart position, `ξ` for chart frequency.
For a symbol in frame variables, pull it into chart variables, then:

* Frequency derivative maps by the columns of `F`.
* Position derivative along a frame field picks up a derivative of
  `F ξ`; in the bracket we get its antisymmetrization among frame indices.
* Compute that combination using the frame bracket applied to the
  linear phase `y · ξ`.

This avoids differentiating any coordinate/coordinate transition maps.
-/

structure Lift (n : ℕ) (M : Type) where
  pt : V n → M
  loc : M → V n
  eq (x) : loc (pt x) = x
  freq : V n → Mat n n
  cd : ContDiff ℝ ∞ freq
  c : Fin n → Fin n → V n
  D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Fin n → (M → E) → M → E
  deq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} {x} (h : ContDiffAt ℝ 1 (fun y => f (pt y)) x) (i) :
    D i f (pt x) = fderiv ℝ (fun y => f (pt y)) x (freq x i)
  bracket {f : M → ℝ} {x} (h : ContDiffAt ℝ 2 (fun y => f (pt y)) x) (i j) :
    D i (D j f) (pt x) - D j (D i f) (pt x) = ∑ k, c i j k • D k f (pt x)

namespace Lift
variable {n : ℕ} {M : Type} (s : Lift n M) (x ξ : V n) (i j : Fin n)

/-- Chart frequency to frame components. -/
def p := s.freq x *ᵥ ξ

lemma cd_p : ContDiff ℝ ∞ (fun y => s.p y ξ) :=
  s.cd.matrix_mulVec contDiff_const

def phase (q : M) := s.loc q ⬝ᵥ ξ

lemma phase_cd : ContDiff ℝ 2 (fun y => s.phase ξ (s.pt y)) := by
  simp only [phase, s.eq]
  exact contDiff_id.dotProduct contDiff_const

lemma phase_diff : s.D i (s.phase ξ) (s.pt x) = s.p x ξ i := by
  let L : V n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun y => y ⬝ᵥ ξ, fun _ _ => add_dotProduct ..⟩, fun c y => smul_dotProduct c y ξ⟩
  rw [s.deq (((s.phase_cd ξ).of_le (by norm_num)).contDiffAt)]
  simp only [phase, s.eq]
  exact congrArg (fun T : V n →L[ℝ] ℝ => T (s.freq x i)) (L.hasFDerivAt (x := x)).fderiv

/-- Frame derivative of a frame component of a fixed chart frequency. -/
def changeCoeff := fderiv ℝ (fun y => s.p y ξ) x (s.freq x i) j

lemma change_eq : s.changeCoeff x ξ i j = s.D i (s.D j (s.phase ξ)) (s.pt x) := by
  have d := s.cd_p ξ
  rw [s.deq]
  · simp only [s.phase_diff]
    rw [fderiv_apply (d.differentiable (by simp) _)]
    rfl
  · simp only [s.phase_diff]
    exact ((contDiff_pi.mp d _).of_le (by simp)).contDiffAt

lemma curl :
    s.changeCoeff x ξ i j - s.changeCoeff x ξ j i = s.c i j ⬝ᵥ s.p x ξ := by
  rw [change_eq, change_eq, s.bracket (s.phase_cd ξ).contDiffAt]
  simp only [s.phase_diff]
  rfl

def pull (a : M → V n → E) (z : PS n) := a (s.pt z.1) (s.p z.1 z.2)

variable {x ξ}

lemma slice_left {f : PS n → E} (h : DifferentiableAt ℝ f (x, ξ)) (v) :
    fderiv ℝ f (x, ξ) (v, 0) = fderiv ℝ (fun y => f (y, ξ)) x v :=
  (DFunLike.congr_fun
    (h.hasFDerivAt.comp (f := fun y => (y, ξ)) x (hasFDerivAt_prodMk_left ..)).fderiv v).symm

lemma slice_right {f : PS n → E} (h : DifferentiableAt ℝ f (x, ξ)) (v) :
    fderiv ℝ f (x, ξ) (0, v) = fderiv ℝ (fun η => f (x, η)) ξ v :=
  (DFunLike.congr_fun
    (h.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)).fderiv v).symm

abbrev Regular (x ξ) (a : M → V n → E) :=
  ContDiffAt ℝ 1 (fun w : PS n => a (s.pt w.1) w.2) (x, s.p x ξ)

abbrev df (x ξ) (a : M → V n → E) (i) :=
  pd i (a (s.pt x)) (s.p x ξ)

abbrev dx (x ξ) (a : M → V n → E) (i) :=
  s.D i (fun y => a y (s.p x ξ)) (s.pt x)

variable {s} {a : M → V n → E} {b : M → V n → F}

lemma diff_pull (h : s.Regular x ξ a) : DifferentiableAt ℝ (s.pull a) (x, ξ) := by
  have ht : DifferentiableAt ℝ (fun z : PS n => (z.1, s.p z.1 z.2)) (x, ξ) :=
    differentiableAt_fst.prodMk (((s.cd.differentiable (by simp) _).comp _
      differentiableAt_fst).matrix_mulVec differentiableAt_snd)
  exact (h.differentiableAt one_ne_zero).comp (f := fun z : PS n => (z.1, s.p z.1 z.2)) (x, ξ) ht

lemma df_eq (h : s.Regular x ξ a) (k) :
    pξ k (s.pull a) (x, ξ) = ∑ i, s.freq x i k • s.df x ξ a i := by
  have d : DifferentiableAt ℝ (a (s.pt x)) (s.p x ξ) :=
    (h.differentiableAt one_ne_zero).comp _ (hasFDerivAt_prodMk_right ..).differentiableAt
  let L := (s.freq x).mulVecLin.toContinuousLinearMap
  rw [pξ, slice_right (diff_pull h)]
  calc
    _ = fderiv ℝ (a (s.pt x)) (s.p x ξ) (s.freq x *ᵥ Pi.single k 1) :=
      DFunLike.congr_fun
        (d.hasFDerivAt.comp (f := L) ξ L.hasFDerivAt).fderiv (Pi.single k 1)
    _ = _ := by rw [mulVec_single_one, fderiv_apply_eq_sum_pd]; rfl

lemma dx_eq (h : s.Regular x ξ a) (i) :
    ∑ k, s.freq x i k • px k (s.pull a) (x, ξ) =
      s.dx x ξ a i + ∑ j, s.changeCoeff x ξ i j • s.df x ξ a j := by
  let f : PS n → E := fun z => a (s.pt z.1) z.2
  have d : DifferentiableAt ℝ f (x, s.p x ξ) := h.differentiableAt one_ne_zero
  let v := s.freq x i
  let w := fderiv ℝ (fun y => s.p y ξ) x v
  calc
    _ = fderiv ℝ (fun y => s.pull a (y, ξ)) x v := by
        simp only [px, slice_left (diff_pull h)]
        rw [fderiv_apply_eq_sum_pd _ _ v]
        rfl
    _ = fderiv ℝ f (x, s.p x ξ) (v, w) :=
      DFunLike.congr_fun (d.hasFDerivAt.comp (f := fun y => (y, s.p y ξ)) x
        ((hasFDerivAt_id x).prodMk (((s.cd_p ξ).differentiable (by simp) x).hasFDerivAt))).fderiv v
    _ = _ := by
      unfold dx
      rw [show (v, w) = (v, 0) + (0, w) by simp, map_add, slice_left d, slice_right d,
        fderiv_apply_eq_sum_pd _ _ w, s.deq]
      · rfl
      · exact h.comp (f := fun y => (y, s.p x ξ)) x (contDiffAt_id.prodMk contDiffAt_const)

lemma contract (L : E →L[ℝ] F →L[ℝ] G)
    (u : Fin n → E) (v : Fin n → F) (R : Mat n n) :
    ∑ k, L (∑ i, R i k • u i) (v k) = ∑ i, L (u i) (∑ k, R i k • v k) := by
  simp only [map_sum, _root_.sum_apply, map_smul,
    _root_.smul_apply]
  exact Finset.sum_comm

lemma bilinear (ha : s.Regular x ξ a) (hb : s.Regular x ξ b)
    (L : E →L[ℝ] F →L[ℝ] G) :
    ∑ k, L (pξ k (s.pull a) (x, ξ)) (px k (s.pull b) (x, ξ)) =
      (∑ i, L (s.df x ξ a i) (s.dx x ξ b i)) +
      ∑ i, ∑ j, s.changeCoeff x ξ i j • L (s.df x ξ a i) (s.df x ξ b j) := by
  simp only [df_eq ha]
  rw [contract L _ (fun k => px k (s.pull b) (x, ξ))]
  simp only [dx_eq hb, map_add, map_sum, map_smul, Finset.sum_add_distrib]

lemma identity [HMul E F G] [BracketMul E F G]
    (ha : s.Regular x ξ a) (hb : s.Regular x ξ b) :
    (∑ k, (pξ k (s.pull a) (x, ξ) * px k (s.pull b) (x, ξ) -
      px k (s.pull a) (x, ξ) * pξ k (s.pull b) (x, ξ))) =
    (∑ i, (s.df x ξ a i * s.dx x ξ b i - s.dx x ξ a i * s.df x ξ b i)) +
      ∑ i, ∑ j, (s.c i j ⬝ᵥ s.p x ξ) • (s.df x ξ a i * s.df x ξ b j) := by
  obtain ⟨L, hL⟩ := BracketMul.bilinear (E := E) (F := F) (G := G)
  have h := bilinear hb ha L.flip
  rw [Finset.sum_comm] at h
  simp only [ContinuousLinearMap.flip_apply] at h
  simp only [← hL, Finset.sum_sub_distrib]
  rw [bilinear ha hb L, h, add_sub_add_comm]
  simp only [← curl, sub_smul, Finset.sum_sub_distrib]

end Lift

variable [LocalGeoAPI]

def full (s : Patch) : Lift 4 ESU where
  pt := s.pt
  loc := s.loc
  eq := s.loc_pt
  freq := s.freq
  cd := s.contDiff_freq
  c := bracketE
  D := Ederiv
  deq h i := by
    rw [s.deriv_pt ((s.cmAt_pt (by simp)).mpr h), fderiv_apply_eq_sum_pd _ _ (s.freq _ _)]
    rfl
  bracket h := Ederiv_bracket ((s.cmAt_pt (WithTop.coe_le_coe.mpr le_top)).mpr h)

def spatialLift (s : SPatch) : Lift 3 S3 where
  pt := s.pt
  loc := s.loc
  eq := s.loc_pt
  freq := s.freq
  cd := s.contDiff_freq
  c i j k := -2 * eps3 i j k
  D := Qderiv
  deq h i := by
    rw [s.deriv_pt ((s.cmAt_pt (by simp)).mpr h), fderiv_apply_eq_sum_pd _ _ (s.freq _ _)]
    rfl
  bracket h := Qderiv_bracket ((s.cmAt_pt (WithTop.coe_le_coe.mpr le_top)).mpr h)

lemma spatial_dot (s : SPatch) (p : V 3) (i j) :
    (spatialLift s).c i j ⬝ᵥ p = -2 * (p ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1)) := by
  rw [dotProduct_comm p, ← smul_eq_mul, ← smul_dotProduct]
  rfl

omit [LocalGeoAPI] in
lemma full_sum (p : V 4) (u : Fin 4 → Fin 4 → G) :
    (∑ i, ∑ j, (bracketE i j ⬝ᵥ p) • u i j) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (-2 * (space p ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1))) • u i.succ j.succ := by
  have dot (i j : Fin 3) :
      bracketE i.succ j.succ ⬝ᵥ p =
        -2 * (space p ⬝ᵥ cross3 (Pi.single i 1) (Pi.single j 1)) := by
    rw [dotProduct_comm (space p), ← smul_eq_mul, ← smul_dotProduct]
    unfold dotProduct
    rw [Fin.sum_univ_succ, bracketE_zero_right, zero_mul, zero_add]
    simp only [bracketE_succ]
    rfl
  have l (j) : bracketE 0 j = 0 := funext fun _ => bracketE_zero_left ..
  have r (i) : bracketE i 0 = 0 := funext fun _ => bracketE_zero_mid ..
  rw [Fin.sum_univ_succ]
  simp only [l, zero_dotProduct, zero_smul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ, r, zero_dotProduct, zero_smul, zero_add]
  simp only [dot]

lemma poisson_full [HMul E F G] [BracketMul E F G]
    {a : ESU → V 4 → E} {b : ESU → V 4 → F} (s : Patch) (z : PS 4)
    (ha : (full s).Regular z.1 z.2 a) (hb : (full s).Regular z.1 z.2 b) :
    s.inChart (poisson a b) z =
      ∑ i, (pξ i (s.inChart a) z * px i (s.inChart b) z -
        px i (s.inChart a) z * pξ i (s.inChart b) z) := by
  refine Eq.trans ?_ (Lift.identity ha hb).symm
  conv_lhs => unfold Patch.inChart poisson
  congr 1
  exact (full_sum ((full s).p z.1 z.2)
    (fun i j => (full s).df z.1 z.2 a i * (full s).df z.1 z.2 b j)).symm

lemma poisson_space [HMul E F G] [BracketMul E F G]
    {a : S3 → V 3 → E} {b : S3 → V 3 → F} (s : SPatch) (z : PS 3)
    (ha : (spatialLift s).Regular z.1 z.2 a) (hb : (spatialLift s).Regular z.1 z.2 b) :
    s.inChart (spatialPoisson a b) z =
      ∑ i, (pξ i (s.inChart a) z * px i (s.inChart b) z -
        px i (s.inChart a) z * pξ i (s.inChart b) z) := by
  refine Eq.trans ?_ (Lift.identity ha hb).symm
  conv_lhs => unfold SPatch.inChart spatialPoisson
  simp only [spatial_dot]
  rfl

/-! ## Passing to ambient coordinates

Ordinary pointwise jets in a patch and ambient pointwise jets can
be used interchangeably. The only compactness needed is spatial;
for variable time origin work always with centered coordinates.
-/

abbrev Ambient := ℝ × V 4
def incl (q : ESU) : Ambient := (q.1, sph.incl q.2)
def proj (v : Ambient) : ESU := (v.1, sph.toSph v.2)

omit [LocalGeoAPI] in
lemma retract (q) : proj (incl q) = q := Prod.ext rfl (sph.toSph_incl _)

omit [LocalGeoAPI] in
lemma proj_cont (q) : ContinuousAt proj (incl q) :=
  continuousAt_fst.prodMk
    (ContinuousAt.comp (f := Prod.snd)
      (sph.continuousAt_toSph (sph.incl_ne_zero q.2)) continuousAt_snd)

variable {b : Budget} {A B : Hy ℝ} {m : ℝ} {s : Hy Patch} {x : Hy (V 4)}

omit [LocalGeoAPI] in
lemma fixed (t : Hy SPatch) : ∃ d : SPatch, Ev (t = d) := by
  have h : Ev (t = ⟨false⟩ ∨ t = ⟨true⟩) := by
    refine .of_forall ?_
    intro i
    rcases t with ⟨_|_⟩
    · exact .inl rfl
    · exact .inr rfl
  rcases ev_or.mp h with h|h <;> exact ⟨_, h⟩

abbrev BoundedX (x : Hy (V 4)) := Ev (‖x‖ ≤ 25 / 64)

omit [LocalGeoAPI] in
lemma compact_x (h : BoundedX x) :
    Ev (space x ∈ Metric.closedBall 0 (25 / 64)) :=
  h.mono fun h => mem_closedBall_zero_iff.mpr
    ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => (norm_le_pi_norm _ i.succ).trans h)

def incSp (d : SPatch) (y) := sph.incl (d.pt y)
def locSp (d : SPatch) (v) := d.loc (sph.toSph v)

lemma spatial_jets (d : Hy SPatch) (b : Budget) (h : BoundedX x) :
    AllJetAt b 1 (incSp d) (space x) ∧
    AllJetAt b 1 (locSp d) (incSp d (space x)) := by
  obtain ⟨r, e⟩ := fixed d
  have cd : ContDiff ℝ ∞ (incSp r) := contDiff_iff_contDiffAt.mpr fun y =>
    cdAt_flat_iff.mp ((sph.cd_incl ∞ _).comp (M := flat 3) (f := r.pt) y (r.cd_pt y))
  constructor
  · refine (AllJetAt.of_compact (isCompact_closedBall ..)
      (fun _ _ => cd.contDiffAt) (compact_x h)).congr
        (e.mono fun e => by rw [e])
  · have cr (y : V 3) : ContDiffAt ℝ ∞ (locSp r) (incSp r y) := by
      refine cdAt_flat_iff.mp (CdAt.comp _ (r.cdAt_loc ?_)
        (sph.cdAt_toSph (sph.incl_ne_zero _)))
      rw [incSp, sph.toSph_incl]
      exact r.valid_pt _
    refine (AllJetAt.of_compact ((isCompact_closedBall 0 (25 / 64)).image cd.continuous)
      (fun _ ⟨y, _, eq⟩ => eq ▸ cr y) ?_).congr (e.mono fun e => by rw [e])
    exact ((compact_x h).and e).mono fun ⟨h, e⟩ => by rw [e]; exact ⟨_, h, rfl⟩

abbrev Emb := Ambient × V 4

def inward (s : Patch) (x : V 4) (z : PS 4) : Emb :=
  (incl (s.pt (x + z.1)) - incl (s.pt x), z.2)

def outward (s : Patch) (x : V 4) (v : Emb) : PS 4 :=
  (s.loc (proj (incl (s.pt x) + v.1)) - x, v.2)

lemma in_jet (s : Hy Patch) (b : Budget) (h : BoundedX x) :
    AllJetAt b 1 (inward s x) 0 := by
  obtain ⟨hi, _⟩ := spatial_jets s.sp b h
  have hd : AllJetAt b 1 (fun z : PS 4 =>
      incSp s.sp (space (x + z.1)) - incSp s.sp (space x)) 0 := by
    refine AllJetAt.sub ?_ (.const hi.val)
    refine AllJetAt.comp_centered (f := fun z : PS 4 => space (x + z.1))
      (hg := hi.congr_point (.of_forall (by intro; simp))) ?_
    refine AllJetAt.pi fun i => ?_
    simp only [Prod.fst_zero, add_zero, Pi.sub_apply, space, Pi.add_apply, add_sub_cancel_left]
    ajprice []
  have ht : AllJetAt b 1 (fun z : PS 4 => 8 * z.1 0) 0 := by ajprice []
  have hs := (ht.prodMk hd).prodMk ((AllJetAt.id (by aprice [])).snd)
  refine hs.congr (.of_forall (.of_forall fun z => ?_))
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change s.t + 8 * (x + z.1) 0 - (s.t + 8 * x 0) = _
  rw [Pi.add_apply]
  ring

lemma out_jet (s : Hy Patch) (b : Budget) (h : BoundedX x) :
    AllJetAt b 1 (outward s x) 0 := by
  obtain ⟨_, hl⟩ := spatial_jets s.sp b h
  have hd : AllJetAt b 1 (fun v : Emb =>
      locSp s.sp (incSp s.sp (space x) + v.1.2)) 0 := by
    refine AllJetAt.comp_centered (f := fun v : Emb => incSp s.sp (space x) + v.1.2)
      (hl.congr_point (.of_forall (by intro; simp))) ?_
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, add_sub_cancel_left]
    ajprice []
  unfold outward Patch.loc
  refine AllJetAt.prodMk (AllJetAt.pi fun i => ?_) ((AllJetAt.id (by aprice [])).snd)
  cases i using Fin.cases with
  | zero =>
    have ht : AllJetAt b 1 (fun v : Emb => v.1.1 / 8) 0 := by ajprice []
    refine ht.congr (.of_forall (.of_forall fun v => ?_))
    simp only [Pi.sub_apply, vecT_zero]
    change (s.t + 8 * x 0 + v.1.1 - s.t) / 8 - x 0 = _
    ring
  | succ i =>
    simp only [Pi.sub_apply, vecT_succ]
    refine (hd.apply i).sub (.const ?_)
    have hb : ‖x‖ ≲[b] 1 := by unfold BoundedX at h; aprice [h]
    refine Budget.Bound.trans ?_ hb
    exact .of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_le_pi_norm ..))

variable {a : Hy (ESU → V 4 → E)} {p : Hy (V 4)} {q : Hy ESU}

def Air (b : Budget) (A : Hy ℝ) (a : Hy (ESU → V 4 → E))
    (q : Hy ESU) (p : Hy (V 4)) (r : Hy ℝ) : Prop :=
  AllJetAt b A (fun v : Emb => a (proj (incl q + v.1)) (p + r • v.2)) 0

lemma chart_iff (hx : BoundedX x) (he : Ev (s.pt x = q)) :
    SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p ↔
      Air b (A * brk p ^ m) a q p (brk p) := by
  constructor
  · intro h
    have ez : Ev (0 = outward s x 0) := .of_forall (by
      intro; simp only [outward, Prod.fst_zero, add_zero, retract, s.loc_pt, sub_self]; rfl)
    refine ((out_jet s b hx).comp_left (h.box.congr_point ez)).congr ?_
    filter_upwards [he] with i hi
    have c : Tendsto (fun v : Emb => proj (incl (s.pt x) + v.1)) (𝓝 0) (𝓝 (s.pt x)) := by
      rw [show 𝓝 (s.pt x) = 𝓝 (proj (incl (s.pt x))) by rw [retract]]
      refine (proj_cont _).tendsto.comp ?_
      simpa using! (continuousAt_const.add continuousAt_fst :
        ContinuousAt (fun v : Emb => incl (s.pt x) + v.1) 0).tendsto
    filter_upwards [c.eventually (s.isOpen_valid.mem_nhds (s.valid_pt _))] with v hv
    simp only [outward, ← hi, add_sub_cancel, s.pt_loc hv]
  · unfold Air
    intro h
    have ez : Ev (0 = inward s x 0) := .of_forall (by
      intro; simp only [inward, Prod.fst_zero, add_zero, sub_self]; rfl)
    refine SymbolAt.of_box (((in_jet s b hx).comp_left (h.congr_point ez)).congr ?_)
    filter_upwards [he] with i hi
    exact .of_forall fun z => by simp only [inward, ← hi, add_sub_cancel, retract]

lemma cover (q : Hy ESU) :
    ∃ (s : Hy Patch) (x : Hy (V 4)), Ev (‖x‖ ≤ 1 / 4) ∧ Ev (s.pt x = q) := by
  choose s x hx he using Patch.cover
  exact ⟨s q, x q, .of_forall ((hx q).trans (by norm_num)), .of_forall (he q)⟩

omit [LocalGeoAPI] in
lemma bounded (hx : Ev (‖x‖ ≤ 1 / 4)) : BoundedX x :=
  hx.mono fun h => h.trans (by norm_num)

lemma air_of (jet : ∀ (t : Hy Patch) (y : Hy (V 4)), Ev (‖y‖ ≤ 1 / 4) →
      SymbolAt b A m (fun z => a (t.pt z.1) z.2) y p)
    (q : Hy ESU) :
    Air b (A * brk p ^ m) a q p (brk p) := by
  obtain ⟨t, y, hy, e⟩ := cover q
  exact (chart_iff (bounded hy) e).mp (jet t y hy)

lemma bigger (jet : ∀ (t : Hy Patch) (y : Hy (V 4)), Ev (‖y‖ ≤ 1 / 4) →
      SymbolAt b A m (fun z => a (t.pt z.1) z.2) y p)
    (hx : BoundedX x) : SymbolAt b A m (fun z => a (s.pt z.1) z.2) x p := by
  exact (chart_iff hx (.of_forall rfl)).mpr (air_of jet _)

/-! ## Homogeneous symbols -/

section
omit [LocalGeoAPI]

lemma ambient_iff :
    Air b A a q p 1 ↔
      AllJetAt b A (fun v : Emb => a (proj v.1) v.2) (incl q, p) := by
  unfold Air
  simp only [one_smul]
  constructor
  · intro h
    refine (AllJetAt.comp_add_left (-(incl q, p))
      (h.congr_point (.of_forall (neg_add_cancel ..).symm))).congr ?_
    exact .of_forall (.of_forall fun v => by simp)
  · intro h
    exact AllJetAt.comp_add_left (incl q, p)
      (h.congr_point (.of_forall (add_zero ..).symm))

lemma Air.change {r r' u : Hy ℝ} {p' : Hy (V 4)}
    (h : Air b A a q p r) (hom : Ev (FrameHomog m a))
    (hp : Ev (p ≠ 0)) (he : Ev (p' = u • p)) (hu : Ev (0 < u)) (hr : Ev (0 < r))
    (hw : r' ≲ u * r) (cost : u ^ m * A ≲ B) :
    Air b B a q p' r' := by
  unfold Air at *
  let c : Hy ℝ := r'/(u * r)
  have hc : c ≲ 1 := by unfold c; aprice [hw]
  have hz : AllJetAt b 1 (fun v : Emb => (v.1, c • v.2)) 0 := by ajprice [hc]
  have d := hz.comp_left (h.congr_point (.of_forall (by intro; ext <;> simp)))
  refine ((d.const_smul (.refl (u ^ m))).mono (b.of_bound cost)).congr ?_
  filter_upwards [hp, he, hu, hr, hom] with i hp he hu hr hom
  have d : ContinuousAt (fun v : Emb => p + r • c • v.2) 0 :=
    continuousAt_const.add ((continuousAt_snd.const_smul c).const_smul r)
  filter_upwards [d.eventually_ne (by simpa using hp)] with v hv
  rw [← hom _ _ hv _ hu, smul_add, he, smul_smul u r, smul_smul,
    mul_div_cancel₀ _ (mul_pos hu hr).ne']

lemma brk_eq (p : V 4) : brk p = Real.sqrt (1 + rad p ^ 2) := by
  rw [rad_sq, brk, dotProduct]
  simp only [pow_two]

lemma bp (p : Hy (V 4)) : Ev (0 < brk p) := .of_forall (brk_pos _)

lemma cost_brk (p : Hy (V 4)) : brk p ≐ 1 + ‖p‖ := by
  have l : Ev (‖p‖ ≤ rad p) := .of_forall (norm_le_rad _)
  have u : Ev (rad p ≤ Real.sqrt (4 : ℕ) * ‖p‖) := .of_forall (rad_le _)
  simp only [brk_eq]
  aprice [l, u]

lemma air_unit_iff (hom : Ev (FrameHomog m a)) :
    (∀ p : Hy (V 4), Ev (p ⬝ᵥ p = 1) → Air b A a q p 1) ↔
    (∀ p : Hy (V 4), Ev (1 < ‖p‖) → Air b (A * brk p ^ m) a q p (brk p)) := by
  constructor
  · intro h p hp
    have hn : Ev (p ≠ 0) := hp.mono fun h => norm_pos_iff.mp (zero_lt_one.trans h)
    have u : Ev (dir p ⬝ᵥ dir p = 1) :=
      hn.mono fun h => by rw [← rad_sq, rad_dir h, one_pow]
    have hr : Ev (1 < rad p) := hp.mono fun h => h.trans_le (norm_le_rad _)
    have e : brk p ≐ rad p := by simp only [brk_eq]; aprice [hr]
    exact (h _ u).change (u := rad p) hom
      (hn.mono fun h => mt dir_eq_zero.mp h) (.of_forall (rad_smul_dir _).symm)
      (hr.mono fun h => zero_lt_one.trans h) (.of_forall zero_lt_one)
      (by aprice [e]) (by aprice [e, hr, bp p])
  · intro h p hp
    let v : Hy (V 4) := (4 : ℝ) • p
    have hv : Ev (rad v = 4) := hp.mono fun h => by
      rw [rad_smul, rad, h, Real.sqrt_one, mul_one, abs_of_pos (by norm_num)]
    have hi : Ev (1 < ‖v‖) := by
      filter_upwards [hv] with i hv
      have hl := rad_le v
      rw [hv] at hl
      rw [show Real.sqrt (4 : ℕ) = 2 from
        (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)] at hl
      linarith
    have e : brk v ≐ 1 := by simp only [brk_eq]; aprice [hv]
    exact (h v hi).change (u := (4 : ℝ)⁻¹) hom
      (hi.mono fun h => norm_pos_iff.mp (zero_lt_one.trans h))
      (.of_forall (inv_smul_smul₀ (by norm_num) p).symm)
      (.of_forall (by intro; positivity)) (bp v)
      (by aprice [e]) (by aprice [e, bp v])

end

/-! ## Chart frequencies -/

section
omit [LocalGeoAPI]

lemma coord_jet (p : Hy (V 4)) :
    SymbolAt b 1 1 (fun z => z.2) x p := .pi fun i => .coord i

lemma base_change {g : Hy (PS 4 → E)} {f : Hy (V 4 → V 4)}
    {y : Hy (V 4)} (he : Ev (f x = y))
    (h : AllJetAt b 1 f x) (hg : SymbolAt b A m g y p) :
    SymbolAt b A m (fun z => g (f z.1, z.2)) x p := by
  have hy : ‖y‖ ≲[b] 1 :=
    .trans (.of_ev_eq (he.mono fun e => congrArg _ e.symm)) h.val
  exact hg.comp (u := fun z => (f z.1, z.2))
    (he.mono fun e => Prod.ext e rfl)
    (SymbolAt.posOnly (h.sub (.const hy)) _) (coord_jet _) ⟨.rfl, .rfl⟩

variable {g : Hy (PS 4 → E)}
variable {L M : Hy (V 4 → Mat 4 4)}

lemma freq_jet (h : AllJetAt b 1 L x) (p : Hy (V 4)) :
    SymbolAt b 1 1 (fun z => L z.1 *ᵥ z.2) x p := by
  simpa only [one_mul, zero_add] using!
    (SymbolAt.posOnly h p).bilinear
      isBoundedBilinearMap_matrix_mulVec.toContinuousLinearMap (coord_jet p)

lemma freq_cost (h : AllJetAt b 1 L x) (p : Hy (V 4)) :
    brk (L x *ᵥ p) ≲[b] brk p := by
  have e := (freq_jet h p).val
  simp only [one_mul, Real.rpow_one] at e
  aprice [cost_brk p, cost_brk (L x *ᵥ p), e]

lemma freq_change (hx : BoundedX x) (h : AllJetAt b 1 L x) (h' : AllJetAt b 1 M x)
    (id : Ev (M x * L x = 1))
    (hg : SymbolAt b A m g x (L x *ᵥ p)) :
    SymbolAt b A m (fun z => g (z.1, L z.1 *ᵥ z.2)) x p := by
  have e : ‖x‖ ≲[b] 1 := by unfold BoundedX at hx; aprice [hx]
  refine hg.comp (u := fun z => (z.1, L z.1 *ᵥ z.2)) (.of_forall rfl)
    (SymbolAt.posOnly ((AllJetAt.id e).sub (.const e)) _) (freq_jet h _) ⟨?_, freq_cost h _⟩
  refine Budget.Bound.trans (.of_ev_eq ?_) (freq_cost h' (L x *ᵥ p))
  exact id.mono fun e => by rw [mulVec_mulVec, e, one_mulVec]

end

lemma chart_freq (hx : BoundedX x) :
    SymbolAt b A m (s.inChart a) x p ↔
      SymbolAt b A m (fun z => a (s.pt z.1) z.2) x (s.freq x *ᵥ p) := by
  have h := Patch.jet_freq s b hx
  have h' := Patch.jet_cot s b hx
  constructor
  · intro h₀
    have e : Ev (p = s.cot x *ᵥ s.freq x *ᵥ p) := .of_forall (by
      intro; rw [mulVec_mulVec, s.cot_freq, one_mulVec])
    refine (freq_change hx h' h (.of_forall (s.freq_cot _))
      (h₀.congr_point (.of_forall rfl) e)).congr ?_
    simp only [Patch.inChart, mulVec_mulVec, Patch.freq_cot, one_mulVec]
    exact .of_forall .rfl
  · exact freq_change hx h h' (.of_forall (s.cot_freq _))

lemma rechart [HPeriod] {t : Hy Patch} {g : Hy (PS 4 → E)}
    (ha : SymbolAt b A m g (t.focus (s.pt x)) (t.cot (t.focus (s.pt x)) *ᵥ p))
    (hx : BoundedX x)
    (hv : Ev (t.valid (s.pt x))) (hy : BoundedX (t.focus (s.pt x))) :
    SymbolAt b A m (fun z => let y := t.focus (s.pt z.1); g (y, t.cot y *ᵥ z.2)) x p :=
  base_change (.of_forall rfl) (Patch.jet_transition s t b hx hv hy)
    (freq_change hy (Patch.jet_cot t b hy) (Patch.jet_freq t b hy)
      (.of_forall (t.freq_cot _)) ha)

/-! ## Frame differentiation -/

lemma frame_eq {a : ESU → V 4 → E} (s : Patch) (i) {x p}
    (h : ContDiffAt ℝ 1 (fun z : PS 4 => a (s.pt z.1) z.2) (x, p)) :
    Ederiv i (fun q => a q p) (s.pt x) =
      ∑ j, s.freq x i j • px j (fun z : PS 4 => a (s.pt z.1) z.2) (x, p) := by
  rw [s.deriv_pt]
  · simp only [px, Lift.slice_left (h.differentiableAt one_ne_zero)]
  · exact (s.cmAt_pt (by simp)).mpr (h.comp (f := fun y => (y, p)) x
      (contDiffAt_id.prodMk contDiffAt_const))

lemma frameD [HPeriod] (h : Symbol b A m a) (i) :
    Symbol b A m (fun q p => Ederiv i (fun y => a y p) q) := by
  constructor
  · filter_upwards [h.per] with j h p hp q
    dsimp
    rw [← Ederiv_shift, funext (h p hp)]
  · intro s x p hx hp
    have hg := h.jet s x p hx hp
    have hf := SymbolAt.posOnly (Patch.jet_freq s b (bounded hx)) p
    have hb (j) : SymbolAt b A m
        (fun z => s.freq z.1 i j • px j (fun v : PS 4 => a (s.pt v.1) v.2) z) x p := by
      simpa only [zero_add, one_mul] using! (hf.entry i j).smul (hg.px j)
    refine (SymbolAt.sum (s := Finset.univ)
      (a := fun j z => s.freq z.1 i j • px j (fun v : PS 4 => a (s.pt v.1) v.2) z)
      (fun j _ => hb j)).congr ?_
    have hd := hg.cd 1
    simp only [Nat.cast_one] at hd
    filter_upwards [hd] with k hd
    filter_upwards [hd.eventually (by simp)] with z hz
    exact frame_eq s i hz

lemma regular [HPeriod] (h : Symbol b A m a) (k : ℕ)
    (q : Hy ESU) (hp : Ev (1 < ‖p‖)) :
    Ev (CmAt ESU k (fun y => a y p) q ∧ ContDiffAt ℝ k (a q) p) := by
  obtain ⟨s, x, hx, e⟩ := cover q
  filter_upwards [(h.jet s x p hx hp).cd k, e] with j d e
  rw [← e]
  refine ⟨(s.cmAt_pt (WithTop.coe_le_coe.mpr le_top)).mpr (d.comp (f := fun y => (y, p)) x
    (contDiffAt_id.prodMk contDiffAt_const)), ?_⟩
  exact d.comp p (contDiffAt_const.prodMk contDiffAt_id)

lemma from_chart [HPeriod]
    (per : Ev (∀ p, 1 < ‖p‖ → Per (fun q => a q p)))
    (h : ∀ (s : Hy Patch) (x ξ : Hy (V 4)),
      Ev (‖x‖ ≤ 1 / 4) → Ev (1 < ‖s.freq x *ᵥ ξ‖) →
        SymbolAt b A m (s.inChart a) x ξ) :
    Symbol b A m a := by
  refine ⟨per, fun s x p hx hp => ?_⟩
  have e : Ev (s.freq x *ᵥ s.cot x *ᵥ p = p) := .of_forall (by
    intro; rw [mulVec_mulVec, s.freq_cot, one_mulVec])
  exact ((chart_freq (bounded hx)).mp (h _ _ _ hx ((e.and hp).mono fun ⟨e, h⟩ => by
    rw [e]; exact h))).congr_point (.of_forall rfl) e

public theorem symbolAlg : SymbolAlg where
  jet_big h _ _ p hx hp := bigger (fun t y hy => h.jet t y p hy hp) hx
  inChart_iff _ _ _ hx := chart_freq hx
  rechart _ _ _ _ := rechart
  of_inChart := from_chart
  val h q p hp := by
    obtain ⟨s, x, hx, e⟩ := cover q
    exact Budget.Bound.trans (.of_ev_eq (e.mono fun e => by rw [e]))
      (h.jet s x p hx hp).val
  reg h k := ev_forall.mpr fun q => ev_forall.mpr fun _ => ev_imp.mpr (regular h k q)
  frameD := frameD
  of_ambient per hom h :=
    ⟨per, fun s x p hx hp =>
      (chart_iff (bounded hx) (.of_forall rfl)).mpr
        ((air_unit_iff hom).mp (fun u hu => ambient_iff.mpr (h _ u hu)) p hp)⟩
  ambient h hom q p hp :=
    ambient_iff.mp ((air_unit_iff hom).mpr
      (fun u hu => air_of (fun s x hx => h.jet s x u hx hu) q) p hp)
  poisson_inChart := poisson_full
  spatialPoisson_inChart := poisson_space
  poisson_map L M K h _ _ _ _ ha hc ha' hc' := by
    unfold poisson Ederiv
    simp only [pd_clm_comp L ha', pd_clm_comp M hc', frD_clm _ ha, frD_clm _ hc,
      h, map_add, map_sum, map_sub, map_smul]

/-! ## Low cutoff -/

section
omit [LocalGeoAPI]

lemma cap_jet (p x : Hy (V 4)) :
    SymbolAt b 1 0 (fun z => freqCap z.2) x p := by
  by_cases h : Ev (p ⬝ᵥ p ≤ 9)
  · refine SymbolAt.of_box ?_
    simp only [Real.rpow_zero, one_mul]
    have hp : Ev (p ∈ Metric.closedBall 0 3) := h.mono fun h =>
      mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans
        ((Real.sqrt_le_iff).mpr ⟨by norm_num, h.trans (by norm_num)⟩))
    have hj : AllJetAt b 1 freqCap p :=
      AllJetAt.of_compact (isCompact_closedBall ..) (fun _ _ =>
        Real.smoothTransition.contDiff.contDiffAt.comp _
          ((contDiffAt_id.dotProduct contDiffAt_id).sub contDiffAt_const)) hp
    have he : Ev (‖p‖ ≤ 3) := hp.mono fun h => mem_closedBall_zero_iff.mp h
    have ha : AllJetAt b 1 (fun z : PS 4 => p + brk p • z.2) 0 := by
      ajprice [he, cost_brk p]
    exact ha.comp_left (hj.congr_point (.of_forall (by intro; simp)))
  · refine (SymbolAt.const (v := fun [_] => (1 : ℝ)) (.const _)).congr ?_
    filter_upwards [ev_not.mpr h] with j hn
    have c : ContinuousAt (fun z : PS 4 => z.2 ⬝ᵥ z.2) (x, p) :=
      (contDiffAt_snd.dotProduct (k := 1) contDiffAt_snd).continuousAt
    filter_upwards [c.eventually (lt_mem_nhds (lt_of_not_ge hn))] with z hz
    change 9 < z.2 ⬝ᵥ z.2 at hz
    exact Real.smoothTransition.one_of_one_le (by linarith only [hz])

lemma cap_zero {p : V 4} (hp : ‖p‖ ≤ 1) : ∀ᶠ v in 𝓝 p, freqCap v = 0 := by
  have r := rad_le p
  have h : p ⬝ᵥ p < 8 := by
    rw [← rad_sq]
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (r.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hp)) _).trans_lt ?_
    rw [Real.sq_sqrt (by positivity)]
    norm_num
  have c : ContinuousAt (fun v => v ⬝ᵥ v) p :=
    (contDiffAt_id.dotProduct (k := 1) contDiffAt_id).continuousAt
  exact (c.eventually (gt_mem_nhds h)).mono fun _ h =>
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le)

lemma cut [HPeriod] (h : Symbol b A m a) : GlobalSymbol b A m (cutLow a) := by
  constructor
  · filter_upwards [h.per] with j hj p q
    dsimp only [cutLow]
    rcases lt_or_ge 1 ‖p‖ with hp|hp
    · exact congrArg _ (hj p hp q)
    · rw [(cap_zero hp).self_of_nhds, zero_smul, zero_smul]
  · intro s x p hx
    by_cases hp : Ev (1 < ‖p‖)
    · simpa only [one_mul, zero_add] using! (cap_jet p x).smul (h.jet s x p hx hp)
    · refine SymbolAt.zero.congr ?_
      filter_upwards [ev_not.mpr hp] with j hp
      filter_upwards [continuousAt_snd.eventually (cap_zero (le_of_not_gt hp))] with z hz
      simp only [cutLow, hz, zero_smul]

end

/-! ## Bump extension -/

lemma cube_jet (hx : BoundedX (intoCube x)) :
    AllJetAt b 1 intoCube x := by
  have hl : ‖intoCube x‖ ≲[b] 1 := by unfold BoundedX at hx; aprice [hx]
  have hb : AllJetAt b 1 (fun y => -x + y) x :=
    AllJetAt.comp_add_left (-x) (.id (by simp only [neg_add_cancel]; aprice []))
  refine (hb.add (.const hl)).congr ?_
  filter_upwards [hx] with j hj
  filter_upwards [eventually_intoCube (hj.trans_lt (by norm_num))] with y hy
  exact hy.trans (by rw [sub_eq_neg_add])

variable [HPeriod] {I J : Type} [Fintype I] [Fintype J]
variable {d : Hy (V 4 → ℝ)}

lemma to_tor {a : Hy (FSym I J)} (h : GlobalSymbol b A m a)
    (s : Hy Patch) (hd : Bump b B d) :
    TorSymbol b (B * A) m (s.toTor d a) := by
  constructor
  · refine .of_forall ?_
    intro j p y k
    change d (intoCube _) • s.inChart a (intoCube (y + grid k), p) = _
    rw [intoCube_add]
    rfl
  · intro x p
    by_cases hx : BoundedX (intoCube x)
    · have hp := (chart_freq (p := p) (s := s) hx).mpr
        (bigger (fun t y => h.jet t y _) hx)
      refine base_change (g := fun z => d z.1 • s.inChart a z)
        (.of_forall rfl) (cube_jet hx) ?_
      simpa only [zero_add] using! (SymbolAt.posOnly (hd.jet (intoCube x)) p).smul hp
    · refine SymbolAt.zero.congr ?_
      filter_upwards [ev_not.mpr hx, hd.inCube] with j hx hd
      have c : ContinuousAt (fun z : PS 4 => ‖intoCube z.1‖) (x, p) :=
        (continuous_norm_intoCube.comp continuous_fst).continuousAt
      filter_upwards [c.eventually (lt_mem_nhds (lt_of_not_ge hx))] with z hz
      change d (intoCube z.1) • s.inChart a (intoCube z.1, z.2) = 0
      rw [hd _ hz, zero_smul]

open Classical in
omit [LocalGeoAPI] [HPeriod] [Fintype I] [Fintype J] in
lemma outside [Period] (s : Patch) {d : V 4 → ℝ} (hd : InCube d)
    (a : MSym 4 I J) (p : V 4) {q}
    (h : ¬(s.valid q ∧ ‖s.focus q‖ ≤ 25 / 64)) :
    s.fromTor d a q p = 0 := by
  rw [s.fromTor_apply]
  split
  next hv =>
    rw [hd _ (lt_of_not_ge (fun e => h ⟨hv, e⟩)), zero_smul]
  next => rfl

lemma from_tor {a : Hy (MSym 4 I J)} (h : TorSymbol b A m a)
    (s : Hy Patch) (hd : Bump b B d) :
    GlobalSymbol b (B * A) m (s.fromTor d a) := by
  classical
  constructor
  · refine .of_forall ?_
    intro j p q
    dsimp
    simp only [Patch.fromTor_apply, s.per_valid q, s.per_focus q]
  · intro t x p hx
    have tend : Ev (Tendsto (fun z : PS 4 => t.pt z.1) (𝓝 (x, p)) (𝓝 (t.pt x))) :=
      .of_forall (fun [_] => (t.cd_pt x).continuousAt.tendsto.comp
        (continuous_fst.continuousAt (x := (x, p))).tendsto)
    by_cases e : Ev (s.valid (t.pt x) ∧ ‖s.focus (t.pt x)‖ ≤ 25 / 64)
    · refine (rechart (g := fun z => d z.1 • a z) ?_ (bounded hx) e.left e.right).congr ?_
      · simpa only [zero_add] using!
          (SymbolAt.posOnly (hd.jet _) _).smul (h.jet (s.focus (t.pt x)) (s.cot _ *ᵥ p))
      · filter_upwards [tend, e.left] with j ht hv
        filter_upwards [ht.eventually (s.isOpen_valid.mem_nhds hv)] with z hz
        simp only [Patch.fromTor_apply, ite_eq_left (show s.valid _ from hz)]
    · refine SymbolAt.zero.congr ?_
      filter_upwards [tend, ev_not.mpr e, hd.inCube] with j ht hn hd
      filter_upwards [ht.eventually (s.not_mem_cube hn)] with z hz
      exact outside s hd _ _ hz

/-! ## Locally bounded number of patches -/

section
omit [HPeriod] [LocalGeoAPI]
variable {α : Hy Type} [∀ [UIdx], Nonempty α]
variable {f : [UIdx] → α → PS 4 → E}

lemma small_sum (h : ∀ i : [UIdx] → α, SymbolAt b A m (f i) x p)
    (n : ℕ) (r : [UIdx] → Finset α) (hc : Ev (r.card ≤ n)) :
    SymbolAt b A m (fun z => ∑ i ∈ r, f i z) x p := by
  classical
  induction n generalizing r with
  | zero =>
    refine SymbolAt.zero.congr ?_
    filter_upwards [hc] with j h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
    simp only [Finset.sum_empty]; exact .rfl
  | succ n ih =>
    by_cases hn : Ev (r.card ≤ n)
    · exact ih _ hn
    have hex : Ev (∃ i, i ∈ r) := (ev_not.mpr hn).mono fun hn =>
      Finset.card_pos.mp (Nat.zero_le n |>.trans_lt (lt_of_not_ge hn))
    obtain ⟨i, hi⟩ := ev_exists'.mp hex
    refine ((h i).add (ih (r.erase i) ?_)).congr ?_
    · filter_upwards [hc, hi] with j hc hi
      rw [Finset.card_erase_of_mem hi]
      exact Nat.sub_le_iff_le_add.mpr hc
    · exact hi.mono fun hi => .of_forall fun z =>
        (Finset.add_sum_erase _ (fun i => f i z) hi).symm

end

open Finset in
def indexSet [Period] (q : ESU) :=
  ({i | arc q.1 (mark i) ≤ 4} : Finset Pane) ×ˢ (univ : Finset Bool)

omit [HPeriod] [LocalGeoAPI] in
lemma index_card [PaneAPI] [Period] (q : ESU) : (indexSet q).card ≤ 34 := by
  have hc := mark_count q.1 (r := 4) (by norm_num)
  norm_num at hc
  rw [indexSet, Finset.card_product]
  exact Nat.mul_le_mul (show _ ≤ 17 by exact_mod_cast hc) (show _ ≤ 2 by simp)

omit [HPeriod] [Fintype I] [Fintype J] in
lemma restrict_mesh [Period] (a : Pane × Bool → MSym 4 I J)
    (d : Pane × Bool → V 4 → ℝ) (hd : ∀ i, InCube (d i)) (q : ESU) :
    ∀ᶠ y in 𝓝 q, ∀ p, (∑ i, (meshChart i).fromTor (d i) (a i)) y p =
      ∑ i ∈ indexSet q, (meshChart i).fromTor (d i) (a i) y p := by
  have hn (i : Pane × Bool) :
      ∀ᶠ y in 𝓝 q, i ∉ indexSet q → ∀ p, (meshChart i).fromTor (d i) (a i) y p = 0 := by
    by_cases hi : i ∈ indexSet q
    · exact .of_forall (fun _ h => (h hi).elim)
    refine ((meshChart i).not_mem_cube ?_).mono fun y hy _ p =>
      outside _ (hd i) _ _ hy
    intro hc
    exact hi (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, arc_of_focus _ hc.2⟩, Finset.mem_univ _⟩)
  filter_upwards [eventually_all.mpr hn] with y hy p
  rw [Finset.sum_apply, Finset.sum_apply]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hy i hi p)).symm

omit [HPeriod] in
public theorem globalAlg [PaneAPI] : GlobalAlg where
  cutLow := cut
  jet_big h _ _ p hx := bigger (fun s x => h.jet s x p) hx
  toTor := to_tor
  fromTor := from_tor
  globalSymbol_mesh := by
    intro _ _ _ _ _ _ _ _ _ a d ha hd
    have hh (i : [UIdx] → Pane × Bool) :=
      from_tor (ha i) (meshChart i) (hd i)
    constructor
    · have e : Ev (∀ i p, Per (fun q => (meshChart i).fromTor (d i) (a i) q p)) :=
        ev_forall'.mpr fun i => (hh i).per
      filter_upwards [e] with j e p q
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => e i p q
    · intro t x p hx
      refine (small_sum (f := fun i z => (meshChart i).fromTor (d i) (a i) (t.pt z.1) z.2)
        (fun i => (hh i).jet t x p hx) 34 (indexSet (t.pt x)) (.of_forall (index_card _))).congr ?_
      have e : Ev (∀ i, InCube (d i)) := ev_forall'.mpr fun i => (hd i).inCube
      filter_upwards [e] with j e
      have c : ContinuousAt (fun z : PS 4 => t.pt z.1) (x, p) :=
        ContinuousAt.comp (f := Prod.fst) (g := t.pt) (x := (x, p))
          (t.cd_pt x).continuousAt continuousAt_fst
      filter_upwards [c.eventually (restrict_mesh a d e _)] with z hz
      exact hz z.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.SymbolProof.symbolAlg
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.SymbolProof.globalAlg

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.SymbolProof
