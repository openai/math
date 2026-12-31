module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.SeamEnergy
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Solve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Grid.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

/-!
# Normalized profile arrays

Continuing `Energy`: construct profile arrays
and build their complex lamp maps.

* Prescribe a sample basis at the seam event, normalized in the metric and
  cylindrical weights `rho` and `weight`.
  Extend to leading profiles (`exists_lead`).
* Check conditioning up to subpowers for the palette (the complexified
  normalizing map). We won't need regularity of the palette itself;
  only that the induced norms vary slowly (`mismatch`).
* At a sight (observation along the ray) build the lamp, taking readings
  there and changing colors by the palette at a nearby reference point.
  In the exact palette the real and imaginary energies add, so we have
  exact rate gain there. Freezing the palette at the reference point
  incurs a small power error (`Lead.forward`, `Lead.backward`).
* We can read this lamp to high precision off the center ray, for
  any readings known to lead with corresponding profiles, modulated
  by a carrier and window (`Lead.reading`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run

set_option autoImplicit false

noncomputable section

open scoped Dominance ER.PolyEst Price

open ER ER.Raw
open Ep (K)
open scoped EstAuto Accelerate FastAdditive

variable [Epoch] {R : Region}

/-! ## Normalizing matrices -/

/-- Exact normalization is available to `frame` under this condition. -/
private def Canvas [Cur] (R : Region) (x : X 4) : Prop :=
  ∀ k b, (dyeMetric R k b x).PosDef

namespace Canvas
variable [Cur] {x : X 4} (h : Canvas R x) (k : Shape) (b : k.Block)
include h

private theorem det : (frame R k b x).det ≠ 0 :=
  (h k b).det_chol_pos.ne'

private theorem norm (v : Lens k b → ℝ) :
    dye R k b x v = (frame R k b x).mv v ⬝ᵥ (frame R k b x).mv v := by
  rw [frame, ← Mat.one_bil, ← Mat.pull_bil, (h k b).pull_chol]
  rfl

end Canvas

section
variable {S : Scale} {x : ℋ (X 4)} (h : Weather R S x)
include h

private theorem canvas : Ev (Canvas R x) := by
  evt [h.rho_pos, h.damped] with p d
  intro k b
  apply Mat.PosDef.smul _ (pow_pos p 2)
  induction k, b using Shape.visit
  · exact Strict.posC d
  · exact Strict.posX d
  · exact Strict.posC d
  · exact Mat.PosDef.one
  · exact Strict.posX d

variable (k : Shape) (b : k.Block)

private theorem dye_lo (v : ℋ (Lens k b → ℝ)) :
    K.g.Dom (‖v‖^2) (dye R k b x v) := by
  apply h.lift.dom
  suffices q : S.g.Dom (‖v‖^2) ((metric (R.norms x) k b).bil v v) by
    simp only [dye, dyeMetric, Mat.smul_bil]
    dominance only [q, h.rho_mag]
  induction k, b using Shape.visit
  · exact Pass.side_lb h true v
  · exact Pass.side_lb h false v
  · exact Pass.side_lb h true v
  · change S.g.Dom _ ((Mat.one 2).bil v v)
    simp only [Mat.one_bil]
    refine .of_le (.all fun [_] => ?_)
    rw [← len_sq_dot, Real.norm_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_len _) _
  · exact Pass.side_lb h false v

end

namespace Pass
open scoped Est

variable (A : Pass R)

/-- Target at center: inverse frame column divided by weight. -/
private def target [Cur] (k : Shape) (b : k.Block) (i : Lens k b) : Lens k b → ℝ :=
  (frame R k b A.a.pt).inv.mv (Pi.single i (A.weight A.a.pt)⁻¹)

private theorem target_bound (k : Shape) (b : k.Block) (i : Lens k b) :
    K.Bd 0 (A.target k b i) := by
  have h := A.air A.center
  have n : Ev ((A.weight A.a.pt)⁻¹ * (A.weight A.a.pt)⁻¹ =
      dye R k b A.a.pt (A.target k b i)) := by
    evt [canvas h] with c
    rw [c.norm, target, Mat.mv_inv_mv (c.det k b)]
    simp
  dominance only [n, A.weight_mag A.center, dye_lo h k b (A.target k b i)]

-- Pick a controlled spatial screen, using slice coercivity.

private theorem screen :
    ∃ e : ℋ (Basis2 ℝ),
      Ev (Screen (R.host A.a.pt) (A.ξ A.a.pt) e) ∧ K.Bd 0 e := by
  have hex : Ev (∃ e, Screen (R.host A.a.pt) (A.ξ A.a.pt) e ∧ ∀ i, e i 0 = 0) := by
    evt [A.front A.center] with f
    obtain ⟨_, i, hi⟩ := null_spatial f.temporal f.null f.ne
    exact ⟨_, gramScreen_screen f.temporal hi, gramScreen_time _ _ _⟩
  obtain ⟨e, he⟩ := Ev.exists_iff.mp hex
  refine ⟨e, he.mono And.left, ?_⟩
  refine Scale.Bd.zero_iff.mpr (.pi fun i => ?_)
  have h := A.air A.center
  let g : ℋ (Mat 4) := tensor R.host A.a.pt
  have u : Ev (‖e i‖^2 ≤ ‖g.slice.inv‖) := by
    evt [he, h.tempo] with he t
    have tail : X.cons 0 (X.tail (e i)) = e i := by
      simpa only [he.2 i] using X.cons_tail (e i)
    have ortho : g.bil (e i) (e i) = 1 := he.1.unit _
    have hm : g.slice.PosDef := t.slice_posDef
    have b := hm.norm_sq_le (X.tail (e i))
    rw [← Mat.bil_slice, tail, ortho, mul_one] at b
    rw [← tail, X.norm_cons, norm_zero, max_eq_right (norm_nonneg _)]
    exact b
  have hi : K.g.Dom g.slice.inv 1 := h.lift.dom h.adm.slice_inv
  dominance only [u, hi]

-- At the seam event, the admissible polarizations surject onto samples.

private theorem prescription {e : ℋ (Basis2 ℝ)}
    (sc : Ev (Screen (R.host A.a.pt) (A.ξ A.a.pt) e)) (he : K.Bd 0 e)
    (k : Shape) (b : k.Block) (v : ℋ (Lens k b → ℝ)) (hv : K.Bd 0 v) :
    ∃ w : ℋ (RootV k b), K.Bd 0 w ∧
      Ev (w ∈ accepts k b (R.host A.a.pt) (A.ξ A.a.pt) ∧
        sampling k b (R.host A.a.pt) (A.ξ A.a.pt) e w = v) := by
  induction k, b using Shape.visit <;> try exact ⟨v, hv, .all ⟨trivial, rfl⟩⟩
  · change ℋ (Four ℝ) at v
    have h := A.air A.center
    have hbd : K.Bd 0 (liftC (R.host A.a.pt) (upar R A.a.pt) (A.ξ A.a.pt) (A.η A.a.pt) v) := by
      polyest [hv, h.host.tame.val, h.u.val, (A.cov A.center).val, (A.partner A.center).val]
    refine ⟨_, hbd, ?_⟩
    evt [A.front A.center] with f
    exact ⟨trivial, liftC_right f.inv f.pair _⟩
  · change ℋ (Two ℝ) at v
    have hbd : K.Bd 0 (liftTT (R.host A.a.pt) e v) := by
      polyest [hv, he, (A.air A.center).host.tame.val]
    refine ⟨_, hbd, ?_⟩
    evt [A.front A.center, sc] with f sc
    exact ⟨symC_lift f.inv sc v, readTT_lift sc v⟩

/-! ## Extending the datum -/

-- A cutoff at the broad scale

private def bead (y : X 3) := Real.smoothTransition (1 - y ⬝ᵥ y)

omit [Epoch] in
private theorem smooth_bead (y : X 3) : CAt ⊤ bead y :=
  (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp y (by unfold dotProduct; fun_prop)

omit [Epoch] in
private theorem bead_off {y : X 3} (h : 1 < ‖y‖) : bead y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [← len_sq_dot]
  price only [h, norm_le_len y]

private def scaleY [Cur] (y : X 3) := K.val ^ R.soft • (y - A.a.z.1)

private theorem range [Cur] (y : X 3) : ‖A.scaleY y‖ ≤ 1 ↔ y ∈ A.wide.D := by
  have p : 0 < K.val ^ R.soft := Real.rpow_pos_of_pos K.pos _
  rw [scaleY, norm_smul, Real.norm_of_nonneg p.le]
  change _ ↔ dist _ _ ≤ K.val ^ (-R.soft)
  rw [Real.rpow_neg K.pos.le, ← one_div, le_div_iff₀' p, dist_eq_norm]

private theorem beads {y : ℋ (X 3)} (hy : Ev (y ∈ A.wide.D)) :
    K.Tame y R.soft 0 (fun y => bead (A.scaleY y)) := by
  have h : K.Tame y R.soft (-R.soft) (fun y => y - A.a.z.1) := by
    refine ⟨.all (contDiffAt_id.sub contDiffAt_const),
      ((Gauge.Drift.kid _).sub (.const _)).ksym (.of_le ?_)⟩
    simp only [← dist_eq_norm]
    exact hy
  have hs : K.Tame y R.soft 0 A.scaleY := by unfold scaleY; est
  refine hs.post (fun y _ => smooth_bead y)
    (.of_compact (isCompact_closedBall 0 1) ?_)
  evt [hy]
  simpa using (A.range _).mpr hy

variable (k : Shape) (b : k.Block) {w : ℋ (RootV k b)}

-- Extend the polarization, preserving admissibility by kernel
-- projection (the only nontrivial case is shear).

private theorem extend (hw : K.Bd 0 w)
    (good : Ev (w ∈ accepts k b (R.host A.a.pt) (A.ξ A.a.pt))) :
    ∃ f : ℋ (X 4 → RootV k b), Ev (f A.a.pt = w) ∧
      ∀ x : ℋ (X 4), A.Core x → K.Tame x R.soft 0 f ∧
        Ev (f x ∈ accepts k b (R.host x) (A.ξ x)) := by
  induction k, b using Shape.visit <;>
    try exact ⟨fun _ => w, .all rfl, fun _ _ => ⟨.const hw, .all trivial⟩⟩
  change ℋ (Ten ℝ) at w
  change Ev (A.S₀ A.a.pt w = 0) at good
  let P : ℋ (X 4 → Ten ℝ) :=
    fun x => liftC (R.host x) (upar R x) (A.ξ x) (A.η x) (A.S₀ x w)
  refine ⟨fun x => w - P x, ?_, ?_⟩
  · evt [good]
    change (w - P A.a.pt : Ten ℝ) = w
    unfold P
    rw [good, (liftC_linear ..).map_zero, sub_zero]
  · intro x hx
    have h := A.air hx
    have hw' : K.Tame x R.soft 0 (fun _ => w) := .const hw
    have t : K.Tame x R.soft 0 P := by
      simp only [P, S₀, IsLinearMap.mk'_apply]
      polyest [h.host.tame, h.u, A.cov hx, A.partner hx, hw']
    refine ⟨hw'.sub t, ?_⟩
    evt [A.front hx] with g
    have c : A.S₀ x (P x) = A.S₀ x w := liftC_right g.inv g.pair _
    change A.S₀ x (w - P x) = 0
    rw [map_sub, c, sub_self]

-- Restrict back to the seam and cut off to broad scale.

private theorem seed (hw : K.Bd 0 w)
    (good : Ev (w ∈ accepts k b (R.host A.a.pt) (A.ξ A.a.pt))) :
    ∃ g : ℋ (X 3 → RootV k b),
      WKB.Seed K A.wide R.soft 0 g ∧ Ev (g A.a.z.1 = w) ∧
      Ev (∀ y, g y ∈ accepts k b (R.host (X.cons A.s y)) (A.ξ (X.cons A.s y))) := by
  obtain ⟨f, e, h⟩ := A.extend k b hw good
  let g : ℋ (X 3 → RootV k b) :=
    fun y => bead (A.scaleY y) • f (X.cons A.s y)
  have off (y : ℋ (X 3)) (hy : Ev (y ∉ A.wide.D)) : Ev (g y = 0) := by
    evt [hy]
    unfold g
    rw [bead_off (lt_of_not_ge ((A.range y).not.mpr hy)), zero_smul]
  have core (y : ℋ (X 3)) (hy : Ev (y ∈ A.wide.D)) : A.Core (X.cons A.s y) := by
    refine ⟨A.small.seam, ?_⟩
    simp only [X.tail_cons]
    exact A.broad.label_near hy
  refine ⟨g, A.broad.seed ?_ off, ?_, ?_⟩
  · intro y hy
    let L := (X.consEquiv 3).toContinuousLinearEquiv.toContinuousLinearMap
    have hs : Ev (CAt ⊤ (X.cons A.s) y) :=
      .all (CAt.clm (contDiffAt_const.prodMk contDiffAt_id) L)
    have ht := (h _ (core y hy)).1.comp hs
      (((Gauge.Drift.const A.s).prodMk (.kid y)).clm L)
    simpa only [add_zero] using (A.beads hy).smul ht
  · evt [e]
    change f (X.cons A.s _) = w at e
    simp [g, scaleY, bead, e]
  · refine Ev.forall_iff.mpr fun y => ?_
    by_cases hy : Ev (y ∈ A.wide.D)
    · evt [(h _ (core y hy)).2] with v
      exact Submodule.smul_mem _ _ v
    · evt [off y (Ev.not_iff.mpr hy)] with e
      rw [e]
      exact Submodule.zero_mem _

-- Transport solves the system and preserves admissibility in the shear case.

private theorem profile (hw : K.Bd 0 w)
    (good : Ev (w ∈ accepts k b (R.host A.a.pt) (A.ξ A.a.pt))) :
    ∃ u : ℋ (X 4 → RootV k b), A.Profile k b u ∧ Ev (u A.a.pt = w) := by
  obtain ⟨g, hg, eg, vg⟩ := A.seed k b hw good
  obtain ⟨u, hu, e, q⟩ := (A.broad_pilot (driver k b)).solve_T hg WKB.Pack.zero
  have init : Ev (∀ y, u (X.cons A.s y) = g y) :=
    e.mono fun e y => congrFun e y
  refine ⟨u, ⟨hu, q, ?_⟩, (init.and eg).mono fun h => (h.1 _).trans h.2⟩
  induction k, b using Shape.visit <;> try exact .all fun _ _ => True.intro
  apply A.preserve hu.smooth hu.support
  · evt [q]
    intro x hx
    have eq : WKB.T (waveEq R .red) A.lot.φ u x = 0 := q hx
    rw [eq, map_zero]
  · evt [init, vg]
    intro y
    rw [init]
    exact vg y

/-- Normalized profile array; we set the receiver at the seam event in
the chosen screen to be the inverse frame. -/
public theorem exists_lead :
    ∃ u : ℋ (Lens k b → X 4 → RootV k b), A.Lead k b u := by
  obtain ⟨e, sc, he⟩ := A.screen
  have issue (i : Lens k b) : ∃ u : ℋ (X 4 → RootV k b), A.Profile k b u ∧
      Ev (sampling k b (R.host A.a.pt) (A.ξ A.a.pt) e (u A.a.pt) = A.target k b i) := by
    obtain ⟨w, hw, q⟩ := A.prescription sc he k b _ (A.target_bound k b i)
    obtain ⟨u, hu, init⟩ := A.profile k b hw (q.mono And.left)
    refine ⟨_, hu, ?_⟩
    evt [q, init]
    rw [init, q.2]
  choose u hu eu using issue
  have H : Ev (∀ i, sampling k b (R.host A.a.pt) (A.ξ A.a.pt) e (u i A.a.pt) = A.target k b i) :=
    Filter.eventually_all.mpr eu
  refine ⟨fun i => u i, hu, ?_⟩
  evt [sc, H, canvas (A.air A.center), A.weight_pos A.center] with sc eq c p
  refine ⟨e, sc, ?_⟩
  intro z
  have m : A.receiver k b (fun i => u i) A.a.pt e = (frame R k b A.a.pt).inv := by
    funext i j
    rw [receiver, eq, target]
    change _ * (_ ⬝ᵥ Pi.single _ _) = _
    rw [dotProduct_single, mul_left_comm, mul_inv_cancel₀ p.ne', mul_one]
  rw [energy, m, c.norm, Mat.mv_inv_mv (c.det k b)]

end Pass

/-! ## Complexifying a real frame -/

section
omit [Epoch]

variable {n : ℕ}

private def re (v : Fin n → ℂ) : X n := fun i => (v i).re
private def im (v : Fin n → ℂ) : X n := fun i => (v i).im

private theorem split_iso (v : Fin n → ℂ) :
    ‖iso _ v‖^2 = re v ⬝ᵥ re v + im v ⬝ᵥ im v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib]
  rfl

private theorem complexMap_parts (M : Mat n) (v : Fin n → ℂ) :
    re (complexMap M v) = M.mv (re v) ∧ im (complexMap M v) = M.mv (im v) := by
  constructor <;> funext i
  · simp [re, complexMap, Matrix.mulVec, dotProduct, Mat.mv]
  · simp [im, complexMap, Matrix.mulVec, dotProduct, Mat.mv]

private theorem complexify_eq {M : Mat n} (h : M.det ≠ 0) (v : Fin n → ℂ) :
    complexify M v = complexMap M v := by
  have hi : Function.Injective (complexMap M) := by
    intro a b e
    have r : re a = re b := Mat.mv_injective h (by
      rw [← (complexMap_parts M a).1, ← (complexMap_parts M b).1, e])
    have s : im a = im b := Mat.mv_injective h (by
      rw [← (complexMap_parts M a).2, ← (complexMap_parts M b).2, e])
    exact funext fun i => Complex.ext (congrFun r i) (congrFun s i)
  have bij : Function.Bijective (complexMap M) :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  rw [complexify, dite_eq_left bij]
  rfl

end

private theorem paint [Cur] {x : X 4} (h : Canvas R x)
    (k : Shape) (b : k.Pair) (v : Slot k b → ℂ) :
    ‖palette R k b x v‖^2 =
      dye R k (ofLex b).2 x (re v) + dye R k (ofLex b).2 x (im v) := by
  rw [palette, ContinuousLinearEquiv.trans_apply, complexify_eq (h.det _ _),
    split_iso, (complexMap_parts _ _).1, (complexMap_parts _ _).2, h.norm, h.norm]

/-! ## Conditioning and the cost of freezing -/

omit [Epoch] in
private theorem reim {n : ℕ} {G : Gauge} (v : ℋ (Fin n → ℂ)) :
    G.Dom (re v) ‖v‖ ∧ G.Dom (im v) ‖v‖ ∧ G.Dom v (‖re v‖ + ‖im v‖) := by
  refine ⟨.of_le (.all ?_), .of_le (.all ?_), .of_le (.all ?_)⟩ <;>
    intro <;> rw [pi_norm_le_iff_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  · exact fun i => (Complex.abs_re_le_norm _).trans (norm_le_pi_norm v i)
  · exact fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm v i)
  · exact fun i => (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (norm_le_pi_norm (re v) i) (norm_le_pi_norm (im v) i))

section
variable {S : Scale} {x : ℋ (X 4)} (h : Weather R S x)
include h

-- Show low regularity of dyeMetric; suffices both for a dye upper
-- bound and for later Lipschitz control.

private theorem dye_sym (k : Shape) (b : k.Block) :
    S.g.Sym 1 (dyeMetric R k b) x (fun _ => 1) 1 := by
  have m : S.g.Sym 1 (fun y => metric (R.norms y) k b) x (fun _ => 1) 1 := by
    have c (p : Bool) := h.norms.clm (unpackCLM.comp (Pass.side p))
    induction k, b using Shape.visit
    · exact c true
    · exact c false
    · exact c true
    · exact .const (.const (Mat.one 2))
    · exact c false
  unfold dyeMetric
  simpa only [sq, one_mul] using (h.rho.mul h.rho).smul m

private theorem dye_hi (k : Shape) (b : k.Block) (v : ℋ (Lens k b → ℝ)) :
    K.g.Dom (dye R k b x v) (‖v‖^2) := by
  have p : S.g.Dom v ‖v‖ := by dominance only
  simpa only [one_mul, dye, sq] using h.lift.dom ((dye_sym h k b).val.bil p p)

private theorem colored (k : Shape) (b : k.Pair) (v : ℋ (Slot k b → ℂ)) :
    K.g.Dom (palette R k b x v) ‖v‖ ∧ K.g.Dom v ‖palette R k b x v‖ := by
  have p := (canvas h).mono fun c => paint c k b v
  have nn (w : ℋ (Slot k b → ℝ)) : Ev (0 ≤ dye R k (ofLex b).2 x w) :=
    (canvas h).mono fun c => (c _ _).nonneg _
  obtain ⟨r, i, t⟩ := reim (G := K.g) v
  constructor
  · dominance only [p, r, i, dye_hi h k (ofLex b).2 (re v), dye_hi h k (ofLex b).2 (im v)]
  · dominance only [p, nn (re v), nn (im v), t,
      dye_lo h k (ofLex b).2 (re v), dye_lo h k (ofLex b).2 (im v)]

end

public theorem palette_bound {k : Shape} {c : Clock} (hc : c.Good R)
    (b : k.Pair) (x : ℋ (X 4)) (hx : Ev (R.safeAt (0.25*c.δ) x)) :
    K.Bd 0 (palette R k b x).toContinuousLinearMap ∧
    K.Bd 0 (palette R k b x).symm.toContinuousLinearMap := by
  have f := colored (hc.scope.weather hx) k b
  constructor
  · exact .of_clm fun v hv => .of_dom ((f v).1.trans hv.dom.norm)
  · refine .of_clm fun v hv => .of_dom ((f ((palette R k b x).symm v)).2.trans ?_)
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv.dom.norm

namespace Pass
variable (A : Pass R)

section

/-! ## Local geometry at a test sight -/

/-- The conditions of `Leaf.Test` needed here (allowing the two
bounds to relax by subpowers). -/
public structure Focus (z : ℋ Sight) : Prop where
  time : A.time 8 z.center
  ray : Ev (Seam.endpt (tensor R.host) A.s A.a.z (z.center 0) = z.center)
  screen : Ev (Screen (R.host z.center) (A.ξ z.center) z.screen)
  size : K.Bd blur z.screen
  near : K.Bd (-blur) (z.refPt - z.center)

variable {y : ℋ (X 4)} {q : ℝ}
variable {A} {z : ℋ Sight} (h : A.Focus z)
include h

private theorem Focus.span : Ev (z.center 0 ∈ A.lot.b.I) := A.span h.time (by norm_num)

private theorem Focus.core : A.Core z.center := by
  have e := A.good.normalized A.half A.pos h.span
  have ht := A.small.endpt_core A.small.seam h.span (z := (A.a.z.1, A.a.p))
    (A.broad.label_near A.centered) A.small.p_ne
  obtain ⟨a, ha, g⟩ := ht.2
  refine ⟨h.span, a, ha, ?_⟩
  evt [h.ray, e, g] with f e g
  rw [← e.symm.trans f]
  exact g

private theorem Focus.halo (hy : K.Bd q (y - z.center)) (hq : q < 0) : A.Core y :=
  A.core_add h.core hy hq (A.span (r := 9) (A.time_add h.time (by norm_num) hy hq) (by norm_num))

private theorem Focus.refPt : A.Core z.refPt := h.halo h.near (neg_neg_of_pos A.scale.1)

end

section
omit [Epoch]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  {f : ℋ (E → F)} {x : ℋ E} {q r : ℝ}

private theorem mvt [Fintype ι] {y : ℋ E}
    (d : K.Bd q (y - x))
    (hf : ∀ w : ℋ E, K.Bd q (w - x) →
      Ev (DifferentiableAt ℝ f w) ∧ ∀ i : ι, K.Bd r (pd i f w)) :
    K.Bd (q+r) (f y - f x) := by
  have h : K.g.Dom (f y - f x) (K.val ^ r * ‖y-x‖) := by
    refine Gauge.dom_segment fun w hw => ?_
    have hw' : K.Bd q (w-x) := by
      intro c hc
      evt [hw, d c hc] with hw hy
      apply le_trans _ hy
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (convex_closedBall x (dist y x)).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr le_rfl) hw
    obtain ⟨a, b⟩ := hf w hw'
    exact ⟨a, fun i => (b i).dom⟩
  dominance only [d, h]

private theorem little {S : Scale} (h : S.Lift K)
    (a : S.g.Sym 1 f x (fun _ => 1) 1) :
    Ev (DifferentiableAt ℝ f x) ∧ ∀ i : ι, K.Bd 0 (pd i f x) :=
  ⟨a.uc.diff le_rfl, fun i => Scale.Bd.zero_iff.mpr (by
    simpa only [mul_one] using h.dom (a.pd (l := 0) i (by simp)).val)⟩

end

section
variable {A} {z : ℋ Sight} (h : A.Focus z)
include h

private theorem dye_diff (k : Shape) (b : k.Block) (v : ℋ (Lens k b → ℝ)) :
    K.g.Dom (dye R k b z.refPt v - dye R k b z.center v)
      (K.val ^ (-blur) * ‖v‖^2) := by
  have p : K.g.Dom v ‖v‖ := by dominance only
  have hp : -blur < 0 := neg_neg_of_pos A.scale.1
  have d := mvt h.near fun _ d =>
    little (A.air h.core).lift (dye_sym (A.air (h.halo d hp)) k b)
  simpa only [dye, sq, Mat.sub_bil, add_zero, mul_assoc] using d.dom.bil p p

private theorem mismatch (k : Shape) (b : k.Pair) :
    Ev (∀ v,
      let x := ‖palette R k b z.center v‖
      let y := ‖palette R k b z.refPt v‖
      |y-x| ≤ K.val ^ (-blur/2)/4 * x) := by
  refine Ev.forall_iff.mpr fun v => ?_
  have d := dye_diff h k (ofLex b).2 (re v)
  have e := dye_diff h k (ofLex b).2 (im v)
  have g := A.air h.refPt
  have c := A.air h.core
  obtain ⟨r, i, _⟩ := reim (G := K.g) v
  -- Difference of squares, factored to cancel the size of v even for tiny vectors.
  have eq : Ev
      ((‖palette R k b z.refPt v‖ - ‖palette R k b z.center v‖) *
          (‖palette R k b z.refPt v‖ + ‖palette R k b z.center v‖) =
        (dye R k (ofLex b).2 z.refPt (re v) - dye R k (ofLex b).2 z.center (re v)) +
        (dye R k (ofLex b).2 z.refPt (im v) - dye R k (ofLex b).2 z.center (im v))) := by
    evt [canvas g, canvas c] with g c
    rw [mul_comm, ← sq_sub_sq, paint g, paint c, add_sub_add_comm]
  dominance only [eq, d, e, r, i, (colored c k b v).2, A.scale.1]

end

section
/-! ## Switch from energy gain to norm bounds, accounting for a small mismatch -/
omit [Epoch]
variable {x y s t g : ℝ}

private theorem sqrt_fw (hx : 0 ≤ x) (h : y^2 ≤ Real.exp (2*g*(t-s)) * x^2) :
    y ≤ Real.exp (g*(t-s))*x := by
  rw [mul_assoc, two_mul, Real.exp_add, ← sq, ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

private theorem sqrt_two (hx : 0 ≤ x) (h : y^2 ≤ 2*x^2) : y ≤ 2*x := by
  price only [hx, h]

private structure Beam (s t g δ u y : ℝ) : Prop where
  fw : s ≤ t → y ≤ (Real.exp (g*(t-s)) + δ)*u
  bw : t ≤ s → u ≤ (Real.exp (g*(s-t)) + δ)*y
  bound : y ≤ 4*u

private theorem beam {u δ : ℝ} (hs : Gain g s t (u^2) (x^2))
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (d : δ ≤ 1)
    (err : |y-x| ≤ δ/4 * x) :
    Beam s t g δ u y := by
  have a := sqrt_two hu hs.fw2
  have b := sqrt_two hx hs.bw2
  constructor
  · intro h
    price only [a, sqrt_fw hu (hs.fw h), err, hx, hδ]
  · intro h
    -- u ≤ min(exp ..., 2) * x; by relative error x ≤ (1+δ/2) * y.
    price only [hx, hδ, d, err, b, sqrt_fw hx (hs.bw h)]
  · price only [hx, a, d, err]

private theorem gain_add {x' y' : ℝ} (h : Gain g s t x y) (k : Gain g s t x' y') :
    Gain g s t (x+x') (y+y') :=
  ⟨fun e => (add_le_add (h.fw e) (k.fw e)).trans_eq (mul_add ..).symm,
   fun e => (add_le_add (h.bw e) (k.bw e)).trans_eq (mul_add ..).symm,
   by rw [mul_add]; exact add_le_add h.fw2 k.fw2,
   by rw [mul_add]; exact add_le_add h.bw2 k.bw2⟩
end

variable {k : Shape}

/-! ## Complex column combinations -/

private theorem single [Cur] (b : k.Pair) (u : Slot k b → X 4 → RootV k (ofLex b).2)
    (z : Sight) (i : Slot k b)
    (hd : (A.receiver k (ofLex b).2 u z.center z.screen).det ≠ 0) :
    A.lamp k b u z (EuclideanSpace.single i 1) =
      palette R k b z.refPt
        (A.weight z.center • A.sample k (ofLex b).2 z.center z.screen (u i z.center)) := by
  change palette R k b z.refPt (complexify _ (Pi.single i 1)) = _
  rw [complexify_eq hd]
  congr 1
  funext
  simp [complexMap, receiver, sample]

section
variable {A} {b : k.Pair} {u : ℋ (Slot k b → X 4 → RootV k (ofLex b).2)} {z : ℋ Sight}
  (h : A.Lead k (ofLex b).2 u) (hz : A.Focus z)
include h hz

private theorem read_gain :
    Ev (∀ w, Gain (k.rate R) A.s (z.center 0) (w ⬝ᵥ w)
      (A.energy k (ofLex b).2 u z.center z.screen w)) := by
  evt [h.action, hz.ray, hz.screen, hz.span] with h ray sc t
  have r := h _ t z.screen
  rw [ray] at r
  exact r sc

private theorem receiver_det :
    Ev ((A.receiver k (ofLex b).2 u z.center z.screen).det ≠ 0) := by
  evt [read_gain h hz] with gain
  apply Mat.det_ne_of_ker
  intro w e
  have g := (gain w).bw2
  rw [energy, e, dye, Mat.bil_zero_left, mul_zero, ← len_sq_dot] at g
  exact len_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm g (sq_nonneg _)))

private theorem beam_ev :
    Ev (∀ w, Beam A.s (z.center 0) (k.rate R) (K.val ^ (-blur/2)) ‖w‖ ‖A.lamp k b u z w‖) := by
  have δ : Ev (K.val ^ (-blur/2) ≤ 1) := by dominance only [A.scale.1]
  evt [read_gain h hz, receiver_det h hz, canvas (A.air hz.core), mismatch hz k b, δ]
    with g hd c e d
  intro w
  obtain ⟨v, rfl⟩ := (iso _).surjective w
  rw [lamp, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.trans_apply, complexify_eq hd]
  -- Energy comparison at the central palette, then switch to `refPt` by `e`.
  refine beam ?_ (norm_nonneg _) (norm_nonneg _) (Real.rpow_nonneg K.pos.le _) d (e _)
  rw [split_iso, paint c, (complexMap_parts _ _).1, (complexMap_parts _ _).2]
  exact gain_add (g (re v)) (g (im v))

public theorem Lead.forward : Ev (A.s ≤ z.center 0 →
    ‖(A.lamp k b u z).toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (z.center 0 - A.s)) + K.val ^ (-blur/2)) := by
  evt [beam_ev h hz] with e
  intro hs
  have := K.pos
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => (e w).fw hs)

public theorem Lead.backward : Ev (z.center 0 ≤ A.s →
    ‖(A.lamp k b u z).symm.toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (A.s - z.center 0)) + K.val ^ (-blur/2)) := by
  evt [beam_ev h hz] with e
  intro ht
  have := K.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
  change ‖(A.lamp k b u z).symm w‖ ≤ _
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (e ((A.lamp k b u z).symm w)).bw ht

public theorem Lead.bound : K.Bd 0 (A.lamp k b u z).toContinuousLinearMap := by
  have hb : Ev (‖(A.lamp k b u z).toContinuousLinearMap‖ ≤ 4) := by
    evt [beam_ev h hz] with e
    exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun w => (e w).bound)
  dominance only [hb]

end

/-! ## Variation around a sight -/

private theorem weight_tame {x : ℋ (X 4)} (hx : A.Core x) : K.Tame x R.soft 0 A.weight := by
  have band := A.small.mass_band A.small.seam (A.good.sk.mag A.small.mag)
  have tm : K.Tame x R.soft 0 (Seam.mass (tensor R.host) A.s A.a.p) :=
    ⟨(A.validity hx).mono Seam.Valid.smooth_mass,
     View.Band.bare_sym (d := Seam.region K A.lot.b) band R.soft_pos.le x hx⟩
  have p := (A.validity hx).mono Seam.Valid.mass_pos
  unfold weight
  constructor
  · evt [tm.smooth, p] with t p
    exact t.sqrt p.ne'
  · refine (tm.sym.drift.sqrt ?_ p).mono ?_
    · dominance only [A.mass_mag hx]
    · dominance only [p, A.mass_mag hx]

private abbrev Trio := X 4 × X 4 × Basis2 ℝ

-- Local Axes on the screens, for differentiating a swatch jointly on Trio.

local instance : Axes (Basis2 ℝ) (Fin (Module.finrank ℝ (Basis2 ℝ))) :=
  Axes.ofBasis (Module.finBasis _ _)

/-- Single weighted sample with evaluation point, weight point and screen
as independent arguments. -/
private def swatch [Cur] (k : Shape) (b : k.Block) (u : X 4 → RootV k b) (w : Trio) :=
  A.weight w.2.1 • A.sample k b w.1 w.2.2 (u w.1)

omit [Epoch] in
private theorem over {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (X 4 → F)} {w : ℋ Trio} {d b : ℝ} (L : Trio →L[ℝ] X 4)
    (h : K.Tame (L w) d b f) : K.Tame w d b (fun w => f (L w)) :=
  h.comp (.all L.contDiff.contDiffAt) ((Gauge.Drift.kid _).clm L)

private theorem swatch_tame {b : k.Block} {u : ℋ (X 4 → RootV k b)}
    {w : ℋ Trio} (h : A.Profile k b u)
    (hx : A.Core w.1) (hy : A.Core w.2.1) (he : K.Bd blur w.2.2) :
    K.Tame w R.soft (2*blur) (A.swatch k b u) := by
  have e : K.Tame w R.soft blur (fun w => w.2.2) := by
    let L : Trio →L[ℝ] Basis2 ℝ :=
      (ContinuousLinearMap.snd ..).comp (ContinuousLinearMap.snd ..)
    refine ⟨.all L.contDiff.contDiffAt, ?_⟩
    exact (((Gauge.Drift.kid _).clm L).kmono (by price only [A.scale.1, R.soft_pos])).ksym he
  have t : K.Tame w R.soft 0 (fun w => A.weight w.2.1) :=
    over ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..)) (A.weight_tame hy)
  suffices s : K.Tame w R.soft (2*blur) (fun w =>
      sampling k b (R.host w.1) (A.ξ w.1) w.2.2 (u w.1)) by
    let L : (Lens k b → ℝ) →L[ℝ] (Lens k b → ℂ) :=
      ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (.proj i)
    simpa only [zero_add] using! t.smul (s.clm L)
  have tu : K.Tame w R.soft 0 (fun w => u w.1) := over (.fst ..) (h.broad.tame _ hx.1)
  have g : K.Tame w R.soft 0 (fun w => upar R w.1) := over (.fst ..) (A.air hx).u
  have a : K.Tame w R.soft 0 (fun w => A.ξ w.1) := over (.fst ..) (A.cov hx)
  have d : 0 ≤ 2*blur := by price only [A.scale.1]
  clear t h
  induction k, b using Shape.visit <;> try exact tu.weaken le_rfl d
  · change ℋ (X 4 → Ten ℝ) at u
    have c : K.Tame w R.soft 0 (fun w => symC (upar R w.1) (A.ξ w.1) (u w.1)) := by
      polyest [tu, g, a]
    exact c.weaken le_rfl d
  · change ℋ (X 4 → Ten ℝ) at u
    change K.Tame w R.soft _ (fun w => readTT w.2.2 (u w.1))
    polyest [tu, e] at blur

private theorem swatch_diff {A : Pass R} {b : k.Block} {u : ℋ (X 4 → RootV k b)} {z : ℋ Sight}
    {x y : ℋ (X 4)} {e : ℋ (Basis2 ℝ)} {q : ℝ}
    (h : A.Profile k b u) (hz : A.Focus z)
    (hx : K.Bd q (x-z.center)) (hy : K.Bd q (y-z.center)) (he : K.Bd q (e-z.screen))
    (hq : q < 0) :
    K.Bd (q+(2*blur+R.soft))
      (A.swatch k b u (x, y, e) - A.swatch k b u (z.center, z.center, z.screen)) := by
  have d : K.Bd q ((x, y, e) - (z.center, z.center, z.screen)) :=
    .of_dom (hx.dom.prodMk (hy.dom.prodMk he.dom))
  apply mvt d
  intro w dw
  have xw : K.Bd q (w.1 - z.center) := .of_dom (dw.dom.clm (.fst ..))
  have yw : K.Bd q (w.2.1 - z.center) := .of_dom ((dw.dom.clm (.snd ..)).clm (.fst ..))
  have ew : K.Bd q (w.2.2 - z.screen) := .of_dom ((dw.dom.clm (.snd ..)).clm (.snd ..))
  have size : K.Bd blur w.2.2 := by dominance only [ew, hz.size, hq, A.scale.1]
  have t := A.swatch_tame h (hz.halo xw hq) (hz.halo yw hq) size
  exact ⟨t.sym.uc.diff le_top, fun i => (t.pd i).val⟩

-- Going from normalized to physical frequency

private theorem physical {x : ℋ (X 4)} (hx : A.Core x) :
    Ev (√(Seam.mass (tensor R.host) A.s A.a.z.2 x) = √A.a.M * A.weight x ∧
      R.grid.bump A.tile.1 (Seam.foot (tensor R.host) A.s (x, A.a.z.2)) = A.window x) := by
  evt [A.small.smul A.small.seam hx A.small.p_ne A.pos, A.pos] with h p
  have e : A.a.M • A.lot.p = A.a.z.2 := smul_inv_smul₀ p.ne' _
  rw [e] at h
  constructor
  · change √(Seam.mass A.lot.b.g A.lot.s _ x) = _
    rw [h.2.2.2, Real.sqrt_mul p.le]
    rfl
  · exact congrArg (R.grid.bump A.tile.1) h.1

private theorem window_bd (x : ℋ (X 4)) : K.Bd 0 (A.window x) := by
  refine .of_le (.all ?_)
  intro
  rw [window, Real.norm_of_nonneg (Grid.bump_nonneg ..), Real.rpow_zero]
  exact Grid.bump_le_one ..

private theorem focal [Cur] (p : 0 < A.a.M) (b : k.Block) (u : X 4 → RootV k b)
    (x y : X 4) (e : Basis2 ℝ) :
    (√A.a.M * A.weight y) • A.leading k b u e x =
      WKB.carrier A.lot.φ A.a.M x • A.window x • A.swatch k b u (x, y, e) := by
  rw [leading, smul_comm _ (WKB.carrier ..), smul_smul,
    mul_right_comm, mul_inv_cancel₀ (Real.sqrt_pos.mpr p).ne', one_mul, smul_comm (A.weight y)]
  rfl

-- Error decomposition before applying the palette

omit [Epoch] in
private theorem paint_error {b : k.Pair} (N : (Slot k b → ℂ) ≃L[ℂ] Color k b)
    {scale χ : ℝ} {G : ℂ} (r : Slot k b → ℂ) {lead swatch₀ swatch : Slot k b → ℂ}
    (h : scale • lead = G • χ • swatch) :
    scale • N r - G • χ • N swatch₀ =
      N (scale • (r - lead) + G • χ • (swatch - swatch₀)) := by
  rw [smul_sub, h, smul_sub, smul_sub, sub_add_sub_cancel]
  simp only [ContinuousLinearEquiv.map_sub, ← Complex.coe_smul,
    ContinuousLinearEquiv.map_smul]

/-- Sufficient criterion on a raw reading `r` to give the `Leaf.Display` reading
estimate. -/
public theorem Lead.reading {A : Pass R} {b : k.Pair}
    {u : ℋ (Slot k b → X 4 → RootV k (ofLex b).2)} {z : ℋ Sight}
    {x y : ℋ (X 4)} {e : ℋ (Basis2 ℝ)}
    (h : A.Lead k (ofLex b).2 u) (hz : A.Focus z) (i : Slot k b)
    (hx : K.Bd (-0.9*R.mesh) (x-z.center)) (hy : K.Bd (-0.9*R.mesh) (y-z.center))
    (he : K.Bd (-0.9*R.mesh) (e-z.screen))
    (r : ℋ (Slot k b → ℂ))
    (hr : K.Bd (-A.m) (r - A.leading k (ofLex b).2 (u i) e x)) :
    Ev (‖(√(Seam.mass (tensor R.host) A.s A.a.z.2 y)) • palette R k b z.refPt r -
      WKB.carrier A.lot.φ A.a.M x •
      R.grid.bump A.tile.1 (Seam.foot (tensor R.host) A.s (x, A.a.z.2)) •
      A.lamp k b u z (EuclideanSpace.single i 1)‖ ≤ K.val ^ (-R.mesh/2)) := by
  have n : -0.9*R.mesh < 0 := by price only [R.mesh_pos]
  have a := hz.halo hx n
  have c := hz.halo hy n
  -- The error before applying the palette: column error weighted up, plus
  -- variation of the weighted sample with (x, y, e).
  let d : ℋ (Slot k b → ℂ) :=
    (√A.a.M * A.weight y) • (r - A.leading k (ofLex b).2 (u i) e x) +
      WKB.carrier A.lot.φ A.a.M x • A.window x •
        (A.swatch k (ofLex b).2 (u i) (x, y, e) -
          A.swatch k (ofLex b).2 (u i) (z.center, z.center, z.screen))
  have bd : K.Bd (-0.7*R.mesh) d := by
    unfold d
    dominance only [hr, A.weight_mag c, A.mag, A.pos, A.ratio, A.window_bd x,
      (A.slim.carrier a A.mag.bd A.mpm).val, swatch_diff (h.profile i) hz hx hy he n,
      A.scale.2, R.mesh_pos]
  have out : Ev (‖palette R k b z.refPt d‖ ≤ K.val ^ (-R.mesh/2)) := by
    dominance only [bd, (colored (A.air hz.refPt) k b d).1, R.mesh_pos]
  evt [out, A.pos, A.physical a, A.physical c, receiver_det h hz] with out p hx hy rr
  rw [hy.1, hx.2, single A b u z i rr, paint_error _ _ (focal A p _ (u i) x y e)]
  exact out

end Pass

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Run
