module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash.PlaneFirst
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# The second variation slot

Width in the second leg can be differentiated after pairing also the
first leg. We exchange integrals and use symmetry and the first-slot
formula. Near zero position in the second leg we cannot use that formula,
but the derivative still integrates to zero there by linearity in momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false
noncomputable section

section
namespace Clash
open ZoomCalc Plane Wave Wave.Through
open scoped FastAdd

variable [Zoom]

/-- Exchanging averages and then splitting position from momentum. -/
lemma unfold_slots [GenericTheory] [IntegrationTheory]
    {f : Sp → KC} {g : Zond → KC} (hf : IntegrableZ f volumeZ) (hg : IntegrableZ g volumeZ)
    {m : Zond → Sp → K} (hm : Lifts (Function.uncurry m)) :
    (∫ᶻ z, f z * ∫ᶻ W, m W z • g W) =
      ∫ᶻ w, ∫ᶻ ω, (∫ᶻ z, m (w, ω) z • f z) * g (w, ω) := by
  let F (W : Zond) (z : Sp) := f z * (m W z • g W)
  have l : LiftsOn (Function.uncurry F) (volumeZ.set ×ˢ volumeZ.set) :=
    (LiftsOn.id.snd.post (integrableZ_volumeZ.mp hf).1).mul
      ((hm.restrict _).smul (LiftsOn.id.fst.post (integrableZ_volumeZ.mp hg).1))
  have s : SupportZ (Function.uncurry F) (volumeZ.set ×ˢ volumeZ.set) := by
    obtain ⟨x, cx, mx, nx⟩ := hf.support
    obtain ⟨y, cy, my, ny⟩ := hg.support
    refine ⟨_, cy.prod cx, Set.prod_mono my mx, fun ⟨W, z⟩ h n => ?_⟩
    change f z * _ ≠ 0 at n
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp n
    exact ⟨ny W h.1 (fun e => b (by simp [e])), nx z h.2 a⟩
  simp only [← integralZ_const_mul_c]
  rw [← integralZ_swap (f := F) l s, volumeZ_prod (integrableZ_integralZ l s)]
  simp only [F, ← integralZ_mul_const_c, mul_smul_comm, smul_mul_assoc]

lemma sym (T : K) (Z W : Zond) : symbolCut T Z W = symbolCut T W Z := by
  rw [symbolCut, twX_swap, twY_swap, KC.abs_neg, KC.abs_neg, KC.abs_conj]
  rfl

def stain (x x' : Rad) (z : Sp) : KC := kip (x' z) (x z)
def edge (T q q' : K) (Z : Zond) (w : Sp) : K :=
  difZ (fun a => symbolCut T (twLoc q a Z) (twBroad q' w)) 0 1

variable {x x' y y' : Rad}

section
variable [GenericTheory] [PlaneTheory] [ElemTheory]

lemma marginal [IntegrationTheory] [PhaseTheory] (T q q' : K)
    (hy : SoftZ y) (hy' : SoftZ y') (Z : Zond) (a : K) :
    broadCut T q q' y y' Z a 0 = wing T q q' Z (stain y y') a := by
  have t := (Tame.const (twLoc q a Z)).symbol (.broad (.const q') Tame.id.fst) T
    (A := Zond)
  have i := (hy.kwig hy').integrableZ.smul_left (t.lifts.restrict _)
  unfold broadCut wing stain
  simp only [loc_zero]
  rw [volumeZ_prod i]
  simp only [integralZ_smul, hy.marginal_kwig hy']

lemma edge_expansion [ArcTheory] (T q q' : K) (w ω z : Sp) :
    edge T q q' (w, ω) z =
      ∑ i, ω i • edge T q q' (w, Pi.single i 1) z := by
  let f (v : Sp) := symbolCut T (twMove q (w, v)) (twBroad q' z)
  have t : Tame f :=
    .symbol (.move (.const q) (.pair (.const w) .id)) (.const _) T
  have eq (v) : edge T q q' (w, v) z = difZ f 0 v := by
    have d := hasDifZ_line_iff.mpr ((t.hol 0).hasDifZ v)
    simp only [zero_add] at d
    exact d.difZ
  have decomp : ∑ i, ω i • (Pi.single i 1 : Sp) = ω := by ext; simp [Pi.single_apply]
  simp only [eq, ← (t.hol 0).difZ_dir_smul, ← (t.hol 0).difZ_dir_sum, decomp]

variable [IntegrationTheory] [KCartDiff] [ArcTheory]

lemma slope_int (T q q' : K) (Z : Zond) (hx : IntegrableZ (stain x x') volumeZ) :
    slope T q q' x x' Z = ∫ᶻ z, edge T q q' Z z • stain x x' z := by
  have t : Tame (fun p : K × Sp => symbolCut T (twLoc q p.1 Z) (twBroad q' p.2)) :=
    .symbol (.loc (.const q) Tame.id.fst (.const Z)) (.broad (.const q') Tame.id.snd) T
  exact (t.derivative hx 0).difZ

lemma slope_expansion (T q q' : K) (w ω : Sp) (hx : IntegrableZ (stain x x') volumeZ) :
    slope T q q' x x' (w, ω) =
      ∑ i, ω i • slope T q q' x x' (w, Pi.single i 1) := by
  simp only [slope_int _ _ _ _ hx, edge_expansion T q q' w ω, Finset.sum_smul, smul_assoc,
    integralZ_sum, integralZ_smul]

lemma exchange (T q q' : K)
    (hx : IntegrableZ (stain x x') volumeZ) (hy : IntegrableZ (kwig y y') volumeZ) :
    (∫ᶻ z, stain x x' z * difZ (broadCut T q q' y y' (z, 0) 0) 0 1) =
      ∫ᶻ w, ∫ᶻ ω, slope T q' q x x' (w, ω) * kwig y y' (w, ω) := by
  have t : Tame (fun p : K × Zond × Sp =>
      symbolCut T (twLoc q' p.1 p.2.1) (twBroad q p.2.2)) :=
    .symbol (.loc (.const q') Tame.id.fst Tame.id.snd.fst)
      (.broad (.const q) Tame.id.snd.snd) T
  have l : Lifts (Function.uncurry (edge T q' q)) :=
    (((Tame.const 0).pair Tame.id).post t.partial₁).lifts
  simp only [slope_int _ _ _ _ hx]
  rw [← unfold_slots hx hy l]
  refine integralZ_congr fun z _ => congrArg ((stain x x' z) * ·) ?_
  unfold broadCut
  simp only [loc_zero, sym T (twBroad q z)]
  exact ((((Tame.id.fst).pair (Tame.id.snd.pair (.const z))).post t).derivative hy 0).difZ

end

lemma fiber [PhaseTheory] {p : ℝ} (hy : RadBand p y) (hy' : RadBand p y')
    (w : Sp) (A : KC) (B : Fin 3 → KC) {L : Sp → KC}
    (lin : ∀ ω, L ω = ∑ i, ω i • L (Pi.single i 1))
    (val : Low p w → ∀ ω, L ω = erg w • (twTime (w, ω) • A +
      ∑ i, twImpact (w, ω) i • B i)) :
    (∫ᶻ ω, L ω * kwig y y' (w, ω)) =
      A * momCurr y y' w (tdir w) + ∑ i, B i * momCurr y y' w (bdir i w) := by
  have test (v : Sp) (C : KC) :
      (∫ᶻ ω, ((v ⬝ᵥ ω) • C) * kwig y y' (w, ω)) = C * momCurr y y' w v := by
    rw [momCurr, ← hy.band.softZ.moment_kwig hy'.band.softZ,
      ← integralZ_const_mul_c]
    exact integralZ_congr fun ω _ => by
      rw [pairZ_eq_dot, dotProduct_comm, mul_smul_comm, smul_mul_assoc]
  by_cases h : Low p w
  · have e := (low_erg.mpr h).ne_zero
    have eq (ω) : L ω = (tdir w ⬝ᵥ ω) • A + ∑ i, (bdir i w ⬝ᵥ ω) • B i := by
      rw [val h]
      simp only [twTime, twImpact, smul_add, Finset.smul_sum, ← mul_smul,
        mul_div_cancel₀ _ e]
    simp only [eq, add_mul, Finset.sum_mul, integralZ_add, integralZ_sum, test]
  · have e (v) : momCurr y y' w v = 0 := by
      have y0 := not_ne_iff.mp ((hy.annular w).mt h)
      have y0' := not_ne_iff.mp ((hy'.annular w).mt h)
      simp [momCurr, y0, y0', kip_zero_left, kip_zero_right]
    have eq : L = fun ω => ∑ i, (Pi.single i 1 ⬝ᵥ ω) • L (Pi.single i 1) :=
      funext fun ω => by simp only [single_dotProduct, one_mul]; exact lin ω
    rw [eq]
    simp only [Finset.sum_mul, integralZ_sum, test, e, mul_zero, Finset.sum_const_zero, add_zero]

lemma sky [MomentTheory] {p : ℝ} (hy : RadBand p y) (hy' : RadBand p y')
    {a : KS2 → KC} (ha : Lifts a)
    {b : KS2 → Fin 3 → KC} (hb : Lifts b) :
    (∫ᶻ w, a (dir w) * momCurr y y' w (tdir w) +
      ∑ i, b (dir w) i * momCurr y y' w (bdir i w)) =
      ∫ᶻ n, mTime y y' n * a n + mImpact y y' n ⬝ᵥ b n ∂kProb2 := by
  simp_rw [mul_comm (mTime y y' _), dotProduct_comm (mImpact y y' _)]
  simp only [dotProduct, integralZ_add, integralZ_sum]
  exact congrArg₂ _ (angVal_int (time_angBand hy hy') ha)
    (Finset.sum_congr rfl (fun i _ => angVal_int (impact_angBand hy hy' i) (hb.apply i)))

lemma second [Through] [ThroughTheory] [KmanTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [PhaseTheory] [SpinTheory] [MomentTheory] [FieldTheory] [PlaneTheory] [PlaneSpinTheory]
    {p : ℝ} (hp : 0 < p) {q q' : K} (hq : Across p q q')
    (hx : RadBand p x) (hx' : RadBand p x') (ex : Function.Even (mρ x x'))
    (hy : RadBand p y) (hy' : RadBand p y') {T : K} (hT : 0 < T) (lT : Low (-100*p) T) :
    (∫ᶻ z, stain x x' z * difZ (broadCut T q q' y y' (z, 0) 0) 0 1) =
      ∫ᶻ n, mρ x x' n * crossAdj (q-q') y y' n ∂kProb2 := by
  have i : IntegrableZ (stain x x') volumeZ := (kip_angBand hx hx').band.softZ.integrableZ
  rw [exchange T q q' i (hy.band.softZ.kwig hy'.band.softZ).integrableZ,
    crossAdj_dual ⟨_, hx⟩ ⟨_, hx'⟩ ⟨_, hy⟩ ⟨_, hy'⟩, neg_sub,
    ← sky hy hy' (crossTime_laws.regular hp hx hx' _).liftsOn
      (crossImpact_laws.regular hp hx hx' _).liftsOn]
  refine integralZ_congr fun w _ =>
    fiber hy hy' w _ _ (fun ω => slope_expansion T _ _ _ ω i) ?_
  intro h ω
  exact first_ray hp hq.symm hx hx' ex hT lT (Z := (w, ω)) h

end Clash
end

section
open ZoomCalc Wave Clash

public theorem makeThroughBridgeTheory [Through] [ThroughTheory] [KmanTheory]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    [PhaseTheory] [SpinTheory] [MomentTheory] [FieldTheory] [PlaneTheory] [PlaneSpinTheory] :
    ThroughBridgeTheory where
  symbolCut_broad hp _ _ hq _ _ hy hy' ey _ hT lT _ hz := ray hp hq hy hy' ey hT lT hz
  broadCut_zero hp _ _ hq _ _ hy hy' ey _ hT lT _ hz := by
    rw [marginal _ _ _ hy.band.softZ hy'.band.softZ]
    simp only [wing, loc_zero]
    exact ray hp hq hy hy' ey hT lT hz
  broadCut_fst hp _ _ hq _ _ hy hy' ey _ hT lT _ hz := by
    simp only [marginal _ _ _ hy.band.softZ hy'.band.softZ]
    exact first_ray hp hq hy hy' ey hT lT hz
  broadCut_snd hp _ _ hq _ _ hx hx' ex _ _ hy hy' := second hp hq hx hx' ex hy hy'

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.makeThroughBridgeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
