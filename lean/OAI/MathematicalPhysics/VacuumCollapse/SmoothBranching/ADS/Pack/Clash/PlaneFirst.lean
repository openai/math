module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash.PlaneWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLatticeGradient
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd

/-!
# First variation on a central ray

Evaluate the Ward formula using the central value; the required boost
relation for the impact potential is provided by the through theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash

set_option autoImplicit false

noncomputable section

open ZoomCalc Plane Wave Wave.Through
open scoped FastAdd

variable [Zoom]

lemma mkD {A : Type} [Add A] [SMul K A] {x v : A} {f g : A → K} {p q : K}
    (h : HasDifZ f x v p) (k : HasDifZ g x v q) :
    HasDifZ (fun y => KC.mk (f y) (g y)) x v (KC.mk p q) :=
  let L : K × K →ₗ[K] KC := {
    toFun z := KC.mk z.1 z.2
    map_add' := by intros; apply KC.ext <;> simp
    map_smul' := by intros; apply KC.ext <;> simp
  }
  (h.pair k).linear L

lemma dir_boost [KmanTheory] [ArcTheory] {f : KS2 → K}
    (hf : SmoothZ f Set.univ) (Z : Zond) (hz : Z.1 ≠ 0) :
    HasDifZ (fun z => f (dir z)) Z.1 (spBoost (twImpact Z) Z.1)
      (twImpact Z ⬝ᵥ KS2.grad f (dir Z.1)) := by
  obtain ⟨_, h⟩ := hf
  have d := hasDifZ_dir_spBoost (twImpact Z) hz
  rw [twImpact_tangent, zero_smul, sub_zero] at d
  have e := d.comp (h.hol _ trivial).pull_ksph_at
  rw [(KS2.grad_dif h.smoothZ _ _).difZ] at e
  rw [dotProduct_comm]
  simpa only [KSph.toSph_val_self] using e

lemma near_across {p : ℝ} {q q' : K} (h : Across p q q') :
    ∀ᶠ k in nhdsZ q, Across p k q' := by
  filter_upwards [disc_mem_nhdsZ p] with k hk
  change High p (k-q) at hk
  obtain ⟨d, hd, w⟩ := hk
  have v : Price d ((k-q').sin - (q-q').sin) :=
    Price.sin_sub (by rwa [sub_sub_sub_cancel_right])
  unfold Across
  simpa only [add_sub_cancel] using (Low.add h (v.high hd))

variable [Through]

def tilt (τ : K) (y y' : Rad) (b : Fin 3 → K) (n : KS2) : KC :=
  KC.mk (b ⬝ᵥ KS2.grad (total τ (fun x => (mρ y y' x).re)) n)
    (b ⬝ᵥ KS2.grad (total τ (fun x => (mρ y y' x).im)) n)

section
variable [ThroughTheory] [MomentTheory] {p : ℝ} {y y' : Rad}

lemma tilted {τ : K} (hs : τ.sin ≠ 0) (hp : 0 < p)
    (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
    {n : KS2} {b : Fin 3 → K} (hb : b ⬝ᵥ n.1 = 0) :
    τ.sin • (∑ i, b i • crossImpact τ y y' n i) =
      τ.cos • tilt τ y y' b n +
      whole τ (angVal (energyWt (densityBoost b (fun w => kip (y' w) (y w))))) n := by
  have h (x) := angVal_boost (kip_angBand hy hy') b x
  have r := dens_laws.regular hp.le hy hy'
  rw [funext h]
  apply KC.ext
  · simp only [KC.smul_re, KC.re_sum, KC.add_re, crossImpact, KC.mk_re,
      tilt, whole, KC.sub_re, dirDif]
    exact Through.boost hs ⟨fun x => congrArg KC.re (ey x), r.re⟩ hb
  · simp only [KC.smul_im, KC.im_sum, KC.add_im, crossImpact, KC.mk_im,
      tilt, whole, KC.sub_im, dirDif]
    exact Through.boost hs ⟨fun x => congrArg KC.im (ey x), r.im⟩ hb

variable [IntegrationTheory] [GenericTheory] [SpinTheory] [PlaneSpinTheory] [PlaneTheory]
  {T q q' : K}

lemma fast_time (hp : 0 < p) (hq : Across p q q')
    (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
    (hT : 0 < T) (lT : Low (-100*p) T) {z : Sp} (hz : Low p z) :
    difZ (fun k => focus T k q' z (fun w => kip (y' w) (y w))) q 1 =
      erg z • crossTime (q-q') y y' (dir z) := by
  have r := dens_laws.regular hp.le hy hy'
  have h : HasDifZ (fun t => crossVal t y y' (dir z)) (q-q') 1
      (crossTime (q-q') y y' (dir z)) :=
    mkD (total_hasDifZ (Low.ne_zero hq) r.re.smoothZ _)
        (total_hasDifZ (Low.ne_zero hq) r.im.smoothZ _)
  have k : HasDifZ (fun t => crossVal (t-q') y y' (dir z)) q 1
      (crossTime (q-q') y y' (dir z)) := by
    rw [← hasDifZ_line_iff]
    simp only [add_sub_right_comm q]
    exact (hasDifZ_line_iff (f := fun t => crossVal t y y' (dir z)) (x := q-q') (v := 1)).mpr h
  refine ((k.const_smul (erg z)).congr ?_).difZ
  filter_upwards [near_across hq] with _ ht
  exact (ray hp ht hy hy' ey hT lT hz).symm

variable [KmanTheory] [ArcTheory]

lemma fast_line (hp : 0 < p) (hq : Across p q q')
    (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
    (hT : 0 < T) (lT : Low (-100*p) T) {Z : Zond} (hz : Low p Z.1) :
    difZ (fun t : K => focus T q q' (Z.1 + t • spBoost (twImpact Z) Z.1)
      (fun w => kip (y' w) (y w))) 0 1 =
      erg Z.1 • tilt (q-q') y y' (twImpact Z) (dir Z.1) := by
  have r := dens_laws.regular hp.le hy hy'
  have cv : HasDifZ (fun z => crossVal (q-q') y y' (dir z))
      Z.1 (spBoost (twImpact Z) Z.1) (tilt (q-q') y y' (twImpact Z) (dir Z.1)) :=
    mkD (dir_boost ((good_total _).smooth r.re.smoothZ) Z hz.ne_zero)
      (dir_boost ((good_total _).smooth r.im.smoothZ) Z hz.ne_zero)
  have d := (hasDifZ_erg_spBoost _ _).smul cv
  rw [twImpact_tangent, zero_mul, zero_smul, zero_add] at d
  apply HasDifZ.difZ
  apply (hasDifZ_line_iff (f := fun z => focus T q q' z _)).mpr
  apply d.congr
  filter_upwards [disc_mem_nhdsZ p] with z hv
  exact (ray hp hq hy hy' ey hT lT (by
    rw [← add_sub_cancel Z.1 z]
    exact hz.add hv)).symm

@[expose] public def slope (T q q' : K) (y y' : Rad) (Z : Zond) : KC :=
  difZ (wing T q q' Z (fun w => kip (y' w) (y w))) 0 1

public lemma first_ray [ElemTheory] (hp : 0 < p) (hq : Across p q q')
    (hy : RadBand p y) (hy' : RadBand p y') (ey : Function.Even (mρ y y'))
    (hT : 0 < T) (lT : Low (-100*p) T) {Z : Zond} (hz : Low p Z.1) :
    slope T q q' y y' Z =
      erg Z.1 • (twTime Z • crossTime (q-q') y y' (dir Z.1) +
        ∑ i, twImpact Z i • crossImpact (q-q') y y' (dir Z.1) i) := by
  have hf := kip_angBand hy hy'
  apply smul_right_injective KC (Low.ne_zero hq)
  dsimp only
  rw [slope, identity _ _ _ hz.ne_zero hf, fast_time hp hq hy hy' ey hT lT hz,
    fast_line hp hq hy hy' ey hT lT hz, central hp (boost_angBand hf _) hq hz hT lT]
  rw [smul_comm (q-q').sin, smul_add (q-q').sin,
    tilted (Low.ne_zero hq) hp hy hy' ey (twImpact_tangent Z)]
  rw [smul_comm _ (erg Z.1), smul_comm (q-q').cos, add_assoc, ← smul_add,
    ← smul_add, mul_smul]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Clash
