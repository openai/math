module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderWalls
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Cutoffs at the arena walls

Getting suitable masks for use during activation. The margins exist
already in the arena; we just have to get the cutoff precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Year Set

variable [Zoom]

theorem gap {l u : ℝ} (h : l < u) : Low 0 (K.real u - K.real l) := by
  simpa only [map_sub] using (ExactPrice.real (sub_ne_zero.mpr h.ne')).low

namespace Scene
variable [Request] [Design] [Forecast] (a : Scene)

abbrev Margin := a.hall.Margin a.X a.y.x

theorem buffer_cost : Hall.Margin.cost a.y.x + a.y.x ≤ a.buffer := by
  unfold Hall.Margin.cost
  eprice [a.y.pos]

variable {a : Scene} (m : a.Margin)
include m

theorem sweep_in {θ φ : ℝ} (h : θ < φ) : a.scan φ ⊆ a.sweep θ :=
  fun _ x _ hy => m.scan_move (K.real_strictMono h) (gap h) x
    ((mem_disc.mp hy).mono a.buffer_cost)

theorem sight (v : a.Verdict) : a.Sight where
  toVerdict := v
  sweep_in _ h _ := sweep_in m h
  cone_in h _ hz := ⟨hz.1, hz.2.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub_left (K.real_strictMono.monotone h) _) m.X_pos.le))⟩

omit m [Request] [Design] [Forecast] in
private theorem length_lifts : Lifts (Hall.length : KV 3 → K) :=
  LiftsOn.sqrt <| LiftsOn.sum fun i _ => (LiftsOn.id.apply i).mul (LiftsOn.id.apply i)

omit m [Request] [Design] [Forecast] in
private theorem radius_lifts : Lifts (Hall.radius : K4 → K) :=
  length_lifts.comp (.pi fun i => LiftsOn.id.apply i.succ) (mapsTo_univ _ _)

private theorem floor_lifts : Lifts a.hall.floor :=
  ((((radius_lifts.sub (.const 3)).abs).mul (.const 4)).sub (.const 1)).max m.lifts_off

theorem scanMark {θ φ : ℝ} (h : θ < φ) :
    Mark a.same {p | p.2 ∈ a.scan φ} {p | p.2 ∈ a.scan θ} := by
  let A (s : ℝ) := {p : StagePt | Hall.front a.X (K.real s) ≤ a.hall.level p.2}
  let B (s : ℝ) := {p : StagePt | a.hall.floor p.2 ≤ Hall.rim a.X (K.real s)}
  have u : Mark a.same (A φ) (A θ) := by
    refine Mark.threshold (m.lifts_level.comp LiftsOn.id.snd (mapsTo_univ _ _)) ?_
      (m.front_gap (K.real_strictMono h) (gap h)).1 (fun _ h => h)
      (fun _ h => le_of_not_ge h)
    rintro p q ⟨t,b,_,e⟩
    simp only [e, shift_eq, m.level_time, m.level_rot]
  by_cases hm : a.hall.lane = .main
  · have e : Hall.rim a.X (K.real φ) < Hall.rim a.X (K.real θ) :=
      add_lt_add_right (m.extra_gap (K.real_strictMono h) (gap h)).1 _
    have w : Mark a.same (B φ) (B θ) := by
      refine Mark.threshold ((floor_lifts m).comp LiftsOn.id.snd (mapsTo_univ _ _)).neg
        ?_ (neg_lt_neg e) (fun _ h => neg_le_neg h) (fun _ h => neg_le_neg (le_of_not_ge h))
      rintro p q ⟨t,b,_,eq⟩
      simp only [eq, shift_eq, m.floor_time, m.floor_rot]
    exact (u.inter w).mono (fun _ h => ⟨h.1, h.2 hm⟩) (fun _ h => ⟨h.1, fun _ => h.2⟩)
  · exact u.mono (fun _ h => h.1) (fun _ h => ⟨h, fun h => (hm h).elim⟩)

end Scene

/-! ## Period motions -/

open Rotate.Iso
open scoped Matrix

def twist4 (θ : K) : K4 →ₗ[K] K4 := (azMat θ).mulVecLin

theorem twist_rot (θ : K) (x : K4) : twist4 θ x = AxK.rot θ x := azMat_mulVec_eq_rot ..

def twist (θ : K) : KV 3 →ₗ[K] KV 3 where
  toFun ξ := ksp (twist4 θ (ktx 0 ξ))
  map_add' ξ η := by
    rw [show ktx 0 (ξ+η) = _ by simpa using ktx_add 0 0 ξ η, map_add, ksp_add]
  map_smul' r ξ := by
    rw [show ktx 0 (r • ξ) = _ by simpa using ktx_smul r 0 ξ, map_smul, ksp_smul]
    rfl

theorem twist_eq (θ) (ξ) : twist θ ξ = ksp (AxK.rot θ (ktx 0 ξ)) := by
  rw [← twist_rot]
  rfl

private theorem pairVec {n} (ξ : KV n) : pairZ ξ ξ = ξ ⬝ᵥ ξ := by
  simp [pairZ_pi, dotProduct]

theorem twist_dot (θ : K) (ξ) : twist θ ξ ⬝ᵥ twist θ ξ = ξ ⬝ᵥ ξ := by
  rw [twist_eq]
  simpa only [show @Hall.spatialPart K = ksp from rfl, ksp_ktx]
    using Hall.dot_rot θ (ktx 0 ξ) (ktx 0 ξ)

private theorem pair4 (θ : K) (x) :
    pairZ (twist4 θ x) (twist4 θ x) = pairZ x x := by
  rw [pairVec, pairVec]
  let M := (az 0 θ).m
  change (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = _
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

  rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, (az 0 θ).orth, Matrix.one_mulVec]

private theorem motions_of_linear {A M : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] [Reps A M]
    [AddCommGroup M] [Module ℝ M] [RepsCart A M]
    [FiniteDimensional K A] {E : A → A → Prop}
    (h : ∀ ⦃x y⦄, E x y → ∃ T : A →ₗ[K] A, (∀ u, pairZ (T u) (T u) = pairZ u u) ∧
        (∀ u, E (u + x) (T u + y))) :
    Motions E := by
  intro x y e
  obtain ⟨T, hp, hT⟩ := h e
  refine ⟨T, LiftsOn.id.linear T, map_add T, LinearMap.surjective_of_injective ?_, hp, hT⟩
  refine (injective_iff_map_eq_zero T).mpr fun z hz => pairZ_self_eq_zero.mp ?_
  rw [← hp, hz, pairZ_self_eq_zero]

theorem shift_add (t θ : K) (x y : K4) :
    shift t θ (x+y) = twist4 θ x + shift t θ y := by
  rw [add_comm x, shift_pos, shift_pos, pos_add, add_comm]
  rfl

theorem matchPt_motions (r : Credit.Lattice) : Motions (matchPt r) := by
  apply motions_of_linear
  rintro x y ⟨t, θ, j, e⟩
  refine ⟨LinearMap.prodMap LinearMap.id (twist4 θ), fun u => ?_, ?_⟩
  · rw [pairZ_prod, pairZ_prod]
    exact congrArg _ (pair4 θ u.2)
  · rintro ⟨v,u⟩
    refine ⟨t, θ, ⟨?_, j.axial⟩, ?_⟩
    · change Round _ _ ((v + y.1) - (v + x.1)) t
      rw [add_sub_add_left_eq_sub]
      exact j.round
    · change twist4 θ u + y.2 = shift t θ (u + x.2)
      rw [e, shift_add]

def Spins (z z' : Plate.Pt K) : Prop :=
  ∃ t θ, z'.1 = shift t θ z.1 ∧ z'.2 = twist θ z.2

theorem spins_motions : Motions Spins := by
  apply motions_of_linear
  rintro x y ⟨t, θ, e, d⟩
  refine ⟨LinearMap.prodMap (twist4 θ) (twist θ), fun u => ?_, fun u => ?_⟩
  · simp only [pairZ_prod, LinearMap.prodMap_apply, pair4]
    rw [pairVec (twist θ _), twist_dot, pairVec u.2]
  · refine ⟨t, θ, ?_, ?_⟩
    · simp only [Prod.fst_add, LinearMap.prodMap_apply, e, shift_add]
    · simp only [Prod.snd_add, LinearMap.prodMap_apply, d, map_add]

theorem Scene.wax [Request] [Design] [Forecast] {a : Scene} (m : a.Margin) (v : a.Verdict) :
    a.Wax where
  toSight := sight m v
  motions := matchPt_motions _
  sweepMark {t u} h := by
    obtain ⟨s, l, r⟩ := exists_between (Trim.θ_strict h)
    exact (scanMark m r).mono (fun _ h => h mem_disc_self) (fun _ h => sweep_in m l h)

/-! ## Cone masking

First, a signal agreeing with the test signal on band and scan, liftable
everywhere (use a harmlessly floored denominator).
-/

open Hall

private def denom (z : Plate.Pt K) : K :=
  max (radius z.1 * length z.2) (mon 1)

private def softSignal (a : Hall K) (z : Plate.Pt K) : K :=
  let x := z.1; let ξ := z.2
  let c := -(pPhi x ξ) / denom z
  max (|(spatialPart x ⬝ᵥ ξ) / denom z| / a.s)
    (min |a.R x - c| (max |a.R x - 1 / 200| (1 - |c|)))

private theorem denom_pos (z) : 0 < denom z :=
  (mon_pos _).trans_le (le_max_right _ _)

private theorem denominator_lifts : Lifts denom :=
  ((Scene.radius_lifts.comp LiftsOn.id.fst (mapsTo_univ _ _)).mul
    (Scene.length_lifts.comp LiftsOn.id.snd (mapsTo_univ _ _))).max (.const _)

private theorem softSignal_lifts {a : Hall K} (hs : a.s ≠ 0) : Lifts (softSignal a) := by
  have lp : Lifts (fun z : Plate.Pt K => pPhi z.1 z.2) := by
    let l : Lifts (@id (Plate.Pt K)) := LiftsOn.id
    exact ((l.fst.apply 1).mul (l.snd.apply 1)).sub ((l.fst.apply 2).mul (l.snd.apply 0))
  have lc := lp.neg.div denominator_lifts (fun z _ => (denom_pos z).ne')
  have lr : Lifts (fun z : Plate.Pt K => a.R z.1) :=
    ((Scene.radius_lifts.comp LiftsOn.id.fst (mapsTo_univ _ _)).sub (.const 3)).div
      (.const _) (fun _ _ => hs)
  refine LiftsOn.max ?_ ((lr.sub lc).abs.min
    ((lr.sub (.const _)).abs.max ((LiftsOn.const 1).sub lc.abs)))
  have ld : Lifts (fun z : Plate.Pt K => spatialPart z.1 ⬝ᵥ z.2) :=
    LiftsOn.sum fun i _ => (LiftsOn.id.fst.apply i.succ).mul (LiftsOn.id.snd.apply i)
  exact (ld.div denominator_lifts (fun z _ => (denom_pos z).ne')).abs.div (.const _)
    (fun _ _ => hs)

private theorem soft_rot (a : Hall K) (θ : K) (x v : K4) :
    softSignal a (AxK.rot θ x, spatialPart (AxK.rot θ v)) =
      softSignal a (x, spatialPart v) := by
  simp only [softSignal, denom, Hall.R, pPhi_rot, dot_rot, radius_rot, length_rot]

private theorem soft_time (a : Hall K) (t : K) (x : K4) (ξ) :
    softSignal a (AxK.shiftT t x, ξ) = softSignal a (x, ξ) := by
  simp only [softSignal, denom, Hall.R, spatialPart_time, radius_time]
  rfl

private theorem soft_honors (a : Hall K) : Honors Spins (softSignal a) := by
  intro z z' h
  obtain ⟨t, θ, r, s⟩ := h
  rw [show z' = (shift t θ z.1, twist θ z.2) from Prod.ext r s, shift_eq, soft_time, twist_eq]
  have e := soft_rot a θ z.1 (ktx 0 z.2)
  rw [show @Hall.spatialPart K = ksp from rfl, ksp_ktx] at e
  exact e.symm

private theorem soft_eq {z : Plate.Pt K} (a : Hall K)
    (hz : z ∈ Plate.band) (hx : ExactPrice 0 (radius z.1)) :
    softSignal a z = a.signal z.1 z.2 := by
  have l := hx.mul (length_exact hz)
  rw [zero_add] at l
  have nn : 0 ≤ radius z.1 * length z.2 :=
    mul_nonneg (K.sqrt_nonneg _) (K.sqrt_nonneg _)
  have lt := ((Price.mon 1).high zero_lt_one).abs_lt l.low
  unfold softSignal denom
  rw [abs_of_pos (mon_pos _), abs_of_nonneg nn] at lt
  rw [max_eq_left lt.le]
  rfl

namespace Scene
variable [Request] [Design] [Forecast] (a : Scene)

def coneMask (θ φ : ℝ) (f : Plate.Pt K → K) : Prop :=
  Honors Spins f ∧ (∀ z, f z ∈ Icc 0 1) ∧ UniformZ a.soft f ∧
    ∀ z ∈ Plate.band, ExactPrice 0 (radius z.1) →
      (a.cone φ z → f z = 0) ∧ (¬a.cone θ z → f z = 1)

variable {a : Scene} (m : a.Margin)
include m

theorem radius_scan {x} (hx : x ∈ a.scan 0.03) : ExactPrice 0 (radius x) :=
  m.scan_radius_exact (by rw [map_ofScientific]; constructor <;> norm_num) hx

theorem cone_move {θ φ : ℝ} (h : θ < φ) {z z'} (hz : z ∈ Plate.band)
    (r : ExactPrice 0 (radius z.1)) (d : z' ∈ disc a.buffer z) :
    a.cone φ z → a.cone θ z' := by
  have hb : 2*a.y.x ≤ a.buffer := by eprice [a.y.pos]
  exact fun g => m.cone_move (K.real_strictMono h) (gap h) g r hz
    (((mem_disc.mp d).mono hb).fst) (((mem_disc.mp d).mono hb).snd)

omit m in
theorem buffer_pos (a : Scene) : 0 < a.buffer :=
  mul_pos (by norm_num) a.y.B0_pos

omit m in
private theorem radius_move {z z' : Plate.Pt K} (r : ExactPrice 0 (radius z.1))
    (d : z' ∈ disc a.buffer z) : ExactPrice 0 (radius z'.1) := by
  simpa only [add_sub_cancel] using
    r.add ((radius_lip (mem_disc.mp d).fst.price).high a.buffer_pos)

theorem exists_coneMask [IntegrationTheory] [GenericTheory] [ElemTheory]
    {θ φ : ℝ} (h : θ < φ) : ∃ f, a.coneMask θ φ f := by
  obtain ⟨i, hi, hi'⟩ := exists_between h
  obtain ⟨j, hj, hj'⟩ := exists_between hi'
  let A (u : ℝ) := {z | a.hall.coneWidth a.X (K.real u) < softSignal a.hall z}
  let U := {z ∈ Plate.band | ExactPrice 0 (radius z.1) ∧ ¬a.cone θ z}
  let B := {z ∈ Plate.band | ExactPrice 0 (radius z.1) ∧ a.cone φ z}
  have mk : Mark Spins (A i) (A j) := by
    have e : a.hall.coneWidth a.X (K.real j) < a.hall.coneWidth a.X (K.real i) :=
      add_lt_add_right (m.extra_gap (K.real_strictMono hj) (gap hj)).1 _
    exact Mark.threshold (softSignal_lifts m.s_pos.ne') (soft_honors a.hall) e
      (fun _ h => le_of_lt h) (fun _ h => le_of_not_gt h)
  suffices ∃ f, Marks Spins U Bᶜ f ∧ UniformZ a.soft f by
    obtain ⟨f, mf, uf⟩ := this
    exact ⟨f, mf.honors, mf.range, uf, fun _ h r =>
      ⟨fun g => mf.zero (fun n => n ⟨h,r,g⟩), fun g => mf.one ⟨h,r,g⟩⟩⟩
  apply mk.freeze spins_motions Wax.soft_buffer
  · rintro z ⟨hz,r,g⟩ y d
    have hy := Plate.disc_subset_band hz a.buffer_pos.le d
    have ry := radius_move r d
    refine lt_of_not_ge fun h => g (cone_move m hi hy ry (mem_disc.mp d).sub_symm
      ⟨Plate.ne_zero_of_mem_band hy, ?_⟩)
    rwa [soft_eq _ hy ry] at h
  · rintro y h z d ⟨hz,r,g⟩
    have e : y ∈ disc a.buffer z := (mem_disc.mp d).sub_symm
    refine not_lt_of_ge ?_ h
    rw [soft_eq _ (Plate.disc_subset_band hz a.buffer_pos.le e) (radius_move r e)]
    exact (cone_move m hj' hz r e g).2

end Scene

theorem rot_full {θ : K} (h : IntK (θ / (2 * K.pi))) (x : K4) : AxK.rot θ x = x := by
  have e := h.wave_eq_one
  rw [KC.wave, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero K.pi_ne_zero)] at e
  have c : θ.cos = 1 := by simpa using congrArg KC.re e
  have s : θ.sin = 0 := by simpa using congrArg KC.im e
  have az : azMat θ = azMat 0 := by simp [azMat, c, s]
  rw [← azMat_mulVec_eq_rot, az, azMat_zero, Matrix.one_mulVec]

/-! ## Angular mask -/

def spiral (t θ : K) (z : Plate.Pt K) : Plate.Pt K :=
  (shift t θ z.1, twist θ z.2)

theorem spiral_full {t θ : K} (h : IntK (θ / (2 * K.pi))) (z) :
    spiral t θ z = Plate.shift t z := by
  rw [spiral, twist_eq, shift, rot_full h, rot_full h, ksp_ktx]
  rfl

theorem spiral_band {z} (hz : z ∈ Plate.band) (t θ) : spiral t θ z ∈ Plate.band := by
  rw [Plate.mem_band] at *
  change ExactPrice 0 (twist θ _)
  have e : pairZ (twist θ z.2) (twist θ z.2) = pairZ z.2 z.2 := by
    rw [pairVec, twist_dot, pairVec]
  constructor
  · rw [← price_pairZ_self, e, price_pairZ_self]
    exact hz.price
  · rw [← low_pairZ_self, e, low_pairZ_self]
    exact hz.low

namespace Scene
variable [Request] [Design] [Forecast] (a : Scene)

structure Shade (j : Rank) (t u : Trim) (f : Plate.Family K) : Prop where
  lifts : LiftsOn (Function.uncurry f) Plate.familyBand
  hol (z) : z ∈ Plate.familyBand → Hol (Function.uncurry f) (disc a.soft z)
  range (v z) : f v z ∈ Icc 0 1
  period {v v' r θ} : a.group.Jump v v' r θ →
    ∀ z ∈ Plate.band, f v' (spiral r θ z) = f v z
  clear {v z} : z ∈ Plate.band → z.1 ∈ a.scan 0.03 → a.bright u j v z → f v z = 0
  dense {v z} : z ∈ Plate.band → z.1 ∈ a.scan 0.03 → ¬a.bright t j v z → f v z = 1

variable {a : Scene} {j : Rank} (h : a.Wind j)
include h

theorem haze_spiral {v v' r θ} (e : a.group.Jump v v' r θ) (z) (hz : z ∈ Plate.band) :
    (a.plan j).haze v' (spiral r θ z) = (a.plan j).haze v z := by
  by_cases c : a.group.mz = 1
  · have t := e.axial
    rw [c, one_mul] at t
    have eq := (h.period e.round).1 v (Plate.ne_zero_of_mem_band hz)
    rw [spiral_full t]
    rwa [add_sub_cancel] at eq
  · rw [h.still c _ _ (spiral_band hz r θ), h.still c _ _ hz]

theorem shade [IntegrationTheory] [GenericTheory] [ElemTheory] [ArcTheory]
    (m : a.Margin) {t u : Trim} (e : t < u) :
    ∃ f, a.Shade j t u f := by
  obtain ⟨f, n, r, b, g⟩ := exists_coneMask m (Trim.θ_strict e)
  have sm : a.y.B0 ≤ a.soft := le_mul_of_one_le_left a.y.B0_pos.le (by norm_num)
  have k := (h.mist_joint (l := u.h) (u := t.h)).mono sm
  refine ⟨fun v z => 1 - (1 - f z) * (1 - a.mist j u.h t.h v z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (LiftsOn.const 1).sub (((LiftsOn.const 1).sub
      (b.lifts.comp LiftsOn.id.snd (mapsTo_univ _ _))).mul ((LiftsOn.const 1).sub k.lifts))
  · exact fun z hz => (Hol.const 1).sub (((Hol.const 1).sub
      ((b.hol z.2).comp Hol.id.snd (fun _ h => h.snd))).mul ((Hol.const 1).sub (k.hol z hz)))
  · intro v z
    obtain ⟨l, l'⟩ := a.mist_range j u.h t.h v z
    have z0 := sub_nonneg.mpr l'
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left z0
      (sub_le_self _ (r z).1)).trans (sub_le_self _ l)), sub_le_self _ (mul_nonneg
        (sub_nonneg.mpr (r z).2) z0)⟩
  · intro v v' r θ jmp z hz
    have eq : f z = f (spiral r θ z) := n ⟨_, _, rfl, rfl⟩
    simp only [mist, haze_spiral h jmp z hz, ← eq]
  · intro v z hz hx hb
    simp only [(g z hz (radius_scan m hx)).1 hb.1,
      a.mist_zero j (Trim.h_strict e) hb.2, sub_zero, one_mul, sub_self]
  · intro v z hz hx hb
    by_cases c : a.cone t.θ z
    · have hm : ¬ (a.plan j).haze v z ≤ K.real t.h := fun g => hb ⟨c,g⟩
      rw [a.mist_one j (Trim.h_strict e) (le_of_not_ge hm), sub_self, mul_zero, sub_zero]
    · rw [(g z hz (radius_scan m hx)).2 c, sub_self, zero_mul, sub_zero]

end Scene

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Act
